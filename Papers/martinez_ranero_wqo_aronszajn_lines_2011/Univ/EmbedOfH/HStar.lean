/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) Instytut Matematyczny PAN,
   2011, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied. See README.md.
   This module is part of the proofs of results that [MR] cites from J. T. Moore and
   S. Todorcevic; these proofs are not adapted from [MR] (see README.md for their sources).
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Delta

/-!
# G2 E4: Proposition B (G2 §3.2)

* `HStar A D` is **(H\*)(A, D)** of G2 §1.2, stated for an uncountable set `S` of indices in a type
  `Γ : Type u` and maps injective on `S` (the form used by the Clique Lemma).
* `hStar_of_forall_embedding`: **(H) ⟹ (H\*)** for a Countryman line `D` (G2 §3.2).
* `HStar.exists_finset`: the iteration **(H\*_k)**, over a finite set of coordinates.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Set

/-- **(H\*)(A, D)** (G2 §1.2): for every uncountable set `S` of indices and maps `x : Γ → A`,
`y : Γ → D` injective on `S`, some uncountable `S' ⊆ S` has `x ξ < x η ↔ y ξ < y η` on `S'`. -/
def HStar (A : Type u) [LinearOrder A] (D : Type u) [LinearOrder D] : Prop :=
  ∀ (Γ : Type u) (S : Set Γ) (x : Γ → A) (y : Γ → D), ¬ S.Countable → InjOn x S → InjOn y S →
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ ξ ∈ S', ∀ η ∈ S', (x ξ < x η ↔ y ξ < y η)

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- **Proposition B**, `(H) ⟹ (H*)` (G2 §3.2): if `D` is Countryman and every uncountable subset of
`A` contains a copy of `D`, then `(H*)(A, D)` holds. -/
theorem hStar_of_forall_embedding (hC : IsCountryman D)
    (hH : ∀ X : Set A, ¬ X.Countable → Nonempty (D ↪o X)) : HStar A D := by
  intro Γ S x y hS hx hy
  obtain ⟨hDunc, K, hKcov, hKchain⟩ := hC
  have hX : ¬ (x '' S).Countable := fun h ↦ hS (MapsTo.countable_of_injOn (mapsTo_image x S) hx h)
  obtain ⟨e⟩ := hH (x '' S) hX
  have hsec : ∀ d : D, ∃ ξ ∈ S, x ξ = (e d : A) := fun d ↦ (e d).2
  choose ξ hξS hξx using hsec
  have hξinj : Function.Injective ξ := fun d d' h ↦
    e.injective (Subtype.ext (by rw [← hξx d, ← hξx d', h]))
  -- pigeonhole on the countable chain cover of `D × D`
  obtain ⟨n, hn⟩ := exists_not_countable_of_forall_exists_mem (not_countable_iff.mpr hDunc)
    (fun n ↦ {d : D | (d, y (ξ d)) ∈ K n}) (fun d ↦ hKcov (d, y (ξ d)))
  set Y := {d : D | (d, y (ξ d)) ∈ K n} with hY
  -- along `Y`, the order of `D` agrees with the order of the `y`-values
  have hmono : ∀ d ∈ Y, ∀ d' ∈ Y, d < d' → y (ξ d) < y (ξ d') := by
    intro d hd d' hd' hlt
    have hne : (d, y (ξ d)) ≠ (d', y (ξ d')) := fun h ↦ hlt.ne (congrArg Prod.fst h)
    rcases hKchain n hd hd' hne with h | h
    · refine lt_of_le_of_ne (Prod.mk_le_mk.mp h).2 fun h' ↦ hlt.ne (hξinj ?_)
      exact hy (hξS d) (hξS d') h'
    · exact absurd (Prod.mk_le_mk.mp h).1 (not_le.mpr hlt)
  refine ⟨ξ '' Y, ?_, ?_, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact hξS d
  · exact fun h ↦ hn (MapsTo.countable_of_injOn (mapsTo_image ξ Y) hξinj.injOn h)
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩
    have hxe : x (ξ d) < x (ξ d') ↔ d < d' := by
      rw [hξx d, hξx d', Subtype.coe_lt_coe, e.lt_iff_lt]
    rw [hxe]
    refine ⟨hmono d hd d' hd', fun h ↦ ?_⟩
    rcases lt_trichotomy d d' with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hmono d' hd' d hd hgt) (not_lt.mpr h.le)

/-- **(H\*_k)** (G2 §3.2): `(H*)` applied once per coordinate aligns finitely many pairs of
injective coordinates on one uncountable set. -/
theorem HStar.exists_finset (hH : HStar A D) {Γ : Type u} {κ : Type*} {S : Set Γ}
    (hS : ¬ S.Countable) (x : κ → Γ → A) (y : κ → Γ → D) (hx : ∀ j, InjOn (x j) S)
    (hy : ∀ j, InjOn (y j) S) (J : Finset κ) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ j ∈ J, ∀ ξ ∈ S', ∀ η ∈ S', (x j ξ < x j η ↔ y j ξ < y j η) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S, subset_rfl, hS, by simp⟩
  | insert j J _ ih =>
    obtain ⟨S1, hS1, hS1c, hal⟩ := ih
    obtain ⟨S2, hS2, hS2c, hal2⟩ :=
      hH Γ S1 (x j) (y j) hS1c ((hx j).mono hS1) ((hy j).mono hS1)
    refine ⟨S2, hS2.trans hS1, hS2c, fun i hi ξ hξ η hη ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hal2 ξ hξ η hη
    · exact hal i hi ξ (hS2 hξ) η (hS2 hη)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
