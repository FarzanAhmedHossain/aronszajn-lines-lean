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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma531Comb

/-!
# The poset `Q` and the MA step (G3 31.6, 31.7, Z7)

For a set `F` and a relation `R`, `QPoset F R` is the poset `Q` of G3 31.6: finite `G ⊆ F` whose
distinct elements are `R`-related, ordered by reverse inclusion (`G′ ≤ G` iff `G ⊆ G′`). It is
closed under subsets and contains the singletons.

* `exists_injective_omega1`: an uncountable set contains an injective `ω₁`-sequence (re-proved
  from `Univ/Minimality/CCC.lean`, to keep `Univ/Moore2006B/` independent of `Univ/Minimality/`).
* `exists_isDenseBelow` (**G3 Z7**): if `Q` is ccc and `F` has elements of arbitrarily large
  height, some `p0 ∈ Q` has every `D_γ = {G : ∃ x ∈ G, ht x > γ}` dense below it. The proof is a
  variant of G3's (no maximal antichain): otherwise each `{x}` has an extension `q_x` with no
  further extension in some `D_{γ_x}`, and the recursion `exists_rec` produces an uncountable
  antichain `⟨q_{x_ξ}⟩`.
* `exists_seq_of_hasCCC` (**G3 31.7**): under PFA (through `MA_ℵ₁`,
  `ProperForcingAxiomAt.exists_generic_mem_of_hasCCC`), there is an `ω₁`-sequence in `F` with
  strictly increasing heights whose distinct members are `R`-related (`F0 = ⋃ G`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

/-- An uncountable set contains an injective `ω₁`-sequence (copied from
`Univ/Minimality/CCC.lean`, `exists_injective_omega1`). -/
theorem exists_injective_omega1 {α : Type u} {S : Set α} (hS : ¬ S.Countable) :
    ∃ g : Omega1.{u} → α, Function.Injective g ∧ ∀ ν, g ν ∈ S := by
  have h1 : #Omega1.{u} ≤ #S := by
    rw [mk_toType, card_ord, aleph_one_le_iff, lt_iff_not_ge, le_aleph0_iff_set_countable]
    exact hS
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h1
  exact ⟨fun ν ↦ (e ν).1, fun _ _ h ↦ e.injective (Subtype.ext h), fun ν ↦ (e ν).2⟩

section QPoset

variable {α : Type u}

/-- **The poset `Q`** (G3 31.6): finite `G ⊆ F` whose distinct elements are `R`-related, ordered by
reverse inclusion. -/
abbrev QPoset (F : Set α) (R : α → α → Prop) : Type u :=
  OrderDual {G : Finset α // (G : Set α) ⊆ F ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → R x y}

namespace QPoset

variable {F : Set α} {R : α → α → Prop}

/-- The finite set of a condition. -/
def set (q : QPoset F R) : Finset α :=
  (OrderDual.ofDual q).1

theorem set_subset (q : QPoset F R) : (q.set : Set α) ⊆ F :=
  (OrderDual.ofDual q).2.1

theorem rel_of_mem (q : QPoset F R) {x y : α} (hx : x ∈ q.set) (hy : y ∈ q.set) (hxy : x ≠ y) :
    R x y :=
  (OrderDual.ofDual q).2.2 x hx y hy hxy

theorem le_iff {q q' : QPoset F R} : q ≤ q' ↔ q'.set ⊆ q.set :=
  Iff.rfl

/-- The condition `{x}`. -/
def single (x : α) (hx : x ∈ F) : QPoset F R :=
  OrderDual.toDual ⟨{x}, by simpa using hx, fun a ha b hb hab ↦ by
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab⟩

theorem mem_single_set (x : α) (hx : x ∈ F) : x ∈ (single (R := R) x hx).set :=
  Finset.mem_singleton_self x

end QPoset

open QPoset

variable {F : Set α} {R : α → α → Prop}

/-- **G3 Z7** (variant). If `Q = QPoset F R` is ccc and `F` has elements of arbitrarily large
height, then some `p0 ∈ Q` has every `D_γ = {G ∈ Q : ∃ x ∈ G, γ < ht x}` dense below it. -/
theorem exists_isDenseBelow (ht : α → Omega1.{u}) (hF : ∀ γ, ∃ x ∈ F, γ < ht x)
    (hccc : HasCCC (QPoset F R)) :
    ∃ p0 : QPoset F R, ∀ γ, IsDenseBelow p0 {q : QPoset F R | ∃ x ∈ q.set, γ < ht x} := by
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  choose x hxF hx using hF
  have h1 : ∀ ξ, ∃ γ, ∃ q ≤ single (R := R) (x ξ) (hxF ξ),
      ∀ r ≤ q, ¬ ∃ y ∈ r.set, γ < ht y := by
    intro ξ
    obtain ⟨γ, hγ⟩ := hcon (single (x ξ) (hxF ξ))
    simp only [IsDenseBelow, not_forall, not_exists, not_and] at hγ
    obtain ⟨q, hq, hr⟩ := hγ
    exact ⟨γ, q, hq, fun r hrq hrD ↦ hr r hrq hrD⟩
  choose γ q hq hqr using h1
  obtain ⟨g, hg⟩ := Prm.exists_rec γ
  have hxq : ∀ ξ, x (g ξ) ∈ (q (g ξ)).set := fun ξ ↦ (hq (g ξ)) (mem_single_set _ (hxF (g ξ)))
  -- for `η < ξ`, no extension of `q (g η)` contains `x (g ξ)`
  have hkey : ∀ η ξ, η < ξ → ∀ r ≤ q (g η), x (g ξ) ∉ r.set := fun η ξ hηξ r hr hmem ↦
    hqr (g η) r hr ⟨x (g ξ), hmem, (hg ξ η hηξ).trans (hx (g ξ))⟩
  have hinj : Function.Injective fun ξ ↦ q (g ξ) := by
    intro η ξ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h' : x (g ξ) ∈ (q (g η)).set := by
        have := hxq ξ
        simp only at h
        rwa [← h] at this
      exact hkey η ξ hlt (q (g η)) le_rfl h'
    · have h' : x (g η) ∈ (q (g ξ)).set := by
        have := hxq η
        simp only at h
        rwa [h] at this
      exact hkey ξ η hlt (q (g ξ)) le_rfl h'
  have hanti : IsAntichain Compat (range fun ξ ↦ q (g ξ)) := by
    rintro _ ⟨η, rfl⟩ _ ⟨ξ, rfl⟩ hne hc
    obtain ⟨r, hr1, hr2⟩ := compat_iff.mp hc
    have hne' : η ≠ ξ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hkey η ξ hlt r hr1 (hr2 (hxq ξ))
    · exact hkey ξ η hlt r hr2 (hr1 (hxq η))
  have hc := hccc.countable_of_isAntichain hanti
  have := hc.to_subtype
  exact Omega1.not_countable_univ (countable_univ_iff.mpr (Function.Injective.countable
    (f := fun ξ ↦ (⟨q (g ξ), mem_range_self ξ⟩ : range fun ξ ↦ q (g ξ)))
    fun a b h ↦ hinj (congrArg Subtype.val h)))

/-- **G3 31.7** (MA step). Under PFA, if `Q = QPoset F R` is ccc and `F` has elements of
arbitrarily large height, then there is an `ω₁`-sequence `f` in `F` with strictly increasing
heights whose distinct members are `R`-related (it enumerates part of `F0 = ⋃ G` for a filter `G`
meeting every `D_γ`). -/
theorem exists_seq_of_hasCCC (hpfa : Forcing.ProperForcingAxiom.{u}) (ht : α → Omega1.{u})
    (hF : ∀ γ, ∃ x ∈ F, γ < ht x) (hccc : HasCCC (QPoset F R)) :
    ∃ f : Omega1.{u} → α, (∀ ξ, f ξ ∈ F) ∧ StrictMono (ht ∘ f) ∧
      ∀ ξ η, ξ ≠ η → R (f ξ) (f η) := by
  obtain ⟨p0, hp0⟩ := exists_isDenseBelow ht hF hccc
  let D : Omega1.{u} → Set (QPoset F R) := fun γ ↦ {q | ∃ x ∈ q.set, γ < ht x}
  have hcard : #(range D) ≤ (aleph 1 : Cardinal.{u}) := mk_range_le.trans_eq mk_omega1
  obtain ⟨G, -, hgen⟩ := ProperForcingAxiomAt.exists_generic_mem_of_hasCCC (P := QPoset F R)
    (hpfa := hpfa) p0 (range D) (by rintro _ ⟨γ, rfl⟩; exact hp0 γ) hcard
  have hD : ∀ γ, ∃ q ∈ G, ∃ x ∈ q.set, γ < ht x := fun γ ↦ by
    obtain ⟨q, ⟨x, hx, hγ⟩, hqG⟩ := hgen (D γ) ⟨γ, rfl⟩
    exact ⟨q, hqG, x, hx, hγ⟩
  choose q hqG x hxq hγx using hD
  obtain ⟨g, hg⟩ := Prm.exists_rec fun γ ↦ ht (x γ)
  have hmono : StrictMono (ht ∘ fun ξ ↦ x (g ξ)) := fun η ξ hηξ ↦
    (hg ξ η hηξ).trans (hγx (g ξ))
  refine ⟨fun ξ ↦ x (g ξ), fun ξ ↦ (q (g ξ)).set_subset (hxq (g ξ)), hmono, fun ξ η hne ↦ ?_⟩
  obtain ⟨r, -, hr1, hr2⟩ := G.directed _ (hqG (g ξ)) _ (hqG (g η))
  exact r.rel_of_mem (hr1 (hxq (g ξ))) (hr2 (hxq (g η)))
    fun h ↦ hne (hmono.injective (congrArg ht h))

end QPoset

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
