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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma531MA
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Thinning an uncountable antichain of `Q` (G3 32.1, 32.12)

`hasCCC_of_cross` reduces the ccc of `Q = QPoset F R` (G3 31.6) to the following statement about
*thinned* families: for every `ω₁`-sequence `e` of `(m+1)`-tuples from `F` such that

* each `e ξ` is an injective enumeration of a condition (distinct entries are `R`-related),
* the blocks have pairwise distinct heights across different indices, and
* all heights in `e ξ` are `≥ ξ` (G3 32.1, repair (i)),

there are `ξ ≠ η` with all cross pairs `(e ξ i, e η i′)` `R`-related.

The proof is G3 32.1: the ∆-system lemma (PaperLib's `Set.exists_not_countable_pairwise_inter_eq`)
gives a root `r`; removing it preserves compatibility (cross pairs meeting `r` lie inside one
condition, `compat_of_cross`); the size of `F_ξ \ r` is fixed, and it is `≥ 1` because the
antichain is injective. For repair (i) we use that `F` has countable height-initial segments and
the blocks are disjoint, and choose the blocks by the recursion `Prm.exists_rec` so that heights
are *block increasing*: every height in a later block exceeds every height in an earlier one.
This gives distinct heights across blocks and heights `≥ ξ` (a strictly increasing map
`ω₁ → ω₁` is `≥ id`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Forcing

section Thin

variable {α : Type u} {F : Set α} {R : α → α → Prop}

namespace QPoset

theorem ext {q q' : QPoset F R} (h : q.set = q'.set) : q = q' :=
  OrderDual.ofDual.injective (Subtype.ext h)

open scoped Classical in
/-- **G3 32.1** (removing the root): if all cross pairs outside a common part `r` are related,
two conditions are compatible (their union is a condition). -/
theorem compat_of_cross (hR : ∀ x y, R x y → R y x) {q q' : QPoset F R} {r : Finset α}
    (hr : r ⊆ q.set) (hr' : r ⊆ q'.set) (h : ∀ x ∈ q.set \ r, ∀ y ∈ q'.set \ r, R x y) :
    Compat q q' := by
  have hcross : ∀ x ∈ q.set, ∀ y ∈ q'.set, x ≠ y → R x y := by
    intro x hx y hy hxy
    by_cases hxr : x ∈ r
    · exact q'.rel_of_mem (hr' hxr) hy hxy
    by_cases hyr : y ∈ r
    · exact q.rel_of_mem hx (hr hyr) hxy
    exact h x (Finset.mem_sdiff.mpr ⟨hx, hxr⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyr⟩)
  refine compat_iff.mpr ⟨OrderDual.toDual ⟨q.set ∪ q'.set, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact union_subset q.set_subset q'.set_subset
  · intro x hx y hy hxy
    rw [Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact q.rel_of_mem hx hy hxy
    · exact hcross x hx y hy hxy
    · exact hR _ _ (hcross y hy x hx (Ne.symm hxy))
    · exact q'.rel_of_mem hx hy hxy
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end QPoset

open QPoset

/-- **G3 32.1 + 32.12** (thinning, abstractly). If `R` is symmetric, `F` has countable
height-initial segments, and every thinned family (injective blocks of size `m+1` inside
conditions, distinct heights across blocks, heights `≥` the index) has two blocks whose cross pairs
are all related, then `Q = QPoset F R` is ccc. -/
theorem hasCCC_of_cross (hR : ∀ x y, R x y → R y x) (ht : α → Omega1.{u})
    (hlev : ∀ γ, {x | x ∈ F ∧ ht x ≤ γ}.Countable)
    (hcore : ∀ (m : ℕ) (e : Omega1.{u} → Fin (m + 1) → α), (∀ ξ i, e ξ i ∈ F) →
      (∀ ξ i i', i ≠ i' → R (e ξ i) (e ξ i')) →
      (∀ ξ η, ξ ≠ η → ∀ i i', ht (e ξ i) ≠ ht (e η i')) →
      (∀ ξ i, ξ ≤ ht (e ξ i)) →
      ∃ ξ η, ξ ≠ η ∧ ∀ i i', R (e ξ i) (e η i')) :
    HasCCC (QPoset F R) := by
  classical
  refine ⟨fun 𝒜 h𝒜 ↦ ?_⟩
  by_contra hnc
  obtain ⟨ac, hacinj, hac𝒜⟩ := exists_injective_omega1 hnc
  -- the ∆-system lemma
  obtain ⟨J, -, r, hJ, hrJ, hJr⟩ := Set.exists_not_countable_pairwise_inter_eq
    (F := fun ξ ↦ (ac ξ).set) (S := univ) Omega1.not_countable_univ
  -- fix the size of `F_ξ \ r`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ {ξ | ξ ∈ J ∧ ((ac ξ).set \ r).card = k}.Countable := by
    by_contra! hcnt
    have hU : (⋃ k : ℕ, {ξ | ξ ∈ J ∧ ((ac ξ).set \ r).card = k}).Countable :=
      countable_iUnion hcnt
    refine hJ (hU.mono fun ξ hξ ↦ ?_)
    rw [Set.mem_iUnion]
    exact ⟨((ac ξ).set \ r).card, hξ, rfl⟩
  rcases k with _ | m
  · -- size `0`: all `F_ξ` equal the root, contradicting injectivity
    obtain ⟨ξ, hξ, η, hη, hne⟩ : ∃ ξ ∈ {ξ | ξ ∈ J ∧ ((ac ξ).set \ r).card = 0},
        ∃ η ∈ {ξ | ξ ∈ J ∧ ((ac ξ).set \ r).card = 0}, ξ ≠ η := by
      by_contra! h
      exact hk (Set.Subsingleton.countable fun ξ hξ η hη ↦ h ξ hξ η hη)
    have hG : ∀ ζ, ζ ∈ J → ((ac ζ).set \ r).card = 0 → (ac ζ).set = r := fun ζ hζ h0 ↦ by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact le_antisymm h0 (hrJ ζ hζ)
    exact hne (hacinj (QPoset.ext ((hG ξ hξ.1 hξ.2).trans (hG η hη.1 hη.2).symm)))
  -- size `m + 1`
  obtain ⟨kk, hkkinj, hkkS⟩ := exists_injective_omega1 hk
  set H : Omega1.{u} → Finset α := fun ν ↦ (ac (kk ν)).set \ r with hHdef
  have hHcard : ∀ ν, (H ν).card = m + 1 := fun ν ↦ (hkkS ν).2
  have hHne : ∀ ν, (H ν).Nonempty := fun ν ↦ by
    rw [← Finset.card_pos, hHcard]
    exact Nat.succ_pos m
  have hHF : ∀ ν, ∀ x ∈ H ν, x ∈ F := fun ν x hx ↦
    (ac (kk ν)).set_subset (Finset.mem_sdiff.mp hx).1
  have hHeq : ∀ ν ν' x, x ∈ H ν → x ∈ H ν' → ν = ν' := by
    intro ν ν' x hx hx'
    by_contra hne
    have h := hJr (hkkS ν).1 (hkkS ν').1 (hkkinj.ne hne)
    simp only [hHdef, Finset.mem_sdiff] at hx hx'
    exact hx.2 (h ▸ Finset.mem_inter.mpr ⟨hx.1, hx'.1⟩)
  -- only countably many blocks have an element of height `≤ γ`
  have hbad : ∀ γ, {ν | ∃ x ∈ H ν, ht x ≤ γ}.Countable := by
    intro γ
    refine ((hlev γ).biUnion fun x _ ↦ (?_ : {ν | x ∈ H ν}.Countable)).mono ?_
    · exact Set.Subsingleton.countable fun ν hν ν' hν' ↦ hHeq ν ν' x hν hν'
    · rintro ν ⟨x, hx, hxγ⟩
      exact mem_biUnion (x := x) ⟨hHF ν x hx, hxγ⟩ hx
  choose b hb using fun γ ↦ Omega1.exists_gt_of_countable (hbad γ)
  have hbig : ∀ γ ν, b γ ≤ ν → ∀ x ∈ H ν, γ < ht x := by
    intro γ ν hν x hx
    by_contra hxγ
    exact absurd (hb γ ν ⟨x, hx, not_lt.mp hxγ⟩) (not_lt.mpr hν)
  -- block-increasing recursion
  obtain ⟨sel, hsel⟩ := Prm.exists_rec fun ν ↦ b ((H ν).sup ht) ⊔ ν
  have hselmono : StrictMono sel := fun η ξ h ↦ le_sup_right.trans_lt (hsel ξ η h)
  have hblock : ∀ η ξ, η < ξ → ∀ x ∈ H (sel η), ∀ x' ∈ H (sel ξ), ht x < ht x' := by
    intro η ξ h x hx x' hx'
    exact (Finset.le_sup hx).trans_lt
      (hbig _ _ (le_sup_left.trans (hsel ξ η h).le) x' hx')
  -- the enumerations
  let en : ∀ ξ, Fin (m + 1) ≃ H (sel ξ) := fun ξ ↦ ((H (sel ξ)).equivFinOfCardEq
    (hHcard (sel ξ))).symm
  let e : Omega1.{u} → Fin (m + 1) → α := fun ξ i ↦ (en ξ i).1
  have heH : ∀ ξ i, e ξ i ∈ H (sel ξ) := fun ξ i ↦ (en ξ i).2
  have heinj : ∀ ξ i i', i ≠ i' → e ξ i ≠ e ξ i' := fun ξ i i' hne h ↦
    hne ((en ξ).injective (Subtype.ext h))
  have heG : ∀ ξ i, e ξ i ∈ (ac (kk (sel ξ))).set := fun ξ i ↦
    (Finset.mem_sdiff.mp (heH ξ i)).1
  have hesurj : ∀ ξ, ∀ x ∈ H (sel ξ), ∃ i, e ξ i = x := fun ξ x hx ↦
    ⟨(en ξ).symm ⟨x, hx⟩, by simp [e]⟩
  -- heights `≥` the index
  let μ : Omega1.{u} → Omega1.{u} := fun ξ ↦ (H (sel ξ)).inf' (hHne (sel ξ)) ht
  have hμ : StrictMono μ := by
    intro η ξ h
    obtain ⟨x, hx, hxμ⟩ := Finset.exists_mem_eq_inf' (hHne (sel η)) ht
    refine (Finset.lt_inf'_iff (hHne (sel ξ))).mpr fun x' hx' ↦ ?_
    change (H (sel η)).inf' _ ht < ht x'
    rw [hxμ]
    exact hblock η ξ h x hx x' hx'
  obtain ⟨ξ, η, hne, hcross⟩ := hcore m e (fun ξ i ↦ hHF _ _ (heH ξ i))
    (fun ξ i i' hii' ↦ (ac (kk (sel ξ))).rel_of_mem (heG ξ i) (heG ξ i') (heinj ξ i i' hii'))
    (fun ξ η hne i i' ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hblock ξ η h _ (heH ξ i) _ (heH η i')).ne
      · exact (hblock η ξ h _ (heH η i') _ (heH ξ i)).ne')
    (fun ξ i ↦ hμ.le_apply.trans (Finset.inf'_le ht (heH ξ i)))
  have hne' : ac (kk (sel ξ)) ≠ ac (kk (sel η)) := fun h ↦
    hne (hselmono.injective (hkkinj (hacinj h)))
  refine h𝒜 (hac𝒜 _) (hac𝒜 _) hne' (compat_of_cross hR (hrJ _ (hkkS _).1) (hrJ _ (hkkS _).1)
    fun x hx x' hx' ↦ ?_)
  obtain ⟨i, rfl⟩ := hesurj ξ x hx
  obtain ⟨i', rfl⟩ := hesurj η x' hx'
  exact hcross i i'

end Thin

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
