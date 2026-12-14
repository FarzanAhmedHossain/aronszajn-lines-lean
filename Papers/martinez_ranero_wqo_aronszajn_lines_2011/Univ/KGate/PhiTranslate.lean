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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsSanity

/-!
# K-gate, part 8: GF6 Lemma K5T, `KLMVPhi T F → PhiProp T F` (GF6 §3.11.0; ZFC)

* `exists_injOn_biUnion` (K5T step 1): a union of `ℵ₁` countable sets of type `Type u` injects into
  `ω₁ = Omega1.{u}` (`Cardinal.mk_biUnion_le` and `ℵ₁ · ℵ₁ = ℵ₁`).
* **Lemma K5T** `phiProp_of_klmvPhi` (steps 2–6): the sequences `U`, `V` read off an injection
  `idx`, the bookkeeping map `ĝ`, and the club `E′ := acc E ∩ {δ : ĝ″δ ⊆ δ}` (strict `acc`,
  erratum E-acc / Decision D-acc; `E′ ⊆ E` by Lemma ACC (a), `acc_subset`). Only (N1)–(N3) are
  used; no property of `T` or `F` is needed.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Cardinal Order Set

/-- **K5T step 1** (indexing; GF6 §3.11.0): if `N ν` is countable for every `ν ∈ E ⊆ ω₁`, then
`⋃_{ν ∈ E} N ν` has cardinality `≤ ℵ₁`, so some `idx : α → ω₁` is injective on it. -/
theorem exists_injOn_biUnion {α : Type u} (E : Set Omega1.{u}) (N : Omega1.{u} → Set α)
    (hN : ∀ ν ∈ E, (N ν).Countable) :
    ∃ idx : α → Omega1.{u}, InjOn idx (⋃ ν ∈ E, N ν) := by
  classical
  have hcard : #(↥(⋃ ν ∈ E, N ν)) ≤ #Omega1.{u} := by
    calc #(↥(⋃ ν ∈ E, N ν)) ≤ #E * ⨆ ν : E, #(N ν.1) := mk_biUnion_le N E
      _ ≤ aleph 1 * aleph 1 := by
        refine mul_le_mul' ((mk_set_le E).trans (mk_ord_toType _).le) (ciSup_le' fun ν ↦ ?_)
        exact (le_aleph0_iff_set_countable.mpr (hN ν.1 ν.2)).trans (aleph0_le_aleph 1)
      _ = aleph 1 := mul_eq_self (aleph0_le_aleph 1)
      _ = #Omega1.{u} := (mk_ord_toType _).symm
  obtain ⟨e⟩ := (le_def _ _).mp hcard
  refine ⟨fun A ↦ if h : A ∈ ⋃ ν ∈ E, N ν then e ⟨A, h⟩ else ⊥, fun A hA B hB hAB ↦ ?_⟩
  simp only [dite_eq_left hA, dite_eq_left hB] at hAB
  exact congrArg Subtype.val (e.injective hAB)

variable {β : Type} {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}

/-- **Lemma K5T** (ZFC; GF6 §3.11.0, new). [KLMV]'s `ϕ(F)`, read as (N1)–(N3) (`KLMVPhi T F`, with
strict `acc` as fixed by erratum E-acc / Decision D-acc), gives `PhiProp T F`.
Step 1: an injection `idx` of `𝒩 := ⋃_{ν ∈ E} N ν` into `ω₁`. Step 2: `U ξ` (resp. `V ξ`) is the
member of `𝒩 ∩ F` (resp. `𝒩 ∩ F^⊥`) with index `ξ`, or `∅`. Step 3: `ĝ ζ` bounds the indices of
the members of `N ν`, `ν ∈ E`, `ν ≤ ζ`. Step 4: `E′ := acc E ∩ closurePoints {ĝ}`, a club `⊆ E`.
Step 5: `idx B < δ` for `δ ∈ E′` and `B ∈ N δ`, by (N2). Step 6: (N3) gives clause (a) or (b). -/
theorem phiProp_of_klmvPhi (h : KLMVPhi T F) : PhiProp T F := by
  classical
  obtain ⟨E, N, hE, hN1, hN2, hN3⟩ := h
  -- Step 1: indexing.
  obtain ⟨idx, hidx⟩ := exists_injOn_biUnion E N fun ν hν ↦ (hN1 ν hν).1
  have hmem : ∀ ν ∈ E, ∀ A ∈ N ν, A ∈ ⋃ ν ∈ E, N ν := fun ν hν A hA ↦ mem_biUnion hν hA
  -- Step 2: the two sequences.
  let U : Omega1.{u} → Set (Node.{u} β) := fun ξ ↦
    if h : ∃ A ∈ (⋃ ν ∈ E, N ν) ∩ F, idx A = ξ then h.choose else ∅
  let V : Omega1.{u} → Set (Node.{u} β) := fun ξ ↦
    if h : ∃ B ∈ (⋃ ν ∈ E, N ν) ∩ perp T F, idx B = ξ then h.choose else ∅
  have hU : ∀ ξ, U ξ ∈ F ∨ U ξ = ∅ := by
    intro ξ
    by_cases h : ∃ A ∈ (⋃ ν ∈ E, N ν) ∩ F, idx A = ξ
    · have hUξ : U ξ = h.choose := dite_eq_left h
      exact Or.inl (hUξ ▸ h.choose_spec.1.2)
    · exact Or.inr (dite_eq_right h)
  have hV : ∀ ξ, V ξ ∈ perp T F ∨ V ξ = ∅ := by
    intro ξ
    by_cases h : ∃ B ∈ (⋃ ν ∈ E, N ν) ∩ perp T F, idx B = ξ
    · have hVξ : V ξ = h.choose := dite_eq_left h
      exact Or.inl (hVξ ▸ h.choose_spec.1.2)
    · exact Or.inr (dite_eq_right h)
  have hUidx : ∀ A ∈ (⋃ ν ∈ E, N ν) ∩ F, U (idx A) = A := by
    intro A hA
    have h : ∃ A' ∈ (⋃ ν ∈ E, N ν) ∩ F, idx A' = idx A := ⟨A, hA, rfl⟩
    have hUA : U (idx A) = h.choose := dite_eq_left h
    rw [hUA]
    exact hidx h.choose_spec.1.1 hA.1 h.choose_spec.2
  have hVidx : ∀ B ∈ (⋃ ν ∈ E, N ν) ∩ perp T F, V (idx B) = B := by
    intro B hB
    have h : ∃ B' ∈ (⋃ ν ∈ E, N ν) ∩ perp T F, idx B' = idx B := ⟨B, hB, rfl⟩
    have hVB : V (idx B) = h.choose := dite_eq_left h
    rw [hVB]
    exact hidx h.choose_spec.1.1 hB.1 h.choose_spec.2
  -- Step 3: the bookkeeping map `ĝ`.
  have hS : ∀ ζ, (idx '' ⋃ ν ∈ E ∩ Iic ζ, N ν).Countable := fun ζ ↦
    (((Omega1.countable_Iic ζ).mono inter_subset_right).biUnion
      fun ν hν ↦ (hN1 ν hν.1).1).image idx
  choose g hg using fun ζ ↦ Omega1.exists_gt_of_countable (hS ζ)
  have hgB : ∀ ν ∈ E, ∀ B ∈ N ν, idx B < g ν := fun ν hν B hB ↦
    hg ν (idx B) (mem_image_of_mem idx (mem_biUnion ⟨hν, mem_Iic.mpr le_rfl⟩ hB))
  -- Step 4: the club `E′ := acc E ∩ closurePoints {ĝ}`, contained in `E` (Lemma ACC).
  let E' : Set Omega1.{u} := acc E ∩ closurePoints {g}
  have hE' : IsClub E' :=
    Omega1.isClub_inter (isClub_acc hE) (isClub_closurePoints (countable_singleton g))
  have hE'E : E' ⊆ E := fun δ hδ ↦ acc_subset hE.dirSupClosed hδ.1
  -- Step 5: indices lie below the level.
  have hidx_lt : ∀ δ ∈ E', ∀ B ∈ N δ, idx B < δ := by
    intro δ hδ B hB
    rw [hN2 δ hδ.1] at hB
    obtain ⟨ν, ⟨hνE, hνδ⟩, hBν⟩ := mem_iUnion₂.mp hB
    exact (hgB ν hνE B hBν).trans (hδ.2.2 g (mem_singleton g) ν hνδ)
  -- Step 6: coverage.
  refine ⟨U, V, E', hE', hU, hV, fun t ht htE' ↦ ?_⟩
  rcases hN3 t.len (hE'E htE') t ht rfl with ⟨νt, hνt, h1⟩ | ⟨B, ⟨hBperp, hBN⟩, htB⟩
  · -- Case (1) of (N3): clause (b) of `PhiProp`, with `δt := νt`.
    refine Or.inr ⟨νt, hνt, fun ν hν hνt' hνlen ↦ ?_⟩
    obtain ⟨A, ⟨hAF, hAN⟩, htA⟩ := h1 ν (hE'E hν) hνt' hνlen
    refine ⟨idx A, hidx_lt ν hν A hAN, ?_⟩
    rw [hUidx A ⟨hmem ν (hE'E hν) A hAN, hAF⟩]
    exact htA
  · -- Case (2) of (N3): clause (a) of `PhiProp`, with `ξ := idx B`.
    refine Or.inl ⟨idx B, hidx_lt t.len htE' B hBN, ?_⟩
    rw [hVidx B ⟨hmem t.len (hE'E htE') B hBN, hBperp⟩]
    exact htB

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
