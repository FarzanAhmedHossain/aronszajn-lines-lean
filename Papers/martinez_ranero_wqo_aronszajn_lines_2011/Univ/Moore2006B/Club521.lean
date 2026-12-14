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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Basic

/-!
# Lemma 5.21 for clubs `E ∈ 𝓔` (G3 §1.4; used in 22.12 and 31.8)

`lemma_5_21` (file `Lemma521`) is stated for a family of T-models that catches every uncountable
`Z ⊆ T`. Here it is specialised to the form of G3 §1.4: the T-models of the elements of a club
`E ∈ 𝓔` (`Tower.IsClubE`). An uncountable `Z ⊆ T` has size `ℵ₁` ((H2)), so its code lies in
`H(ℵ₂)` and, by cofinality of `E`, in some `P ∈ E`; then `Z` is a set of the T-model of `P`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-- Every `Z ⊆ T` (for `T` with countable levels) has its code in some element of a club
`E ∈ 𝓔`: `|Z| ≤ ℵ₁`, so `setCode Z ∈ H(ℵ₂)`, and `E` is cofinal in `[H(ℵ₂)]^{≤ℵ₀}`. -/
theorem exists_mem_setCode_mem_of_isClubE (hT : ∀ α, (level T α).Countable) {E : ZFSet.{u}}
    (hE : tw.IsClubE E) {Z : Set (Node.{u} Bool)} (hZT : Z ⊆ T) : ∃ P ∈ E, setCode Z ∈ P := by
  have hZ : setCode Z ∈ H_ (aleph 2) := setCode_mem_hereditarilyLt le_rfl
    ((mk_le_mk_of_subset hZT).trans (card_le_aleph_one_of_countable_level hT))
  obtain ⟨P, hPE, hZP⟩ := hE.isZFClub.cofinal {setCode Z}
    (fun z hz ↦ (ZFSet.mem_singleton.mp hz) ▸ hZ)
    ((Set.countable_singleton (setCode Z)).mono fun z hz ↦ ZFSet.mem_singleton.mp hz)
  exact ⟨P, hPE, hZP (ZFSet.mem_singleton.mpr rfl)⟩

/-- **[M06] Lemma 5.21** (ZFC; G3 §1.4, proof §3.2) for a club `E ∈ 𝓔`. Let `T` satisfy
(H1)–(H4) and let `X : ω₁ → Fin n → T` be pairwise disjoint tuples (arbitrary enumerations). If
no element of `E` rejects any `X_ξ`, then there are `ξ ≠ η` such that `X_ξ(j) ⊥ X_η(j)` and
`X_ξ(j) ∧ X_η(j) ∈ K` for every `j < n`. This is the form applied in G3 22.12 and 31.8. -/
theorem lemma_5_21_club (hT : IsStandingTree T) (hW : tWit T c ≤ tw.L₀.h) {E : ZFSet.{u}}
    (hE : tw.IsClubE E) {n : ℕ} (X : Omega1.{u} → Fin n → Node.{u} Bool)
    (hXT : ∀ ξ j, X ξ j ∈ T)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (range (X ξ)) (range (X η)))
    (hrej : ∀ ξ, ∀ P ∈ E, ¬ Rej T c K (range (X ξ)) P) :
    ∃ ξ η, ξ ≠ η ∧
      ∀ j, IsTreeIncompatible (X ξ j) (X η j) ∧ Node.meet (X ξ j) (X η j) ∈ K := by
  let Ps : Set (TModel T c) := {M | ∃ P ∈ E, ∃ (hP : TClosed T c (P : Set ZFSet.{u}))
    (hPc : (P : Set ZFSet.{u}).Countable), M = hP.toTModel hT.aTree hPc}
  refine lemma_5_21 hT X hXT hdisj Ps ?_ ?_
  · intro Z hZT _
    obtain ⟨P, hPE, hZP⟩ := exists_mem_setCode_mem_of_isClubE hT.aTree.countable_level hE hZT
    have hP0 := hE.subset_E0 hPE
    exact ⟨_, ⟨P, hPE, tClosed_of_mem_E0 hW hP0, countable_of_mem_E0 hP0, rfl⟩, hZP⟩
  · rintro ξ M ⟨P, hPE, hP, hPc, rfl⟩ hr
    exact hrej ξ P hPE ((rej_iff hT.aTree hP hPc).mpr hr)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
