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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Thm522

/-!
# Staged towers (G3 §5.1–§5.2)

The witness functions of the `λ`-level (`lamWit522`, ...) mention the posets `∂(K)`, `∂H(K)`, which
are built from the levels `ℵ₂` and `θ₂` of the tower. `Tower.ofLists` builds these two levels
without looking at the `λ`-list, so a witness list computed from a first tower `tw₀` can be put
into the `λ`-list of a second tower with the same lower levels (`exists_tower_of_lists`). For
`lamWit522` the required invariance holds by `rfl` (`Prm` depends on the tower only through
`∂H(K)`).

* `exists_tower_of_lists`: the general staged construction.
* `exists_tower_thm522`: a tower for Theorem 5.22′ (`tWit T c` in the `ℵ₂`-list, `lamWit522` in
  the `λ`-list).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

/-- **Staged towers.** Given an `ℵ₂`-list `h₀` and a `θ₂`-list `h₂` (bounded at their levels and
above) and a `λ`-list `F tw` computed from a tower, invariant under changing the `λ`-list of
`Tower.ofLists h₀ h₂` and bounded at `H(λ)`, there is a tower containing all three. -/
theorem exists_tower_of_lists (h₀ h₂ : Skolem.{u})
    (hb₀ : Closed h₀ (H_ (aleph 2) : Set ZFSet.{u})) (hb₀₂ : Closed h₀ (H_ theta2 : Set ZFSet.{u}))
    (hb₀lam : Closed h₀ (H_ lam : Set ZFSet.{u})) (hb₂ : Closed h₂ (H_ theta2 : Set ZFSet.{u}))
    (hb₂lam : Closed h₂ (H_ lam : Set ZFSet.{u})) (F : Tower.{u} → Skolem.{u})
    (hF : ∀ (hlam hlam' : Skolem.{u}) (hblam : Closed hlam (H_ lam : Set ZFSet.{u}))
      (hblam' : Closed hlam' (H_ lam : Set ZFSet.{u})),
      F (Tower.ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam) =
        F (Tower.ofLists h₀ h₂ hlam' hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam'))
    (hFb : ∀ tw, Closed (F tw) (H_ lam : Set ZFSet.{u})) :
    ∃ tw : Tower.{u}, h₀ ≤ tw.L₀.h ∧ h₀ ⊔ h₂ ≤ tw.L₂.h ∧ F tw ≤ tw.Llam.h := by
  let tw₀ := Tower.ofLists h₀ h₂ h₂ hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hb₂lam
  refine ⟨Tower.ofLists h₀ h₂ (F tw₀) hb₀ hb₀₂ hb₀lam hb₂ hb₂lam (hFb tw₀),
    Tower.le_ofLists_L₀ h₀ h₂ (F tw₀) hb₀ hb₀₂ hb₀lam hb₂ hb₂lam (hFb tw₀),
    Tower.le_ofLists_L₂ h₀ h₂ (F tw₀) hb₀ hb₀₂ hb₀lam hb₂ hb₂lam (hFb tw₀), ?_⟩
  rw [hF (F tw₀) h₂ (hFb tw₀) hb₂lam]
  exact Tower.le_ofLists_Llam h₀ h₂ (F tw₀) hb₀ hb₀₂ hb₀lam hb₂ hb₂lam (hFb tw₀)

/-- **A tower for Theorem 5.22′**: `tWit T c` (G1b) is in the `ℵ₂`-list and `lamWit522` in the
`λ`-list. -/
theorem exists_tower_thm522 {T : Set (Node.{u} Bool)} (hT : ∀ α, (level T α).Countable)
    (c : Node.{u} Bool → ℕ) (K : Set (Node.{u} Bool)) :
    ∃ tw : Tower.{u}, tWit T c ≤ tw.L₀.h ∧ lamWit522 tw T c K ≤ tw.Llam.h := by
  obtain ⟨tw, h0, -, hlam⟩ := exists_tower_of_lists (tWit T c) ⊥
    (closed_tWit_hereditarilyLt hT isRegular_aleph_two le_rfl)
    (closed_tWit_hereditarilyLt hT isRegular_theta2 Tower.aleph_two_le_theta2)
    (closed_tWit_hereditarilyLt hT isRegular_lam Tower.aleph_two_le_lam)
    (fun _ _ _ hy ↦ absurd hy (by simp)) (fun _ _ _ hy ↦ absurd hy (by simp))
    (fun tw ↦ lamWit522 tw T c K) (fun _ _ _ _ ↦ rfl) (fun _ ↦ closed_lamWit522_lam)
  exact ⟨tw, h0, hlam⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
