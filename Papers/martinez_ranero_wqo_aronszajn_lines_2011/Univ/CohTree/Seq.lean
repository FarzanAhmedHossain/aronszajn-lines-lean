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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsSanity

/-!
# Todorčević's coherent finite-to-one sequence on `ω₁` (GB1b §2, D1; L1)

The sequence is `cohSeq` of `CountrymanExistence.lean` (Todorčević's construction by well-founded
recursion along ladders), on the well-order `ω₁`. Its two properties (F) and (Coh) are
`isCoherentFiniteToOne_cohSeq`, since every initial segment of `ω₁` is countable.

## Main declarations

* `CohTree.eSeq`: the sequence on `ω₁` (GB1b §3, "Throughout, e := cohSeq").
* `CohTree.eSeq_finite` (F) and `CohTree.eSeq_coh` (Coh) (GB1b §1.4).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

namespace CohTree

/-- The coherent finite-to-one sequence `e` on `ω₁` (GB1b §3: "Throughout, e := `cohSeq`"; D1).
`eSeq α` is read as a map on `Iio α`. -/
noncomputable def eSeq : Omega1.{u} → Omega1.{u} → ℕ :=
  cohSeq

/-- **(F)** (GB1b §1.4): `{ξ < α : e α ξ ≤ n}` is finite. -/
theorem eSeq_finite (α : Omega1.{u}) (n : ℕ) : {ξ | ξ < α ∧ eSeq α ξ ≤ n}.Finite :=
  (isCoherentFiniteToOne_cohSeq Omega1.countable_Iio).1 α n

/-- **(Coh)** (GB1b §1.4): for `β ≤ α`, `{ξ < β : e β ξ ≠ e α ξ}` is finite. -/
theorem eSeq_coh {β α : Omega1.{u}} (h : β ≤ α) :
    {ξ | ξ < β ∧ eSeq β ξ ≠ eSeq α ξ}.Finite :=
  (isCoherentFiniteToOne_cohSeq Omega1.countable_Iio).2 β α h

end CohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
