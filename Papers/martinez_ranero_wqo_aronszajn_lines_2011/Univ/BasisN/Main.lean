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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.PartE
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Thin
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.TheoremN
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.PartA2

/-!
# G1c: `BasisN` (Theorem 12; blueprint B10–B12)

Moore's basis theorem for Aronszajn lines in the form `BasisN` (G1c).

* `nT_of_relCat`: G1c Theorem N (Part D), with Theorem Th (Part B, `thinStmt`) discharged under
  PFA; the remaining input is `RelCAT(T)` for `T = cohTree` (Part A, Theorem R).
* `basisN_of_relCat`: G1c Theorem 12 (Part E) from Theorem N, for any proof of Theorem R.
* `basisN_of`: **G1c Theorem 12** from K5 (`PhiPFA`), with Theorem R from B7 (`relCat_cohTree`,
  Part A).
* `basisN`: **`BasisN`**, with K5 from `Univ/KGate/` (`phiPFA`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

/-- **G1c Theorem N** (Part D, §3 D1–D8), with Theorem Th (Part B) discharged under PFA: if
`RelCAT(T)` holds for `T = cohTree` (G1c Part A, Theorem R), then `(N_T)` holds. -/
theorem nT_of_relCat (hPFA : Forcing.ProperForcingAxiom.{u}) (hRel : RelCAT cohTree.{u}) :
    NT.{u} :=
  nT_of_thin_relCat hPFA (thinStmt hPFA) hRel

/-- **G1c Theorem 12** (Part E) from Theorem N (Part D) and Theorem Th (Part B), for any proof of
G1c Part A, Theorem R (under PFA, `RelCAT(T)` for `T = cohTree`). -/
theorem basisN_of_relCat
    (hRel : Forcing.ProperForcingAxiom.{u} → RelCAT cohTree.{u}) : BasisN.{u} :=
  basisN_of_nT fun hPFA ↦ nT_of_relCat hPFA (hRel hPFA)

/-- **G1c Theorem 12** (Moore 2009, Thm 1.2 in the form `BasisN`; blueprint B12): K5 (`PhiPFA`)
implies `BasisN`. Theorem R (Part A) is `relCat_cohTree`, from Theorem B7-G3
(`Univ/Moore2006B/`); Theorem Th (Part B) is `thinStmt`; Theorem N (Part D) is `nT_of_thin_relCat`
with Lemma W (Part C); Part E is `basisN_of_nT` with GF6 Theorem M8 and GB1b Theorem 2. -/
theorem basisN_of (hK : PhiPFA.{u}) : BasisN.{u} :=
  basisN_of_relCat fun hPFA ↦ relCat_cohTree hK hPFA

/-- **`BasisN`** (Moore 2009, Thm 1.2; G1c Theorem 12): under PFA, every Aronszajn line embeds
`C_T` or its reverse, for the Countryman line `C_T = toLexSet cohTree`, and `C_T` embeds into
every Aronszajn line that embeds into it. K5 is `phiPFA` (`Univ/KGate/PhiPFA.lean`). -/
theorem basisN : BasisN.{u} :=
  basisN_of phiPFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
