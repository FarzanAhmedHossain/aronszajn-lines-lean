/-
Unit G1C, Moore 2009 "A universal Aronszajn line", Thm 1.2.
Development harness only (MooreDev); see `MooreDev/BasisN/PROGRESS.md`.
-/
module

public import MooreDev.BasisN.PartE
public import MooreDev.BasisN.TheoremN
public import MooreDev.BasisN.Thin
public import MooreDev.BasisN.PartA2

/-!
# G1c: `BasisN` (Theorem 12; blueprint B10–B12)

`design/univ/gates/G1c/proof.md` (round 2, referee ACCEPT).

* `nT_of_relCat`: G1c Theorem N (Part D), with Theorem Th (Part B, `thinStmt`) discharged under
  PFA; the remaining input is `RelCAT(T)` for `T = cohTree` (Part A, Theorem R).
* `basisN_of_relCat`: G1c Theorem 12 (Part E) from Theorem N, for any proof of Theorem R.
* `basisN_of`: **G1c Theorem 12** from K5 (`PhiPFA`), with Theorem R from B7 (`relCat_cohTree`,
  Part A).
* `basisN`: **`BasisN`**, with K5 from unit KG (`phiPFA`).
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
implies `BasisN`. Theorem R (Part A) is `relCat_cohTree`, from Theorem B7-G3 (unit G3); Theorem Th
(Part B) is `thinStmt`; Theorem N (Part D) is `nT_of_thin_relCat` with Lemma W (Part C); Part E is
`basisN_of_nT` with GF6 Theorem M8 and GB1b Theorem 2. -/
theorem basisN_of (hK : PhiPFA.{u}) : BasisN.{u} :=
  basisN_of_relCat fun hPFA ↦ relCat_cohTree hK hPFA

/-- **`BasisN`** (Moore 2009, Thm 1.2; G1c Theorem 12): under PFA, every Aronszajn line embeds
`C_T` or its reverse, for the Countryman line `C_T = toLexSet cohTree`, and `C_T` embeds into
every Aronszajn line that embeds into it. K5 is unit KG's `phiPFA`. -/
theorem basisN : BasisN.{u} :=
  basisN_of phiPFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
