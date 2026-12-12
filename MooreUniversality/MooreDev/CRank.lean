/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import MooreDev.CRank.Rel
public import MooreDev.CRank.Quot
public import MooreDev.CRank.Stages
public import MooreDev.CRank.Thm43

/-!
# [MR] Definition 4.2 and Theorem 4.3: condensation maps and the C-rank

Umbrella module. See `MooreDev/CRank/PROGRESS.md`.

- `CRank/Rel.lean`: the condensation relation `x ∼ y` (`condRel`), an equivalence relation with
  convex classes.
- `CRank/Quot.lean`: convex setoids, the induced order on the quotient, one condensation step
  (`condSetoid`), directed suprema of setoids.
- `CRank/Stages.lean`: [MR] Definition 4.2 (`stage`, `c`, `Aα`).
- `CRank/Thm43.lean`: [MR] Theorem 4.3 (`theorem_4_3`) and the C-rank (`cRank`).
-/
