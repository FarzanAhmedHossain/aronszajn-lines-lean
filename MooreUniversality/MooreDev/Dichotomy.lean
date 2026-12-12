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

public import MooreDev.Dichotomy.Interval
public import MooreDev.Dichotomy.Fusion
public import MooreDev.Dichotomy.Mixed
public import MooreDev.Dichotomy.Main
public import MooreDev.Dichotomy.Corollaries
public import MooreDev.Dichotomy.Payoff

/-!
# Moore's dichotomy (Moore 2009, Proposition 6.1; [MR] Theorem 3.12)

Umbrella module. See `MooreDev/Dichotomy/PROGRESS.md`.

- `Dichotomy/Interval.lean`: Lemma AP (`exists_admissible`), Lemma F (`exists_family`), pointed
  intervals (`PInt`) and `C`-mixed lines (`Mixed`).
- `Dichotomy/Fusion.lean`: the fusion along `ζ_C` (`seqP`, `phi`, `phi_strictMono`).
- `Dichotomy/Mixed.lean`: the splitting lemma (`exists_split`) and (★′), a `C`-mixed Aronszajn
  line contains `η_C` (`emb_of_mixed`, `MA(ℵ₁)`).
- `Dichotomy/Main.lean`: Lemma OM (`equi_of_isEmpty_orderDual`), Moore's dichotomy
  (`mooreDichotomy : MooreDichotomy.{u}`) and (★) (`exists_interval_equi`, `star`).
- `Dichotomy/Corollaries.lean`: Theorem W (`emb_of_cDense`) and the characterisation of mixed lines
  (`mixed_tfae`).
- `Dichotomy/Payoff.lean`: the MR package's Theorems 1.2, 1.3, 3.12, 4.5 and 4.8 with `PFA` as the
  only hypothesis (`*_pfa`).
-/
