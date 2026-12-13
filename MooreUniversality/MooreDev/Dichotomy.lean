/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source attribution (new proof of a stated result):
   Statement from: Justin Tatch Moore, "A universal Aronszajn line", Math. Res. Lett. 16 (2009),
   121-131, Proposition 6.1, stated there without proof; cited as Theorem 3.12 in Carlos
   Martinez-Ranero, "Well-quasi-ordering Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1, which is copyright (c) the author(s) and licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). The proof of Proposition 6.1 in this
   unit is new (AI-generated Lean 4 formalization) and is not adapted from either paper; it uses
   [MR] Fact 3.11 and the definitions and theorems of the Martinez-Ranero work package. The
   statement on [MR] p. 205 (Theorem W) is likewise taken from [MR]; its proof here is new. No
   endorsement by the original authors is implied. See README.md.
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
