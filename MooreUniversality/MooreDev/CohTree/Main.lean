/-
Unit CTREE (gate GB1b), Moore 2009 "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/CohTree/PROGRESS.md`.
-/
module

public import MooreDev.CohTree.Seq
public import MooreDev.CohTree.Pos
public import MooreDev.CohTree.Basic
public import MooreDev.CohTree.Aronszajn
public import MooreDev.CohTree.Key
public import MooreDev.CohTree.TypeChain
public import MooreDev.CohTree.Block
public import MooreDev.CohTree.Psi
public import MooreDev.CohTree.Countryman

/-!
# Unit CTREE: the coherent Countryman tree `cohTree` (gate GB1b, blueprint B1a/B1b)

All statements are in ZFC except Corollary 4 (PFA, through G1a Theorem B).

* `Seq`: the coherent finite-to-one sequence `e` (copied from the MR package's private `cohSeq`,
  `CountrymanExistence.lean` l.92-226), GB1b D1.
* `Pos`: `ι : ω₁ ×ₗ ω ≃o ω₁` and the block API (GB1b Step 1).
* `Basic`: the codes `b_α`, `cohTree`, Theorem 1 Step 4 ((H1), (H3), (H4), levels, successors,
  pruned).
* `Aronszajn`: Theorem 1 Step 5 (no uncountable chain), `isATree_cohTree`, `isStandingTree_cohTree`.
* `Key`: the lexicographic order of nodes as a `Pi.Lex` order of keys.
* `TypeChain`: **Theorem 3** (Type-Chain Theorem), `isCountryman_of_coherent_finiteToOne`.
* `Block`: the block line `V` and the weight `π` (Lemmas 6.1, 6.2).
* `Psi`: the block map `Ψ` (Lemmas 7.1, 7.2, 7.3).
* `Countryman`: **Theorem 2** (`isCountryman_cohTree`) and **Corollary 4**
  (`isSpecialTree_cohTree`).
-/
