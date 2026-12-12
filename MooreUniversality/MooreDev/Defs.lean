/-
Shared definitions for the formalization of Moore 2009, "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/NOTES.md`.
-/
module

public import MooreDev.DefsOmega1
public import MooreDev.DefsTree
public import MooreDev.DefsLine
public import MooreDev.DefsProps
public import MooreDev.DefsSanity

/-!
# Shared definitions (umbrella module)

Import this module to get every shared definition of the development. All declarations live in
`namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`; work inside that namespace (or
`open` it) so that the scoped instances on `Omega1` (`DefsOmega1`) are active.

* `MooreDev.DefsOmega1`: `ω₁` facts and scoped instances, F1′ (`closurePoints`,
  `isClub_closurePoints`), Lemma ACC for the strict `acc` (`acc_subset`, `isClub_acc`),
  `clubClosure`, `nextE` and (RE).
* `MooreDev.DefsTree`: `Node`, `Node.trunc`, `level`, `IsATree`, `IsPruned`, `IsSpecialTree`,
  `IsSpecializing`, `restrictClub`, `prunedPart`, `IsSubtree`, `perp`, `cl`, `toLexSet`,
  `orientedFamily`, `IsLevelEnum`, the meet layer (`Node.diff`, `Node.delta`, `Node.meet`,
  `Node.flip`, `meets`, `deltaSet`, `IsStandingTree`).
* `MooreDev.DefsLine`: `IsAleph1Dense`, `IsNonStationary`, `deltaA`, `Respects`.
* `MooreDev.DefsProps`: `EmbedOfH`, `BasisN`, `PhiProp`, `KLMVPhi`, `PhiPFA`.
* `MooreDev.DefsSanity`: non-degeneracy lemmas.

`MooreDev.DefsBridgeMR` (not imported here) compares `IsAleph1Dense` with the MR package's
Definition 3.7.
-/

@[expose] public section
