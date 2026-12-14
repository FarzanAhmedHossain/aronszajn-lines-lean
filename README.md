# Aronszajn lines under PFA: Moore's dichotomy and universality, Martinez-Ranero's wqo theorem

A Palomar-format wrapper (Mathlib-only challenge, comparator-checked solution) around the Lean 4
formalization in the Martinez-Ranero package of
[`FarzanAhmedHossain/formal-papers-2011`](https://github.com/FarzanAhmedHossain/formal-papers-2011)
(directory `journals/martinez-ranero-wqo-aronszajn-lines-2011`, revision
`f23518521cb557ac34d77b3c5c403482024f436a`), which builds on PaperLib
([`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) at
`49b5d41e2a5d1ccbb67c171160a8a5edeb37b275`). This repository contains no proofs of its own beyond
the translation layer `Bridge.lean` and the calibration checks of `NonVacuity.lean`: the
mathematics is in the package.

## What is claimed

`Challenge.lean` (imports Mathlib only) states ten theorems, with `sorry` proofs;
`Solution.lean` proves them. All hypotheses are explicit; `PFA` and `MA(ℵ₁)` are stated for forcing
notions in `Type u`, the universe of the linear orders.

| Theorem | Hypothesis | Statement | Source |
|---|---|---|---|
| `exists_countryman_line` | — (ZFC) | a Countryman line exists | Shelah 1976 (proof: Todorčević's coherent sequences) |
| `countryman_minimal_of_MA` | `MA(ℵ₁)` | a Countryman line `D` embeds into each uncountable `S ⊆ D` | Moore 2007, Thm 1.6; Todorčević, *Walks*, Thm 2.1.12; [MR] Fact 3.10 |
| `moore_universality` | `PFA` | for Countryman `C`, every Aronszajn line embeds into `η_C` | Moore 2009, Thm 1.2; [MR] Thm 1.4 |
| `moore_dichotomy` | `PFA` | for Countryman `C`, an Aronszajn line `A` is bi-embeddable with `η_C`, or has a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1 (corrected); [MR] Thm 3.12 |
| `aronszajn_contains_countryman_or_reverse` | `PFA` | for Countryman `C`, every Aronszajn line contains a copy of `C` or of `C*` | Moore 2006; [MR] Thm 1.3 |
| `aronszajn_lines_wqo` | `PFA` | Aronszajn lines are wqo under embeddability (Mathlib's `WellQuasiOrdered`) | [MR] Thm 1.2 |
| `aronszajn_lines_wqo_seq` | `PFA` | the same, sequence form: `∃ i < j, A i ↪o A j` | [MR] Thm 1.2 |
| `aronszajn_lines_bqo` | `PFA` | Aronszajn lines are bqo under embeddability | [MR] Thm 4.8 |
| `aronszajn_or_countable_wqo` | `PFA` | the class `𝒜` of [MR] §1 (Aronszajn or countable) is wqo | [MR] Thm 1.2 for `𝒜` |
| `aronszajn_or_countable_bqo` | `PFA` | the class `𝒜` is bqo | [MR] Thm 4.8 for `𝒜` |

```lean
theorem exists_countryman_line : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C

theorem countryman_minimal_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (D : Type u) [LinearOrder D] (hD : IsCountryman D) (S : Set D) (hS : Uncountable S) :
    Nonempty (D ↪o S)

theorem moore_universality (hPFA : ProperForcingAxiom.{u}) (C : Type u) [LinearOrder C]
    (hC : IsCountryman C) (A : Type u) [LinearOrder A] (hA : IsAronszajnLine A) :
    Nonempty (A ↪o MooreEta C)

theorem moore_dichotomy (hPFA : ProperForcingAxiom.{u}) (C A : Type u) [LinearOrder C]
    [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Equi A (MooreEta C) ∨
      ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ)

theorem aronszajn_contains_countryman_or_reverse (hPFA : ProperForcingAxiom.{u}) (C A : Type u)
    [LinearOrder C] [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A)

theorem aronszajn_lines_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))

theorem aronszajn_lines_wqo_seq (hPFA : ProperForcingAxiom.{u}) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Nonempty (A i ↪o A j)

theorem aronszajn_lines_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))

theorem aronszajn_or_countable_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦ Nonempty (A.1 ↪o B.1))

theorem aronszajn_or_countable_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦ Nonempty (A.1 ↪o B.1))
```

(The names `IsCountryman`, `MartinsAxiom`, `ProperForcingAxiom`, `IsAronszajnLine`, `MooreEta`,
`Equi`, `IsBetterQuasiOrder` are those of namespace `AronszajnPFA`, opened in both files.)

## The definition layer (`ChallengeDeps.lean`)

`ChallengeDeps.lean` imports only Mathlib and defines, in namespace `AronszajnPFA`, a copy of
every PaperLib or package definition that the statements need. `Challenge.lean` contains that
text verbatim (after its own header), so its only import is Mathlib; `Solution.lean` imports
`ChallengeDeps`, so the constants the two files name are the same. Each copy has the body of its
source; only the namespace differs, and, in two places, a proof term inside a structure literal
(`omegaSup` and `shiftMap` use the structure fields `countable'` and `infinite'` where PaperLib
uses its lemmas `countable_coe` and `infinite`, which return those fields). Mathlib's `Order.PFilter`, `IsCofinal`, `IsLowerSet`,
`WellQuasiOrdered`, `LinOrd`, `Cardinal.aleph`, `Lex`, `⊕ₗ` are used directly.

| `AronszajnPFA.` | mirrors | file |
|---|---|---|
| `Compat`, `IsDense` | `Forcing.Compat`, `Forcing.IsDense` | PaperLib/SetTheory/Forcing/Basic.lean |
| `IsGenericFilter 𝒟 G` | `Order.PFilter.IsGeneric 𝒟 G` | PaperLib/SetTheory/Forcing/Basic.lean |
| `IsPredenseBelow`, `IsMasterFor`, `IsMasterCondition`, `IsProper` | `Forcing.*` (same names) | PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean |
| `CountableSubset` (+ `instSetLike`, `instPartialOrder`, `omegaSup`, `IsOmegaChainClosed`, `IsClub`) | `Set.CountableSubset` (same names) | PaperLib/SetTheory/IteratedProperForcing/CountableClub.lean |
| `ProperForcingAxiomAt`, `ProperForcingAxiom` | `Forcing.ProperForcingAxiomAt`, `Forcing.ProperForcingAxiom` | PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean |
| `Compatible`, `Incompatible`, `IsForcingAntichain`, `IsDenseSet`, `HasCountableChainCondition` | `Order.*` (same names) | PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean |
| `MartinsAxiom` | `Cardinal.MartinsAxiom` | PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean |
| `IsAronszajnLine` | `Order.IsAronszajnLine` | PaperLib/Topology/Order/SuslinLine/Defs.lean |
| `Emb` | `PaperLib.Order.Laver.Emb` | PaperLib/Order/LinearOrder/Laver/Embeddability.lean |
| `IsCountryman` | `Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman` | package, Countryman.lean |
| `Equi` | `Papers.….Equi` | package, Embedding.lean |
| `MooreZeta`, `MooreZeta.zero`, `MooreEta`, `instLinearOrderMooreEta` | `Papers.….MooreZeta`, `MooreZeta.zero`, `MooreEta` and its `LinearOrder` instance | package, MooreLine.lean |
| `InfSubNat` (+ `instSetLike`, `toCantor`, `instTopologicalSpace`, `enum`, `min`, `shiftMap`) | `Descriptive.InfSubNat` (same names; `Descriptive.shiftMap`) | PaperLib/SetTheory/Descriptive/EllentuckTopology.lean |
| `IsBetterBinaryRelation`, `IsBetterQuasiOrder` | `Descriptive.*` (same names) | PaperLib/SetTheory/Descriptive/BetterQuasiOrder.lean |

`Bridge.lean` (untrusted) proves the translations used by `Solution.lean`, and their converses:
`AronszajnPFA.IsProper P ↔ Forcing.IsProper P`, `AronszajnPFA.ProperForcingAxiomAt κ ↔
Forcing.ProperForcingAxiomAt κ` (clubs of the two copies of `[X]^{≤ω}` correspond under the
evident bijection), `AronszajnPFA.MartinsAxiom κ ↔ Cardinal.MartinsAxiom κ`, the definitional
equalities for `IsAronszajnLine`, `IsCountryman`,
`Equi`, the identity order isomorphism between the two copies of `η_C`, and the transfer of
better-quasi-orders along a relation-preserving bijection (the two copies of `[ℕ]^∞` are
homeomorphic by a map commuting with the shift).

## Calibration of the hypotheses (`NonVacuity.lean`)

`NonVacuity.lean` (untrusted, not part of the comparator check) uses the two-way bridges to carry
PaperLib's ZFC facts over to the definitions of `ChallengeDeps.lean`:

* `properForcingAxiomAt_calibration`: `PFA(ℵ₀)` holds, while `PFA(ℵ₂)` and `PFA(𝔠)` are refutable.
  So `ProperForcingAxiom := ProperForcingAxiomAt (aleph 1)` sits at the only nontrivial value:
  with `aleph 2` (or `continuum`) in its place every `PFA` theorem would be vacuous.
* `martinsAxiom_calibration`: `MA(ℵ₀)` holds and `MA(𝔠)` is refutable.
* `exists_countryman_aronszajn`: in ZFC there is a Countryman line `C`, and `C` and `η_C` are
  Aronszajn lines, so the line hypotheses are satisfiable.

All three depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Building

Lean `v4.36.0`; Mathlib, PaperLib and the package at the revisions pinned in `lakefile.toml` and
`lake-manifest.json`.

```sh
lake build Challenge Solution    # Challenge warns "declaration uses 'sorry'" by design
```

`lakefile.toml` sets the package options `autoImplicit = false`, `relaxedAutoImplicit = false`,
`maxSynthPendingDepth = 3` and `pp.unicode.fun = true` (Mathlib's own settings); lake applies them
to both `Challenge.lean` and `Solution.lean`. Elaborating `Challenge.lean` with Lean's defaults
instead (`lake env lean Challenge.lean`, no options) gives the same constants: all 113 constants
the module adds (the definitions, their auxiliary declarations, and the ten statements) have the
same types and values with and without these options.

The first build compiles Mathlib, PaperLib and the package (several hours without caches).

## Checking with comparator

`comparator.json` lists the ten theorems and permits only `propext`, `Quot.sound`,
`Classical.choice`. With Lean ≥ v4.35.0 the comparator is built into Lake (it needs `bubblewrap`):

```sh
lake comparator              # reads comparator.json
```

Alternatively use [`leanprover/comparator`](https://github.com/leanprover/comparator) as described
in its README.

## Notes

1. **Moore's dichotomy.** Moore (2009, Prop. 6.1) states the dichotomy without proof, and its first
   alternative is misprinted as "bi-embeddable with `C`"; as printed the statement is false (`η_C`
   itself is a counterexample). `moore_dichotomy` states the corrected form used by
   Martinez-Ranero as Theorem 3.12; the package's proof (`Univ/Dichotomy/`) is new.
2. **"Separable".** `IsAronszajnLine` (PaperLib's definition) excludes uncountable suborders of
   real type, i.e. order-embeddings of uncountable sets of reals; [MR] §1 says "uncountable
   separable suborder". The two readings define the same class, but this is not formalized.
3. **The class `𝒜`.** [MR] §1 defines `𝒜` by the three exclusions without requiring
   uncountability; the package proves (`isLiteralA_iff`) that this class is exactly "Aronszajn line
   or countable", which is the form stated here.
4. **Universes.** `PFA` and `MA(ℵ₁)` quantify over forcing notions in `Type u` and the linear
   orders live in `Type u`. Reading `Type u` as `V_κ` for an inaccessible `κ`, these are the usual
   axioms.
5. **Skipped.** Not stated here, because a faithful Mathlib-only statement would need large extra
   definition layers: [MR] Theorem 4.3 and Definition 4.2 (the transfinite condensations and the
   C-rank), Theorem 4.5 and Lemma 4.7 (the hierarchy of fragmented Aronszajn lines `𝒜^α` and the
   lines `D^±_α`), and the further corollaries in the package's `Moore.lean` (e.g. that any two
   Countryman lines are bi-embeddable up to reversal). The package proves them (see its README).
6. **Theorem 1.3.** The package derives [MR] Theorem 1.3 (Moore's basis theorem for Aronszajn
   lines, Moore 2006) from the dichotomy and `C ⪯ η_C`; `aronszajn_contains_countryman_or_reverse`
   states it for an arbitrary Countryman line `C`.
