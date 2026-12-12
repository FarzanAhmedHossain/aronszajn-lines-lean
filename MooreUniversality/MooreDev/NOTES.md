# MooreDev shared definitions (unit DEFS)

Shared definitions and statements for the formalization of Moore 2009, "A universal Aronszajn line",
Thm 1.2 (`mooreUniversality : MooreUniversality.{u}`, `mooreMinimality : MooreMinimality.{u}`, MR
package `Hypotheses.lean`). Plan: `design/univ/blueprint.md` rev 2, amended by `gates/SUMMARY.md`
(§3, §6, §7) and `gates/SUMMARY_K.md` (ED1-ED6, EN1-EN6). These planning documents and the
paper-level gate proofs they cite (GF6, G1a–G1c, G2, G3, GB1b, K) are not part of this repository.

The `Defs*.lean` files are frozen for the other units. If a unit needs a change, it reports it in its
`progress_notes`; it does not edit `Defs*`.

## 1. Files

| File | Lines | Content |
|---|---|---|
| `Defs.lean` | 35 | Umbrella module: publicly imports the five files below. **Import this.** |
| `DefsOmega1.lean` | 428 | `ω₁` facts, scoped instances, F1′, strict `acc` with Lemma ACC, `clubClosure`, `nextE`, (RE) |
| `DefsTree.lean` | 437 | `Node`, `trunc`, levels, `IsATree`, pruned/special, subtrees, `perp`, `cl`, `toLexSet`, `orientedFamily`, `IsLevelEnum`, meet layer, `IsStandingTree` |
| `DefsLine.lean` | 63 | `IsAleph1Dense`, `IsNonStationary`, `deltaA`, `Respects` |
| `DefsProps.lean` | 82 | `EmbedOfH`, `BasisN`, `PhiProp`, `KLMVPhi`, `PhiPFA` |
| `DefsSanity.lean` | 359 | Non-degeneracy lemmas; also basic API for the meet layer |
| `DefsBridgeMR.lean` | 65 | `isAleph1Dense_iff_mr`: agreement with MR Def 3.7. **Not** imported by `Defs.lean`, because it pulls in `Theorem48` |

All files build with `lake build` (warningAsError, all lakefile linters). There is no `sorry`,
`axiom`, `native_decide`, `implemented_by` or `maxHeartbeats` option. All 138 theorems were checked
with `#print axioms`: each uses at most `propext`, `Classical.choice`, `Quot.sound`.

## 2. How to use

```lean
module
public import MooreDev.Defs
@[expose] public section
namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ   -- or: open Papers.….Univ
...
```

* Every declaration lives in `namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`. Inside
  it, MR names (`Omega1`, `IsCountryman`, `countable_Iio_omega1`, …) resolve unqualified. The
  namespace `Univ` avoids a clash with MR's `IsAleph1Dense` (a structure in `Theorem48.lean`).
* **Scoped instances on `Omega1`** (`DefsOmega1.lean:127-146`): `Nonempty`, `Uncountable`,
  `NoMaxOrder`, `IsRegularCardinalOrder`, and `ConditionallyCompleteLinearOrderBot`. The last is
  Mathlib's `WellFoundedLT.conditionallyCompleteLinearOrderBot`, the same instance Mathlib's
  `Club.lean` uses locally. It gives `sInf`, `sSup`, `⊥`. They are active only inside the namespace or
  after `open …Univ`. No global instance is put on the upstream type `Omega1`, following the MR
  convention.
  - Definitions that use `sInf` or `⊥` on `Omega1` are `noncomputable`.
  - Instance names must not be dotted. A `scoped instance Omega1.instX` would be scoped to
    `Univ.Omega1`, not to `Univ`.
* Name ambiguity: if a file imports both `Defs` and MR `Theorem48`, and `open`s both
  `Papers.martinez_ranero_wqo_aronszajn_lines_2011` and `…Univ`, then `IsAleph1Dense` is ambiguous.
  Inside `namespace …Univ` it resolves to ours, since the innermost namespace wins. Otherwise write
  `Univ.IsAleph1Dense`.
* Translations of gate notation:

| Gate notation | Here |
|---|---|
| `zeroΩ₁`, "ν ≠ 0" | `⊥`; `¬ IsMin ν` (`Omega1.isMin_iff_eq_bot`) |
| `exists_gt_of_countable_Ω₁` (PaperLib, l.169) | `Omega1.exists_gt_of_countable` |
| `Set.countable_Iio_aleph_one_toType` | `Omega1.countable_Iio` (also MR `countable_Iio_omega1`) |
| `lt_succ_Ω₁`, `not_isSuccLimit_succ_Ω₁` (PaperLib, private) | Mathlib `Order.lt_succ`, `Order.not_isSuccLimit_succ` (need the scoped `NoMaxOrder`) |
| blueprint F1 `isClub_closurePoints (f : ℕ → …)` (0 included) | `isClub_setOf_forall_lt f` |
| K §5.2 `isClub_closurePoints (h : ℕ → …)` (F1′, ν ≠ 0) | `isClub_closurePoints_nat h` |
| F1′ for a countable set ℋ of maps | `isClub_closurePoints (hℋ : ℋ.Countable)` |
| `IsClub.inter` for ω₁ | `Omega1.isClub_inter`, `Omega1.isClub_iInter` (countable) |
| `t ↾ ν` | `t.trunc ν` (`Node.trunc`) |
| `F^⊥` | `perp T F` |
| `+F`, `−F` | `orientedFamily T C`, `orientedFamily T Cᵒᵈ` |
| `∧(X)`, `Δ(Z,t)`, `s ⊓ b`, `σ_ξ` | `meets X`, `deltaSet Z t`, `Node.meet s b`, `Node.flip ξ s` |

## 3. Definitions

| Definition | Where | Source | Notes |
|---|---|---|---|
| `Omega1` | MR `SumTools.lean:67` | GF6 §1.1, K §1.1 | Reused, not redefined. `DefsOmega1` imports `SumTools` (`Hypotheses` does not import it). |
| `Omega1.countable_Iio`, `countable_Iic`, `not_countable_univ`, `uncountable`, `nonempty`, `exists_gt_of_countable`, `bddAbove_of_countable`, `exists_gt`, `noMaxOrder`, `cof_eq`, `cof_ne_aleph0`, `isRegularCardinalOrder` | `DefsOmega1.lean:53-115` | GF6 §1.1, K §1.1 | Re-proved. The PaperLib versions live in private or unbuilt modules (MappingReflectionPoset, UlamMatrix, ClubFilter). This is SUMMARY_K EN4 "private Omega1 instance (I3)". |
| `closurePoints ℋ` | `DefsOmega1.lean:184` | K §3.9 Step 2 (F1′), GF6 F1 | `{ν \| ¬IsMin ν ∧ ∀ h ∈ ℋ, ∀ ζ < ν, h ζ < ν}`. Club for countable ℋ (`isClub_closurePoints`). If `succ ∈ ℋ`, every point is a limit (`isSuccLimit_of_mem_closurePoints`). |
| `acc E` | `DefsOmega1.lean:269` | K §1.1, §3.10.2, §5.1 (Decision D-acc); GF6 F1 amended by E-acc (SUMMARY_K ED1) | **Strict**: `{ν \| ¬IsMin ν ∧ ∀ η < ν, ∃ ξ ∈ E, η < ξ ∧ ξ < ν}`. It is neither `AccPt` (no topology on `Omega1`) nor Mathlib's `IsCofinal` on `Iio ν`, which gives the weak reading. Lemma ACC: `acc_subset (hE : DirSupClosed E)`, `isClub_acc (hE : IsClub E)`. Sanity: `succ_notMem_acc`, versus `succ_mem_weakAcc` under the weak reading. |
| `clubClosure C` | `DefsOmega1.lean:342` | G1a Lemma 10; SUMMARY_K EN5 ("closure of an unbounded set is a club") | `C ∪ acc C`. Club for cofinal `C` (`isClub_clubClosure`). It is the least closed superset (`clubClosure_subset`). |
| `nextE E ξ` | `DefsOmega1.lean:380` | GF6 §1.1; blueprint F1 | `sInf (E ∩ Ioi ξ)`. API: `nextE_mem`, `lt_nextE`, `nextE_le`, `lt_nextE_iff`, `nextE_mono`, and (RE) `nextE_eq_nextE_iff`. |
| `Node β` | `DefsTree.lean:42` | blueprint §2 (`Seq` renamed); GF6 §1.1; K §1.1 | `abbrev` for `Order.EndExtensionTree Omega1.{u} β`, with `β : Type` so that `Node β : Type u`. |
| `Node.trunc t ν` | `DefsTree.lean:50` | blueprint §2; K §1.1 | `t.restrict ν` if `ν ≤ len t`, else `t`. (TR)(i)-(iv): `len_le_of_le`, `trunc_le`/`trunc_mono`, `trunc_eq_trunc_of_le`, `len_trunc_of_le`. (T1)-(T3) of G1a §1.1: `le_iff_eq_trunc`, `le_total_of_le`, `eq_of_trunc_eq_of_isSuccLimit`. |
| `level T α` | `DefsTree.lean:165` | GF6 §1.1; K §1.1 | `{t ∈ T \| t.len = α}`. |
| `IsATree T` | `DefsTree.lean:175` | GF6 §1.1; K §1.1; G1a §1.1; G1b (H1)-(H2); blueprint F4 | Structure with fields `isLowerSet`, `not_countable`, `countable_level`, `countable_of_isChain` (every chain countable, which is [KLMV]'s and G1b's form). The blueprint's "no cofinal branch" form is equivalent: `isATree_iff`, using `IsCofinalBranch` (`DefsTree.lean:186`). Derived: `IsATree.trunc_mem`, `nonempty_level` (GF6 §1.1), `not_exists_isCofinalBranch`. |
| `IsPruned`, `IsSpecialTree`, `restrictClub`, `prunedPart` | `DefsTree.lean:264-286` | G1a §5.1 (verbatim) | |
| `IsSpecializing T c` | `DefsTree.lean:272` | G1b §5.2 ((H5)) | Generalized from `Bool` to `β`; with `β := Bool` it is verbatim. `isSpecialTree_iff_exists_isSpecializing`. |
| `IsSubtree T U` | `DefsTree.lean:291` | GF6 §1.1 (erratum to blueprint F4); K §1.1 | `U ⊆ T ∧ IsLowerSet U ∧ ¬ U.Countable`. Subtrees are **uncountable**. |
| `perp T F` | `DefsTree.lean:295` | GF6 §1.1; K §1.1 | `{U \| IsSubtree T U ∧ ∀ V ∈ F, (U ∩ V).Countable}`. |
| `cl T U` | `DefsTree.lean:300` | GF6 §1.1, §5.6 | `U ∪ {t ∈ T \| IsSuccLimit t.len ∧ ∀ ν < t.len, t.trunc ν ∈ U}`. Nonzero limits only, so `cl_empty : cl T ∅ = ∅`, which U4 needs. |
| `toLexSet X` | `DefsTree.lean:307` | blueprint F4d, RL-10; GF6 §1.1 "Lex order" | Subtype of PaperLib's `Order.EndExtensionLex Omega1 β`. It is a `def`, with a `noncomputable instance [LinearOrder β] : LinearOrder (toLexSet X)`. API: `node`, `mk`, `node_mk`, `mk_node`, `node_injective`, `ext`, `le_iff`, `lt_iff` (both `Iff.rfl`), `lt_of_node_lt`, `inclusion : toLexSet X ↪o toLexSet Y`. |
| `orientedFamily T C` | `DefsTree.lean:372` | blueprint U1; GF6 §1.1 (±F) | `{U \| IsSubtree T U ∧ Nonempty (toLexSet U ↪o C)}`. `−F` is `orientedFamily T Cᵒᵈ`. |
| `IsLevelEnum T τ` | `DefsTree.lean:380` | K §1.3 (K0, verbatim) | Existence: `IsATree.exists_isLevelEnum`. |
| `Node.diff`, `Node.delta`, `Node.meet`, `Node.flip` | `DefsTree.lean:398-414` | G1b §1.2, §5.2 ([10] Defs 5.2, 5.4, 5.6) | `diff`, `delta`, `meet` are generalized from `Bool` to `β`; `flip` is for `Bool`. `delta` is junk (`⊥`) on comparable pairs, so always pair it with `IsTreeIncompatible`. API (in `DefsSanity`): `isTreeIncompatible_iff_diff_nonempty`, `delta_mem_diff`, `meet_eq_trunc_delta`, `len_meet`, `meet_le_left`, `meet_le_right`, `flip_flip`, `diff_flip`. |
| `meets X` | `DefsTree.lean:419` | G1c §1.1, G3 §1.1 ([10] Def 5.6, `∧(X)`) | `{m \| ∃ s ∈ X, ∃ t ∈ X, IsTreeIncompatible s t ∧ Node.meet s t = m}`. |
| `deltaSet Z t` | `DefsTree.lean:423` | G1b §5.2 (`Δ(Z,t)`) | Generalized to `β`. |
| `IsStandingTree T` | `DefsTree.lean:429` | G1b §5.2 ((H1)-(H4), verbatim) | (H5) is `IsSpecialTree T`, or `∃ c, IsSpecializing T c`. |
| `IsAleph1Dense L` | `DefsLine.lean:33` | GF6 §1.2 (verbatim; settles G2 [UNSURE-2]) | Includes the ±∞ clauses. For lines of size ℵ₁ it agrees with MR Def 3.7 (`DefsBridgeMR.isAleph1Dense_iff_mr`). |
| `IsNonStationary L` | `DefsLine.lean:43` | GF6 §1.2 (verbatim); G2 §1.2 | Defined on a type. For a set `S`, use the subtype `↥S` (GF6 §5.6). |
| `deltaA ι x y` | `DefsLine.lean:53` | blueprint F2; GF6 §1.1; G2 §1.4 | `sInf (ι '' Ico (min x y) (max x y))`. `L : Type*`; junk at `x = y`. |
| `Respects ιA ιD q ε` | `DefsLine.lean:58` | G2 §1.4, §5; GF6 §1.1, §5.2 (shared by G2's P and GF6's `RespPoset`) | (R1) ∧ (R2) for a finite graph `q : Finset (A × D)`. |
| `EmbedOfH` | `DefsProps.lean:38` | G2 §1.3 Theorem A (verbatim) | Proved by the G2 unit as `embedOfH`. |
| `BasisN` | `DefsProps.lean:46` | blueprint §2.4; G1c §1.4 (verbatim) | Proved as `basisN_of (hK : PhiPFA)`. |
| `PhiProp T F` | `DefsProps.lean:55` | blueprint K5 row ([U] Thm 4.2), verbatim | `{β : Type}` explicit. |
| `KLMVPhi T F` | `DefsProps.lean:67` | GF6 §5.1 (verbatim) with strict `acc` (K §5.1, D-acc) | (N1)-(N3) of GF6 §3.11.0. |
| `PhiPFA` | `DefsProps.lean:78` | GF6 §5.1 (verbatim); SUMMARY R1 = K5; K §0 | Proved as `phiPFA` by the K unit. |

### Deliberately not in `Defs` (unit-local; the owning unit defines them)

* `cohTree`, `blockPos`, `code`, `diffSet`, `Block`, `blocks`: GB1b (B1a/B1b). Other units
  (G1a, G1b, G1c, G3) should state their results for an abstract `T` with `IsStandingTree T`,
  `IsATree T` and so on, and get the `cohTree` instance from the GB1b unit at assembly time.
* `TModel`, `IdealP`: G1b. `IsBinMeet`, `floorE`: G1c. `RespPoset`, `phiMap`, `SignedCover`: GF6.
  `PromiseCond`, the levels `cl_c`, `(H*)`: G2. `SpecCond`, `ClubIsoCond`, `Param`, `skolemOp`: G1a.
  `KX`, `gap`, `Perp`, `SigmaK`, `ReflCond`, `sTree`, `wit`, `htBound`: K. Each is used by one unit
  only.
* `MooreEta`, `IsCountryman`, `Omega1`: MR package. `Order.IsAronszajnLine`,
  `Forcing.ProperForcingAxiom`: PaperLib.

## 4. Sanity lemmas (`DefsSanity.lean`)

Each notion is shown to be satisfiable, and its content-carrying clauses are shown to have teeth.

* ω₁: `closurePoints_empty`, `isClub_not_isMin`, `acc_univ` (strict accumulation points of `ω₁` are
  exactly the limits), `succ_notMem_acc` and `succ_mem_weakAcc` (strict versus weak reading),
  `exists_mem_acc_gt`, `nextE_univ` (`= succ`).
* Trees: `cl_empty`, `subset_cl`, `cl_subset`, `mem_cl_of_isSuccLimit`, `not_isATree_of_countable`,
  `not_isATree_univ` (the full tree has a cofinal branch, `Node.const`), `IsATree.isSubtree_self`,
  `perp_empty`, `notMem_perp_of_mem` (`F ∩ F^⊥ = ∅`), `isPruned_univ`,
  `isSpecialTree_of_countable`, `IsSpecialTree.countable_of_isChain`, `not_isSpecialTree_univ`.
* Meets: `diff_comm`, `diff_self`, `delta_comm`, `delta_le`, `meet_eq_trunc_delta`, `len_meet`,
  `meet_le_left/right`, `meets_subset`, `len_flip`, `flip_flip`, `flip_of_len_le`, `diff_flip`
  (`σ_ξ` changes exactly coordinate `ξ`).
* Lines: `not_isAleph1Dense_of_countable`, `not_isAleph1Dense_omega1`,
  `IsAleph1Dense.noMinOrder/noMaxOrder/denselyOrdered`, `isNonStationary_of_countable`,
  `not_isNonStationary_omega1` (a well-order is never non-stationary), `deltaA_comm`, `deltaA_le`,
  `deltaA_mem` (Δ is attained), `respects_empty`, `respects_singleton`.
* Props: `IsATree.phiProp_empty` and `IsATree.klmvPhi_empty` (the definitions are satisfiable).
  `EmbedOfH`, `BasisN` and `PhiPFA` are the theorems to be proved, so they have no sanity lemma.
* Bridge: `isAleph1Dense_iff_mr (hL : #L = ℵ₁)`.

No positive ZFC example of an ℵ₁-dense line is given. ℝ would need
`Mathlib.Data.Real.Cardinality`, which is not built in this Mathlib checkout. GF6 F6 provides such
lines inside every Aronszajn line.

## 5. Design decisions

1. **D-acc (SUMMARY_K ED1).** `acc` is the strict accumulation-point operator of K §3.10.2.
   GF6 F1, K5T step 4 and K6.3-K6.4 must use it through `acc_subset`/`isClub_acc`. K5a proves (N2)
   from the weak hypothesis, which `ν ∈ acc E` implies by `le_of_lt`.
2. **"ν ≠ 0" is `¬ IsMin ν`** (K §5.1). It is the side condition of Mathlib's
   `SuccOrder.accPt_principal`, should a topology ever be put on `Omega1`.
3. **`IsATree` stores "every chain is countable"** rather than "no cofinal branch": [KLMV] and G1b
   use the former, and the latter follows (`isATree_iff` proves the equivalence).
4. **Subtrees are uncountable** (GF6 erratum to blueprint F4). `IsNormalTree` is dropped (SUMMARY
   §6.3); the pruned part (`prunedPart`) replaces it.
5. **`cl` uses `Order.IsSuccLimit`**, which is false at 0. Under the other convention `cl T ∅` would
   be `{root}`, and GF6 U4 would fail.
6. **`Node.trunc` is total**: it is the identity above `len`. (TR)(ii) then holds without side
   conditions.
7. **Generalization to `β`** of `IsSpecializing`, `Node.diff/delta/meet`, `meets` and `deltaSet`.
   G1b states them for `Bool`; G3 needs `T^[n]` with `β = Fin n → Bool`. At `β := Bool` the
   definitions are verbatim.
8. **`toLexSet` is a `def`** with a `LinearOrder` instance, not an `abbrev`. So the end-extension
   order on `Node β` and the lex order never clash. Move between them with `toLexSet.node` and
   `toLexSet.mk`.
9. **Interface propositions are plain `def`s** in an `@[expose] public section`, used as theorem
   arguments (blueprint §2.4). They are not added to the MR `Hypotheses.lean`. The final wiring
   (SUMMARY §6.11) is
   `mooreUniversality := mooreUniversality_of embedOfH (basisN_of phiPFA) phiPFA`.
10. **Re-proved rather than imported**: the Omega1 API (see §3). Mathlib's
    `WellFoundedLT.conditionallyCompleteLinearOrderBot` replaces PaperLib's private
    `ConditionallyCompleteLinearOrderBot Ω₁` instance.
11. **Not on disk.** SUMMARY §5's residual list (R2, E1-E7) is not in any file; SUMMARY_K rebuilds it
    as ED1-ED6 and EN1-EN6. This unit covers EN3 (F1′, Lemma ACC), EN5 (`IsATree` fields, the (TR)
    wrappers, `IsLevelEnum`, the F4d API, "the closure of an unbounded set is a club") and the shared
    part of EN4 (the Omega1 instance).

## 6. Build notes (important for every unit)

* Build with `lake build` from the `MooreUniversality/` directory (see its `README.md`). To check a
  single file `MooreDev/X.lean`, build its imports with `lake build` first and run
  `lake env lean MooreDev/X.lean`. Plain `lean` does not apply the lakefile linters (such as the
  100-character line limit), so `lake build` remains the reference check.
* PaperLib's `SetTheory/Cardinal/EndExtensionTree` and `EndExtensionLex`, and their dependency
  `MartinsAxiomConsequences`, were not built in the formal-papers checkout. They were built once with
  `lake build PaperLib.SetTheory.Cardinal.EndExtensionLex`; this added build artifacts only and
  changed no sources.
* Build command for this unit:
  `lake build MooreDev.Defs MooreDev.DefsBridgeMR 2>&1 | grep -E "error|warning|✖|Build completed"`.
