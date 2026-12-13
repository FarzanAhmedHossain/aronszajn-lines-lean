# MooreDev: final audit (2026-12-12)

*Repository note.* This audit was run in the development tree, which also contains a trivial
`Smoke.lean` (8 lines) that is not in this repository. The counts below are those of this
repository's tree, and the build was re-run in this subproject.

**Verdict: PASS.** All three headline theorems (`mooreUniversality`, `mooreMinimality`,
`mooreDichotomy`) are proved unconditionally. Their statements are syntactically the MR package's
`Hypotheses.lean` props, so all three hypotheses of the MR package are discharged. The library has
no `sorry` and no `axiom`. The axiom closure is `propext`, `Classical.choice`, `Quot.sound`.

## Units

All twelve units are DONE with 0 sorries: MIN, EMB, KG, CTREE, CLUB, M06, B4Z, G3, G1C, ASM
(each review was ACCEPT), CRank ([MR] Definition 4.2 and Theorem 4.3, the C-rank; see
`CRank/PROGRESS.md`) and DICH (Moore's dichotomy, Moore 2009 Prop. 6.1 = [MR] Theorem 3.12; see
`Dichotomy/PROGRESS.md`). DICH's proof is new (Moore 2009 states Prop. 6.1 without proof); it is
complete and kernel-checked in Lean, but has not yet been written up or refereed as a paper proof
(see `Dichotomy/PROGRESS.md`).

## 1. Full build

```
cd MooreUniversality
timeout 3600 lake build MooreDev 2>&1 | grep -E "error|warning|✖|Build completed|sorry"
```

The output was one line:

```
Build completed successfully (7107 jobs).
```

* The build ran with `warningAsError = true`, `autoImplicit = false` and all lakefile linters
  (`longFile` limit 1500, 100-character lines, `sorryStatement`, and so on).
* No errors, warnings or `sorry` warnings.
* The `MooreDev` lean_lib glob `MooreDev.+` builds all 138 `.lean` files, including
  `DefsSanity.lean`, `DefsBridgeMR.lean` and the umbrella modules `CRank.lean` and
  `Dichotomy.lean`.

## 2. Forbidden constructs

Searched recursively over `MooreDev/**/*.lean` with `grep -w`:

| Pattern | Hits |
|---|---|
| `sorry` | 0 |
| `axiom` (as a word, and as a declaration `^\s*(private )?axiom `) | 0 |
| `native_decide` | 0 |
| `implemented_by` | 0 |
| `admit` | 5. All are the English word "admit" in docstrings: `Universality/Main.lean:68`, `Carrier/Tower.lean:544`, `Carrier/SideCond.lean:385`, `Carrier/Transport.lean:91`, `Carrier/Level.lean:291`. None is a tactic. |
| `maxHeartbeats` (any value) | 0 |
| `opaque`, `unsafe`, `@[extern`, `partial def`, `debug.skipKernelTC` | 0 |
| `#print`, `#eval`, `#check`, `#exit` | 0 |

The only `set_option` in the library is `set_option smartUnfolding false in` at
`Moore2006B/B7.lean:214`, on `lamWit524_ofLists`. It is a `rfl`-unfolding aid and is
kernel-checked.

## 3. `#print axioms`

The check files were scratch files outside MooreDev, with `import MooreDev.Main` and
`import MooreDev.Dichotomy`. They were run with `lake env lean`.

| Declaration | Axioms |
|---|---|
| `Univ.mooreUniversality` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.mooreMinimality` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.embedOfH` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.BasisN.basisN` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.phiPFA` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.mooreUniversality_of` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.mooreDichotomy` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.Dichotomy.emb_of_mixed`, `.exists_interval_equi`, `.emb_of_cDense`, `.mixed_tfae` | `propext`, `Classical.choice`, `Quot.sound` |
| `Univ.theorem_4_8_pfa`, `Univ.theorem_4_5_pfa` and the other nine `Univ.*_pfa` | `propext`, `Classical.choice`, `Quot.sound` |
| `CRank.theorem_4_3`, `CRank.cRank_lt_omega2_of_isFragmented` | `propext`, `Classical.choice`, `Quot.sound` (see `CRank/PROGRESS.md`) |

`Univ` abbreviates `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`.

## 4. The headline types are the MR Hypotheses props

| Theorem | File | Statement |
|---|---|---|
| `mooreUniversality` | `MooreDev/Main.lean` | `theorem mooreUniversality : MooreUniversality.{u} := mooreUniversality_of embedOfH BasisN.basisN phiPFA` |
| `mooreMinimality` | `MooreDev/Minimality/Main.lean:35` | `theorem mooreMinimality : MooreMinimality.{u}` |
| `mooreDichotomy` | `MooreDev/Dichotomy/Main.lean` | `theorem mooreDichotomy : MooreDichotomy.{u}` |

The first two are re-exported by `MooreDev/Main.lean`. `mooreDichotomy` builds on
`MooreDev/Main.lean` and is exported by the umbrella `MooreDev/Dichotomy.lean`.
`MooreDev/Dichotomy/Payoff.lean` instantiates the MR main theorems (Theorems 1.2, 1.3, 3.12, 4.5
in the repaired-hierarchy form, and 4.8) with all three, so they hold with `PFA` as the only
set-theoretic hypothesis.

A meta check (`run_cmd`, comparing `Expr`s without unfolding) reported, for each theorem:

* `levelParams = [u]`.
* The stored type is exactly `Expr.const Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreUniversality [u]`, or `…MooreMinimality [u]` / `…MooreDichotomy [u]`.
* `syntacticEq = true`.
* The constant is declared in module `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Hypotheses`.

The following also elaborate:

```lean
example : MooreUniversality.{0} := Univ.mooreUniversality
example : MooreMinimality.{0} := Univ.mooreMinimality
example : MooreUniversality.{v} := Univ.mooreUniversality.{v}
example : MooreMinimality.{v} := Univ.mooreMinimality.{v}
example : MooreDichotomy.{0} := Univ.mooreDichotomy
example : MooreDichotomy.{v} := Univ.mooreDichotomy.{v}
```

MooreDev declares nothing named `MooreUniversality`, `MooreMinimality`, `MooreDichotomy`, `MooreEta`,
`IsCountryman`, `IsAronszajnLine`, `ProperForcingAxiom` or `MartinsAxiom`. It has no `export`,
`notation`, `macro` or `elab` that could shadow them.

The MR package is used at commit `7d2e847` of
FarzanAhmedHossain/formal-papers-2011 (the head of google-deepmind/formal-papers-2011 PR #1). The MR package was not edited.

## 5. Line counts

| Directory | `.lean` files | Lines | Unit |
|---|---|---|---|
| `MooreDev/` (top level: `Defs*`, `Main`, umbrellas `CRank`, `Dichotomy`) | 10 | 1584 | DEFS / ASM / CRank / DICH |
| `BasisN/` | 9 | 2109 | G1C |
| `Carrier/` | 20 | 5348 | B4Z |
| `ClubIso/` | 11 | 2444 | CLUB |
| `CohTree/` | 10 | 1758 | CTREE |
| `EmbedOfH/` | 12 | 2856 | EMB |
| `KGate/` | 9 | 1460 | KG |
| `Minimality/` | 13 | 3493 | MIN |
| `Moore2006/` | 7 | 1372 | M06 |
| `Moore2006B/` | 21 | 5819 | G3 |
| `Universality/` | 6 | 1425 | ASM |
| `CRank/` | 4 | 721 | CRank |
| `Dichotomy/` | 6 | 974 | DICH |
| **Total** | **138** | **31363** | |

The largest file is `Carrier/Tower.lean` with 610 lines, so every file is under the 1500-line
limit.

## 6. Remaining sorries and hypothesis arguments

**None.**

* There are no `sorry`s anywhere in MooreDev (§2).
* `mooreUniversality`, `mooreMinimality` and `mooreDichotomy` take no arguments. Their types are
  the bare MR props (§4). The MR props contain the antecedents `PFA`, `MA(ℵ₁)` and `PFA`
  respectively; those are the paper's own hypotheses.
* Every intermediate theorem that takes a hypothesis is discharged by a proved theorem:

| Conditional theorem | Hypotheses | Discharged by | Paper step |
|---|---|---|---|
| `mooreUniversality_of` (`Universality/Main.lean:176`) | `EmbedOfH`, `BasisN`, `PhiPFA` | `embedOfH`, `BasisN.basisN`, `phiPFA` | GF6 §3.9–§3.12, Corollary U6 |
| `BasisN.basisN_of` (`BasisN/Main.lean:47`) | `PhiPFA` | `phiPFA` | G1c Theorem 12 |
| `BasisN.basisN_of_relCat` (`BasisN/Main.lean`) | `PFA → RelCAT cohTree` | `relCat_cohTree` | G1c Part A, from B7-G3 |

* `embedOfH` (G2 EmbedOfH) and `phiPFA` (K-gate K5, with the strict `acc`, ED1 / Lemma ACC) are
  unconditional theorems.

## 7. Notes (non-blocking)

These are style and tooling observations only.

* **Missing section header.** `CohTree/Main.lean` and `Moore2006/Main.lean` are pure umbrella
  modules: `module` plus `public import`s and a module docstring. They have no
  `@[expose] public section` and contain no declarations. All other files follow the MR header
  pattern.
* **Strength-preserving deviations.** Each unit's `PROGRESS.md` records its proof-design deviations,
  and each states that no statement was weakened. See `Universality/`, `EmbedOfH/`, `KGate/`,
  `ClubIso/` and `Moore2006B/`.
* **Unneeded optional parts.** These were not formalized because the headline theorems do not use
  them:
  - the K §5.2 extras `sigmaK_stationary` and `isDense_Dlen`;
  - the G2 §3.8 aside;
  - G1a Theorem B in the Minimality route, which GF6 §3.9 remark 2 and §4.4 erratum 7 allow to be
    bypassed.
