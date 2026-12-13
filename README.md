# Well-quasi-ordering Aronszajn lines in Lean 4

A Lean 4 + Mathlib formalization of

> C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. **213** (2011),
> 197–211 ([MR]).

The paper proves: **(PFA) the class of Aronszajn lines is better-quasi-ordered (bqo), hence
well-quasi-ordered (wqo), under embeddability.**

The formalization proves this theorem **relative to an explicit hypothesis structure `MRHyp C`**.
Each field of `MRHyp C` is a published consequence of PFA or MA_ℵ₁, cited in its docstring.
These set-theoretic inputs are **not** proved from PFA in Lean: Lean/Mathlib has no
forcing-axiom development. Everything else is proved, using only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no `axiom` declaration.

**AI-generated code.** The Lean code, docstrings and notes in this repository were written by an
AI system (Claude, Anthropic) under human direction. The Lean kernel has checked every proof
(`lake build`, `#print axioms`). Kernel checking guarantees that the theorems follow from
the stated definitions and hypotheses. It does not guarantee that the definitions and the
hypotheses `MRHyp` faithfully represent the mathematical literature. They were reviewed with
care, as described below and in `NOTES.md`, but readers should check them independently.

## Main theorem

```lean
-- AronszajnLines/MRHyp.lean
def MRTheorem48 : Prop := Laver.IsBQO ALine.Emb.{u}
def MRMainTarget : Prop := ∀ (C : Type u) [LinearOrder C], MRHyp C → MRTheorem48.{u}

-- AronszajnLines/Main.lean
theorem mr_main : MRMainTarget.{u}
theorem mr_main_wqo {C : Type u} [LinearOrder C] (h : MRHyp C) : MRTheorem12.{u}
  -- MRTheorem12 := WellQuasiOrdered ALine.Emb.{u}
theorem mr_main_seq {C : Type u} [LinearOrder C] (h : MRHyp C) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Emb (A i) (A j)
theorem mr_main_literal {C : Type u} [LinearOrder C] (h : MRHyp C) : MRLiteral48.{u}
  -- MRLiteral48 := IsBQO on {L : LinOrd.{u} // IsLiteralA L}: [MR] §1's literal class,
  -- countable orders included (AronszajnLines/LiteralClass.lean)
```

The definitions involved:

* `ALine.{u}` is the type of Aronszajn lines with carrier in `Type u`. An **Aronszajn line**
  (`IsAronszajnLine`) is an uncountable linear order with no copy of `ω₁`, no copy of `ω₁*`, and
  no uncountable suborder of real type. [MR] §1 does not require uncountability, so its literal
  class also contains all countable orders; `mr_main_literal` covers that class too (countable
  members are handled by Laver's theorem).
* `ALine.Emb` is embeddability, i.e. the existence of a strictly increasing map.
* `Laver.IsBQO` is the bqo notion of the `LOEmb` library (Simpson–Pequignot form: every locally
  constant map `[ℕ]^ω → Q` is good for the shift). The `LOEmb` library proves it equivalent to
  the Nash-Williams block/barrier definition.

[MR] Def 2.6 uses Borel maps for the Ellentuck topology instead. The equivalence of the two
definitions is standard (Ellentuck / Galvin–Prikry) but is not formalized here.

Other headline results in `Main.lean`:

| Lean name | Statement |
|---|---|
| `MRHyp.theorem48`, `MRHyp.theorem12` | [MR] Thm 4.8 (bqo) and Thm 1.2 (wqo) |
| `MRHyp.fragmented_iff_inH` | [MR] Thm 4.5: an A-line is fragmented (`η_C ⋠ A`) iff it lies in some level `𝒜^α`, `α < ω₂` |
| `MRHyp.lemma47` | [MR] Lemma 4.7: `D^±_α` are incomparable A-lines of rank `α`, with properties (1)–(3) |
| `MRHyp.lvl_bqo`, `MRHyp.fragmented_bqo` | every level `𝒜^α` (`α < ω₂`) is bqo; the fragmented A-lines are bqo |

## The hypotheses `MRHyp C`

`C` is a parameter: the paper's fixed `ℵ₁`-dense Countryman line.

| Field | Statement | Source |
|---|---|---|
| `countryman` | `C` is Countryman | choice of `C` (exists in ZFC: Shelah 1976, Todorcevic's `C(ρ₀)`) |
| `aleph1Dense` | `C` is `ℵ₁`-dense | choice of `C` |
| `minimal` | every Countryman line embeds into each of its uncountable suborders | MA_ℵ₁; Todorcevic, *Walks on ordinals* Thm 2.1.12; Moore–Todorcevic 2026, Remark 4.4. [MR] Fact 3.10 is the case of `C` |
| `dichotomy` | every A-line is `≡ η_C` or contains an interval `≡ C` or `≡ C*` | PFA; Moore, *A universal Aronszajn line* (2009), Prop. 6.1 = [MR] Thm 3.12 |
| `universal` | every A-line embeds into `η_C` | PFA; Moore 2009 Thm 1.2 = [MR] Thm 1.4 |

`η_C` is Moore's line: the eventually-zero sequences in `(C* + 1 + C)^ℕ`, ordered
lexicographically.

### What is derived from `MRHyp` rather than assumed

The following are **derived**, not assumed:

* Moore's two-element basis ([MR] Thm 1.3).
* `C × C ≡ C` ([MR] Fact 3.11).
* "every Countryman line is `≡ C` or `≡ C*`".
* `MRHyp C ⇒ MRHyp C'` for every `ℵ₁`-dense Countryman `C'`.

The following facts are proved outright in ZFC:

* Countryman ⇒ Aronszajn.
* `C ⋠ C*`.
* Countable orders embed into A-lines.
* A-lines have size `ℵ₁`.
* `η_C` is an A-line.
* The lexicographic square of a Countryman line is Countryman.
* Given minimality (`HypC`), every uncountable member of the hierarchy is an A-line
  (`Lvl.isAronszajnLine`).

### Relation to the 2026 Countryman corrections

[MR] §3–4 uses the statement "MA_ℵ₁ implies that any two Countryman lines are equivalent or
reverse equivalent" (Todorcevic, *Walks* Cor. 2.1.13). It was shown in 2026 to be consistently
false:

* Moore–Todorcevic, arXiv:2610.05574, Thm 4.3(2);
* Polymeris, arXiv:2610.05582, Thm A.

It is **not** assumed here. The only place [MR] needs it is Lemma 4.7(3) at `α = 0`, where one
needs "every Countryman line is `≡ C` or `≡ C*`". This is derived instead from Moore's basis
theorem (obtained from the PFA dichotomy) together with the MA_ℵ₁ minimality of *every*
Countryman line. The latter survives the corrections (MT2026, Remark 4.4).

Consequently, in this formalization Lemma 4.7 and the bqo of each level depend only on ZFC plus
MA_ℵ₁ minimality (the structure `HypC`). PFA is used only for Thm 4.5 (dichotomy) and in the
final assembly (universality of `η_C`).

## Repaired gaps

The paper's §4 contains several gaps. They are repaired here; details are in the module
docstrings and in `NOTES.md`.

1. **Hierarchy (Def 4.4).** The literal classes `𝒜^α` are not closed under embeddability, so
   "rank is monotone" fails. We use the downward-closed hierarchy `Lvl` (`Hierarchy.lean`) and
   prove downward closure, monotonicity in `α`, and rank monotonicity. [MR]'s classes are
   contained in ours under `MRHyp` (`MRHyp.origLvl_lvl`).
2. **The lines `D^±_α`.** They have a uniform definition and are least upper bounds
   (`Lemma47.lean`). They are proved to be A-lines (`DD_isAronszajnLine`).
3. **Lemma 4.7(3), strict vs non-strict.** [MR] states strict inequalities but proves `⪯`.
   Strictness is derived from incomparability (`lemma47_three`). Incomparability is proved
   directly, and the induction is strengthened by a clause needed at limit stages.
4. **Countryman lines at level 0.** See the 2026 corrections above.
5. **Thm 4.5.** It is proved without the transfinite condensation and C-rank of Def 4.2 /
   Thm 4.3, which contain unproved claims. Instead we use a single condensation
   `x ∼ y ⇔ [x,y] ∈ ⋃_{α<ω₂} 𝒜^α` (`Thm45.lean`). The regularity of `ℵ₂` is made explicit.
   "The condensation of an A-line is an A-line" is formalized for sets of representatives.
6. **Thm 4.8.** The Galvin–Prikry theorem is replaced by plain bqo lemmas in LOEmb's framework
   (`BQOTools.lean`, `LevelBQO.lean`):
   - disjoint sums of bqos are bqo;
   - a rank lemma for maps into ordinals (`isBQO_of_rank`);
   - **Laver's theorem** (`Laver.laver`) for countable labelled orders.

   One induction covers successor, limit and zero levels.
7. **Final assembly.** The paper never spells out the passage from "each `𝒜^α` is bqo" to "all
   A-lines are bqo". Here it is done through `⋃_{α<ω₂} 𝒜^α` (rank lemma) and the top class
   `{A ≡ η_C}` (universality).

The definition of Aronszajn line adds uncountability, following Moore's papers. Without it,
[MR] Thm 1.3 would fail for countable orders.

## Not formalized

* PFA / BPFA / MA_ℵ₁ themselves, and the derivations of the `MRHyp` fields from them.
* The existence of an `ℵ₁`-dense Countryman line, and the existence of `ℵ₁`-dense suborders of
  Countryman lines. These are needed only for the informal argument that `MRHyp` is satisfiable
  under PFA.
* The equivalence of `Laver.IsBQO` with [MR] Def 2.6 (Ellentuck-Borel maps).
* "separable ⇔ contains an uncountable real type" (definition of A-line).
* [MR]'s Def 4.2 / Thm 4.3 (C-rank) and the bound `α + 2` in its proof of Thm 4.5. They are not
  needed.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (Lean v4.37.0-rc2). Dependencies:
Mathlib and [`laver-fraisse-lean`](https://github.com/FarzanAhmedHossain/laver-fraisse-lean)
(`LOEmb`, which provides embeddability, lexicographic sums and a sorry-free proof of Laver's
theorem).

```bash
lake exe cache get   # optional: download Mathlib build cache
lake build
```

**Warning on build logs.** `LOEmb` triggers a "imports `Mathlib` … module system" warning that
lake replays very many times. An unfiltered `lake build` log can exceed 10 GB (13.4 GB was
observed), so **never write the raw stream to a file**; filter it first:

```bash
lake build 2>&1 | grep -v "module system\|imports .Mathlib" | grep -E "error|warning: .*AronszajnLines/|Build"
```

To check the axioms of the main theorem:

```lean
import AronszajnLines
#print axioms AronszajnLines.mr_main   -- [propext, Classical.choice, Quot.sound]
```

## File overview

| File | Content |
|---|---|
| `Defs.lean` | Aronszajn / Countryman / `ℵ₁`-dense lines, `η_C`, `ALine` |
| `Omega1`, `Countryman`, `ALineBasic`, `Card`, `LexProd`, `LexSquare`, `EtaC`, `EtaMono` | ZFC facts |
| `MRHyp.lean` | the hypotheses `MRHyp`, derived facts, the target statements |
| `Setup.lean` | the abstract §4 hypotheses `HypC` (ZFC + MA_ℵ₁ minimality) |
| `SumTools.lean` | tools on lexicographic sums |
| `Hierarchy.lean` | repaired hierarchy `Lvl`, rank |
| `Lemma47.lean`, `LvlALine.lean` | `D^±_α`, [MR] Lemma 4.7 |
| `InH.lean`, `Thm45.lean` | `⋃_{α<ω₂} 𝒜^α`, [MR] Thm 4.5 |
| `BQOTools.lean`, `LevelBQO.lean` | bqo lemmas, [MR] Thm 4.8 for the hierarchy |
| `LiteralClass.lean` | [MR] §1's literal class (countable orders included); `MRTheorem48.literal` |
| `Main.lean` | headline statements and the main theorem |
| `Fact311.lean` | historical: [MR]'s own proof of Fact 3.11 |

## Subproject: `MooreUniversality/`

The separate Lake project [`MooreUniversality/`](MooreUniversality/README.md) (Lean `v4.36.0`,
PaperLib, module system) proves all three hypotheses of the MR work package of formal-papers-2011
unconditionally from PaperLib's PFA and MA(ℵ₁): `theorem mooreUniversality :
MooreUniversality.{u}`, `theorem mooreMinimality : MooreMinimality.{u}` and `theorem
mooreDichotomy : MooreDichotomy.{u}`. Moore states the dichotomy (2009, Prop. 6.1 = [MR] Thm 3.12)
without proof. The proof there is new; it is kernel-checked but not yet refereed as a paper proof.
With these, the MR package's main theorems, including Theorem 4.8 (Aronszajn lines are bqo), hold
with PFA as the only set-theoretic hypothesis. The subproject also formalizes [MR] Definition 4.2
and Theorem 4.3.

## Related work

This formalization was written alongside the author's paper on automorphisms of the
embeddability quotient of linear orders (Zenodo, concept DOI
[10.5281/zenodo.24884871](https://doi.org/10.5281/zenodo.24884871)). The formalization found
that one of that paper's uses of [MR] needs correction; see the version 2 corrigendum
([10.5281/zenodo.24884961](https://doi.org/10.5281/zenodo.24884961)).

## License

Apache License 2.0, see `LICENSE`. Copyright 2026 Farzan Ahmed Hossain.
