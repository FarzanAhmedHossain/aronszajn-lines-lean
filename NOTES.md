# AronszajnLines: formalization notes

This project formalizes C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math.
213 (2011) 197–211 ([MR]): under PFA, the Aronszajn lines are bqo (hence wqo) under
embeddability. It builds on `LOEmb` (laver-fraisse-lean), which supplies `Emb`/`Equi`,
lexicographic sums, Hausdorff's theorem and a sorry-free Laver theorem.

Status: **all milestones M1–M7 are complete. The main theorem `mr_main : MRMainTarget`
(`Main.lean`) is proved: under `MRHyp C`, the Aronszajn lines are bqo (hence wqo) under
embeddability (also for [MR]'s literal class with countable orders, `mr_main_literal`). There is no `sorry` and no `axiom`.** Every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. The hypotheses `MRHyp` (published forcing-axiom
consequences) are **not** derived from PFA in Lean.

**WARNING: NEVER redirect unfiltered `lake build` output to a file.** It can exceed 10 GB (a
13.4 GB raw log was produced in the stage-6 referee run and filled the disk): LOEmb's "imports
`Mathlib` … designed for use with the module system" warning is replayed millions of times.
Filter *before* anything touches the disk. Always filter, e.g.
`lake build 2>&1 | grep -v "module system\|imports .Mathlib" | grep -E "error|warning: .*AronszajnLines/|Build" | tail -50`.

## File map

| File | Content |
|---|---|
| `Defs.lean` | `Omega1`, `IsAronszajnLine`, `IsCountryman`, `IsAleph1Dense`, `IsInterval`, `EtaD`, `etaZero`, `EtaC` (Moore's `η_C`), `ALine` |
| `Omega1.lean` | ω₁ facts: uncountable, countable initial segments, every uncountable well-order contains ω₁ (across universes) |
| `Countryman.lean` | ZFC: Countryman ⇒ Aronszajn; closure of Countryman lines under reversal and uncountable suborders; `C` and `C*` are far |
| `ALineBasic.lean` | ZFC: closure of A-lines under suborders, `≡` and reversal; A-lines are not scattered and not σ-scattered; every countable order embeds into every A-line |
| `Card.lean` | ZFC: every A-line has cardinality `ℵ₁` |
| `LexProd.lean` | Embedding lemmas for `×ₗ` and `Σₗ` |
| `LexSquare.lean` | ZFC: `IsCountryman.lexSquare` — the lexicographic square of a Countryman line is Countryman |
| `EtaC.lean` | ZFC: `η_C` is an A-line whenever `C` is |
| `EtaMono.lean` | ZFC: `C ⪯ C' ⇒ η_C ⪯ η_{C'}`; `η_C ≡ η_{C*}`; hence `η_C` depends only on the class of `C` up to `≡` and reversal |
| `MRHyp.lean` | The hypothesis structure `MRHyp`; derived `basis` and `square`; `of_countryman` (independence of `C`); `IsFragmented`; target statements `MRTheorem48`, `MRTheorem12`, `MRMainTarget`; the Countryman algebra (M3); `etaC_greatest` |
| `Setup.lean` | The abstract §4 hypotheses `IsBase B` (a "base line" `B ∈ {C, C*}`) and `HypC C`; derived from `MRHyp` by `MRHyp.hypC` |
| `SumTools.lean` | ZFC tools on `Σₗ`: regrouping along monotone maps, normal forms (`sigma_normalize`), regrouping into countably many pieces (`exists_regroup`), countable cofinal/coinitial subsets, the "gap" embedding lemma (`emb_sigma_of_gaps`), the fibre lemma for embeddings of sums (`exists_fiber_of_emb`), the labelling `lab`, `block_hit`, `convex_hit` |
| `Hierarchy.lean` | M4: the repaired hierarchy `Lvl C α` (= `𝒜^α`), `Low`, `CS`, `rank`; downward closure, monotonicity in `α`, rank monotonicity; [MR]'s literal hierarchy `OrigLvl` and its comparison `OrigLvl.lvl` |
| `Lemma47.lean` | M5: the lines `DD C α b` (= `D^±_α`), universality, Lemma 4.7(1)–(3) (strict form), incomparability, `rank D^±_α = α`, the decomposition lemma, rank comparison; main induction `good` |
| `LvlALine.lean` | Stage 4: `NoBad` closed under `Σₗ`; every member of `Lvl` is `NoBad` (`Lvl.noBad`), uncountable members are A-lines; `DD_isAronszajnLine` |
| `InH.lean` | Stage 5 (M6): `InH C` = `⋃_{α<ω₂} 𝒜^α`; closure under `⪯`, countable orders, `C`/`C*`-indexed sums (`InH.sigma`, regularity of `ℵ₂`), unions of two convex pieces (`inH_union`) |
| `Thm45.lean` | Stage 5 (M6): [MR] Thm 4.5 repaired without transfinite condensation: `HRel`, `hSetoid`, `inHS_of_hrel` (classes are in `InH`), `inH_of_noBad`, `inH_of_fragmented`; hypothesis `Dichotomy C` |
| `BQOTools.lean` | Stage 5 (M7): `isBQO_of_rank` (rank lemma), `locConst_eq_of_shift`, `isBQO_of_isEmpty` — replace [MR]'s uses of Galvin–Prikry |
| `LevelBQO.lean` | Stage 5 (M7): `EmbQ`, codes `CSCode`/`LevelCode`, `lvl_bqo_step`, `low_bqo`, `lvl_bqo` (every `𝒜^α`, `α<ω₂`, is bqo), `inH_bqo` |
| `LiteralClass.lean` | Stage 6 (fix R1): [MR] §1's literal class `IsLiteralA` (uncountability dropped, countable orders included), `isAronszajnLine_iff_isLiteralA`, `IsLiteralA.of_countable`, `IsAronszajnLine.not_emb_countable`, `MRTheorem48.literal` |
| `Main.lean` | Stage 5: headline statements under `MRHyp`: Thm 4.5 both inclusions (`MRHyp.fragmented_iff_inH`), `MRHyp.lemma47`, `MRHyp.lvl_bqo`, `MRHyp.fragmented_bqo`, `MRHyp.theorem48`, `MRHyp.theorem12`, **`mr_main : MRMainTarget`**, `mr_main_wqo`, `mr_main_seq`; stage 6: `mr_main_literal`, `mr_main_literal_wqo` |
| `Fact311.lean` | Historical: [MR]'s own proof of Fact 3.11 from minimality, ℵ₁-density and "uncountably many disjoint open intervals" (Fact 3.9). Superseded by `MRHyp.square` |

## Definitions (M1): choices made

* **Aronszajn line** (`IsAronszajnLine`). [MR] §1 reads "linear orderings which do not contain
  uncountable separable suborders or ω₁ or ω₁*". Taken literally, this includes countable
  orders. Moore's papers say explicitly that an Aronszajn line is **uncountable**, and [MR] uses
  that reading (e.g. Thm 1.3 is false for countable orders). Our definition therefore has four
  parts: the order is uncountable, `ω₁ ⋠ A`, `ω₁* ⋠ A`, and every real-type suborder (one that
  embeds into `ℝ`) is countable.
  - "Separable" is read as "real type", as in Moore. The two readings define the same class.
    This is a standard argument, recorded in the `Defs.lean` docstring and not formalized.
  - `#A = ℵ₁` is **not** part of the definition. It is proved in ZFC (`IsAronszajnLine.mk_eq_aleph_one`).
* **Countryman** (`IsCountryman`, [MR] Def 3.8): the order is uncountable, and `C × C` with the
  coordinatewise order (Mathlib's default order on `C × C`) is covered by countably many chains.
* **ℵ₁-dense** (`IsAleph1Dense`, [MR] Def 3.7).
* **Products and sums.** [MR]'s `A × B` (Def 2.3(1), lexicographic with the first coordinate
  dominant, i.e. "A copies of B") is `A ×ₗ B`. [MR]'s `∑_{i∈I} A_i` is LOEmb's `Σₗ i, A i`.
  The reverse order `A*` is `Aᵒᵈ`.
* **Interval** (in Thm 3.12): a convex subset (`Set.OrdConnected`). This is the weakest reading,
  so the hypothesis `dichotomy` is the weakest form of the statement.
* **`η_C`** is defined concretely as in [MR] Thm 1.4 / Moore 2009. Let `D = C* + 1 + C`. Then
  `η_C` is the set of eventually-zero sequences in `D^ℕ`, where zero is the middle point, ordered
  lexicographically.
* `ALine.{u} = {L : LinOrd.{u} // IsAronszajnLine L}`.

## The hypothesis structure `MRHyp C`

`C` is a parameter, the paper's fixed ℵ₁-dense Countryman line. Since stage 2 the structure has
**five** fields:

| Field | Statement | Source and hypothesis |
|---|---|---|
| `countryman` | `IsCountryman C` | choice of `C` (ZFC-satisfiable) |
| `aleph1Dense` | `IsAleph1Dense C` | choice of `C` (ZFC-satisfiable: an ℵ₁-dense suborder of `C(ρ₀)`) |
| `minimal` | every Countryman `D : Type u` embeds into each of its uncountable suborders | Todorcevic, *Walks* Thm 2.1.12 (MA_ℵ₁); confirmed by MT2026 Rem. 4.4. [MR] Fact 3.10 is the case `D = C` |
| `dichotomy` | every A-line is `≡ η_C` or has a convex subset `≡ C` or `≡ C*` | Moore 2009 Prop 6.1 = [MR] Thm 3.12 (PFA) |
| `universal` | every A-line embeds into `η_C` | Moore 2009 Thm 1.2 = [MR] Thm 1.4 (PFA) |

Former fields, now **theorems** (stage-2 referee fixes F1, F2):

| Theorem | Statement | Derivation |
|---|---|---|
| `MRHyp.square` | `C ×ₗ C ≡ C` ([MR] Fact 3.11) | ZFC `IsCountryman.lexSquare` + `minimal` applied to the Countryman line `C ×ₗ C` (no Fact 3.9 needed) |
| `MRHyp.basis` | every A-line contains `C` or `C*` ([MR] Thm 1.3 = Moore 2006, main theorem) | from `dichotomy` and the ZFC fact `C ⪯ η_C`. Accounting: the basis theorem alone needs only BPFA (Krueger–Moore); here it comes from the PFA dichotomy, which is assumed anyway |

Consistency and minimality of the fields:

* **No field is refutable in ZFC.** Under PFA, every field holds for any ℵ₁-dense Countryman
  `C`, and ZFC proves that such a `C` exists. The "any" is now justified formally by
  `MRHyp.of_countryman`: `MRHyp C`, `IsCountryman C'`, `IsAleph1Dense C'` ⇒ `MRHyp C'`
  (`minimal` does not mention `C`; `η_C ≡ η_{C'}` because `C' ≡ C` or `C' ≡ C*`, by the ZFC
  lemmas of `EtaMono.lean`; intervals `≡ C`/`≡ C*` are transported). Moore proves his theorems
  for a fixed Countryman line `C_M`; an ℵ₁-dense suborder `C₀ ⊆ C_M` is `≡ C_M` by minimality,
  so `η_{C₀} ≡ η_{C_M}` and the dichotomy/universality transfer to `C₀`, and then to every
  ℵ₁-dense Countryman `C` by `of_countryman`.
  - Note: referee 2 suggested `η_{C*} ≅ (η_C)*`. This is not literally right:
    `D(C) = C* + 1 + C` is self-dual, so `(η_C)* ≅ η_C`, whereas `D(C*) = C + 1 + C*` is in
    general not isomorphic to `D(C)`. The correct ZFC statement, `η_C ≡ η_{C*}`, is proved by
    interleaving: a point of the left (right) block of `D(C)` is sent to a pair `(l, ·)`
    (`(r, ·)`) in `D(C*)²` with `l < 0 < r` (`etaC_emb_of_blocks`).
* **Universes.** All quantifiers range over `Type u`. No field quantifies over arbitrary orders
  where only A-lines or Countryman lines are meant.
* **The false MA_ℵ₁ claim is avoided.** "MA_ℵ₁ ⇒ any two Countryman lines are equivalent or
  reverse-equivalent" (*Walks* Cor 2.1.13) is consistently false (MT2026 Thm 4.3(2); P2026
  Thm A), and it is **not** assumed. The consequence the paper needs, that every Countryman
  line is `≡ C` or `≡ C*`, is **derived** from `basis` (hence from `dichotomy`) + `minimal`
  (`MRHyp.countryman_equi`).
* **Statements proved in ZFC instead of assumed.** The following are theorems, not fields:
  - Countryman ⇒ Aronszajn.
  - `C ⋠ C*`.
  - Countable orders embed into A-lines.
  - A-lines have size ℵ₁.
  - `η_C` is an A-line; `η_C` is monotone in `C` and invariant under `C ↦ C*` up to `≡`.
  - The lexicographic square of a Countryman line is Countryman.

The targets of M7 were recorded as `Prop`s in stage 2 and are **proved in stage 5**
(`Main.lean`):
* `MRTheorem48 : Prop := Laver.IsBQO ALine.Emb.{u}` ([MR] Thm 4.8, bqo);
* `MRTheorem12 : Prop := WellQuasiOrdered ALine.Emb.{u}` ([MR] Thm 1.2, wqo), with
  `MRTheorem48.wqo : MRTheorem48 → MRTheorem12` proved;
* `MRMainTarget : Prop := ∀ (C : Type u) [LinearOrder C], MRHyp C → MRTheorem48.{u}`, the final
  theorem, proved as `mr_main : MRMainTarget.{u}`; `MRMainTarget.wqo` gives the wqo form.

## Repairs and deviations from the paper (so far)

1. **Lemma 4.7(3), case α = 0** ("every Countryman line is ≡ C or ≡ C*"). [MR] justifies this
   by Fact 3.10 (MA_ℵ₁) alone, and that justification is insufficient (MT2026, P2026). The
   repair is `MRHyp.countryman_equi`: Moore's basis applied to the Countryman line `D` puts `C`
   or `C*` inside `D`, and minimality of `D` (not of `C`) then gives `D ⪯ C` or `D ⪯ C*`. The
   two alternatives exclude each other (`countryman_not_equi_both`).
2. **Uncountability** is added to the definition of an Aronszajn line (see above).
3. **ℵ₁ cardinality of A-lines.** [MR]'s Thm 4.3 uses this without proof ("since A has size
   ℵ₁"). We prove it in ZFC in `Card.lean` by a closing-off argument: build representatives of
   the `D_α`-classes for an increasing ω₁-sequence of countable sets. This is a streamlined
   version of the partition-tree argument.

The §4 gaps addressed in stage 3 (M4–M5) are listed in the section "Stage 3" below; those
addressed in stage 5 (M6–M7: Thm 4.5, condensations, Thm 4.8, final assembly) in the section
"Stage 5".

## Open problems / not formalized

* The existence of an ℵ₁-dense Countryman line (Shelah / Todorcevic's `C(ρ₀)`) is not
  formalized. It is only needed to show that `MRHyp` is satisfiable in ZFC + PFA.
* Fact 3.9 (Countryman lines have no Suslin suborder) is not formalized. It is no longer needed:
  `square` is derived via `IsCountryman.lexSquare` (stage 2).
* The equivalence between "separable" and "real type" (definition of A-line) is recorded but not
  formalized.
* The bridge from an actual forcing axiom (PFA/BPFA/MA_ℵ₁) to the fields of `MRHyp` is
  out of scope. The fields are published theorems; see the citations above.
* (Added stage 4, referee 1 F4.) The ZFC fact "every Countryman line has an `ℵ₁`-dense
  (hence Countryman) suborder" is not formalized. It is used only in the informal
  independence-of-`C` / non-vacuity argument in the `MRHyp` docstring (shrinking Moore's `C` to
  an `ℵ₁`-dense `C₀`); no Lean statement depends on it.
* (Added stage 4, referee 1 F3.) `Laver.IsBQO` (locally constant maps on `[ℕ]^ω`, Simpson /
  Pequignot) replaces [MR] Def 2.6 (Borel maps for the Ellentuck topology). The two are
  equivalent by the standard Ellentuck / Galvin–Prikry argument, which is not formalized.
* `Lvl → OrigLvl` (converse comparison of the hierarchies) and agreement of our `D^±_α` with
  [MR]'s at limit `α`: plausible, not formalized, not needed.
* (Stage 5.) [MR]'s transfinite condensation `c_α` (Def 4.2), the C-rank and Thm 4.3 are
  **not formalized**: the repaired proof of Thm 4.5 does not need them (see "Stage 5"). The
  bound "`rank A < C-rank(A) + 2`" of [MR]'s proof is therefore not formalized either; we only
  prove `rank A < ω₂`.

## Stage 2: referee fixes

Both referees passed stage 1. Fixes made (all verified real unless noted):

* **F1 (ref. 1; ref. 2 §7): `square` was redundant.** New ZFC theorem
  `IsCountryman.lexSquare : IsCountryman C → IsCountryman (C ×ₗ C)` (`LexSquare.lean`; colour
  `((a,b),(c,d))` by the chains containing `(a,c)`, `(b,d)`, `(a,d)`, `(b,c)`; four-case analysis
  in `lexSquare_key`). Then `MRHyp.square` follows from `minimal` alone
  (`equi_of_emb_countryman` with `D := C ×ₗ C`). Field removed. This also makes [MR]'s
  dependence on Fact 3.9 disappear; `Fact311.lean` is kept as a historical formalization.
* **F2 (ref. 1): `basis` was redundant given `dichotomy`.** Now the theorem `MRHyp.basis`
  (`A ≡ η_C` gives `C ⪯ η_C ⪯ A`; otherwise an interval `≡ C` or `≡ C*`). Field removed;
  docstring keeps the set-theoretic accounting (Moore 2006, BPFA suffices).
* **R1 / item 3 (both): independence of the choice of `C`.** New file `EtaMono.lean`
  (`etaC_emb_of_pair`, `etaC_emb_of_blocks`, `etaC_mono`, `etaC_dual_emb`, `etaC_emb_dual`,
  `etaC_equi_dual`, `etaC_equi_of_equi`, `etaC_equi_of_equi_dual`) and the theorem
  `MRHyp.of_countryman`. Referee 2's intermediate claim `η_{C*} ≅ (η_C)*` was corrected (see
  above); the conclusion `η_C ≡ η_{C*}` holds and is proved.
* **R2 / item 4: final targets stated** as `MRMainTarget`, `MRTheorem12`, with proved wqo
  corollaries. `MRTheorem48` now uses `ALine.Emb` (so `ALine.Emb` is no longer unused; R3).
* **R3: `dif_pos` deprecations** in `Card.lean` replaced by `simp only [hS, ↓reduceDIte]`.
  Numbering: "[MR] Thm 1.3" refers to [MR]'s numbering; in Moore 2006 it is the main theorem
  (five-element basis, "C is any Countryman line"). Docstrings say so.
* **Build hygiene (both):** documented at the top of this file.
* **Not done (optional R4 / item 5):** formalizing "separable ⇔ real type", and Fact 3.9 (now
  unnecessary).
* **Restructuring:** `EtaC.lean` no longer imports `MRHyp.lean`; `MRHyp.etaC_greatest` moved to
  `MRHyp.lean`. Imports are now minimal (a shallow DAG, not a chain):
  `Defs → Omega1 → Countryman → ALineBasic`, `Omega1 → Card`, `Defs → LexProd`,
  `Defs → LexSquare`, `ALineBasic + LexProd → EtaC → EtaMono`,
  `EtaMono + LexSquare + Card → MRHyp`, `LexProd → Fact311`.
* **Build blocker found and fixed: exponential `.trace` files.** Lake stores LOEmb's
  "imports `Mathlib` … module system" warnings in every downstream module's `.trace` file, and
  the count roughly **doubles with each level of import depth** (measured: 1.5 MB at `Defs`, then
  7 MB, 15 MB, 30 MB, …). With the stage-1 linear import chain extended by the new files, the
  `MRHyp.trace` reached 983 MB and lake crashed with "Stack overflow detected" when building the
  next module. Flattening the import graph (above) brought `MRHyp.trace` down to 146 MB, and
  `lake build` succeeds (18429 jobs, 0 errors, 0 project warnings).
  **Rule for M4–M7: keep import depth minimal.** Each extra level on top of `MRHyp` roughly
  doubles the trace (≈290 MB, 580 MB, 1.2 GB, …), and about 2 GB crashes lake. Prefer files
  that import only `Defs`/`LexProd`/`ALineBasic` and the specific lemmas they need, put
  `MRHyp`-dependent material in few, wide files, and import them side by side from the root
  rather than in a chain. Check with `ls -la .lake/build/lib/lean/AronszajnLines/*.trace`.

Stage-2 counts: `MRHyp` has 5 fields (3 set-theoretic: `minimal` (MA_ℵ₁), `dichotomy`,
`universal` (PFA); 2 describe the parameter `C`).

## Stage 3 (M4–M5): hierarchy, ranks, `D^±_α`, Lemma 4.7

### Abstract hypotheses (`Setup.lean`)

The §4 files do **not** import `MRHyp.lean`. They work relative to `HypC C`: `C` and `C*` are
base lines (`IsBase`: uncountable, dense, no `ω₁`/`ω₁*`, real-type suborders countable,
`B × B ⪯ B`, every countable order embeds, *minimality* `X uncountable, X ⪯ B ⇒ B ⪯ X`, and an
injection `B → ω₁`), and `C`, `C*` are incomparable. `MRHyp.hypC : HypC C` (in `MRHyp.lean`)
derives this from `MRHyp`. Only minimality is set-theoretic (MA_ℵ₁; [MR] Fact 3.10); the rest
is ZFC given that `C` is an ℵ₁-dense Countryman line. Usage: `lemma47_three h.hypC hα hA`.

### Repair 1: the hierarchy (`Hierarchy.lean`)

[MR] Def 4.4 puts the Countryman lines at level 0 and takes `≡`-classes of `C`/`C*`-indexed sums
at higher levels. This is not closed under `⪯` (e.g. a countable line is not in `𝒜^0`), so
the remark after Def 4.6 that rank is monotone under `⪯` fails for the literal definition.
Repaired definition (`inductive Lvl C : Ordinal → LinOrd → Prop`):

* `base`: `A ⪯ C` or `A ⪯ C*` puts `A` in every level;
* `sum`: `A ⪯ ∑_{i∈I} F_i` with `I ⪯ C` or `I ⪯ C*` and `F_i ∈ 𝒜^{ξ_i}`, `ξ_i < α`.

Then downward closure (`Lvl.of_emb`), closure under `≡` (`Lvl.of_equi`), monotonicity in `α`
(`Lvl.mono`; unproved in [MR]), and rank monotonicity (`rank_mono`) are immediate. The two
hierarchies have the same union under `MRHyp`: `MRHyp.origLvl_lvl` gives `OrigLvl ⊆ Lvl`
(through `countryman_equi`). The converse direction (every `Lvl`-line embeds into an
`OrigLvl`-line of the same level) is plausible but not formalized. For the bqo argument only the
`⪯`-closed version is usable.

`Low C α X` := `X` has at most one point, or `X ∈ 𝒜^ξ` for some `ξ < α` ("rank `< α`").
`CS C α A` := `A ⪯` a countable sum of `Low C α` lines (the third alternative of 4.7(3)).

### Repair 2: the lines `D^±_α` (`Lemma47.lean`)

Uniform definition by well-founded recursion:
`D^σ_α = ∑_{m ∈ B×(B×ℕ)} P_α(λ(m))`, with `B = C` (σ = +) or `C*` (σ = −), labels
`Lab α = {⋆} ∪ {+,−} × α`, pieces `P_α(⋆) = 1`, `P_α(σ',ξ) = D^{σ'}_ξ`, and labelling
`λ(b,(b',n)) = g(s(b'), n)`. Here `s : B → ω₁` is injective and in `g : ω₁ × ℕ → Lab α` every label
occurs in every late enough column (exists because `|α| ≤ ℵ₁`). Every block `{b} × (B×ℕ)` carries
every label (`block_hit`), and so does every uncountable convex subset of the index
(`convex_hit`). The second fact replaces [MR]'s limit-stage "dense partition of `C` into
`cf(α)` pieces" and its use of Fact 3.9. The resulting `D^±_α` are `⪯`-least upper bounds of the
`B`-indexed sums of lines of rank `< α` (universality, `emb_DD_of_sum`). Up to `≡` this agrees
with [MR] at successors (`DD_succ_equi`). At limits both definitions give that least upper
bound; that comparison is not formalized.

### Repair 3: Lemma 4.7, strict form, and the induction

`structure Good C α` (proved for all `α < ω₂` by `good`, a well-founded induction) bundles:

* `mem`: `D^±_α ∈ 𝒜^α`;
* `tri`: every `A ∈ 𝒜^α` is `≡ D^+_α`, `≡ D^-_α`, or `CS C α A`;
* `cs_le`: `CS`-lines embed into both;
* `incomp`: `D^+_α`, `D^-_α` are incomparable;
* `big`: a line of rank exactly `α` contains `D^±_ξ` for all `ξ < α`.

[MR] states `A ≺ D^±_α` (strict) in 4.7(3) but proves only `⪯`. Strictness follows from
`incomp` and `cs_le`: if `D^σ_α ⪯ A` and `A` is `CS`, then `D^σ_α ⪯ D^{−σ}_α`
(`lt_DD_of_cs`, `lemma47_three`). [MR]'s induction carries only (1)–(3). The clause `big` is
needed at limits: if uncountably many "rank classes" occur, each gap between classes contains a
summand of rank `> ξ`, and `big` at that rank provides `D_ξ` inside it (`core_limit`).
Incomparability is proved directly (`incomp_step`, via the fibre lemma `exists_fiber_of_emb` and
`convex_hit`). It is not taken from [MR], whose argument for it is only implicit.

Proof skeleton of `tri`, for `A ≡ ∑_{i∈I} G_i` with `I ⪯ B_σ` and `G_i` of rank `< α` (normal
form `Lvl.exists_sum_equi`); `core` decides between `D^σ_α ⪯ ∑ G` and `CS`:

* `α = 0`: `X = {i | G_i ≠ ∅}`. If `X` is uncountable, minimality gives `B ⪯ X`. Otherwise
  `∑ G ⪯ X` is countable.
* `α = β+1`: `X = {i | D^{−σ}_β ⪯ G_i}`. If `X` is uncountable, `D^σ_{β+1} ⪯ B × D^{−σ}_β ⪯ ∑ G`.
  If `X` is countable, regroup (`cs_of_regroup`, built on `exists_regroup`): every `X`-free
  piece `S` has `∑_S G ⪯ B × D^σ_β ⪯ D^σ_β`, by 4.7(1) at `β`.
* `α` limit: classes of `i ~ j` ⇔ "ranks on `[i,j]` are bounded below `α`". If there are
  uncountably many classes, use the gaps (`emb_sigma_of_gaps`) and `big`. If countably many,
  regroup with `Y` = countable cofinal and coinitial subsets of every class; an `X`-free convex
  piece lies between two points of one class, so it has rank `< α`.

Main exported statements: `DD_mem`, `lemma47_one`, `lemma47_two`, `lemma47_three`,
`DD_incomparable`, `DD_rank`, `DD_succ_equi`, `lt_DD_of_cs`, `decomp`, `emb_DD_of_lvl`, `DD_emb_of_rank`,
`emb_of_lvl_of_lt_rank`, `emb_of_rank_lt`, `card_le_aleph_one_iff_lt_omega2`.

### Build hygiene (stage 3)

The §4 files import only `Defs`/`LexProd`/`Card` and `Setup`/`SumTools`/`Hierarchy`. Measured
traces: `Hierarchy` 7 MB, `SumTools` 15 MB, `Lemma47` 38 MB; `MRHyp` is still 146 MB (it now also
imports the tiny `Setup` and `Hierarchy`). **Recommendation for M6–M7:** state everything
relative to `HypC C` and import `Lemma47` but *not* `MRHyp`. Specialize to `MRHyp` only in one
final leaf (`MRMainTarget` from `MRHyp.hypC`); that leaf will have a trace of about 400 MB.
A full unfiltered `lake build` log is about 2.6 GB, so always filter it.

## Stage 4: referee fixes after M4–M5

Both referees passed stage 3 (M1–M5). All their points were checked and found real; all were
fixed. No `MRHyp` field changed.

### What is proved now (in addition to stage 3)

* `LvlALine.lean` (new; imports `Lemma47`, `EtaC`; not `MRHyp`):
  * `NoBad.emb_sigma_dual`, `NoBad.not_emb_omega1_sigma`, `NoBad.countable_of_emb_real_sigma`,
    `NoBad.sigma`: the class `NoBad` (no `ω₁`, no `ω₁*`, no uncountable real type) is closed
    under lexicographic sums `Σₗ` over a `NoBad` index (ZFC).
  * `NoBad.of_isBase`, `Lvl.noBad (hC : HypC C) : Lvl C α A → NoBad A`,
    `Lvl.isAronszajnLine`: every uncountable member of the repaired hierarchy is an A-line.
  * `DD_isAronszajnLine (hC : HypC C) (hα : α.card ≤ ℵ₁) b : IsAronszajnLine (DD C α b)`.
    Together with `DD_incomparable` and `DD_rank` this is now the full statement of [MR]
    Lemma 4.7 ("two incomparable A-lines of rank `α`") — referee F1 (both referees).
  * `Lvl.noBad` will also be useful in M6–M7 (it shows that the hierarchy contains only A-lines
    and lines with no bad suborders).

### What is assumed and why (unchanged)

`MRHyp C` (5 fields: `countryman`, `aleph1Dense` = choice of the parameter; `minimal` =
MA_ℵ₁, Todorcevic Walks 2.1.12 via MT2026 Rem 4.4; `dichotomy` = PFA, Moore 2009 Prop 6.1 =
[MR] Thm 3.12; `universal` = PFA, Moore 2009 Thm 1.2 = [MR] Thm 1.4). `HypC C` is derived
(`MRHyp.hypC`).

**Precise set-theoretic accounting (referee 2 F3).** The formalized Lemma 4.7 (`good`,
`lemma47_*`, `DD_*`, `decomp`, `emb_of_rank_lt`, `DD_isAronszajnLine`) depends only on
`HypC C`, i.e. on ZFC plus the MA_ℵ₁ minimality of `C` and `C*` (`IsBase.minimal`; `square`
follows from minimality of the Countryman line `C ×ₗ C`). So for the repaired hierarchy
Lemma 4.7 is genuinely an MA_ℵ₁-level result, which sharpens the paper's "(MA_ω₁)" label. PFA
enters only through `MRHyp.origLvl_lvl` / `countryman_equi` (placing Countryman lines in level
0, via Moore's basis theorem obtained from the dichotomy) and, in M6, through Thm 4.5
(fragmented A-lines lie in the hierarchy, via the dichotomy).

### Referee fixes

* F1 (both): `D^±_α` are A-lines — proved (`DD_isAronszajnLine`), see above.
* F2 (both): the `Hierarchy.lean` module docstring claimed as fact that both hierarchies have
  the same union for A-lines; reworded to "plausible, not formalized". Similarly the
  `Lemma47.lean` module docstring no longer asserts agreement with [MR]'s limit construction.
* F3 (referee 1): the `MRTheorem48` docstring and the open-problems list now record that
  `Laver.IsBQO` replaces [MR] Def 2.6, with the Ellentuck/Galvin–Prikry equivalence not
  formalized.
* F3 (referee 2): set-theoretic accounting above.
* F4 (referee 1): the ZFC fact on `ℵ₁`-dense Countryman suborders is now listed under open
  problems and flagged in the `MRHyp` docstring.
* F5 (referee 2): the `minimal` docstring notes that Walks 2.1.12 was checked only via
  secondary sources (MT2026 Rem 4.4, PM2025).
* F5 / F4 (status): M6–M7 remained open at stage 4 (done in stage 5, see below); the final theorem must be `theorem mr_main :
  MRMainTarget.{u}`.

### Build hygiene (stage 4)

Builds were run as `lake build 2>&1 | grep -v "module system\|imports .Mathlib" | grep ...`
into `/tmp/.../st4/build_f.log` (a few KB). Never write the unfiltered log to disk.

## Stage 5: milestones M6–M7 (Theorem 4.5, Theorem 4.8, main theorem)

### What is proved

* **[MR] Thm 4.5, both inclusions** (`MRHyp.fragmented_iff_inH`): an A-line `A : Type u` is
  fragmented (`η_C ⋠ A`) iff it lies in `𝒜^α` (repaired hierarchy) for some `α < ω₂`.
  - `⊆` (`inH_of_fragmented`, `Thm45.lean`) uses only `HypC C` and `Dichotomy C` (= the field
    `MRHyp.dichotomy`, Moore's PFA dichotomy).
  - `⊇` (`MRHyp.fragmented_of_inH`, `Main.lean`) uses `universal`: if `η_C ⪯ A ∈ 𝒜^α` then
    `D^+_{α+1} ⪯ η_C ⪯ A`, so `rank D^+_{α+1} ≤ α`, contradicting `DD_rank`.
* **Every level is bqo** (`lvl_bqo`, `LevelBQO.lean`), and so is `⋃_{α<ω₂} 𝒜^α` (`inH_bqo`);
  both depend only on `HypC C` (ZFC + MA_ℵ₁ minimality).
* **[MR] Thm 4.8 / Thm 1.2** (`MRHyp.theorem48`, `MRHyp.theorem12`), and the final theorem
  `mr_main : MRMainTarget` with corollaries `mr_main_wqo`, `mr_main_seq`.
* `MRHyp.lemma47` restates the full [MR] Lemma 4.7 (A-lines, rank, incomparability, (1)–(3)).

### Repairs and deviations (stage 5)

1. **Thm 4.5 without transfinite condensation.** [MR] iterates the condensation `c` (Def 4.2)
   along the ordinals, defines the C-rank (Thm 4.3, "since `A` has size `ℵ₁` this process must
   stop for some ordinal less than `ω₂`" — the precise argument is not given) and proves
   `A ∈ ⋃_{ξ<α+2} 𝒜^ξ` by induction on the C-rank (limit case only sketched; the claim "every
   partition of a fragmented A-line into convex intervals is itself a fragmented A-line" is
   unproved, and false as stated for countable partitions). We replace this by a single
   condensation: `x ∼ y` iff `[x,y] ∈ ⋃_{α<ω₂} 𝒜^α` (`HRel`).
   - `∼` is an equivalence with convex classes (`inH_union` for transitivity).
   - Every class is in `⋃_{α<ω₂} 𝒜^α` (`inHS_of_hrel`: countable cofinal/coinitial subsets plus
     Tool B regrouping).
   - If the condensation `R` (a set of representatives) is countable, `A` is a countable sum of
     classes. If it is uncountable, it is an A-line, which is the formal content of "the
     condensation of an A-line is an A-line": a set of representatives is a suborder (proved
     via `NoBad`). It is also fragmented, so by the dichotomy it contains an interval
     `I ≡ C` or `C*`. The union of the classes in `I` is a `C`/`C*`-indexed sum of classes,
     hence in the class, which merges two distinct classes: a contradiction.
2. **Regularity of `ℵ₂`** (`InH.sigma`): sums indexed by `I ⪯ C` (so `|I| ≤ ℵ₁`) of lines of
   levels `< ω₂` have level `< ω₂`, via Mathlib's `iSup_add_one_lt_of_lt_cof` and
   `cof ω_2 = ℵ_2`. [MR] uses this implicitly.
3. **Galvin–Prikry replaced by plain bqo lemmas** (`BQOTools.lean`, `LevelBQO.lean`).
   - [MR]'s first use (splitting `𝒜^α` into `≡ D^+_α`, `≡ D^-_α`, rest) becomes a code
     `Bool ⊕ CSCode` reflecting embeddability, with `Laver.IsBQO.sum` and
     `Laver.isBQO_of_finite`.
   - The "rest" is coded by countable (σ-scattered) `Low C α`-labelled orders, which are bqo by
     **Laver's theorem** `Laver.laver`. This replaces [MR]'s appeal to Thm 2.8 on `Q`-types.
   - [MR]'s second use (comparing ranks along `X ↦ X ∖ {min X}`) becomes the rank lemma
     `isBQO_of_rank`, with `emb_of_rank_lt` as its input. The only Ramsey input is LOEmb's
     clopen Ramsey theorem `Laver.finite_ramsey`. [MR]'s "by going to an infinite subset we can
     assume the rank is constant" is `locConst_eq_of_shift`.
   - [MR] splits the induction into successor and limit `α`. One argument (`lvl_bqo_step`)
     covers all `α`, including `α = 0`.
4. **Final assembly** (unstated in [MR]). An A-line either contains `η_C` (then `A ≡ η_C` by
   universality) or lies in `⋃_{α<ω₂} 𝒜^α`. The code `PUnit ⊕ InH` reflects embeddability
   (`MRHyp.theorem48`).
5. **Strict vs non-strict in Lemma 4.7(3):** handled in stage 3 (`lemma47_three`). The bqo proof
   uses only the non-strict `decomp`.

### What each result depends on (set-theoretic accounting)

| Result | Hypotheses |
|---|---|
| `lvl_bqo`, `inH_bqo`, `low_bqo`, Lemma 4.7 | `HypC C` (ZFC + MA_ℵ₁ minimality of `C`, `C*`) |
| `inH_of_fragmented` (Thm 4.5, `⊆`) | `HypC C` + `Dichotomy C` (PFA) |
| `MRHyp.fragmented_of_inH` (Thm 4.5, `⊇`) | `HypC C` + `universal` (PFA) |
| `MRHyp.theorem48`, `mr_main` | all of `MRHyp C` (`minimal`, `dichotomy`, `universal`; `C` ℵ₁-dense Countryman) |
| `isBQO_of_rank`, `locConst_eq_of_shift`, `inH_union`, `InH.sigma` | ZFC (+ `HypC` for the last two) |

The `MRHyp` structure was not changed in stage 5 (still five fields).

### Build hygiene (stage 5)

`InH.lean` deliberately imports `Setup`/`SumTools`/`Hierarchy` rather than `Lemma47` (it
re-proves `card_le_aleph_one_iff_lt_omega2` as `card_le_aleph_one_iff_lt_omega2'`). `Thm45` and
`LevelBQO` import `InH` and `Lemma47` side by side. This keeps their traces at 153 MB and
107 MB; with a chain `Lemma47 → InH → Thm45` the traces were 291–368 MB.

`Main.lean` (imports `MRHyp`, `Thm45`, `LevelBQO`, `LvlALine`) has a 672 MB trace. Do **not**
import `Main` from another project module: such a module would reach the ≈2 GB range at which
lake crashed in stage 2. The root `AronszajnLines.lean` is unaffected (its trace is 3.4 MB).
Filtered build: `lake build 2>&1 | grep -v "module system\|imports .Mathlib" | grep -E
"error|warning: .*AronszajnLines/|Build"` → "Build completed successfully (18449 jobs)".

## Stage 6: referee fixes after M6–M7 (final stage)

Both stage-6 referees returned PASS with no blocking defects. All their recommended and
optional points that concern the code or documentation were verified and addressed.

### What is proved (final state)

* `mr_main : MRMainTarget` ([MR] Thm 4.8): for every `C : Type u` with `MRHyp C`, the
  Aronszajn lines in `Type u` are bqo under embeddability (`Laver.IsBQO ALine.Emb`);
  `mr_main_wqo`, `mr_main_seq` ([MR] Thm 1.2).
* **New:** `mr_main_literal : MRHyp C → MRLiteral48` and `mr_main_literal_wqo`: the same for
  [MR] §1's *literal* class `𝒜` (no `ω₁`, no `ω₁*`, no uncountable real type, countable orders
  included).
* Intermediate results (unchanged): Thm 4.5 both inclusions (`MRHyp.fragmented_iff_inH`),
  Lemma 4.7 (`MRHyp.lemma47`), bqo of each level and of `⋃_{α<ω₂} 𝒜^α` (`lvl_bqo`,
  `inH_bqo`), and all ZFC facts listed in the file map.
* No `sorry`, no `axiom`; every listed declaration depends only on `propext`,
  `Classical.choice`, `Quot.sound` (`IsAronszajnLine.not_emb_countable`: `propext` only).

### What is assumed and why (unchanged)

`MRHyp C` has the same five fields as in stage 5: `countryman`, `aleph1Dense` (choice of the
parameter `C`, ZFC-satisfiable); `minimal` (MA_ℵ₁, Todorcevic *Walks* 2.1.12, confirmed by
MT2026 Rem 4.4); `dichotomy` (PFA, Moore 2009 Prop 6.1 = [MR] Thm 3.12; Moore gives only a
sketch); `universal` (PFA, Moore 2009 Thm 1.2 = [MR] Thm 1.4). The consistently false
"MA_ℵ₁ ⇒ Countryman lines pairwise ≡ up to reversal" is not encoded; `countryman_equi`,
`basis`, `square` are derived.

### Repairs of the paper's gaps (summary, all from earlier stages)

1. Hierarchy (Def 4.4) made downward closed; monotone in `α`; rank monotone (stage 3).
2. `D^±_α` redefined so Lemma 4.7 holds at limit stages (stage 3).
3. Lemma 4.7(3) in the strict form, proved by a joint induction (stage 3).
4. Thm 4.5 proved with a single condensation, avoiding Def 4.2/Thm 4.3 (stage 5).
5. Galvin–Prikry replaced by `isBQO_of_rank` and `locConst_eq_of_shift` (stage 5).
6. Final assembly `PUnit ⊕ InH` made explicit (stage 5).
7. **New (stage 6):** the passage from uncountable A-lines to [MR]'s literal class.

### Referee fixes (stage 6)

* **R1 (referee 1, recommended): done.** New file `LiteralClass.lean`. `IsLiteralA` is [MR]
  §1's definition without uncountability; `isAronszajnLine_iff_isLiteralA` (A-line ⇔ literal
  and uncountable); `IsLiteralA.of_countable`; `IsAronszajnLine.not_emb_countable`;
  `MRTheorem48.literal : MRTheorem48 → MRLiteral48`. Proof: code countable members as `inl` in
  the σ-scattered orders (bqo by `Laver.sigmaScattered_bqo`, via
  `Laver.sigmaScattered_of_countable`) and uncountable ones as `inr` in `ALine`; `IsBQO.sum`.
  Headline forms `mr_main_literal`, `mr_main_literal_wqo` added to `Main.lean`. The
  `IsAronszajnLine` and `MRTheorem48` docstrings now point to the literal version.
* **R2 / S1 (both referees, build hygiene): done.** Prominent warning at the top of this file and
  in `README.md`: never write unfiltered `lake build` output to disk (13.4 GB observed). The
  13.4 GB log from the referee run is no longer on disk (checked: the `mrref1` scratch directory
  contains only small files). Stage-6 builds were filtered (log ≈ 84 KB).
* **O1 (referee 1, optional): done.** The `MRHyp` module docstring and the `minimal` docstring now
  say explicitly that `minimal` is assumed for *every* Countryman line (as in the published
  MA_ℵ₁ theorem), which is stronger than [MR] Fact 3.10 (about `C` only), and that this
  generality is needed for `countryman_equi`.
* **O2 (referee 1) / S3, S4 (referee 2): kept as documented.** `Lvl → OrigLvl` and the limit-stage
  comparison of `D^±_α` stay in the open-problems list; the "sketch only" caveat for Moore's
  Prop 6.1 and the secondary-source caveat for *Walks* 2.1.12 remain in the docstrings.
* **S2 (referee 2, optional): not done.** "Every Countryman line has an `ℵ₁`-dense Countryman
  suborder" remains unformalized (open problems). No Lean statement depends on it; it only
  enters the informal non-vacuity argument for `MRHyp`.

### Build (stage 6)

`lake build`: "Build completed successfully (18451 jobs)", exit 0, 0 errors, 0 warnings from
project files. Traces: `LiteralClass.trace` 313 MB, `Main.trace` 672 MB (unchanged).
`LiteralClass` imports only `MRHyp`, `ALineBasic` and LOEmb's Laver theorem, and `Main`
imports it (not the other way round); still no module may import `Main`.

