# CRank: [MR] Definition 4.2 and Theorem 4.3 (progress)

Status: **DONE**. 0 sorry. `lake build MooreDev.CRank` and the full
`lake build MooreDev` succeed (filtered output: `Build completed successfully`). Axioms of the
headline theorems: `propext`, `Classical.choice`, `Quot.sound` (checked with
`#print axioms` in a scratch file outside the library).

Namespace: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank`.

## Files

| File | Content |
|---|---|
| `CRank/Rel.lean` | `piece C : Bool → Type u` (C / Cᵒᵈ), `condRel C X x y` (spec design 1), refl (with `Nonempty C`), symm, trans (glue `[x,z] ⪯ [x,y] + [y,z]`, `I ⊕ₗ J ⪯ ℚ` via `Order.embedding_from_countable_to_dense`), convexity `condRel_of_le_of_le`, `condRel_equivalence` |
| `CRank/Quot.lean` | `IsConvexSetoid`, linear order on `Quotient r`, `quotient_mk_le_mk`, `condSetoid` (convex, `le_condSetoid`), `iSup_apply_of_directed`, `isConvexSetoid_iSup_of_directed` |
| `CRank/Stages.lean` | `succStep`, `stage` (via `Ordinal.limitRecOn`), `stage_zero/add_one/limit`, `stage_mono`, instance `instIsConvexSetoidStage`, `stage_limit_apply`, `stage_add_one_eq`, `c`, `Aα`, `c_zero`, `mem_c_add_one`, `c_limit`, `c_mono`, `c_eq_c_iff`, `c_ordConnected` |
| `CRank/Thm43.lean` | `stage_eq_of_add_one_eq` (step a), `exists_stage_stable` (step b), `exists_c_stable` (general, `#A ≤ ℵ₁`), `theorem_4_3` (IsFragmented), `cRank`, `cRank_le`, `c_cRank`, `cRank_lt_omega2`, `cRank_lt_omega2_of_isFragmented`, `c_cRank_of_isFragmented` |
| `CRank.lean` | umbrella |

## Headline statements

```
theorem theorem_4_3 (hA : IsFragmented C A) :
    ∃ α < (ω_ 2 : Ordinal.{u}), ∀ β ≥ α, ∀ x : A, c C β x = c C α x
theorem exists_c_stable (hA : #A ≤ ℵ₁) : ∃ α < (ω_ 2 : Ordinal.{u}), ∀ β ≥ α, ∀ x : A, c C β x = c C α x
noncomputable def cRank : Ordinal.{u} := sInf {α | ∀ β ≥ α, ∀ x : A, c C β x = c C α x}
theorem cRank_lt_omega2_of_isFragmented (hA : IsFragmented C A) : cRank C A < ω_ 2
theorem c_cRank_of_isFragmented (hA : IsFragmented C A) :
    ∀ β ≥ cRank C A, ∀ x : A, c C β x = c C (cRank C A) x
theorem cRank_le (h : ∀ β ≥ α, ∀ x : A, c C β x = c C α x) : cRank C A ≤ α
```
(all with `[LinearOrder C] [Nonempty C]`, `C A : Type u`).

## Deviations from the spec design

1. `IsConvexSetoid` is a Prop-valued **class** (one field `convex`, same statement as the spec's
   def), so that the quotient order `LinearOrder (Quotient r)` is an instance and
   `condRel C (Quotient (stage β))` elaborates without `letI`. `condSetoid C r` takes
   `[IsConvexSetoid r]` instead of an explicit `hr`. The stages get a global instance
   `instIsConvexSetoidStage`.
2. The successor step is the total function `succStep C r := if h : IsConvexSetoid r then
   condSetoid C r else r`; `stage_add_one_eq` removes the guard.
3. The limit stage is `⨆ β : Set.Iio α, stage β` (index subtype instead of `⨆ β < α`).
4. Monotonicity of the stages is proved first (it does not need convexity, since
   `r ≤ succStep C r` always). Convexity at limits then uses that the sup of a directed family is
   its union (`iSup_apply_of_directed`), instead of the chain argument for arbitrary families.
5. `stage` is universe-polymorphic in the ordinal (`Ordinal.{w}`); Theorem 4.3 and `cRank` use
   `Ordinal.{u}` (the universe of `A`), matching MR's `ω_ 2`.
6. `condRel` allows `X : Type v` (any universe); the index `I` lives in `Type u` (as `C`).

## Not formalized (by design)

The paper's proof also asserts "the condensation of an A-line is itself an A-line"; this is not
part of Thm 4.3 and is not formalized (MR README note 15). Later uses of the C-rank are not
formalized. Both are stated in the `Thm43.lean` docstring.

## Remaining

Nothing.
