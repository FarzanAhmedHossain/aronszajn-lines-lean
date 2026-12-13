# Dichotomy: Moore's dichotomy (Moore 2009, Prop. 6.1; [MR] Theorem 3.12) (progress)

Status: **DONE**. 0 sorry. The full `lake build MooreDev` succeeds (filtered output in
this subproject: `Build completed successfully (7107 jobs)`). Axioms of every headline theorem:
`propext`, `Classical.choice`, `Quot.sound` (`mixed_interval` uses only `propext`, `Quot.sound`). Checked
with `#print axioms` in a scratch file outside the library.

Namespace: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ` (the headline theorem and the
payoff) and `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Dichotomy` (everything else).

## Statement

```
theorem mooreDichotomy : MooreDichotomy.{u}
```

`MooreDichotomy` is the MR package's third hypothesis (`Hypotheses.lean`): under `PFA`, for a
Countryman line `C` and an Aronszajn line `A`, either `A ≡ η_C`, or `A` has a nonempty interval
`I` with `I ≡ C` or `I ≡ C*`. Moore states it as Proposition 6.1 of *A universal Aronszajn line*
(Math. Res. Lett. 16 (2009)) without proof, with the first alternative misprinted as "`C`"
(corrected to `η_C` as in Moore's Oberwolfach Report 2/2008, Prop. 4); [MR] cites it as
Theorem 3.12. The type of `mooreDichotomy` is syntactically `MooreDichotomy.{u}`
(`levelParams = [u]`), and both `example : MooreDichotomy.{0} := Univ.mooreDichotomy` and the
universe-polymorphic `example : MooreDichotomy.{v} := Univ.mooreDichotomy.{v}` elaborate.

With `mooreMinimality` and `mooreUniversality`, all three hypotheses of the MR package are now
theorems; `Payoff.lean` states the MR main theorems with `PFA` as the only hypothesis.

## Proof outline

Split on whether `A` is **`C`-mixed** (every uncountable interval contains `C` and `C*`).

* **Mixed case** (`MA(ℵ₁)` only, plus universality).
  - Lemma AP (ZFC): every uncountable `S ⊆ A` has an admissible point, with uncountably many
    points of `S` on each side.
  - Lemma F (`MA(ℵ₁)`): from `C ↪o K` (`K` an interval) get uncountable intervals
    `(J_c)_{c ∈ C}` inside `K`, ordered as `C`. Uses [MR] Fact 3.11 (`C ×ₗ C ⪯ C`, from
    `mooreMinimality`).
  - Splitting lemma: a pointed interval `(J, x)` of a mixed line splits into pointed intervals
    indexed by `ζ_C = C* ⊕ₗ (1 ⊕ₗ C)`, ordered as `ζ_C`, inside `J`, with the centre keeping `x`.
  - Fusion (ZFC): iterating a splitting along an eventually-zero `f : ℕ → ζ_C` and taking the
    eventual point gives a strictly increasing `η_C → A`. Hence (★′): `η_C ⪯ A`.
  - `A ⪯ η_C` is `mooreUniversality`. So `A ≡ η_C`.
* **Non-mixed case** (`PFA`). Some uncountable interval `I` omits `C*` (or `C`); Lemma OM gives
  `I ≡ C` (or `I ≡ C*`): take an ℵ₁-dense non-stationary `D ⊆ C` (Theorem F6); every uncountable
  `X ⊆ I` contains `C`, hence `D`, by `BasisN.basisN`; so `I ↪o D ⊆ C` by `embedOfH`, and
  `C ↪o I` by `BasisN.basisN`.

No new forcing argument is needed: `PFA` enters only through `mooreUniversality`, `embedOfH` and
`BasisN.basisN`, and `MA(ℵ₁)` (from `PFA`, `martinsAxiom_aleph_one`) through Fact 3.11.

## Files

| File | Content |
|---|---|
| `Dichotomy/Interval.lean` | `exists_admissible` (Lemma AP), `exists_family` (Lemma F), `PInt`, `Mixed`, `zeta_cases`, `incl` |
| `Dichotomy/Fusion.lean` | `seqP`, `seqP_congr`, `seqP_anti`, `seqP_x_eq`, `phi`, `phi_eq`, `phi_strictMono` (ZFC) |
| `Dichotomy/Mixed.lean` | `exists_split` (splitting lemma), `emb_of_mixed` ((★′), `MA(ℵ₁)`) |
| `Dichotomy/Main.lean` | `equi_of_isEmpty_orderDual` (Lemma OM), `Univ.mooreDichotomy`, `exists_interval_equi`, `star` ((★)) |
| `Dichotomy/Corollaries.lean` | `mixed_of_cDense`, `emb_of_cDense` (Theorem W, [MR] p. 205), `ordConnected_image_val`, `mixed_interval`, `mixed_tfae` |
| `Dichotomy/Payoff.lean` | eleven `Univ.*_pfa` theorems: [MR] Theorems 1.2, 1.3, 3.12, 4.5 (repaired), 4.8 and variants with `PFA` only |
| `Dichotomy.lean` | umbrella |

Imports: each file imports its predecessor; `Interval` imports `MooreDev.Main`; `Corollaries`
and `Payoff` import `Main`; `Payoff` also imports the MR package's `Main`. The unit is not
imported by `MooreDev/Main.lean` (it imports `MooreDev.Main`).

## Headline declarations

```
theorem mooreDichotomy : MooreDichotomy.{u}
theorem Dichotomy.emb_of_mixed (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) (hmix : Mixed C A) :
    Nonempty (MooreEta C ↪o A)
theorem Dichotomy.equi_of_isEmpty_orderDual (hPFA : Forcing.ProperForcingAxiom.{u})
    (hC : IsCountryman C) (hI : Order.IsAronszajnLine I) (hno : IsEmpty (Cᵒᵈ ↪o I)) : Equi I C
theorem Dichotomy.exists_interval_equi (hPFA) (hC) (hA) (hη : IsEmpty (MooreEta C ↪o A)) :
    ∃ I : Set A, I.OrdConnected ∧ ¬ I.Countable ∧ (Equi I C ∨ Equi I Cᵒᵈ)
theorem Dichotomy.emb_of_cDense (hPFA) (hC) (hA)
    (hW : ∀ x y : A, x < y → IsEmpty (Icc x y ↪o C) ∧ IsEmpty (Icc x y ↪o Cᵒᵈ)) :
    Nonempty (MooreEta C ↪o A)
theorem Dichotomy.mixed_tfae (hPFA) (hC) (hA) :
    List.TFAE [Mixed C A,
      ∀ I : Set A, I.OrdConnected → ¬ I.Countable → IsEmpty (I ↪o C) ∧ IsEmpty (I ↪o Cᵒᵈ),
      ∀ I : Set A, I.OrdConnected → ¬ I.Countable → Equi I (MooreEta C)]
theorem theorem_4_8_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))
```

## Axioms

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for `mooreDichotomy`,
`exists_admissible`, `exists_family`, `exists_split`, `phi_strictMono`, `emb_of_mixed`,
`equi_of_isEmpty_orderDual`, `exists_interval_equi`, `star`, `mixed_of_cDense`, `emb_of_cDense`,
`mixed_tfae` and all eleven `*_pfa` theorems, and `[propext, Quot.sound]` for `mixed_interval`.
The unit has no `sorry`, `axiom`, `native_decide` or `implemented_by`.

## Notes

* Theorem 4.5 in `Payoff.lean` is the MR package's repaired-hierarchy theorem (`Lvl`, with
  `[DenselyOrdered C]`), not the printed statement; for the literal hierarchy only the direction
  `isFragmented_of_origLvl` is available.
* (★′) needs only `MA(ℵ₁)`; Lemma OM, (★), Theorem W and the dichotomy use `PFA`.
* The new proof has not yet been written up as a refereed paper proof; the Lean development is
  the only complete written proof.

## Remaining

Nothing in Lean.
