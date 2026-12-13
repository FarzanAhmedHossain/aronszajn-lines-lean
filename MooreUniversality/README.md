# Moore's universal Aronszajn line, unconditionally (Lean 4)

This subproject proves, from PaperLib's combinatorial Proper Forcing Axiom and Martin's Axiom, the
three hypotheses that the Martinez-Ranero work package
([formal-papers-2011 PR #1](https://github.com/google-deepmind/formal-papers-2011/pull/1))
states as explicit `Prop`s in `Hypotheses.lean`:

```lean
-- MooreDev/Main.lean
theorem mooreUniversality : MooreUniversality.{u}
  -- PFA → ∀ Countryman C, ∀ Aronszajn line A, A ↪o MooreEta C   (Moore 2009, Thm 1.2)
theorem mooreMinimality : MooreMinimality.{u}
  -- MA(ℵ₁) → every Countryman line embeds into every uncountable suborder of it

-- MooreDev/Dichotomy/Main.lean
theorem mooreDichotomy : MooreDichotomy.{u}
  -- PFA → ∀ Countryman C, ∀ Aronszajn line A,
  --   A ≡ MooreEta C ∨ A has a nonempty interval I with I ≡ C or I ≡ C*
  --   (Moore 2009, Prop. 6.1 = [MR] Thm 3.12)
```

All three theorems have exactly the types of the MR package's props (checked syntactically, see
`MooreDev/STATUS.md`), contain no `sorry`, and depend only on `propext`, `Classical.choice` and
`Quot.sound`.

It also contains `MooreDev/CRank/`: [MR] Definition 4.2 (the transfinite condensation maps
`c_α`) and Theorem 4.3 (for a fragmented Aronszajn line the condensations stabilize below ω₂; the
C-rank), which the MR package bypasses (its README, note 15).

**Moore's dichotomy.** Moore states Prop. 6.1 of *A universal Aronszajn line* (2009) without proof,
and we found no proof in the literature. The proof in `MooreDev/Dichotomy/` is new. It splits on
whether every uncountable interval of `A` contains copies of both `C` and `C*`:
- If so, a fusion argument along `ζ_C` embeds `η_C` into `A` (ZFC plus [MR] Fact 3.11 under
  MA(ℵ₁)), and universality gives `A ≡ η_C`.
- If not, an uncountable interval omits `C` or `C*`, and `embedOfH` with `BasisN` makes it
  `≡ C` or `≡ C*`.

The proof is complete and kernel-checked, but it has not yet been written up or refereed as a
paper proof; `MooreDev/Dichotomy/PROGRESS.md` gives the outline.

`MooreDev/Dichotomy/Payoff.lean` instantiates the MR package's main theorems (Theorems 1.2, 1.3,
3.12, 4.5 in the package's repaired-hierarchy form, and 4.8) with all three theorems. They then
hold with PFA as the only set-theoretic hypothesis, for example:

```lean
theorem theorem_4_8_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))
```

## Layout

| Directory | Content |
|---|---|
| `MooreDev/Defs*.lean` | shared definitions (ω₁ API, strict `acc`, trees, `PhiProp`, `KLMVPhi`) |
| `MooreDev/Minimality` | `mooreMinimality` (Moore 2009 §3 under MA(ℵ₁)) |
| `MooreDev/EmbedOfH` | `embedOfH` |
| `MooreDev/KGate` | `phiPFA`: KLMV's ϕ(F) from PFA, via a mapping-reflection-style proper poset |
| `MooreDev/CohTree`, `ClubIso` | a coherent Countryman tree; club isomorphism and specialness |
| `MooreDev/Moore2006`, `Moore2006B` | Moore 2006, Props 5.8–5.11 and Lemmas 5.21–5.34 without BPFA |
| `MooreDev/Carrier` | ZFSet hull models and the transport used by `Moore2006B` |
| `MooreDev/BasisN` | `BasisN` |
| `MooreDev/Universality` | the assembly: `mooreUniversality_of` |
| `MooreDev/CRank` | [MR] Definition 4.2 and Theorem 4.3 |
| `MooreDev/Dichotomy` | `mooreDichotomy` and the PFA-only MR main theorems (`Payoff.lean`) |

`MooreDev/NOTES.md` documents the definitions; `MooreDev/STATUS.md` is the final audit. Docstrings
cite paper-level gate proofs (GF6, G1a–G1c, G2, G3, GB1b, K) by section; those notes are not part
of this repository.

## Building

This subproject uses Lean `v4.36.0` and the module system, like PaperLib, so it is a separate Lake
project from the parent repository (which uses `v4.37.0-rc2`).

```
cd MooreUniversality
lake exe cache get   # Mathlib build cache
lake build
```

Dependencies (pinned in `lakefile.toml` / `lake-manifest.json`): PaperLib from
google-deepmind/formal-papers at `49b5d41e2`, and the MR work package from
FarzanAhmedHossain/formal-papers-2011 at `7d2e847`.

## Caveats

The Lean kernel checks that the theorems follow from the definitions. It does not check that
PaperLib's `ProperForcingAxiom` and `MartinsAxiom`, or the MR package's `IsCountryman`,
`IsAronszajnLine` and `MooreEta`, faithfully represent the literature; readers should check those
definitions independently. The Lean code, docstrings and notes here were written by an AI system
under human direction, as in the parent repository.
