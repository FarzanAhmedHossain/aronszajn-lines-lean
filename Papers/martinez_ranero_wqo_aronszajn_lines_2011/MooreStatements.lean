/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) Instytut Matematyczny PAN,
   2011, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreLine

/-!
# The statements of the three results of Moore used by [MR]

[MR] relies on three results of J. T. Moore, which it cites without proof. This module states
them as `Prop`-valued definitions whose bodies are exactly the cited statements, **including
their forcing-axiom antecedents**:

* `MooreMinimality`: `MA(ℵ₁)` implies that every Countryman line is minimal, i.e. embeds into
  each of its uncountable suborders (Moore 2007, Theorem 1.6; [MR] Fact 3.10).
* `MooreUniversality`: under `PFA`, for every Countryman line `C`, every Aronszajn line embeds
  into `η_C` (Moore 2009, Theorem 1.2; [MR] Theorem 1.4).
* `MooreDichotomy`: under `PFA`, every Aronszajn line `A` is bi-embeddable with `η_C`, or
  contains a nonempty interval bi-embeddable with `C` or with `C*` (Moore 2009,
  Proposition 6.1; [MR] Theorem 3.12).

All three are **proved** in this package, in ZFC (with the forcing axiom as the antecedent of
each statement): `mooreMinimality` (`Facts.lean`), `mooreUniversality` and `mooreDichotomy`
(`Moore.lean`), from the proofs in the directory `Univ/`. No theorem of the package takes any
of them as a hypothesis.

**Universe convention.** `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` and
`Forcing.ProperForcingAxiom.{u}` quantify over forcing notions in `Type u`, and the linear orders
are taken in the same `Type u`. Reading `Type u` as `V_κ` for an inaccessible `κ`, these are
the usual `MA(ℵ₁)` and `PFA`, and every forcing notion used for orders of size `ℵ₁` lies in
`Type u`.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `MooreMinimality`, `MooreUniversality`, `MooreDichotomy`: the three statements.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Sections 1 and 3.
- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), no. 2, 437–457, Theorem 1.6, DOI: 10.1307/mmj/1187647002.
- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131,
  Theorem 1.2 and Proposition 6.1, DOI: 10.4310/MRL.2009.v16.n1.a12.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

/-- **Minimality of Countryman lines under `MA(ℵ₁)`** (statement; proved as `mooreMinimality`):
Martin's Axiom at `ℵ₁` implies that every Countryman line `D` embeds into each of its
uncountable suborders `S`.

Source: J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*,
Michigan Math. J. 55 (2007), 437–457, Theorem 1.6 ("`MA(ℵ₁)` implies that every Countryman line
is minimal"). Moore notes that it is unclear who first proved it; a proof can be obtained using
techniques of Todorčević (Lipschitz maps on trees), and S. Todorčević, *Walks on Ordinals and
Their Characteristics* (2007), Theorem 2.1.12, essentially proves it. [MR] uses it as Fact 3.10,
citing *Walks*.

The antecedent `MA(ℵ₁)` is part of the statement. Here `MA(ℵ₁)` is `Cardinal.MartinsAxiom` for
ccc preorders in `Type u`, and `D : Type u`. -/
@[expose] def MooreMinimality : Prop :=
  Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) →
    ∀ (D : Type u) [LinearOrder D], IsCountryman D →
      ∀ S : Set D, Uncountable S → Nonempty (D ↪o S)

/-- **Moore's universal Aronszajn line** (statement; proved as `mooreUniversality`): under
`PFA`, for every Countryman line `C`, every Aronszajn line embeds into `η_C = MooreEta C`.

Source: J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
Theorem 1.2 ("(PFA) Every Aronszajn line is isomorphic to a suborder of `η_C`", for a fixed
but arbitrary Countryman line `C`). Used by [MR] as Theorem 1.4.

The antecedent `PFA` is part of the statement. Here `PFA` is `Forcing.ProperForcingAxiom.{u}`
(proper posets in `Type u`), and `C`, `A : Type u`. -/
@[expose] def MooreUniversality : Prop :=
  Forcing.ProperForcingAxiom.{u} →
    ∀ (C : Type u) [LinearOrder C], IsCountryman C →
      ∀ (A : Type u) [LinearOrder A], Order.IsAronszajnLine A → Nonempty (A ↪o MooreEta C)

/-- **Moore's dichotomy for Aronszajn lines** (statement; proved as `mooreDichotomy`): under
`PFA`, for every Countryman line `C` and every Aronszajn line `A`, either `A` is bi-embeddable
with `η_C`, or `A` contains a nonempty interval (a nonempty order-convex set) bi-embeddable with
`C` or with `C*`.

Source: J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
Proposition 6.1, stated in the concluding remarks **without proof**. As printed, its first
alternative reads "bi-embeddable with `C`"; this is a misprint for `η_C` (as printed the
statement is false: `η_C` itself is an Aronszajn line that is not bi-embeddable with `C`, since
`C* ⪯ η_C` but `C* ⋠ C`, and every interval of `η_C` with at least two points contains a copy
of `η_C` (hence of both `C` and `C*`), and an interval bi-embeddable with `C` or `C*` is
uncountable). [MR] uses the corrected form as Theorem 3.12, citing Moore. The proof of
`mooreDichotomy` (`Univ/Dichotomy/`) is new.

The antecedent `PFA` is part of the statement. Here `PFA` is `Forcing.ProperForcingAxiom.{u}`
and `C`, `A : Type u`. -/
@[expose] def MooreDichotomy : Prop :=
  Forcing.ProperForcingAxiom.{u} →
    ∀ (C : Type u) [LinearOrder C] (A : Type u) [LinearOrder A],
      IsCountryman C → Order.IsAronszajnLine A →
        Equi A (MooreEta C) ∨
          ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
