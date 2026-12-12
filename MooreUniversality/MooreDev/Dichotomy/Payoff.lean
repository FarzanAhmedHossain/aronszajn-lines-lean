/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import MooreDev.Dichotomy.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Main

/-!
# Payoff: the MR package's theorems with `PFA` as the only hypothesis

The MR package states its main theorems under three hypotheses: Moore's minimality theorem
(`MooreMinimality`), Moore's universality theorem (`MooreUniversality`) and Moore's dichotomy
(`MooreDichotomy`). MooreDev proves all three (`mooreMinimality`, `mooreUniversality`,
`mooreDichotomy`). This file instantiates the MR theorems with these proofs, so each one below
has `PFA`, the paper's own hypothesis, as its only set-theoretic hypothesis.

Theorem 4.5 is the MR package's repaired-hierarchy version (`Lvl`, with `[DenselyOrdered C]`),
not the printed statement; for [MR]'s literal hierarchy the package proves only one direction of
Theorem 4.5 (`isFragmented_of_origLvl`), via the inclusion `OrigLvl ⊆ Lvl` (`origLvl_lvl`).

The theorems carry the suffix `_pfa`; a declaration `Univ.theorem_4_8` would shadow MR's
`theorem_4_8` inside the namespace `Univ`.

## Main declarations

- `theorem_1_2_pfa`, `theorem_1_2_seq_pfa`, `theorem_1_2_literal_pfa`: [MR] Theorem 1.2, the
  Aronszajn lines are well-quasi-ordered by embeddability.
- `theorem_4_8_pfa`, `theorem_4_8_literal_pfa`: [MR] Theorem 4.8, they are even
  better-quasi-ordered.
- `theorem_1_3_pfa`, `theorem_3_12_pfa`: [MR] Theorems 1.3 and 3.12.
- `theorem_4_5_pfa`, `isFragmented_of_origLvl_pfa`, `origLvl_lvl_pfa`: [MR] Theorem 4.5 (repaired)
  and the comparison with the literal hierarchy.
- `equi_or_equi_orderDual_pfa`: any two Countryman lines are bi-embeddable up to reversal.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorems 1.2, 1.3, 3.12, 4.5 and 4.8.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Cardinal Ordinal

/-- **[MR] Theorem 3.12** (Moore's dichotomy, MR's form; `PFA` only): for a Countryman line `C`
and an Aronszajn line `A`, `A ≡ η_C` or some nonempty interval of `A` is bi-embeddable with `C`
or `C*`. -/
theorem theorem_3_12_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Equi A (MooreEta C) ∨
      ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ) :=
  theorem_3_12 hPFA mooreDichotomy hC hA

/-- **[MR] Theorem 1.3** (Moore's basis theorem; `PFA` only): every Aronszajn line contains a copy
of `C` or of `C*`, for any Countryman line `C`. -/
theorem theorem_1_3_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) :=
  theorem_1_3 hPFA mooreDichotomy hC hA

/-- **[MR] Theorem 4.5**, repaired-hierarchy version (`PFA` only): for a dense Countryman line `C`
and an Aronszajn line `A`, `A` contains no copy of `η_C` iff `A` lies in `Lvl C α` for some
`α < ω₂`. -/
theorem theorem_4_5_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hCc : IsCountryman C) [DenselyOrdered C] {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) :
    ¬ Nonempty (MooreEta C ↪o A) ↔
      ∃ α : Ordinal.{u}, α < ω_ 2 ∧ Lvl C α (LinOrd.of A) :=
  theorem_4_5 hPFA mooreMinimality mooreUniversality mooreDichotomy hCc hA

/-- **[MR] Theorem 4.8** (`PFA` only): the Aronszajn lines are better-quasi-ordered by
embeddability. -/
theorem theorem_4_8_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_4_8 hPFA mooreMinimality mooreUniversality mooreDichotomy

/-- **[MR] Theorem 1.2** (`PFA` only): the Aronszajn lines are well-quasi-ordered by
embeddability. -/
theorem theorem_1_2_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_1_2 hPFA mooreMinimality mooreUniversality mooreDichotomy

/-- **[MR] Theorem 1.2**, sequence form (`PFA` only): in every sequence `(A n)` of Aronszajn lines
some `A i` embeds into some `A j` with `i < j`. -/
theorem theorem_1_2_seq_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, Order.IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Nonempty (A i ↪o A j) :=
  theorem_1_2_seq hPFA mooreMinimality mooreUniversality mooreDichotomy A hA

/-- **[MR] Theorem 4.8** for the literal class `𝒜` of [MR] §1 (`IsLiteralA`; `PFA` only): it is
better-quasi-ordered by embeddability. -/
theorem theorem_4_8_literal_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_4_8_literal hPFA mooreMinimality mooreUniversality mooreDichotomy

/-- **[MR] Theorem 1.2** for the literal class `𝒜` of [MR] §1 (`IsLiteralA`; `PFA` only): it is
well-quasi-ordered by embeddability. -/
theorem theorem_1_2_literal_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_1_2_literal hPFA mooreMinimality mooreUniversality mooreDichotomy

/-- Under `PFA`, any Countryman line `D` is bi-embeddable with `C` or with `C*`, for a Countryman
line `C`. -/
theorem equi_or_equi_orderDual_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D] (hD : IsCountryman D) :
    Equi D C ∨ Equi D Cᵒᵈ :=
  hC.equi_or_equi_orderDual hPFA mooreMinimality mooreDichotomy hD

/-- Under `PFA`, [MR]'s literal hierarchy (Definition 4.4) is contained in the MR package's
repaired hierarchy: `OrigLvl C α A` implies `Lvl C α A`. -/
theorem origLvl_lvl_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {α : Ordinal.{u}} {A : LinOrd.{u}} (hA : OrigLvl C α A) :
    Lvl C α A :=
  origLvl_lvl hPFA mooreMinimality mooreDichotomy hC hA

/-- Under `PFA`, an Aronszajn line in [MR]'s literal hierarchy below `ω₂` (for a dense Countryman
line `C`) is fragmented ([MR] Definition 4.1): it contains no copy of `η_C`. -/
theorem isFragmented_of_origLvl_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u}
    [LinearOrder C] (hCc : IsCountryman C) [DenselyOrdered C] {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) {α : Ordinal.{u}} (hα : α < ω_ 2)
    (hO : OrigLvl C α (LinOrd.of A)) : IsFragmented C A :=
  isFragmented_of_origLvl hPFA mooreMinimality mooreUniversality mooreDichotomy hCc hA
    hα hO

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
