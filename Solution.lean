/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import ChallengeDeps
import Bridge
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Moore
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Facts
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.LiteralClass

/-!
# Solution

Untrusted. The statements of `Challenge.lean`, verbatim, each proved by delegating to the
Martinez-Ranero package (`FarzanAhmedHossain/formal-papers-2011`, directory
`journals/martinez-ranero-wqo-aronszajn-lines-2011`, namespace
`Papers.martinez_ranero_wqo_aronszajn_lines_2011`):

* `exists_countryman_line` ← `exists_isCountryman` (CountrymanExistence.lean);
* `countryman_minimal_of_MA` ← `mooreMinimality` (Facts.lean);
* `moore_universality` ← `mooreUniversality`, `moore_dichotomy` ← `mooreDichotomy`,
  `aronszajn_contains_countryman_or_reverse` ← `theorem_1_3` (Moore.lean);
* `aronszajn_lines_wqo`, `aronszajn_lines_wqo_seq`, `aronszajn_lines_bqo` ← `theorem_1_2`,
  `theorem_1_2_seq`, `theorem_4_8` (Main.lean);
* `aronszajn_or_countable_wqo`, `aronszajn_or_countable_bqo` ← `theorem_1_2_literal`,
  `theorem_4_8_literal` (Main.lean) and `isLiteralA_iff` (LiteralClass.lean).

The translation between the definitions of `ChallengeDeps.lean` and those of PaperLib and the
package is in `Bridge.lean`.
-/

@[expose] public section

universe u

open AronszajnPFA

/-- **Shelah: Countryman lines exist (ZFC).** In every universe there is a Countryman line (so the
hypotheses `IsCountryman C` below are satisfiable). -/
theorem exists_countryman_line : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.exists_isCountryman

/-- **Minimality of Countryman lines under `MA(ℵ₁)`** (Moore 2007, Theorem 1.6; Todorčević,
*Walks on ordinals*, Theorem 2.1.12; [MR] Fact 3.10): every Countryman line embeds into each of
its uncountable suborders. -/
theorem countryman_minimal_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (D : Type u) [LinearOrder D] (hD : IsCountryman D) (S : Set D) (hS : Uncountable S) :
    Nonempty (D ↪o S) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.mooreMinimality
    (Bridge.martinsAxiom hMA) D hD S hS

/-- **Moore's universal Aronszajn line** (Moore 2009, Theorem 1.2; [MR] Theorem 1.4): under
`PFA`, for every Countryman line `C`, every Aronszajn line order-embeds into `η_C`. -/
theorem moore_universality (hPFA : ProperForcingAxiom.{u}) (C : Type u) [LinearOrder C]
    (hC : IsCountryman C) (A : Type u) [LinearOrder A] (hA : IsAronszajnLine A) :
    Nonempty (A ↪o MooreEta C) :=
  (Papers.martinez_ranero_wqo_aronszajn_lines_2011.mooreUniversality
    (Bridge.properForcingAxiom hPFA) C hC A hA).map
      fun f ↦ f.trans (Bridge.mooreEtaIso C).symm.toOrderEmbedding

/-- **Moore's dichotomy** (Moore 2009, Proposition 6.1, with the misprint `C` corrected to `η_C`;
[MR] Theorem 3.12): under `PFA`, for every Countryman line `C`, every Aronszajn line `A` is
bi-embeddable with `η_C`, or has a nonempty interval (order-convex subset) bi-embeddable with `C`
or with its reverse `C*`. -/
theorem moore_dichotomy (hPFA : ProperForcingAxiom.{u}) (C A : Type u) [LinearOrder C]
    [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Equi A (MooreEta C) ∨
      ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ) := by
  rcases Papers.martinez_ranero_wqo_aronszajn_lines_2011.mooreDichotomy
    (Bridge.properForcingAxiom hPFA) C A hC hA with ⟨⟨f⟩, ⟨g⟩⟩ | h
  · exact Or.inl ⟨⟨f.trans (Bridge.mooreEtaIso C).symm.toOrderEmbedding⟩,
      ⟨(Bridge.mooreEtaIso C).toOrderEmbedding.trans g⟩⟩
  · exact Or.inr h

/-- **Moore's basis theorem for Aronszajn lines** ([MR] Theorem 1.3; Moore 2006): under `PFA`, for
every Countryman line `C`, every Aronszajn line contains a copy of `C` or a copy of `C*`. -/
theorem aronszajn_contains_countryman_or_reverse (hPFA : ProperForcingAxiom.{u}) (C A : Type u)
    [LinearOrder C] [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_3
    (Bridge.properForcingAxiom hPFA) hC hA

/-- **[MR] Theorem 1.2** (`PFA`): the Aronszajn lines are well-quasi-ordered by embeddability. -/
theorem aronszajn_lines_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_2 (Bridge.properForcingAxiom hPFA)

/-- **[MR] Theorem 1.2** (`PFA`), sequence form: in every sequence `A 0, A 1, …` of Aronszajn
lines there are indices `i < j` such that `A i` order-embeds into `A j`. -/
theorem aronszajn_lines_wqo_seq (hPFA : ProperForcingAxiom.{u}) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Nonempty (A i ↪o A j) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_2_seq
    (Bridge.properForcingAxiom hPFA) A hA

/-- **[MR] Theorem 4.8** (`PFA`): the Aronszajn lines are better-quasi-ordered by
embeddability. -/
theorem aronszajn_lines_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  Bridge.isBetterQuasiOrder_of_equiv
    (Equiv.subtypeEquivRight fun L ↦ (Bridge.isAronszajnLine_iff L).symm)
    (fun _ _ ↦ Iff.rfl)
    (Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_4_8 (Bridge.properForcingAxiom hPFA))

/-- **[MR] Theorem 1.2 for the class `𝒜` of [MR] §1** (`PFA`): the linear orders that are
Aronszajn lines or countable are well-quasi-ordered by embeddability. -/
theorem aronszajn_or_countable_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦
        Nonempty (A.1 ↪o B.1)) := by
  intro f
  obtain ⟨i, j, hij, h⟩ :=
    Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_2_literal
      (Bridge.properForcingAxiom hPFA)
      (fun n ↦ ⟨(f n).1,
        Papers.martinez_ranero_wqo_aronszajn_lines_2011.isLiteralA_iff.mpr (f n).2⟩)
  exact ⟨i, j, hij, h⟩

/-- **[MR] Theorem 4.8 for the class `𝒜` of [MR] §1** (`PFA`): the linear orders that are
Aronszajn lines or countable are better-quasi-ordered by embeddability. -/
theorem aronszajn_or_countable_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦
        Nonempty (A.1 ↪o B.1)) :=
  Bridge.isBetterQuasiOrder_of_equiv
    (Equiv.subtypeEquivRight fun L ↦
      Papers.martinez_ranero_wqo_aronszajn_lines_2011.isLiteralA_iff (A := L))
    (fun _ _ ↦ Iff.rfl)
    (Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_4_8_literal
      (Bridge.properForcingAxiom hPFA))
