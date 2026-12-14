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
   This module is part of a new proof of Moore's dichotomy (J. T. Moore, Math. Res. Lett. 16
   (2009), Proposition 6.1, stated there without proof), which [MR] cites as Theorem 3.12; the
   proof is not adapted from [MR] or from Moore's paper.
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Dichotomy.Mixed
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Main

/-!
# Moore's dichotomy (Moore 2009, Proposition 6.1; [MR] Theorem 3.12)

**Theorem** (`PFA`). Let `C` be a Countryman line and `A` an Aronszajn line. Then either `A` is
bi-embeddable with `η_C`, or `A` has a nonempty interval `I` that is bi-embeddable with `C` or
with `C*`.

Moore states this as Proposition 6.1 of *A universal Aronszajn line* without proof; the first
alternative is "`A ≡ η_C`" (the printed "`C`" is corrected as in Moore's Oberwolfach Report
2/2008, Prop. 4). The Lean statement is `MooreDichotomy` (`MooreStatements.lean`), which
`mooreDichotomy` proves; it is restated at the top level of the package in `Moore.lean`.

**Proof.** Split on whether `A` is `C`-mixed.

* *Mixed.* `η_C ⪯ A` by (★′) (`emb_of_mixed`, `MA(ℵ₁)`), and `A ⪯ η_C` by Moore's universality
  theorem (`mooreUniversality`), so `A ≡ η_C`.
* *Not mixed.* Some uncountable interval `I` omits `C*` (or `C`). Then `I ≡ C` (or `I ≡ C*`) by
  `equi_of_isEmpty_orderDual`: an ℵ₁-dense non-stationary `D ⊆ C` (Theorem F6) embeds into every
  uncountable `X ⊆ I` by Moore's basis theorem (`BasisN.basisN`), since `X` has no copy of `C*`;
  hence `I ↪o D ⊆ C` by `embedOfH`, and `C ↪o I` by the basis theorem again.

The strong form of (★) (`exists_interval_equi`, `star`) is the second case for lines without a
copy of `η_C`.

## Main declarations

- `equi_of_isEmpty_orderDual`: an Aronszajn line without `C*` is bi-embeddable with `C` (`PFA`).
- `mooreDichotomy`: Moore's dichotomy, `MooreDichotomy.{u}`.
- `exists_interval_equi`: (★), if `η_C ⋠ A` then some uncountable interval of `A` is
  bi-embeddable with `C` or `C*`.
- `star`: (★) in embedding form, some uncountable interval embeds into `C` or `C*`.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 3.12.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open PaperLib.Order.Laver Set

namespace Dichotomy

/-- **Lemma OM** (`PFA`). If `C` is Countryman and the Aronszajn line `I` contains no copy of
`C*`, then `I` is bi-embeddable with `C`.

Proof: take an ℵ₁-dense non-stationary `D ⊆ C` (Theorem F6). By Moore's basis theorem
(`BasisN.basisN`) every uncountable `X ⊆ I` contains a copy of `C`, hence of `D`; so `I ↪o D` by
`embedOfH`, and `C ↪o I` by the basis theorem applied to `I`. This step needs `PFA`, not just
`MA(ℵ₁)`. -/
theorem equi_of_isEmpty_orderDual (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) {I : Type u} [LinearOrder I]
    (hI : Order.IsAronszajnLine I) (hno : IsEmpty (Cᵒᵈ ↪o I)) : Equi I C := by
  obtain ⟨Dp, hDpc, hDpd, hDpns⟩ := exists_aleph1Dense_nonStationary hC.isAronszajnLine
  have hH : ∀ X : Set I, ¬ X.Countable → Nonempty (Dp ↪o X) := by
    intro X hX
    rcases BasisN.basisN hPFA C hC X (IsAronszajnLine.subtype hI X hX) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨(OrderEmbedding.subtype _).trans e⟩
    · exact (hno.false (e.trans (OrderEmbedding.subtype _))).elim
  obtain ⟨g⟩ := embedOfH hPFA I Dp hI (hC.subtype Dp hDpc) hDpd hDpns hH
  refine ⟨⟨g.trans (OrderEmbedding.subtype _)⟩, ?_⟩
  rcases BasisN.basisN hPFA C hC I hI with h | ⟨⟨e⟩⟩
  · exact h
  · exact (hno.false e).elim

end Dichotomy

open Dichotomy

/-- **Moore's dichotomy** (Moore 2009, Prop. 6.1, corrected; [MR] Theorem 3.12). Under `PFA`,
for a Countryman line `C` and an Aronszajn line `A`: `A` is bi-embeddable with `η_C`, or some
nonempty interval of `A` is bi-embeddable with `C` or with `C*`. The type is exactly the
statement `MooreDichotomy.{u}` of `MooreStatements.lean`. -/
theorem mooreDichotomy : MooreDichotomy.{u} := by
  intro hPFA C _ A _ hC hA
  have hMA := hPFA.martinsAxiom_aleph_one
  by_cases hmix : Mixed C A
  · exact Or.inl ⟨mooreUniversality hPFA C hC A hA, emb_of_mixed hMA hC hA hmix⟩
  · right
    simp only [Mixed, not_forall] at hmix
    obtain ⟨I, hIc, hIu, hI⟩ := hmix
    have hIA : Order.IsAronszajnLine I := IsAronszajnLine.subtype hA I hIu
    have hIne : I.Nonempty := by
      by_contra h
      exact hIu (Set.not_nonempty_iff_eq_empty.mp h ▸ countable_empty)
    refine ⟨I, hIne, hIc, ?_⟩
    rw [not_and_or] at hI
    rcases hI with h | h
    · -- no copy of `C`: apply the lemma to `Cᵒᵈ`
      right
      refine equi_of_isEmpty_orderDual hPFA hC.orderDual hIA ⟨fun e ↦ h ⟨?_⟩⟩
      exact (OrderIso.dualDual C).symm.toOrderEmbedding.trans e
    · left
      exact equi_of_isEmpty_orderDual hPFA hC hIA ⟨fun e ↦ h ⟨e⟩⟩

namespace Dichotomy

/-- **(★)**, bi-embeddability form (`PFA`). If `C` is Countryman and the Aronszajn line `A` has
no copy of `η_C`, then `A` has an uncountable interval bi-embeddable with `C` or with `C*`. -/
theorem exists_interval_equi (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) (hη : IsEmpty (MooreEta C ↪o A)) :
    ∃ I : Set A, I.OrdConnected ∧ ¬ I.Countable ∧ (Equi I C ∨ Equi I Cᵒᵈ) := by
  have hMA := hPFA.martinsAxiom_aleph_one
  by_cases hmix : Mixed C A
  · exact (hη.false (emb_of_mixed hMA hC hA hmix).some).elim
  · simp only [Mixed, not_forall] at hmix
    obtain ⟨I, hIc, hIu, hI⟩ := hmix
    have hIA : Order.IsAronszajnLine I := IsAronszajnLine.subtype hA I hIu
    refine ⟨I, hIc, hIu, ?_⟩
    rw [not_and_or] at hI
    rcases hI with h | h
    · right
      refine equi_of_isEmpty_orderDual hPFA hC.orderDual hIA ⟨fun e ↦ h ⟨?_⟩⟩
      exact (OrderIso.dualDual C).symm.toOrderEmbedding.trans e
    · left
      exact equi_of_isEmpty_orderDual hPFA hC hIA ⟨fun e ↦ h ⟨e⟩⟩

/-- **(★)**, embedding form (`PFA`). If `C` is Countryman and the Aronszajn line `A` has no copy
of `η_C`, then some uncountable interval of `A` embeds into `C` or into `C*`. -/
theorem star (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A)
    (hη : IsEmpty (MooreEta C ↪o A)) :
    ∃ I : Set A, I.OrdConnected ∧ ¬ I.Countable ∧
      (Nonempty (I ↪o C) ∨ Nonempty (I ↪o Cᵒᵈ)) := by
  obtain ⟨I, hIc, hIu, h | h⟩ := exists_interval_equi hPFA hC hA hη
  · exact ⟨I, hIc, hIu, Or.inl h.1⟩
  · exact ⟨I, hIc, hIu, Or.inr h.1⟩

end Dichotomy

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
