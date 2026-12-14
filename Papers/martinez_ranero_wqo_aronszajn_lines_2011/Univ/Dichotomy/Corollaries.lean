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
   proof is not adapted from [MR] or from Moore's paper. The statement on [MR] p. 205 (Theorem W)
   is taken from [MR]; its proof here is new.
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Dichotomy.Main

/-!
# Moore's dichotomy, corollaries: Theorem W and a characterisation of mixed lines

Two consequences of the proof of Moore's dichotomy, both under `PFA`, for a Countryman line `C`
and an Aronszajn line `A`.

* **Theorem W** (`emb_of_cDense`): if no nondegenerate closed interval `[x, y]` of `A` embeds
  into `C` or into `C*`, then `η_C ⪯ A`. This is the form of the dichotomy that [MR] uses on
  p. 205. Proof: by Lemma OM every uncountable interval of such an `A` contains `C` and `C*`
  (`mixed_of_cDense`), and (★′) applies.
* **TFAE** (`mixed_tfae`): `A` is `C`-mixed ⇔ no uncountable interval of `A` embeds into `C` or
  into `C*` ⇔ every uncountable interval of `A` is bi-embeddable with `η_C`.

## Main declarations

- `mixed_of_cDense`, `emb_of_cDense`: Theorem W.
- `ordConnected_image_val`, `mixed_interval`: intervals of intervals; mixedness passes to intervals.
- `mixed_tfae`: the three characterisations of `C`-mixed lines.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 3.12 and p. 205.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open PaperLib.Order.Laver Set

open Dichotomy

namespace Dichotomy

/-- Under `PFA`, if no nondegenerate closed interval of the Aronszajn line `A` embeds into `C` or
into `C*`, then `A` is `C`-mixed. Proof: an uncountable interval omitting `C*` (or `C`) would be
bi-embeddable with `C` (or `C*`) by Lemma OM, and so would embed a closed subinterval into it. -/
theorem mixed_of_cDense (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A)
    (hW : ∀ x y : A, x < y → IsEmpty (Icc x y ↪o C) ∧ IsEmpty (Icc x y ↪o Cᵒᵈ)) :
    Mixed C A := by
  intro I hIc hIu
  have hIA : Order.IsAronszajnLine I := IsAronszajnLine.subtype hA I hIu
  have hnt : I.Nontrivial := by
    by_contra h
    exact hIu (Set.not_nontrivial_iff.mp h).finite.countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt.exists_lt
  have hsub : Icc x y ⊆ I := hIc.out hx hy
  constructor
  · by_contra hno
    have hE : Equi I Cᵒᵈ := by
      refine equi_of_isEmpty_orderDual hPFA hC.orderDual hIA ⟨fun e ↦ hno ⟨?_⟩⟩
      exact (OrderIso.dualDual C).symm.toOrderEmbedding.trans e
    obtain ⟨g⟩ := hE.1
    exact (hW x y hxy).2.false ((incl hsub).trans g)
  · by_contra hno
    obtain ⟨g⟩ := (equi_of_isEmpty_orderDual hPFA hC hIA ⟨fun e ↦ hno ⟨e⟩⟩).1
    exact (hW x y hxy).1.false ((incl hsub).trans g)

/-- **Theorem W** (`PFA`; the form of the dichotomy used in [MR], p. 205). If `C` is Countryman
and no nondegenerate closed interval of the Aronszajn line `A` embeds into `C` or into `C*`, then
`A` contains a copy of `η_C`. -/
theorem emb_of_cDense (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A)
    (hW : ∀ x y : A, x < y → IsEmpty (Icc x y ↪o C) ∧ IsEmpty (Icc x y ↪o Cᵒᵈ)) :
    Nonempty (MooreEta C ↪o A) :=
  emb_of_mixed hPFA.martinsAxiom_aleph_one hC hA (mixed_of_cDense hPFA hC hA hW)

/-- Intervals of an interval are intervals: the image of an order-connected subset of an
order-connected set is order-connected. -/
theorem ordConnected_image_val {A : Type u} [LinearOrder A] {I : Set A} (hI : I.OrdConnected)
    {J : Set I} (hJ : J.OrdConnected) : (Subtype.val '' J).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨haz, hzb⟩
  have hzI : z ∈ I := hI.out a.2 b.2 ⟨haz, hzb⟩
  exact ⟨⟨z, hzI⟩, hJ.out ha hb ⟨haz, hzb⟩, rfl⟩

/-- Mixedness is inherited by intervals. -/
theorem mixed_interval {C : Type u} [LinearOrder C] {A : Type u} [LinearOrder A]
    (hmix : Mixed C A) {I : Set A} (hI : I.OrdConnected) : Mixed C I := by
  intro J hJc hJu
  have hJ'c := ordConnected_image_val hI hJc
  have hJ'u : ¬ (Subtype.val '' J).Countable := fun h ↦
    hJu ((h.preimage Subtype.val_injective).mono (subset_preimage_image _ _))
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := hmix _ hJ'c hJ'u
  have memI : ∀ w : (Subtype.val '' J : Set A), w.1 ∈ I := fun w ↦ by
    obtain ⟨a, -, ha⟩ := w.2
    exact ha ▸ a.2
  have memJ : ∀ w : (Subtype.val '' J : Set A), (⟨w.1, memI w⟩ : I) ∈ J := fun w ↦ by
    obtain ⟨a, haJ, ha⟩ := w.2
    have : a = ⟨w.1, memI w⟩ := Subtype.ext ha
    exact this ▸ haJ
  let f : (Subtype.val '' J : Set A) ↪o J :=
    OrderEmbedding.ofStrictMono (fun w ↦ ⟨⟨w.1, memI w⟩, memJ w⟩) fun _ _ h ↦ h
  exact ⟨⟨e.trans f⟩, ⟨e'.trans f⟩⟩

/-- **Mixed lines, TFAE** (`PFA`). For a Countryman line `C` and an Aronszajn line `A`, the
following are equivalent: `A` is `C`-mixed; no uncountable interval of `A` embeds into `C` or into
`C*`; every uncountable interval of `A` is bi-embeddable with `η_C`. -/
theorem mixed_tfae (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    List.TFAE [Mixed C A,
      ∀ I : Set A, I.OrdConnected → ¬ I.Countable →
        IsEmpty (I ↪o C) ∧ IsEmpty (I ↪o Cᵒᵈ),
      ∀ I : Set A, I.OrdConnected → ¬ I.Countable → Equi I (MooreEta C)] := by
  have hMA := hPFA.martinsAxiom_aleph_one
  tfae_have 1 → 2 := by
    intro hmix I hIc hIu
    obtain ⟨⟨e⟩, ⟨e'⟩⟩ := hmix I hIc hIu
    exact ⟨⟨fun g ↦ hC.isEmpty_orderDual_orderEmbedding.false (e'.trans g)⟩,
      ⟨fun g ↦ hC.isEmpty_orderEmbedding_orderDual.false (e.trans g)⟩⟩
  tfae_have 2 → 1 := by
    intro h2 I hIc hIu
    have hIA : Order.IsAronszajnLine I := IsAronszajnLine.subtype hA I hIu
    constructor
    · by_contra hno
      have hE : Equi I Cᵒᵈ := by
        refine equi_of_isEmpty_orderDual hPFA hC.orderDual hIA ⟨fun e ↦ hno ⟨?_⟩⟩
        exact (OrderIso.dualDual C).symm.toOrderEmbedding.trans e
      exact (h2 I hIc hIu).2.false hE.1.some
    · by_contra hno
      exact (h2 I hIc hIu).1.false
        (equi_of_isEmpty_orderDual hPFA hC hIA ⟨fun e ↦ hno ⟨e⟩⟩).1.some
  tfae_have 1 → 3 := by
    intro hmix I hIc hIu
    have hIA : Order.IsAronszajnLine I := IsAronszajnLine.subtype hA I hIu
    exact ⟨mooreUniversality hPFA C hC I hIA, emb_of_mixed hMA hC hIA (mixed_interval hmix hIc)⟩
  tfae_have 3 → 1 := by
    intro h3 I hIc hIu
    obtain ⟨-, ⟨g⟩⟩ := h3 I hIc hIu
    obtain ⟨e⟩ := MooreEta.nonempty_orderEmbedding (C := C)
    obtain ⟨e'⟩ := MooreEta.nonempty_orderDual_orderEmbedding (C := C)
    exact ⟨⟨e.trans g⟩, ⟨e'.trans g⟩⟩
  tfae_finish

end Dichotomy

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
