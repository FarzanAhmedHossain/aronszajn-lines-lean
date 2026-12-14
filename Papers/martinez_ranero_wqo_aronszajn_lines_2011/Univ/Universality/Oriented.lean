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
   This module is part of the proofs of results that [MR] cites from J. T. Moore and
   S. Todorcevic; these proofs are not adapted from [MR] (see README.md for their sources).
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Closure
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.TreeLex

/-!
# Theorem U2 (Moore Lemma 4.4; GF6 §3.9) with its two (H) derivations

Assume PFA, `EmbedOfH` and `BasisN`. Let `T ⊆ β^{<ω₁}` be an A-tree (`β` linearly ordered; GF6
uses `β = Bool`) and `C` a Countryman line, and write `+F = orientedFamily T C`,
`−F = orientedFamily T Cᵒᵈ`. Then `(+F)^⊥ = −F` (`perp_orientedFamily`) and `(−F)^⊥ = +F`
(`perp_orientedFamily_orderDual`).

* Step U2.0: the auxiliary lines `D⁺ ⊆ C`, `D⁻ ⊆ Cᵒᵈ` (uncountable, ℵ₁-dense, non-stationary) come
  from Theorem F6 (`exists_aleph1Dense_nonStationary`); they are Countryman (`subtype`).
* Step U2.1 (`orientedFamily_orderDual_subset_perp`): Galvin
  (`countable_of_orderEmbedding_of_orderEmbedding_orderDual`).
* Steps U2.2–U2.3 (`perp_subset_orientedFamily_orderDual`): (H)(U, D⁻) via `BasisN`; the case
  `C ↪o X` is impossible by Step U2.4.
* Step U2.4 (`downClosure_mem_orientedFamily`): for a lex-increasing `y : C → T`,
  `V = ↓y[C] ∈ +F`, via (H)(V, D⁺): uncountable antichains (F4c(c), `exists_antichain`), (LX1)
  (`lex_lt_iff_of_incomparable`) and Theorem M8 (`mooreMinimality`).
* Step U2.5: duality, `orientedFamily T Cᵒᵈᵒᵈ = orientedFamily T C` (`OrderIso.dualDual`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

namespace Universality

variable {β : Type}

/-- `toLexSet X` is countable iff `X` is. -/
theorem countable_toLexSet_iff {X : Set (Node.{u} β)} : Countable (toLexSet X) ↔ X.Countable := by
  constructor
  · intro h
    refine (countable_range (toLexSet.node : toLexSet X → Node.{u} β)).mono ?_
    intro t ht
    exact ⟨toLexSet.mk t ht, rfl⟩
  · intro h
    have : Countable X := h.to_subtype
    exact Function.Injective.countable (f := fun x : toLexSet X ↦ (⟨x.node, x.node_mem⟩ : X))
      fun a b hab ↦ toLexSet.ext (congrArg Subtype.val hab)

/-- The range of an injective map on an uncountable type is uncountable. -/
theorem not_countable_range {α γ : Type*} [Uncountable α] {f : α → γ}
    (hf : Function.Injective f) : ¬ (range f).Countable := by
  intro h
  have : Countable (range f) := h.to_subtype
  exact not_countable (α := α)
    (Function.Injective.countable (f := rangeFactorization f)
      fun a b hab ↦ hf (congrArg Subtype.val hab))

section Oriented

variable [LinearOrder β] {C : Type u} [LinearOrder C]

/-- **Step U2.1** (GF6 §3.9, Galvin): `−F ⊆ (+F)^⊥`. For `U ∈ −F` and `V ∈ +F`, `U ∩ V` embeds
into both `C` and `Cᵒᵈ`, so it is countable. -/
theorem orientedFamily_orderDual_subset_perp (hC : IsCountryman C) (T : Set (Node.{u} β)) :
    orientedFamily T Cᵒᵈ ⊆ perp T (orientedFamily T C) := by
  rintro U ⟨hU, ⟨g⟩⟩
  refine ⟨hU, ?_⟩
  rintro V ⟨-, ⟨f⟩⟩
  exact countable_toLexSet_iff.mp (hC.countable_of_orderEmbedding_of_orderEmbedding_orderDual
    ((toLexSet.inclusion inter_subset_right).trans f)
    ((toLexSet.inclusion inter_subset_left).trans g))

/-- The core of **Step U2.4** (GF6 §3.9), under `MA_ℵ₁`: if `y : C → T` is lex-increasing and
`V = ↓y[C]`, then every uncountable `Z ⊆ (V, <_lex)` contains a copy of `C`. `Z` contains an
uncountable antichain `Z₀` (F4c(c)); choosing `φ(z) ∈ y[C]` above each `z ∈ Z₀` is lex-increasing
by (LX1), so `S = y⁻¹[φ[Z₀]]` is uncountable, and `C ↪o S` by Theorem M8. -/
theorem nonempty_orderEmbedding_of_downClosure
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C)
    {T : Set (Node.{u} β)} (hT : IsATree T) {y : C → Node.{u} β}
    (hy : StrictMono fun c ↦ toEndExtensionLex (y c)) (Z : Set (toLexSet {t ∈ T | ∃ c, t ≤ y c}))
    (hZ : ¬ Z.Countable) : Nonempty (C ↪o Z) := by
  -- the nodes of `Z`
  set Z' : Set (Node.{u} β) := toLexSet.node '' Z
  have hZ'V : Z' ⊆ {t ∈ T | ∃ c, t ≤ y c} := by
    rintro _ ⟨z, -, rfl⟩
    exact z.node_mem
  have hZ' : ¬ Z'.Countable := fun hc ↦
    hZ ((hc.preimage toLexSet.node_injective).mono (subset_preimage_image toLexSet.node Z))
  -- an uncountable antichain `Z₀ ⊆ Z'` (F4c(c))
  obtain ⟨Z₀, hZ₀Z', hZ₀, hanti⟩ := exists_antichain hMA hT (hZ'V.trans fun t ht ↦ ht.1) hZ'
  have hinc : ∀ a ∈ Z₀, ∀ b ∈ Z₀, a ≠ b → IsTreeIncompatible a b := fun a ha b hb hab ↦
    ⟨hanti ha hb hab, hanti hb ha hab.symm⟩
  -- `φ(z) = y (cz z)` above each `z ∈ Z₀`
  have hc : ∀ z : Z₀, ∃ c, z.1 ≤ y c := fun z ↦ (hZ'V (hZ₀Z' z.2)).2
  choose cz hcz using hc
  have hczinj : Function.Injective cz := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    rcases Node.le_total_of_le (hcz a) (hab ▸ hcz b) with h | h
    · exact (hinc a.1 a.2 b.1 b.2 hne').1 h
    · exact (hinc a.1 a.2 b.1 b.2 hne').2 h
  have : Uncountable Z₀ := ⟨fun h ↦ hZ₀ (countable_coe_iff.mp h)⟩
  have hS : Uncountable (range cz) :=
    ⟨fun h ↦ not_countable_range hczinj (countable_coe_iff.mp h)⟩
  -- Theorem M8: `C ↪o S`
  obtain ⟨g⟩ := mooreMinimality hMA C hC (range cz) hS
  choose zsel hzsel using fun c ↦ (g c).2
  have hw : ∀ c, ∃ w ∈ Z, w.node = (zsel c).1 := fun c ↦ hZ₀Z' (zsel c).2
  choose w hwZ hwnode using hw
  refine ⟨OrderEmbedding.ofStrictMono (fun c ↦ ⟨w c, hwZ c⟩) fun c₁ c₂ h ↦ ?_⟩
  have h1 : cz (zsel c₁) < cz (zsel c₂) := by
    rw [hzsel c₁, hzsel c₂]
    exact g.strictMono h
  have h2 := hy h1
  have hne : (zsel c₁).1 ≠ (zsel c₂).1 := fun he ↦ h1.ne (congrArg cz (Subtype.ext he))
  have h3 := (lex_lt_iff_of_incomparable (hinc _ (zsel c₁).2 _ (zsel c₂).2 hne)
    (hcz (zsel c₁)) (hcz (zsel c₂))).mpr h2
  change toEndExtensionLex (w c₁).node < toEndExtensionLex (w c₂).node
  rw [hwnode c₁, hwnode c₂]
  exact h3

/-- **Step U2.4** (GF6 §3.9, the second (H) derivation): if `y : C → T` is lex-increasing, then
`V = ↓y[C] = {t ∈ T : ∃ c, t ≤ y c}` is in `+F`. `V` is a subtree and an Aronszajn line (F4c(a));
(H)(V, D⁺) holds by `nonempty_orderEmbedding_of_downClosure`, so `EmbedOfH` gives
`V ↪o D⁺ ⊆ C`. -/
theorem downClosure_mem_orientedFamily (hPFA : Forcing.ProperForcingAxiom.{u})
    (hS : EmbedOfH.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T)
    {y : C → Node.{u} β} (hyT : ∀ c, y c ∈ T) (hy : StrictMono fun c ↦ toEndExtensionLex (y c)) :
    {t ∈ T | ∃ c, t ≤ y c} ∈ orientedFamily T C := by
  have hMA := hPFA.martinsAxiom_aleph_one
  set V := {t ∈ T | ∃ c, t ≤ y c}
  have hyinj : Function.Injective y := fun a b h ↦ hy.injective (congrArg toEndExtensionLex h)
  have : Uncountable C := hC.uncountable
  have hVsub : IsSubtree T V := by
    refine ⟨fun t ht ↦ ht.1, ?_, fun hc ↦ not_countable_range hyinj (hc.mono ?_)⟩
    · rintro t s hst ⟨htT, c, htc⟩
      exact ⟨hT.isLowerSet hst htT, c, hst.trans htc⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨hyT c, c, le_rfl⟩
  -- Step U2.0: the auxiliary line `D⁺ ⊆ C`
  obtain ⟨Dp, hDpc, hDpd, hDpns⟩ := exists_aleph1Dense_nonStationary hC.isAronszajnLine
  have hVA : Order.IsAronszajnLine (toLexSet V) := isAronszajnLine_of_subset hT hVsub.1 hVsub.2.2
  have hH : ∀ Z : Set (toLexSet V), ¬ Z.Countable → Nonempty (Dp ↪o Z) := by
    intro Z hZ
    obtain ⟨g⟩ := nonempty_orderEmbedding_of_downClosure hMA hC hT hy Z hZ
    exact ⟨(OrderEmbedding.subtype _).trans g⟩
  obtain ⟨e⟩ := hS hPFA (toLexSet V) Dp hVA (hC.subtype Dp hDpc) hDpd hDpns hH
  exact ⟨hVsub, ⟨e.trans (OrderEmbedding.subtype _)⟩⟩

/-- **Steps U2.2–U2.3** (GF6 §3.9): `(+F)^⊥ ⊆ −F`. For `U ∈ (+F)^⊥`, (H)(U, D⁻) holds: an
uncountable `X ⊆ U` is an Aronszajn line (F4c(a)), so `BasisN` gives `Cᵒᵈ ↪o X` (and then
`D⁻ ↪o X`) or `e : C ↪o X`; in the latter case `V = ↓e[C] ∈ +F` (Step U2.4) and `U ∩ V ⊇ e[C]` is
uncountable, a contradiction. Then `EmbedOfH` gives `U ↪o D⁻ ⊆ Cᵒᵈ`. -/
theorem perp_subset_orientedFamily_orderDual (hPFA : Forcing.ProperForcingAxiom.{u})
    (hS : EmbedOfH.{u}) (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)}
    (hT : IsATree T) : perp T (orientedFamily T C) ⊆ orientedFamily T Cᵒᵈ := by
  intro U hU
  -- Step U2.0: the auxiliary line `D⁻ ⊆ Cᵒᵈ`
  obtain ⟨Dm, hDmc, hDmd, hDmns⟩ :=
    exists_aleph1Dense_nonStationary hC.orderDual.isAronszajnLine
  have hUA : Order.IsAronszajnLine (toLexSet U) := isAronszajnLine_of_subset hT hU.1.1 hU.1.2.2
  have hH : ∀ X : Set (toLexSet U), ¬ X.Countable → Nonempty (Dm ↪o X) := by
    intro X hX
    rcases hN hPFA C hC X (IsAronszajnLine.subtype hUA X hX) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exfalso
      have hyT : ∀ c, (e c).1.node ∈ T := fun c ↦ hU.1.1 (e c).1.node_mem
      have hy : StrictMono fun c ↦ toEndExtensionLex (e c).1.node := fun a b hab ↦
        (show (e a).1 < (e b).1 from e.strictMono hab)
      have hyinj : Function.Injective fun c ↦ (e c).1.node := fun a b h ↦
        hy.injective (congrArg toEndExtensionLex h)
      have : Uncountable C := hC.uncountable
      have hV := downClosure_mem_orientedFamily hPFA hS hC hT hyT hy
      refine not_countable_range hyinj ((hU.2 _ hV).mono ?_)
      rintro _ ⟨c, rfl⟩
      exact ⟨(e c).1.node_mem, hyT c, c, le_rfl⟩
    · exact ⟨(OrderEmbedding.subtype _).trans e⟩
  obtain ⟨g⟩ := hS hPFA (toLexSet U) Dm hUA (hC.orderDual.subtype Dm hDmc) hDmd hDmns hH
  exact ⟨hU.1, ⟨g.trans (OrderEmbedding.subtype _)⟩⟩

/-- Step U2.5 (GF6 §3.9): `orientedFamily T Cᵒᵈᵒᵈ = orientedFamily T C`. -/
theorem orientedFamily_orderDual_orderDual (T : Set (Node.{u} β)) :
    orientedFamily T Cᵒᵈᵒᵈ = orientedFamily T C := by
  ext U
  exact and_congr_right fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨f.trans (OrderIso.dualDual C).symm.toOrderEmbedding⟩,
    fun ⟨f⟩ ↦ ⟨f.trans (OrderIso.dualDual C).toOrderEmbedding⟩⟩

end Oriented

end Universality

open Universality

variable {β : Type} [LinearOrder β] {C : Type u} [LinearOrder C]

/-- **Theorem U2** (Moore Lemma 4.4; GF6 §1.3, §3.9, §5.1): under PFA, `EmbedOfH` and `BasisN`,
for an A-tree `T` and a Countryman line `C`, `(+F)^⊥ = −F`, i.e.
`perp T (orientedFamily T C) = orientedFamily T Cᵒᵈ`. -/
theorem perp_orientedFamily (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u})
    (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) :
    perp T (orientedFamily T C) = orientedFamily T Cᵒᵈ :=
  (perp_subset_orientedFamily_orderDual hPFA hS hN hC hT).antisymm
    (orientedFamily_orderDual_subset_perp hC T)

/-- **Theorem U2**, other half (GF6 §3.9, Step U2.5): `(−F)^⊥ = +F`. Hence `+F = (+F)^⊥⊥`, and
`σF = (−σF)^⊥` for both signs. -/
theorem perp_orientedFamily_orderDual (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u})
    (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) :
    perp T (orientedFamily T Cᵒᵈ) = orientedFamily T C := by
  rw [perp_orientedFamily hPFA hS hN hC.orderDual hT, orientedFamily_orderDual_orderDual]

/-! ### Corollary U3 for `σF` (GF6 §1.3, §3.10)

Since `σF = (−σF)^⊥` (U2), the closure properties of perp families (`biUnion_mem_perp`,
`cl_mem_perp`, `hatW_mem_perp` in `Univ/Universality/Closure.lean`) transfer to `σF`. They are
stated for `σ = +`; for `σ = −` apply them to the Countryman line `Cᵒᵈ`. -/

/-- **Corollary U3 (i)** (GF6 §1.3, §3.10): `σF` is closed under nonempty countable unions. -/
theorem biUnion_mem_orientedFamily (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u})
    (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) {ι : Type*}
    {s : Set ι} (hs : s.Countable) (hne : s.Nonempty) {U : ι → Set (Node.{u} β)}
    (hU : ∀ i ∈ s, U i ∈ orientedFamily T C) : (⋃ i ∈ s, U i) ∈ orientedFamily T C := by
  rw [← perp_orientedFamily_orderDual hPFA hS hN hC hT] at hU ⊢
  exact biUnion_mem_perp hs hne hU

/-- **Corollary U3 (ii)** (GF6 §1.3, §3.10): `σF` is closed under `cl`. -/
theorem cl_mem_orientedFamily (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u})
    (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T)
    {U : Set (Node.{u} β)} (hU : U ∈ orientedFamily T C) : cl T U ∈ orientedFamily T C := by
  rw [← perp_orientedFamily_orderDual hPFA hS hN hC hT] at hU ⊢
  exact cl_mem_perp hT (fun V (hV : V ∈ orientedFamily T Cᵒᵈ) ↦ hV.1.2.1) hU

/-- **Corollary U3 (iii)** (GF6 §1.3, §3.10, §5.1 `hat_mem_orientedFamily`): if `W ∈ σF` is closed,
then `Ŵ = W ∪ {x ∈ T ∖ W : len x ≤ next_E(γ_W(x))} ∈ σF` (for any `E`; GF6 uses a club). -/
theorem hat_mem_orientedFamily (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u})
    (hN : BasisN.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T)
    {W : Set (Node.{u} β)} (hW : W ∈ orientedFamily T C) (hcl : cl T W = W) (E : Set Omega1.{u}) :
    hatW T E W ∈ orientedFamily T C := by
  rw [← perp_orientedFamily_orderDual hPFA hS hN hC hT] at hW ⊢
  exact hatW_mem_perp hT (fun V (hV : V ∈ orientedFamily T Cᵒᵈ) ↦ hV.1.2.1) hW hcl.subset E

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
