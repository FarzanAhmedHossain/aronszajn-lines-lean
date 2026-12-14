/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import ChallengeDeps
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.BetterQuasiOrder
public import PaperLib.Topology.Order.SuslinLine.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreStatements
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.LiteralClass

/-!
# Bridges between the challenge definitions and PaperLib / the Martinez-Ranero package

Untrusted. For each definition of `ChallengeDeps.lean` (namespace `AronszajnPFA`), this module
proves that it agrees with the PaperLib or package definition it mirrors:

* the forcing axioms, in both directions: `AronszajnPFA.IsProper P ↔ Forcing.IsProper P`,
  `AronszajnPFA.ProperForcingAxiomAt κ ↔ Forcing.ProperForcingAxiomAt κ` and
  `AronszajnPFA.MartinsAxiom κ ↔ Cardinal.MartinsAxiom κ` (the countable subsets of PaperLib and
  of `ChallengeDeps` are two copies of the same structure; clubs are transported along the
  evident bijection). `Solution.lean` uses the forward directions; the converses are used in
  `NonVacuity.lean`;
* the order-theoretic notions (`IsAronszajnLine`, `IsCountryman`, `Equi`, `MooreEta`):
  definitional equalities;
* better-quasi-orders: `Descriptive.IsBetterQuasiOrder` transfers to
  `AronszajnPFA.IsBetterQuasiOrder` along any relation-preserving bijection (the two copies of
  `[ℕ]^∞` are identified by a homeomorphism commuting with the shift).
-/

@[expose] public section

universe u v

namespace AronszajnPFA.Bridge

/-! ## Countable subsets and clubs -/

/-- The two copies of `[X]^{≤ω}` are in bijection. -/
def csEquiv (X : Type u) : AronszajnPFA.CountableSubset X ≃ Set.CountableSubset X where
  toFun a := ⟨a.carrier, a.countable'⟩
  invFun a := ⟨a.carrier, a.countable'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A PaperLib club pulls back to a club of `ChallengeDeps`. -/
theorem isClub_preimage {X : Type u} {𝒞 : Set (Set.CountableSubset X)}
    (h : Set.CountableSubset.IsClub 𝒞) :
    AronszajnPFA.CountableSubset.IsClub (csEquiv X ⁻¹' 𝒞) := by
  refine ⟨fun f hf hmem ↦ ?_, fun a ↦ ?_⟩
  · exact h.1 (fun n ↦ csEquiv X (f n)) (fun m n hmn ↦ hf hmn) hmem
  · obtain ⟨b, hb, hab⟩ := h.2 (csEquiv X a)
    exact ⟨(csEquiv X).symm b, by simpa using hb, hab⟩

/-- A club of `ChallengeDeps` pulls back to a PaperLib club. -/
theorem isClub_preimage_symm {X : Type u} {𝒞 : Set (AronszajnPFA.CountableSubset X)}
    (h : AronszajnPFA.CountableSubset.IsClub 𝒞) :
    Set.CountableSubset.IsClub ((csEquiv X).symm ⁻¹' 𝒞) := by
  refine ⟨fun f hf hmem ↦ ?_, fun a ↦ ?_⟩
  · exact h.1 (fun n ↦ (csEquiv X).symm (f n)) (fun m n hmn ↦ hf hmn) hmem
  · obtain ⟨b, hb, hab⟩ := h.2 ((csEquiv X).symm a)
    exact ⟨csEquiv X b, by simpa using hb, hab⟩

/-- Properness in the sense of PaperLib implies properness in the sense of `ChallengeDeps`. -/
theorem isProper_of_forcing (P : Type u) [Preorder P] [hP : Forcing.IsProper P] :
    AronszajnPFA.IsProper P := by
  refine ⟨fun I D hD hDl ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hmaster⟩ := hP.exists_club_master I D hD hDl
  exact ⟨csEquiv (I ⊕ P) ⁻¹' 𝒞, isClub_preimage h𝒞, fun Z hZ p hp ↦ hmaster _ hZ p hp⟩

/-- Properness in the sense of `ChallengeDeps` implies properness in the sense of PaperLib. -/
theorem forcing_isProper_of_isProper (P : Type u) [Preorder P] [hP : AronszajnPFA.IsProper P] :
    Forcing.IsProper P := by
  refine ⟨fun I D hD hDl ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hmaster⟩ := hP.exists_club_master I D hD hDl
  exact ⟨(csEquiv (I ⊕ P)).symm ⁻¹' 𝒞, isClub_preimage_symm h𝒞,
    fun Z hZ p hp ↦ hmaster _ hZ p hp⟩

/-- The two properness notions agree. -/
theorem isProper_iff (P : Type u) [Preorder P] : AronszajnPFA.IsProper P ↔ Forcing.IsProper P :=
  ⟨fun _ ↦ forcing_isProper_of_isProper P, fun _ ↦ isProper_of_forcing P⟩

/-- `PFA(κ)` in the sense of `ChallengeDeps` is equivalent to PaperLib's `PFA(κ)`. -/
theorem properForcingAxiomAt_iff (κ : Cardinal.{u}) :
    AronszajnPFA.ProperForcingAxiomAt κ ↔ Forcing.ProperForcingAxiomAt κ := by
  constructor
  · intro h P _ _ _ 𝒟 hD hcard
    have := isProper_of_forcing P
    exact h P 𝒟 hD hcard
  · intro h P _ _ _ 𝒟 hD hcard
    have := forcing_isProper_of_isProper P
    exact h P 𝒟 hD hcard

/-- `PFA` in the sense of `ChallengeDeps` is equivalent to PaperLib's `PFA`. -/
theorem properForcingAxiom_iff :
    AronszajnPFA.ProperForcingAxiom.{u} ↔ Forcing.ProperForcingAxiom.{u} :=
  properForcingAxiomAt_iff _

/-- `PFA` in the sense of `ChallengeDeps` implies PaperLib's `PFA`. -/
theorem properForcingAxiom (h : AronszajnPFA.ProperForcingAxiom.{u}) :
    Forcing.ProperForcingAxiom.{u} :=
  properForcingAxiom_iff.1 h

/-- `MA(κ)` in the sense of `ChallengeDeps` implies PaperLib's `MA(κ)`. -/
theorem martinsAxiom {κ : Cardinal.{u}} (h : AronszajnPFA.MartinsAxiom κ) :
    Cardinal.MartinsAxiom κ := by
  rw [Cardinal.martinsAxiom_iff]
  intro P _ _ hccc 𝒟 hD hcard
  -- PaperLib's `MartinsAxiom.lean` does not expose its definitions, so we unfold them through
  -- their characterization lemmas.
  refine h P ⟨fun A hA ↦ hccc.1 (Order.isForcingAntichain_iff.mpr ?_)⟩ 𝒟
    (fun D hDm ↦ Order.isDenseSet_iff.mp (hD D hDm)) hcard
  exact hA.mono' fun p q hpq ↦ Order.incompatible_iff.mpr fun hc ↦ hpq (Order.compatible_iff.mp hc)

/-- PaperLib's `MA(κ)` implies `MA(κ)` in the sense of `ChallengeDeps`. -/
theorem martinsAxiom_of_cardinal {κ : Cardinal.{u}} (h : Cardinal.MartinsAxiom κ) :
    AronszajnPFA.MartinsAxiom κ := by
  rw [Cardinal.martinsAxiom_iff] at h
  intro P _ _ hccc 𝒟 hD hcard
  have hc : Order.HasCountableChainCondition P := ⟨fun A hA ↦ by
    rw [Order.isForcingAntichain_iff] at hA
    exact hccc.countable_of_isForcingAntichain (hA.mono' fun p q hpq ↦ by
      rw [Order.incompatible_iff, Order.compatible_iff] at hpq
      exact hpq)⟩
  obtain ⟨G, hG⟩ := h P hc 𝒟 (fun D hDm ↦ Order.isDenseSet_iff.mpr (hD D hDm)) hcard
  exact ⟨G, hG⟩

/-- The two versions of `MA(κ)` are equivalent. -/
theorem martinsAxiom_iff (κ : Cardinal.{u}) :
    AronszajnPFA.MartinsAxiom κ ↔ Cardinal.MartinsAxiom κ :=
  ⟨martinsAxiom, martinsAxiom_of_cardinal⟩

/-! ## Lines -/

theorem isAronszajnLine_iff (X : Type u) [LinearOrder X] :
    AronszajnPFA.IsAronszajnLine X ↔ Order.IsAronszajnLine X := Iff.rfl

theorem isCountryman_iff (C : Type u) [LinearOrder C] :
    AronszajnPFA.IsCountryman C ↔ Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman C :=
  Iff.rfl

theorem equi_iff (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] :
    AronszajnPFA.Equi α β ↔ Papers.martinez_ranero_wqo_aronszajn_lines_2011.Equi α β := Iff.rfl

/-- The two copies of `η_C` are order-isomorphic (by the identity map). -/
def mooreEtaIso (C : Type u) [LinearOrder C] :
    AronszajnPFA.MooreEta C ≃o Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreEta C where
  toEquiv := Equiv.refl _
  map_rel_iff' := Iff.rfl

/-! ## Better-quasi-orders -/

/-- The two copies of `[ℕ]^∞` are in bijection. -/
def infEquiv : AronszajnPFA.InfSubNat ≃ Descriptive.InfSubNat where
  toFun X := ⟨X.carrier, X.infinite'⟩
  invFun X := ⟨X.carrier, X.infinite'⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem continuous_infEquiv_symm : Continuous infEquiv.symm := by
  refine continuous_induced_rng.2 ?_
  have : AronszajnPFA.InfSubNat.toCantor ∘ infEquiv.symm = Descriptive.InfSubNat.toCantor := by
    rfl
  rw [this]
  exact continuous_induced_dom

theorem infEquiv_symm_shiftMap (X : Descriptive.InfSubNat) :
    infEquiv.symm (Descriptive.shiftMap X) =
      AronszajnPFA.InfSubNat.shiftMap (infEquiv.symm X) := rfl

/-- Transfer of better-quasi-orders along a relation-preserving bijection. -/
theorem isBetterQuasiOrder_of_equiv {α : Type u} {β : Type v} {R : α → α → Prop}
    {S : β → β → Prop} (g : α ≃ β) (hRS : ∀ a b, R a b ↔ S (g a) (g b))
    (h : Descriptive.IsBetterQuasiOrder R) : AronszajnPFA.IsBetterQuasiOrder S := by
  refine ⟨fun φ hφ ↦ ?_, ⟨fun a b c hab hbc ↦ ?_⟩⟩
  · let ψ : Descriptive.InfSubNat → α := fun X ↦ g.symm (φ (infEquiv.symm X))
    have hψ : ∀ a : α, IsOpen (ψ ⁻¹' {a}) := by
      intro a
      have : ψ ⁻¹' {a} = infEquiv.symm ⁻¹' (φ ⁻¹' {g a}) := by
        ext X
        simp [ψ, Equiv.symm_apply_eq]
      rw [this]
      exact (hφ (g a)).preimage continuous_infEquiv_symm
    obtain ⟨X, hX⟩ := h.1 ψ hψ
    refine ⟨infEquiv.symm X, ?_⟩
    have := (hRS _ _).1 hX
    simpa [ψ, infEquiv_symm_shiftMap] using this
  · have h2 := h.2.trans (g.symm a) (g.symm b) (g.symm c)
    simp only [hRS, Equiv.apply_symm_apply] at h2
    exact h2 hab hbc

end AronszajnPFA.Bridge
