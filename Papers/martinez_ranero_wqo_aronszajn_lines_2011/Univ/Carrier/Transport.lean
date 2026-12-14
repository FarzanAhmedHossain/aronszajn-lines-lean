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

public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

/-!
# Carrier B4-Z, part 1: transport of properness and of PFA along `Shrink`

The posets `∂(K)` and `∂H(K)` of G3 §1.2 are built on the ZFSet carrier (G3 §5.2, route B4-Z), so
their condition types live in `Type (u+1)` (PaperLib's `ZFSet.ForcingCond : Type (u+1)`), while
`Forcing.ProperForcingAxiom.{u}` only quantifies over posets in `Type u`. The members of a ZFSet
form a `u`-small type (Mathlib `ZFSet.small_coe`), so these posets are `u`-small. This file
transports properness and PFA along `Shrink`:

* `isDenseEmbedding_orderIso`, `isProper_iff_of_orderIso`: every order isomorphism is a PaperLib
  dense embedding, so properness is invariant under order isomorphisms across universes
  (`Forcing.IsDenseEmbedding.isProper_iff`, `ProperPoset.lean`).
* `isProper_shrink_iff`, `isProper_shrink`: `IsProper (Shrink.{u} P) ↔ IsProper P`.
* `pfilterComap`: the preimage of a filter along an order isomorphism.
* `exists_generic_mem_of_small`, `exists_generic_of_small`: **PFA.{u} applies to every `u`-small
  proper preorder `P : Type v`**, in the pointed form `ProperForcingAxiomAt.exists_generic_mem`
  used by G3 22.10 (`IsDenseBelow p₀`, `#𝒟 ≤ ℵ₁`) and in the plain form of `ProperForcingAxiom`.
-/

@[expose] public section

universe u v w

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Forcing

section OrderIsoTransport

variable {P : Type v} {Q : Type w} [Preorder P] [Preorder Q]

/-- Every order isomorphism is a dense embedding in PaperLib's sense (monotone, reflects
compatibility, dense range). -/
theorem isDenseEmbedding_orderIso (e : P ≃o Q) : IsDenseEmbedding e := by
  refine ⟨e.monotone, fun p₁ p₂ h ↦ ?_, fun q ↦ ⟨q, le_rfl, e.symm q, e.apply_symm_apply q⟩⟩
  obtain ⟨r, hr₁, hr₂⟩ := h
  exact ⟨e.symm r, e.symm_apply_le.mpr hr₁, e.symm_apply_le.mpr hr₂⟩

/-- Properness is invariant under order isomorphisms, also across universes
(`IsDenseEmbedding.isProper_iff`, `ProperPoset.lean`). -/
theorem isProper_iff_of_orderIso (e : P ≃o Q) : IsProper P ↔ IsProper Q :=
  (isDenseEmbedding_orderIso e).isProper_iff

/-- The preimage of an order filter along an order isomorphism. -/
def pfilterComap (e : P ≃o Q) (G : Order.PFilter Q) : Order.PFilter P :=
  (Order.IsPFilter.of_def (F := e ⁻¹' (G : Set Q))
    (let ⟨q, hq⟩ := G.nonempty; ⟨e.symm q, by simpa using hq⟩)
    (fun x hx y hy ↦
      let ⟨z, hz, hzx, hzy⟩ := G.directed _ hx _ hy
      ⟨e.symm z, by simpa using hz, e.symm_apply_le.mpr hzx, e.symm_apply_le.mpr hzy⟩)
    (fun hxy hx ↦ G.mem_of_le (e.monotone hxy) hx)).toPFilter

@[simp]
theorem mem_pfilterComap {e : P ≃o Q} {G : Order.PFilter Q} {p : P} :
    p ∈ pfilterComap e G ↔ e p ∈ G :=
  Iff.rfl

end OrderIsoTransport

section ShrinkTransport

variable {P : Type v} [Preorder P] [Small.{u} P]

/-- `Shrink.{u} P` is proper iff `P` is (the `Type (u+1) → Type u` transport). -/
theorem isProper_shrink_iff : IsProper (Shrink.{u} P) ↔ IsProper P :=
  (isProper_iff_of_orderIso (orderIsoShrink.{u} P)).symm

/-- Properness of the `u`-small model `Shrink.{u} P` of a proper `P`. -/
theorem isProper_shrink [IsProper P] : IsProper (Shrink.{u} P) :=
  isProper_shrink_iff.mpr ‹_›

/-- Cardinality bookkeeping for the transport of a family of sets along `Shrink`. -/
theorem mk_image_image_le_aleph_one {𝒟 : Set (Set P)} (hcard : #𝒟 ≤ aleph 1) :
    #((fun D : Set P ↦ (orderIsoShrink.{u} P) '' D) '' 𝒟) ≤ aleph 1 := by
  have h := (mk_image_le_lift (f := fun D : Set P ↦ (orderIsoShrink.{u} P) '' D)
    (s := 𝒟)).trans (lift_le.mpr hcard)
  rw [lift_aleph, Ordinal.lift_one, ← Ordinal.lift_one.{u, v}, ← lift_aleph] at h
  exact lift_le.mp h

/-- **PFA for `u`-small posets, pointed form.** Under `ProperForcingAxiom.{u}`, every `u`-small
proper preorder `P : Type v` (for instance `ZFSet.ForcingCond pSet leSet : Type (u+1)`), every
`p₀ : P` and every family `𝒟` of at most `ℵ₁` sets dense below `p₀` admit a `𝒟`-generic filter
containing `p₀`. This is the form of `ProperForcingAxiomAt.exists_generic_mem` used by G3 22.10
and G1c A.3, transported along `Shrink`. -/
theorem exists_generic_mem_of_small (hpfa : ProperForcingAxiom.{u}) [IsProper P] (p₀ : P)
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 := by
  have : IsProper (Shrink.{u} P) := isProper_shrink
  let e := orderIsoShrink.{u} P
  let push : Set P → Set (Shrink.{u} P) := fun D ↦ e '' D
  have hdense' : ∀ D' ∈ push '' 𝒟, IsDenseBelow (e p₀) D' := by
    rintro _ ⟨D, hD, rfl⟩ q hq
    obtain ⟨r, hrq, hrD⟩ := hdense D hD (e.symm q) (e.symm_apply_le.mpr hq)
    exact ⟨e r, e.le_symm_apply.mp hrq, r, hrD, rfl⟩
  obtain ⟨G', hp₀G', hG'⟩ := (show ProperForcingAxiomAt (aleph 1 : Cardinal.{u}) from hpfa)
    |>.exists_generic_mem (e p₀) (push '' 𝒟) hdense' (mk_image_image_le_aleph_one hcard)
  refine ⟨pfilterComap e G', hp₀G', fun D hD ↦ ?_⟩
  obtain ⟨_, ⟨r, hrD, rfl⟩, hq⟩ := hG' (push D) ⟨D, hD, rfl⟩
  exact ⟨r, hrD, hq⟩

/-- **PFA for `u`-small posets.** `ProperForcingAxiom.{u}` in the form of its definition, for a
nonempty proper `u`-small preorder `P : Type v`. -/
theorem exists_generic_of_small (hpfa : ProperForcingAxiom.{u}) [Nonempty P] [IsProper P]
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  let ⟨G, _, hG⟩ := exists_generic_mem_of_small hpfa (Classical.arbitrary P) 𝒟
    (fun D hD ↦ (hdense D hD).isDenseBelow _) hcard
  ⟨G, hG⟩

end ShrinkTransport

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
