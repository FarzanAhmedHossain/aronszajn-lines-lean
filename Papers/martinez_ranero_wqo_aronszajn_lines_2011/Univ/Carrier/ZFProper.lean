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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Transport
public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.ForcingModel

/-!
# Carrier B4-Z, part 2: ZFSet-coded posets under PFA

This file connects ZFSet-coded posets with `ProperForcingAxiom.{u}`:

  ZFSet-coded poset `(pSet, leSet)` → `ZFSet.IsZFProper.isProper` (bridge (c′),
  `ForcingModel.lean`) → `Shrink` to `Type u` → `ProperForcingAxiom.{u}`.

* `small_forcingCond`: `ZFSet.ForcingCond pSet leSet : Type (u+1)` is `u`-small, because its
  elements inject into the members of the ZFSet `pSet` (Mathlib `ZFSet.small_coe`).
* `isProper_shrink_forcingCond`: `IsZFProper pSet leSet` gives `IsProper` for the `Type u` copy
  `Shrink.{u} (ForcingCond pSet leSet)`.
* `exists_generic_mem_of_isZFProper`, `exists_generic_of_isZFProper`: under
  `ProperForcingAxiom.{u}`, every `IsZFProper` ZFSet preorder admits generic filters for families
  of at most `ℵ₁` dense (or dense-below-`p₀`) sets.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Forcing ZFSet

/-- The condition type `ZFSet.ForcingCond pSet leSet : Type (u+1)` of a ZFSet-coded preorder is
`u`-small: `c ↦ c.val` injects it into the members of `pSet` (`ZFSet.small_coe`). -/
instance small_forcingCond (pSet leSet : ZFSet.{u}) : Small.{u} (ForcingCond pSet leSet) :=
  small_of_injective (f := fun c : ForcingCond pSet leSet ↦ (⟨c.val, c.mem⟩ : pSet))
    fun _ _ h ↦ ForcingCond.ext (congrArg Subtype.val h)

/-- `IsZFProper` gives `IsProper` for the `Type u` model `Shrink.{u} (ForcingCond pSet leSet)`
(bridge (c′) followed by the `Shrink` transport). -/
theorem isProper_shrink_forcingCond {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    (hP : IsZFProper pSet leSet) : IsProper (Shrink.{u} (ForcingCond pSet leSet)) :=
  have := hP.isProper
  isProper_shrink

/-- **PFA for ZFSet-coded proper preorders, pointed form.** A ZFSet-coded proper preorder admits,
under `ProperForcingAxiom.{u}`, a filter through `p₀` meeting `ℵ₁` sets dense below `p₀`. -/
theorem exists_generic_mem_of_isZFProper (hpfa : ProperForcingAxiom.{u})
    {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)] (hP : IsZFProper pSet leSet)
    (p₀ : ForcingCond pSet leSet) (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := hP.isProper
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

/-- **PFA for ZFSet-coded proper preorders, plain form.** `ProperForcingAxiom.{u}` holds for
nonempty ZFSet-coded proper preorders, whose condition types live in `Type (u+1)`. -/
theorem exists_generic_of_isZFProper (hpfa : ProperForcingAxiom.{u})
    {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)] (hP : IsZFProper pSet leSet)
    [Nonempty (ForcingCond pSet leSet)] (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), G.IsGeneric 𝒟 :=
  have := hP.isProper
  exists_generic_of_small hpfa 𝒟 hdense hcard

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
