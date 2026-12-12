/-
Carrier unit B4Z (G3 §5.2, BR-2/BR-3; SUMMARY §7.5, SUMMARY_K EN1), file 2: the smoke test.
Development harness only (MooreDev); see `MooreDev/Carrier/PROGRESS.md`.
-/
module

public import MooreDev.Carrier.Transport
public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.ForcingModel

/-!
# Carrier B4-Z, part 2: ZFSet-coded posets under PFA (the smoke test of SUMMARY §7.5)

SUMMARY §7.5 asks for the pipeline

  ZFSet-coded poset `(pSet, leSet)` → `ZFSet.IsZFProper.isProper` (bridge (c′), GF6 referee
  round 2 §7 issue 2; ForcingModel.lean:657) → `Shrink` to `Type u` → `ProperForcingAxiom.{u}`.

* `small_forcingCond`: `ZFSet.ForcingCond pSet leSet : Type (u+1)` is `u`-small, because its
  elements inject into the members of the ZFSet `pSet` (Mathlib `ZFSet.small_coe`).
* `isProper_shrink_forcingCond`: `IsZFProper pSet leSet` gives `IsProper` for the `Type u` copy
  `Shrink.{u} (ForcingCond pSet leSet)`.
* `exists_generic_mem_of_isZFProper`, `exists_generic_of_isZFProper`: **the smoke test.** Under
  `ProperForcingAxiom.{u}`, every `IsZFProper` ZFSet preorder admits generic filters for families
  of at most `ℵ₁` dense (or dense-below-`p₀`) sets.
* `smokeTest_trivial`, `smokeTest_discreteTwo`: the pipeline instantiated at PaperLib's two
  concrete proper ZFSet posets.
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
(bridge (c′) followed by the `Shrink` transport; SUMMARY_K EN1). -/
theorem isProper_shrink_forcingCond {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    (hP : IsZFProper pSet leSet) : IsProper (Shrink.{u} (ForcingCond pSet leSet)) :=
  have := hP.isProper
  isProper_shrink

/-- **Smoke test, pointed form (SUMMARY §7.5).** A ZFSet-coded proper preorder admits, under
`ProperForcingAxiom.{u}`, a filter through `p₀` meeting `ℵ₁` sets dense below `p₀`. -/
theorem exists_generic_mem_of_isZFProper (hpfa : ProperForcingAxiom.{u})
    {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)] (hP : IsZFProper pSet leSet)
    (p₀ : ForcingCond pSet leSet) (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := hP.isProper
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

/-- **Smoke test, plain form (SUMMARY §7.5).** `ProperForcingAxiom.{u}` holds for nonempty
ZFSet-coded proper preorders, whose condition types live in `Type (u+1)`. -/
theorem exists_generic_of_isZFProper (hpfa : ProperForcingAxiom.{u})
    {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)] (hP : IsZFProper pSet leSet)
    [Nonempty (ForcingCond pSet leSet)] (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), G.IsGeneric 𝒟 :=
  have := hP.isProper
  exists_generic_of_small hpfa 𝒟 hdense hcard

/-- The pipeline at PaperLib's trivial proper ZFSet poset `({∅}, {pair ∅ ∅})`. -/
theorem smokeTest_trivial (hpfa : ProperForcingAxiom.{u})
    (𝒟 : Set (Set (@ForcingCond.{u} {∅} {pair ∅ ∅}))) :
    letI : Fact (IsZFPreorder ({∅} : ZFSet.{u}) {pair ∅ ∅}) := ⟨isZFPreorder_trivial⟩
    (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ aleph 1 →
      ∃ G : Order.PFilter (@ForcingCond.{u} {∅} {pair ∅ ∅}), G.IsGeneric 𝒟 := by
  let _ : Fact (IsZFPreorder ({∅} : ZFSet.{u}) {pair ∅ ∅}) := ⟨isZFPreorder_trivial⟩
  have : Nonempty (@ForcingCond.{u} {∅} {pair ∅ ∅}) := ⟨⟨∅, mem_singleton.mpr rfl⟩⟩
  exact exists_generic_of_isZFProper hpfa isZFProper_trivial 𝒟

/-- The pipeline at PaperLib's top-free two-element discrete proper ZFSet poset. -/
theorem smokeTest_discreteTwo (hpfa : ProperForcingAxiom.{u})
    (𝒟 : Set (Set (@ForcingCond.{u} discreteTwoPoset discreteTwoLe))) :
    letI : Fact (IsZFPreorder discreteTwoPoset.{u} discreteTwoLe.{u}) :=
      ⟨isZFPreorder_discreteTwo⟩
    (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ aleph 1 →
      ∃ G : Order.PFilter (@ForcingCond.{u} discreteTwoPoset discreteTwoLe), G.IsGeneric 𝒟 := by
  let _ : Fact (IsZFPreorder discreteTwoPoset.{u} discreteTwoLe.{u}) :=
    ⟨isZFPreorder_discreteTwo⟩
  have : Nonempty (@ForcingCond.{u} discreteTwoPoset discreteTwoLe) :=
    ⟨⟨∅, mem_insert_iff.mpr (.inl rfl)⟩⟩
  exact exists_generic_of_isZFProper hpfa isZFProper_discreteTwo 𝒟

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
