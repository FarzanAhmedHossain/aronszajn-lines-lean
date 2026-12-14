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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank.Rel

/-!
# Convex equivalence relations and the condensation step

A setoid on a linear order is *convex* if its classes are convex (`IsConvexSetoid`). The quotient
by a convex setoid carries the induced linear order (`⟦x⟧ ≤ ⟦y⟧ ↔ x ≤ y ∨ x ≈ y`), which is the
order of [MR]'s `A_1 = {[x] : x ∈ A}` ("ordered by `[x] < [y]` if `x < y`").

`condSetoid r` is one condensation step: `x` and `y` are related iff `⟦x⟧ ∼ ⟦y⟧` in the quotient
`A / r`, i.e. `c(c_r(x)) = c(c_r(y))` in [MR]'s notation. It is again convex and contains `r`.

Finally, the supremum of a directed family of setoids is their union (`iSup_apply_of_directed`).

## Main declarations

- `IsConvexSetoid`, `instLinearOrderQuotient`, `quotient_mk_le_mk`.
- `condSetoid`, `isConvexSetoid_condSetoid`, `le_condSetoid`.
- `iSup_apply_of_directed`, `isConvexSetoid_iSup_of_directed`.
-/

@[expose] public section

universe u v w

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank

open PaperLib.Order.Laver

/-- A setoid on a linear order is **convex** if its classes are convex: `x ≤ y ≤ z` and `x ≈ z`
imply `x ≈ y`. (A class, so that the quotient order below is an instance.) -/
class IsConvexSetoid {A : Type v} [LinearOrder A] (r : Setoid A) : Prop where
  convex : ∀ x y z : A, x ≤ y → y ≤ z → r x z → r x y

variable {A : Type v} [LinearOrder A]

section Quot

variable (r : Setoid A) [hr : IsConvexSetoid r]

/-- If `x ≤ y` are not related, then everything related to `x` is below everything related
to `y`. -/
theorem IsConvexSetoid.lt_of_not_rel {x y x' y' : A} (hxy : x ≤ y) (hn : ¬ r x y) (hx : r x x')
    (hy : r y y') : x' < y' := by
  by_contra hle
  push Not at hle
  rcases le_or_gt y x' with h | h
  · exact hn (hr.convex x y x' hxy h hx)
  · have h1 : r y' x' := hr.convex y' x' y hle h.le (r.symm hy)
    exact hn (r.trans hx (r.trans (r.symm h1) (r.symm hy)))

/-- The relation `x ≤ y ∨ x ≈ y` respects a convex setoid. -/
theorem IsConvexSetoid.le_or_rel_congr {x y x' y' : A} (hx : r x x') (hy : r y y') :
    (x ≤ y ∨ r x y) ↔ (x' ≤ y' ∨ r x' y') := by
  have key : ∀ {x y x' y' : A}, r x x' → r y y' → (x ≤ y ∨ r x y) → (x' ≤ y' ∨ r x' y') := by
    intro x y x' y' hx hy h
    by_cases hr' : r x y
    · exact Or.inr (r.trans (r.symm hx) (r.trans hr' hy))
    · exact Or.inl (hr.lt_of_not_rel r (h.resolve_right hr') hr' hx hy).le
  exact ⟨key hx hy, key (r.symm hx) (r.symm hy)⟩

/-- The order on `Quotient r`: `⟦x⟧ ≤ ⟦y⟧ ↔ x ≤ y ∨ x ≈ y`. -/
def quotLE : Quotient r → Quotient r → Prop :=
  Quotient.lift₂ (fun x y ↦ x ≤ y ∨ r x y) fun _ _ _ _ hx hy ↦
    propext (hr.le_or_rel_congr r hx hy)

/-- **The induced linear order on the quotient by a convex setoid.** -/
noncomputable instance instLinearOrderQuotient : LinearOrder (Quotient r) where
  le := quotLE r
  le_refl := Quotient.ind fun _ ↦ Or.inl le_rfl
  le_trans := by
    refine Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z ↦ ?_
    change (x ≤ y ∨ r x y) → (y ≤ z ∨ r y z) → (x ≤ z ∨ r x z)
    rintro (h₁ | h₁) (h₂ | h₂)
    · exact Or.inl (h₁.trans h₂)
    · rcases le_or_gt x z with h | h
      · exact Or.inl h
      · exact Or.inr (r.symm (hr.convex z x y h.le h₁ (r.symm h₂)))
    · rcases le_or_gt x z with h | h
      · exact Or.inl h
      · exact Or.inr (r.trans h₁ (hr.convex y z x h₂ h.le (r.symm h₁)))
    · exact Or.inr (r.trans h₁ h₂)
  le_antisymm := by
    refine Quotient.ind fun x ↦ Quotient.ind fun y ↦ ?_
    change (x ≤ y ∨ r x y) → (y ≤ x ∨ r y x) → _
    rintro (h₁ | h₁) (h₂ | h₂)
    · exact congrArg _ (le_antisymm h₁ h₂)
    · exact Quotient.sound (r.symm h₂)
    · exact Quotient.sound h₁
    · exact Quotient.sound h₁
  le_total := Quotient.ind fun x ↦ Quotient.ind fun y ↦ (le_total x y).imp Or.inl Or.inl
  toDecidableLE := Classical.decRel _

theorem quotient_mk_le_mk {x y : A} :
    (Quotient.mk r x ≤ Quotient.mk r y) ↔ x ≤ y ∨ r x y := Iff.rfl

/-- The quotient map is monotone. -/
theorem quotient_mk_monotone : Monotone (Quotient.mk r) := fun _ _ h ↦ Or.inl h

end Quot

section Cond

variable {C : Type u} [LinearOrder C] [Nonempty C]

/-- **One condensation step** ([MR] Definition 4.2 (2)): `x` and `y` are related iff
`⟦x⟧ ∼ ⟦y⟧` in `A / r`, where `∼` is `condRel C`. -/
def condSetoid (C : Type u) [LinearOrder C] [Nonempty C] (r : Setoid A) [IsConvexSetoid r] :
    Setoid A :=
  ⟨fun x y ↦ condRel C (Quotient r) (Quotient.mk r x) (Quotient.mk r y),
    ⟨fun _ ↦ condRel_refl _, condRel_symm, condRel_trans⟩⟩

theorem condSetoid_apply (r : Setoid A) [IsConvexSetoid r] {x y : A} :
    condSetoid C r x y ↔ condRel C (Quotient r) (Quotient.mk r x) (Quotient.mk r y) := Iff.rfl

/-- A condensation step yields a convex setoid. -/
instance isConvexSetoid_condSetoid (r : Setoid A) [IsConvexSetoid r] :
    IsConvexSetoid (condSetoid C r) :=
  ⟨fun _ _ _ hxy hyz h ↦ condRel_of_le_of_le (quotient_mk_monotone r hxy)
    (quotient_mk_monotone r hyz) h⟩

/-- A condensation step coarsens the relation. -/
theorem le_condSetoid (r : Setoid A) [IsConvexSetoid r] : r ≤ condSetoid C r := fun x y h ↦ by
  change condRel C (Quotient r) _ _
  rw [Quotient.sound h]
  exact condRel_refl _

end Cond

section Sup

variable {ι : Type w}

omit [LinearOrder A] in
/-- The supremum of a nonempty directed family of setoids is their union. -/
theorem iSup_apply_of_directed [Nonempty ι] {f : ι → Setoid A} (hf : Directed (· ≤ ·) f)
    {x y : A} : (⨆ i, f i) x y ↔ ∃ i, f i x y := by
  refine ⟨fun h ↦ ?_, fun ⟨i, h⟩ ↦ le_iSup f i h⟩
  let U : Setoid A := ⟨fun x y ↦ ∃ i, f i x y,
    ⟨fun x ↦ ⟨Classical.arbitrary ι, (f _).refl x⟩, fun ⟨i, h⟩ ↦ ⟨i, (f i).symm h⟩,
      fun ⟨i, h₁⟩ ⟨j, h₂⟩ ↦ by
        obtain ⟨k, hik, hjk⟩ := hf i j
        exact ⟨k, (f k).trans (hik h₁) (hjk h₂)⟩⟩⟩
  have hle : (⨆ i, f i) ≤ U := iSup_le fun i _ _ h ↦ ⟨i, h⟩
  exact hle h

/-- The supremum of a nonempty directed family of convex setoids is convex. -/
theorem isConvexSetoid_iSup_of_directed [Nonempty ι] {f : ι → Setoid A}
    (hf : Directed (· ≤ ·) f) (hc : ∀ i, IsConvexSetoid (f i)) : IsConvexSetoid (⨆ i, f i) :=
  ⟨fun x y z hxy hyz h ↦ by
    rw [iSup_apply_of_directed hf] at h ⊢
    obtain ⟨i, h⟩ := h
    exact ⟨i, (hc i).convex x y z hxy hyz h⟩⟩

end Sup

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank
