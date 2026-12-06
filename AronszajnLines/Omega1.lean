import AronszajnLines.Defs

/-!
# Basic facts about `ω₁` as a linear order
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal Ordinal

theorem omega1_not_countable : ¬ Countable Omega1.{u} := by
  rw [← Cardinal.mk_le_aleph0_iff, mk_toType, card_omega, not_le]
  exact aleph0_lt_aleph_one

theorem omega1_countable_Iio (a : Omega1.{u}) : (Set.Iio a).Countable := by
  have h1 : (Set.Iio a : Set Omega1.{u}) = ToType.mk '' Set.Iio (ToType.mk.symm a) := by
    ext x; simp only [Set.mem_Iio, Set.mem_image]
    constructor
    · intro hx; exact ⟨ToType.mk.symm x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have := ToType.mk.lt_iff_lt.mpr hy
      simpa using this
  rw [h1]
  refine Set.Countable.image ?_ _
  have hlt : ((ToType.mk.symm a : Set.Iio (ω₁ : Ordinal.{u})) : Ordinal.{u}) < ω₁ :=
    (ToType.mk.symm a).2
  have hc := countable_Iio_of_lt_omega_one hlt
  have : (Set.Iio (ToType.mk.symm a)) =
      (Subtype.val ⁻¹' Set.Iio ((ToType.mk.symm a : Set.Iio (ω₁ : Ordinal.{u})) : Ordinal.{u})) := by
    ext x; simp
  rw [this]
  exact hc.preimage Subtype.val_injective

/-- Every uncountable well-ordered type contains a copy of `ω₁` (any universes). -/
theorem emb_omega1_of_wellFoundedLT (W : Type v) [LinearOrder W] [WellFoundedLT W]
    (h : ¬ Countable W) : Emb Omega1.{u} W := by
  have hle : Ordinal.lift.{v} (typeLT Omega1.{u}) ≤ Ordinal.lift.{u} (typeLT W) := by
    rw [type_toType, ← ord_aleph, lift_ord, Cardinal.ord_le, ← Ordinal.lift_card, card_type,
      lift_aleph, Ordinal.lift_one, aleph_one_le_iff, lt_iff_not_ge, Cardinal.lift_le_aleph0,
      Cardinal.mk_le_aleph0_iff]
    exact h
  obtain ⟨f⟩ := lift_type_le.{u, v, 0}.mp hle
  exact ⟨InitialSeg.toOrderEmbedding f⟩

/-- `ω₁` in different universes. -/
theorem emb_omega1_omega1 : Emb Omega1.{u} Omega1.{v} :=
  emb_omega1_of_wellFoundedLT _ omega1_not_countable

theorem emb_omega1_iff {X : Type w} [LinearOrder X] : Emb Omega1.{u} X ↔ Emb Omega1.{v} X :=
  ⟨fun h => emb_omega1_omega1.trans h, fun h => emb_omega1_omega1.trans h⟩

theorem emb_omega1_dual_iff {X : Type w} [LinearOrder X] :
    Emb (Omega1.{u})ᵒᵈ X ↔ Emb (Omega1.{v})ᵒᵈ X :=
  ⟨fun h => emb_omega1_omega1.dual.trans h, fun h => emb_omega1_omega1.dual.trans h⟩

/-- Every uncountable subset of `ω₁` contains a copy of `ω₁`. -/
theorem emb_omega1_of_not_countable (P : Set Omega1.{u}) (h : ¬ P.Countable) :
    Emb Omega1.{u} P :=
  emb_omega1_of_wellFoundedLT P (by rwa [← Set.countable_coe_iff] at h)

/-- An uncountable subset of `ω₁` is cofinal. -/
theorem omega1_exists_gt_of_not_countable (P : Set Omega1.{u}) (h : ¬ P.Countable)
    (a : Omega1.{u}) : ∃ p ∈ P, a < p := by
  by_contra hc
  push Not at hc
  apply h
  refine ((omega1_countable_Iio a).union (Set.countable_singleton a)).mono ?_
  intro p hp
  rcases (hc p hp).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

end AronszajnLines
