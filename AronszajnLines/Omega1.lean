import AronszajnLines.Defs

/-!
# Basic facts about `ω₁` as a linear order
-/

universe u v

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

/-- Every uncountable well-ordered type contains a copy of `ω₁`. -/
theorem emb_omega1_of_wellFoundedLT (W : Type u) [LinearOrder W] [WellFoundedLT W]
    (h : ¬ Countable W) : Emb Omega1.{u} W := by
  have hle : typeLT Omega1.{u} ≤ typeLT W := by
    rw [type_toType, ← ord_aleph, Cardinal.ord_le, card_type, aleph_one_le_iff, lt_iff_not_ge,
      Cardinal.mk_le_aleph0_iff]
    exact h
  obtain ⟨f⟩ := type_le_iff.mp hle
  exact ⟨InitialSeg.toOrderEmbedding f⟩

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
