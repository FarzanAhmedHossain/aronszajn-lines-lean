/-
Shared definitions for the formalization of Moore 2009, "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/NOTES.md`.
-/
module

public import MooreDev.DefsSanity
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Theorem48

/-!
# Shared definitions: bridge to the MR package's `ℵ₁`-dense lines

`Univ.IsAleph1Dense` (GF6 §1.2: every interval with endpoints in `L ∪ {±∞}` is uncountable) and the
MR package's `IsAleph1Dense` ([MR] Definition 3.7, `Theorem48.lean`: `#L = ℵ₁`, no endpoints, every
nonempty open interval has `ℵ₁` elements) agree on lines of cardinality `ℵ₁`
(`isAleph1Dense_iff_mr`). The GF6 form makes no cardinality assumption; it is the one used by G2 and
GF6, whose lines are Aronszajn lines and so have cardinality `ℵ₁` anyway.

This file is not imported by `MooreDev.Defs` (it pulls in `Theorem48`). Both predicates are called
`IsAleph1Dense`; this file names them `Univ.IsAleph1Dense` and
`martinez_ranero_wqo_aronszajn_lines_2011.IsAleph1Dense` explicitly.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Cardinal Set

/-- A set of cardinality `ℵ₁` is uncountable. -/
theorem not_countable_of_mk_eq_aleph_one {α : Type u} {s : Set α} (hs : #s = ℵ₁) :
    ¬ s.Countable := by
  intro hc
  have h1 : #s ≤ ℵ₀ := hc.le_aleph0
  rw [hs] at h1
  exact absurd h1 (not_le.mpr aleph0_lt_aleph_one)

/-- An uncountable subset of a set of cardinality `ℵ₁` has cardinality `ℵ₁`. -/
theorem mk_eq_aleph_one_of_not_countable {α : Type u} (hα : #α = ℵ₁) {s : Set α}
    (hs : ¬ s.Countable) : #s = ℵ₁ := by
  refine le_antisymm (hα ▸ mk_set_le s) (aleph_one_le_iff.mpr ?_)
  rw [aleph0_lt_mk_iff]
  exact ⟨fun hc ↦ hs (countable_coe_iff.mp hc)⟩

/-- For lines of cardinality `ℵ₁`, GF6's `IsAleph1Dense` agrees with [MR] Definition 3.7. -/
theorem isAleph1Dense_iff_mr {L : Type u} [LinearOrder L] (hL : #L = ℵ₁) :
    Univ.IsAleph1Dense L ↔ martinez_ranero_wqo_aronszajn_lines_2011.IsAleph1Dense L := by
  constructor
  · intro h
    exact ⟨hL, h.noMinOrder, h.noMaxOrder, fun a b hab ↦
      mk_eq_aleph_one_of_not_countable hL (h.2.1 a b hab)⟩
  · intro h
    have hIoo : ∀ a b : L, a < b → ¬ (Ioo a b).Countable := fun a b hab ↦
      not_countable_of_mk_eq_aleph_one (h.mk_Ioo a b hab)
    refine ⟨?_, hIoo, fun b ↦ ?_, fun a ↦ ?_⟩
    · rw [← aleph0_lt_mk_iff, hL]
      exact aleph0_lt_aleph_one
    · obtain ⟨a, hab⟩ := h.noMin.exists_lt b
      exact fun hc ↦ hIoo a b hab (hc.mono Ioo_subset_Iio_self)
    · obtain ⟨b, hab⟩ := h.noMax.exists_gt a
      exact fun hc ↦ hIoo a b hab (hc.mono Ioo_subset_Ioi_self)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
