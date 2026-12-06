import AronszajnLines.Defs

/-!
# Abstract hypotheses on the base line `C` used in §4 of [MR] (milestones M4–M5)

The fine-structure theory of [MR] §4 (the hierarchy `𝒜^α`, the lines `D^±_α`, Lemma 4.7)
uses only a handful of properties of the fixed line `C` and of its reverse `C*`. We collect
them in the `Prop`-valued structures `IsBase` (properties of one "base" line `B ∈ {C, C*}`) and
`HypC` (both bases, plus the incomparability of `C` and `C*`).

Every field is a consequence of `MRHyp C` (`MRHyp.hypC` in `MRHyp.lean`); most of them are
ZFC facts about `ℵ₁`-dense Countryman lines, and the only set-theoretic input is the
`MA_ℵ₁` minimality of `C` (field `IsBase.minimal`, [MR] Fact 3.10) and `C × C ⪯ C`
([MR] Fact 3.11, derived from minimality). Working relative to `HypC` keeps the §4 files
independent of the heavy `MRHyp` import (see the build-hygiene note in `NOTES.md`).
-/

universe u

namespace AronszajnLines

open LOEmb Cardinal

/-- The properties of a *base line* `B` (one of `C`, `C*`) used in [MR] §4. -/
structure IsBase (B : Type u) [LinearOrder B] : Prop where
  /-- `B` is uncountable. -/
  uncountable : ¬ Countable B
  /-- `B` is densely ordered (`C` is `ℵ₁`-dense). -/
  dense : DenselyOrdered B
  /-- `ω₁ ⋠ B`. -/
  not_emb_omega1 : ¬ Emb Omega1.{u} B
  /-- `ω₁* ⋠ B`. -/
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ B
  /-- Every real-type suborder of `B` is countable. -/
  real : ∀ S : Set B, Emb S ℝ → S.Countable
  /-- `B × B ⪯ B` ([MR] Fact 3.11). -/
  square : Emb (B ×ₗ B) B
  /-- `ℕ ⪯ B`. -/
  nat : Emb ℕ B
  /-- Every countable order (in `Type u`) embeds into `B`. -/
  countable : ∀ (L : Type u) [LinearOrder L] [Countable L], Emb L B
  /-- Minimality ([MR] Fact 3.10, `MA_ℵ₁`): every uncountable `X ⪯ B` contains `B`. -/
  minimal : ∀ (X : Type u) [LinearOrder X], ¬ Countable X → Emb X B → Emb B X
  /-- `#B ≤ ℵ₁`, in the form of an injection into `ω₁`. -/
  inj : ∃ s : B → Omega1.{u}, Function.Injective s

/-- The hypotheses on `C` used in [MR] §4: both `C` and `C*` are base lines, and they are
incomparable. Derived from `MRHyp C` in `MRHyp.hypC`. -/
structure HypC (C : Type u) [LinearOrder C] : Prop where
  base : IsBase C
  base_dual : IsBase Cᵒᵈ
  not_emb_dual : ¬ Emb C Cᵒᵈ
  not_dual_emb : ¬ Emb Cᵒᵈ C

theorem IsBase.nonempty {B : Type u} [LinearOrder B] (h : IsBase B) : Nonempty B := by
  by_contra hne
  exact h.uncountable (by rw [not_nonempty_iff] at hne; infer_instance)

end AronszajnLines
