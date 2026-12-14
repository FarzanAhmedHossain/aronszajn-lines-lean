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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank.Stages
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Thm45

/-!
# [MR] Theorem 4.3: the condensation process stops below `ω₂`; the C-rank

[MR] Theorem 4.3: for `A ∈ 𝒜_F` there is `α < ω₂` with `c_β(x) = c_α(x)` for all `x ∈ A` and all
`β ≥ α`; the least such `α` is the **C-rank** of `A`.

The proof is pure ZFC and uses only `#A ≤ ℵ₁` (`exists_c_stable`):

* (a) if `stage (α + 1) = stage α`, then `stage β = stage α` for every `β ≥ α`
  (`stage_eq_of_add_one_eq`; at limits use monotonicity);
* (b) otherwise, choosing for every `α < ω₂` a pair in `stage (α + 1) \ stage α` gives an
  injection of `ω₂` into `A × A` (by monotonicity of the stages), contradicting
  `#(A × A) ≤ ℵ₁`.

This is the paper's argument ("Note that `c_α(x) ⊆ c_β(x)` for `α ≤ β`. Since `A` has size `ℵ₁`
this process must stop for some ordinal less than `ω₂`.").

**Not formalized.** The paper's proof goes on to assert that "the condensation of an A-line is
itself an A-line" and draws consequences for `A_α` at the C-rank. This is not part of the statement
of Theorem 4.3 and is not formalized here: with Aronszajn lines read as uncountable (README.md,
notes 6 and 15), it fails when the condensation has only countably many classes (for example for
`A = C`, whose first condensation has a single class). Later uses of the C-rank ([MR]
Theorem 4.5) are not formalized here either; the package proves a repaired Theorem 4.5 by a
different route (`Thm45.lean`).

## Main declarations

- `stage_eq_of_add_one_eq`, `exists_stage_stable`, `exists_c_stable` (general form, `#A ≤ ℵ₁`).
- `theorem_4_3`: [MR] Theorem 4.3 for fragmented Aronszajn lines.
- `cRank`, `cRank_le`, `c_cRank`, `cRank_lt_omega2`, `cRank_lt_omega2_of_isFragmented`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 4.3.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank

open Cardinal Ordinal Order

variable (C : Type u) [LinearOrder C] [Nonempty C] {A : Type u} [LinearOrder A]

/-- Equality of all classes at two stages is equality of the stages. -/
theorem forall_c_eq_iff {α β : Ordinal.{u}} :
    (∀ x : A, c C β x = c C α x) ↔ stage C A β = stage C A α := by
  refine ⟨fun h ↦ Setoid.ext fun x y ↦ ?_, fun h x ↦ ?_⟩
  · exact Set.ext_iff.mp (h x) y
  · unfold c
    rw [h]

/-- **Step (a)**: once a successor step changes nothing, the stages are constant from then on. -/
theorem stage_eq_of_add_one_eq {α : Ordinal.{u}} (h : stage C A (α + 1) = stage C A α)
    {β : Ordinal.{u}} (hαβ : α ≤ β) : stage C A β = stage C A α := by
  refine le_antisymm ?_ (stage_mono C hαβ)
  induction β using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hαβ]
  | add_one β ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · have hle := Order.lt_add_one_iff.mp hlt
      rw [stage_add_one, le_antisymm (ih hle) (stage_mono C hle), ← stage_add_one, h]
    · exact le_rfl
  | limit β hβ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [stage_limit C hβ]
      refine iSup_le fun γ ↦ (stage_mono C (le_max_left γ.1 α)).trans ?_
      exact ih _ (max_lt γ.2 hlt) (le_max_right _ _)
    · exact le_rfl

omit [LinearOrder A] in
/-- `#(A × A) ≤ ℵ₁` when `#A ≤ ℵ₁`. -/
theorem mk_prod_le_aleph_one (hA : #A ≤ ℵ₁) : #(A × A) ≤ ℵ₁ := by
  rw [mk_prod, Cardinal.lift_id]
  exact (mul_le_mul' hA hA).trans (mul_eq_self (aleph0_le_aleph 1)).le

/-- **Step (b)**: for `#A ≤ ℵ₁`, some successor step below `ω₂` changes nothing. -/
theorem exists_stage_stable (hA : #A ≤ ℵ₁) :
    ∃ α < (ω_ 2 : Ordinal.{u}), stage C A (α + 1) = stage C A α := by
  by_contra H
  push Not at H
  have hpair : ∀ α : Set.Iio (ω_ 2 : Ordinal.{u}),
      ∃ p : A × A, stage C A (α.1 + 1) p.1 p.2 ∧ ¬ stage C A α.1 p.1 p.2 := by
    intro α
    have hne := H α.1 α.2
    have hnle : ¬ stage C A (α.1 + 1) ≤ stage C A α.1 := fun hle ↦
      hne (le_antisymm hle (stage_mono C (le_self_add)))
    rw [Setoid.le_def] at hnle
    push Not at hnle
    obtain ⟨x, y, h₁, h₂⟩ := hnle
    exact ⟨(x, y), h₁, h₂⟩
  choose p hp using hpair
  have hinj : Function.Injective p := by
    have key : ∀ α α' : Set.Iio (ω_ 2 : Ordinal.{u}), α.1 < α'.1 → p α ≠ p α' := by
      intro α α' hlt heq
      have h1 := stage_mono C (Order.add_one_le_iff.mpr hlt) (hp α).1
      rw [heq] at h1
      exact (hp α').2 h1
    intro α α' heq
    rcases lt_trichotomy α.1 α'.1 with hlt | heq' | hlt
    · exact absurd heq (key α α' hlt)
    · exact Subtype.ext heq'
    · exact absurd heq.symm (key α' α hlt)
  have hcard := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_le] at hcard
  have hlt := card_le_aleph_one_iff_lt_omega2.mp (hcard.trans (mk_prod_le_aleph_one hA))
  exact lt_irrefl _ hlt

/-- **[MR] Theorem 4.3, general form** (ZFC): if `#A ≤ ℵ₁`, there is `α < ω₂` such that
`c_β(x) = c_α(x)` for all `x ∈ A` and all `β ≥ α`. -/
theorem exists_c_stable (hA : #A ≤ ℵ₁) :
    ∃ α < (ω_ 2 : Ordinal.{u}), ∀ β ≥ α, ∀ x : A, c C β x = c C α x := by
  obtain ⟨α, hα, h⟩ := exists_stage_stable C hA
  exact ⟨α, hα, fun β hβ ↦ (forall_c_eq_iff C).mpr (stage_eq_of_add_one_eq C h hβ)⟩

/-- **[MR] Theorem 4.3.** Let `A ∈ 𝒜_F` (a fragmented Aronszajn line). Then there is an ordinal
`α < ω₂` such that `c_β(x) = c_α(x)` for all `x ∈ A` and `β ≥ α`.

(The paper's proof also asserts that condensations of A-lines are A-lines; that claim is not part
of this statement and is not formalized, see the module docstring.) -/
theorem theorem_4_3 (hA : IsFragmented C A) :
    ∃ α < (ω_ 2 : Ordinal.{u}), ∀ β ≥ α, ∀ x : A, c C β x = c C α x :=
  exists_c_stable C (IsAronszajnLine.mk_eq_aleph_one hA.1).le

variable (A) in
/-- **The C-rank** ([MR] Theorem 4.3): the least `α` such that `c_β(x) = c_α(x)` for all `x ∈ A`
and all `β ≥ α`. (`sInf ∅ = 0`; the set is nonempty when `#A ≤ ℵ₁`, `c_cRank`.) -/
noncomputable def cRank : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | ∀ β ≥ α, ∀ x : A, c C β x = c C α x}

/-- The C-rank is below every stabilization point. -/
theorem cRank_le {α : Ordinal.{u}} (h : ∀ β ≥ α, ∀ x : A, c C β x = c C α x) :
    cRank C A ≤ α :=
  csInf_le' h

/-- The C-rank is itself a stabilization point (for `#A ≤ ℵ₁`); with `cRank_le`, it is the least
one. -/
theorem c_cRank (hA : #A ≤ ℵ₁) : ∀ β ≥ cRank C A, ∀ x : A, c C β x = c C (cRank C A) x := by
  obtain ⟨α, -, h⟩ := exists_c_stable C hA
  exact csInf_mem (s := {α : Ordinal.{u} | ∀ β ≥ α, ∀ x : A, c C β x = c C α x}) ⟨α, h⟩

/-- The C-rank is `< ω₂` (for `#A ≤ ℵ₁`). -/
theorem cRank_lt_omega2 (hA : #A ≤ ℵ₁) : cRank C A < ω_ 2 := by
  obtain ⟨α, hα, h⟩ := exists_c_stable C hA
  exact (cRank_le C h).trans_lt hα

/-- The C-rank of a fragmented Aronszajn line is `< ω₂` ([MR] Theorem 4.3). -/
theorem cRank_lt_omega2_of_isFragmented (hA : IsFragmented C A) : cRank C A < ω_ 2 :=
  cRank_lt_omega2 C (IsAronszajnLine.mk_eq_aleph_one hA.1).le

/-- The C-rank of a fragmented Aronszajn line is a stabilization point ([MR] Theorem 4.3). -/
theorem c_cRank_of_isFragmented (hA : IsFragmented C A) :
    ∀ β ≥ cRank C A, ∀ x : A, c C β x = c C (cRank C A) x :=
  c_cRank C (IsAronszajnLine.mk_eq_aleph_one hA.1).le

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank
