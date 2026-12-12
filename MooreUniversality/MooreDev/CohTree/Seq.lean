/-
Unit CTREE (gate GB1b), Moore 2009 "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/CohTree/PROGRESS.md`.
-/
module

public import MooreDev.Defs
public import Mathlib.Order.PartialSups

/-!
# Todorčević's coherent finite-to-one sequence (GB1b §2, D1; L1)

This file is a **copy** of the construction of `cohSeq` in the MR package,
`Papers/martinez_ranero_wqo_aronszajn_lines_2011/CountrymanExistence.lean`, l.92–226
(`exists_ladder`, `ladder`, `ladder_mono`, `ladder_lt`, `exists_le_ladder`, `cohSeq`,
`cohSeq_unfold`, `cohSeq_eq_of_lt`, `cohSeq_props`; authors of the original: Farzan Ahmed Hossain,
Apache 2.0). It had to be copied rather than imported: the package's `IsCoherentFiniteToOne` and
`cohSeq` are not `@[expose]`d and the helper lemmas are `private`, so a downstream module cannot
extract the two properties (F) and (Coh) (GB1b §4 "Lean-side caveat", referee report M5). The
mathematics is unchanged; only the names live in our namespace.

## Main declarations

* `CohTree.cohSeq`: the sequence `e : W → W → ℕ` on a well-order `W`.
* `CohTree.cohSeq_props`: (F) and (Coh) when every `Iio α` is countable.
* `CohTree.eSeq`: the sequence on `ω₁` (GB1b §3, "Throughout, e := cohSeq").
* `CohTree.eSeq_finite` (F) and `CohTree.eSeq_coh` (Coh) (GB1b §1.4).
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

namespace CohTree

open Set

section Construction

variable {W : Type v} [LinearOrder W]

/-- A monotone sequence below `α`, cofinal in `α` when `Iio α` is countable (copied from the MR
package, `CountrymanExistence.lean`, private `exists_ladder`). -/
theorem exists_ladder (α : W) :
    ∃ c : ℕ → W, Monotone c ∧ ((Iio α).Nonempty → ∀ k, c k < α) ∧
      ((Iio α).Countable → ∀ β < α, ∃ k, β ≤ c k) := by
  by_cases hne : (Iio α).Nonempty
  · by_cases hc : (Iio α).Countable
    · obtain ⟨f, hf⟩ := hc.exists_eq_range hne
      have hf' : ∀ k, f k < α := fun k ↦ by
        have : f k ∈ Iio α := hf ▸ mem_range_self k
        exact this
      refine ⟨partialSups f, (partialSups f).monotone, fun _ k ↦ ?_, fun _ β hβ ↦ ?_⟩
      · rw [partialSups_apply, Finset.sup'_lt_iff]
        exact fun j _ ↦ hf' j
      · have : β ∈ range f := hf ▸ hβ
        obtain ⟨k, rfl⟩ := this
        exact ⟨k, le_partialSups f k⟩
    · exact ⟨fun _ ↦ hne.some, monotone_const, fun _ _ ↦ hne.some_mem, fun h ↦ (hc h).elim⟩
  · refine ⟨fun _ ↦ α, monotone_const, fun h ↦ (hne h).elim, fun _ β hβ ↦ (hne ⟨β, hβ⟩).elim⟩

/-- The chosen ladder below `α` (copied from the MR package, private `ladder`). -/
noncomputable def ladder (α : W) : ℕ → W := Classical.choose (exists_ladder α)

theorem ladder_mono (α : W) : Monotone (ladder α) :=
  (Classical.choose_spec (exists_ladder α)).1

theorem ladder_lt {α : W} (h : (Iio α).Nonempty) (k : ℕ) : ladder α k < α :=
  (Classical.choose_spec (exists_ladder α)).2.1 h k

theorem exists_le_ladder {α : W} (h : (Iio α).Countable) {β : W} (hβ : β < α) :
    ∃ k, β ≤ ladder α k :=
  (Classical.choose_spec (exists_ladder α)).2.2 h β hβ

variable [WellFoundedLT W]

open scoped Classical in
/-- **Todorčević's coherent finite-to-one sequence** on a well-order `W` (copied from the MR
package, `cohSeq`): by well-founded recursion, for `ξ < ladder α k` with `k` least,
`cohSeq α ξ = max (cohSeq (ladder α k) ξ) k`; all other values are `0`. -/
noncomputable def cohSeq : W → W → ℕ :=
  WellFoundedLT.fix fun α IH ξ ↦
    if h : ∃ k, ξ < ladder α k then
      if hk : ladder α (Nat.find h) < α then max (IH _ hk ξ) (Nat.find h) else 0
    else 0

open scoped Classical in
theorem cohSeq_unfold (α ξ : W) : cohSeq α ξ =
    if h : ∃ k, ξ < ladder α k then
      if ladder α (Nat.find h) < α then max (cohSeq (ladder α (Nat.find h)) ξ) (Nat.find h)
      else 0
    else 0 := by
  unfold cohSeq
  exact congrFun (WellFoundedLT.fix_eq (motive := fun _ : W ↦ W → ℕ) _ α) ξ

/-- Below a rung of the ladder, `cohSeq α` is computed from an earlier (or the same) rung. -/
theorem cohSeq_eq_of_lt {α ξ : W} (hne : (Iio α).Nonempty) {k : ℕ}
    (h : ξ < ladder α k) :
    ∃ j ≤ k, ξ < ladder α j ∧ cohSeq α ξ = max (cohSeq (ladder α j) ξ) j := by
  classical
  have hex : ∃ k, ξ < ladder α k := ⟨k, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  rw [cohSeq_unfold, dite_eq_left_of_eq_true (eq_true hex),
    ite_eq_left_of_eq_true _ _ (eq_true (ladder_lt hne _))]

/-- The two properties (F) and (Coh) of `cohSeq`, by well-founded induction (copied from the MR
package, private `cohSeq_props`). -/
theorem cohSeq_props (hW : ∀ α : W, (Iio α).Countable) (α : W) :
    (∀ n, {ξ | ξ < α ∧ cohSeq α ξ ≤ n}.Finite) ∧
      ∀ β ≤ α, {ξ | ξ < β ∧ cohSeq β ξ ≠ cohSeq α ξ}.Finite := by
  induction α using WellFoundedLT.induction with
  | _ α IH =>
  by_cases hne : (Iio α).Nonempty
  swap
  · refine ⟨fun n ↦ (finite_empty).subset fun ξ hξ ↦ hne ⟨ξ, hξ.1⟩,
      fun β hβ ↦ (finite_empty).subset fun ξ hξ ↦ hne ⟨ξ, hξ.1.trans_le hβ⟩⟩
  -- Below each rung, `cohSeq α` agrees with the rung's sequence up to finitely many points.
  have hrung : ∀ k, {ξ | ξ < ladder α k ∧ cohSeq α ξ ≠ cohSeq (ladder α k) ξ}.Finite := by
    intro k
    refine (finite_iUnion fun j : Fin (k + 1) ↦
      ((IH (ladder α k) (ladder_lt hne k)).2 (ladder α j)
        (ladder_mono α (Nat.lt_succ_iff.mp j.2))).union
        ((IH (ladder α j) (ladder_lt hne j)).1 k)).subset ?_
    rintro ξ ⟨hξ, hne'⟩
    obtain ⟨j, hjk, hj, heq⟩ := cohSeq_eq_of_lt hne hξ
    refine mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hjk⟩, ?_⟩
    by_cases hc : cohSeq (ladder α j) ξ = cohSeq (ladder α k) ξ
    · refine Or.inr ⟨hj, ?_⟩
      rcases le_total (cohSeq (ladder α j) ξ) j with h | h
      · change cohSeq (ladder α j) ξ ≤ k
        omega
      · rw [max_eq_left h] at heq; exact absurd (heq.trans hc) hne'
    · exact Or.inl ⟨hj, hc⟩
  refine ⟨fun n ↦ ?_, fun β hβ ↦ ?_⟩
  · have hsub : ({ξ | ξ < α ∧ ∀ k, ladder α k ≤ ξ} : Set W).Subsingleton := by
      rintro x ⟨hx, hxL⟩ y ⟨hy, hyL⟩
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hy
        exact absurd (hxL k) (not_le.mpr (h.trans_le hk))
      · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hx
        exact absurd (hyL k) (not_le.mpr (h.trans_le hk))
    refine (hsub.finite.union (finite_iUnion fun j : Fin (n + 1) ↦
      (IH (ladder α j) (ladder_lt hne j)).1 n)).subset ?_
    rintro ξ ⟨hξ, hle⟩
    by_cases hc : ∃ k, ξ < ladder α k
    · obtain ⟨k, hk⟩ := hc
      obtain ⟨j, -, hj, heq⟩ := cohSeq_eq_of_lt hne hk
      have h1 := le_max_left (cohSeq (ladder α j) ξ) j
      have h2 := le_max_right (cohSeq (ladder α j) ξ) j
      refine Or.inr (mem_iUnion.mpr ⟨⟨j, by omega⟩, hj, show cohSeq (ladder α j) ξ ≤ n by omega⟩)
    · push Not at hc
      exact Or.inl ⟨hξ, hc⟩
  · rcases hβ.lt_or_eq with hβ | rfl
    · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hβ
      refine (((IH (ladder α k) (ladder_lt hne k)).2 β hk).union (hrung k)).subset ?_
      rintro ξ ⟨hξ, hne'⟩
      by_cases hc : cohSeq β ξ = cohSeq (ladder α k) ξ
      · exact Or.inr ⟨hξ.trans_le hk, fun h ↦ hne' (hc.trans h.symm)⟩
      · exact Or.inl ⟨hξ, hc⟩
    · exact (finite_empty).subset fun ξ hξ ↦ hξ.2 rfl

end Construction

/-! ### The sequence on `ω₁` -/

/-- The coherent finite-to-one sequence `e` on `ω₁` (GB1b §3: "Throughout, e := `cohSeq`"; D1).
`eSeq α` is read as a map on `Iio α`. -/
noncomputable def eSeq : Omega1.{u} → Omega1.{u} → ℕ :=
  cohSeq

/-- **(F)** (GB1b §1.4): `{ξ < α : e α ξ ≤ n}` is finite. -/
theorem eSeq_finite (α : Omega1.{u}) (n : ℕ) : {ξ | ξ < α ∧ eSeq α ξ ≤ n}.Finite :=
  (cohSeq_props Omega1.countable_Iio α).1 n

/-- **(Coh)** (GB1b §1.4): for `β ≤ α`, `{ξ < β : e β ξ ≠ e α ξ}` is finite. -/
theorem eSeq_coh {β α : Omega1.{u}} (h : β ≤ α) :
    {ξ | ξ < β ∧ eSeq β ξ ≠ eSeq α ξ}.Finite :=
  (cohSeq_props Omega1.countable_Iio α).2 β h

end CohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
