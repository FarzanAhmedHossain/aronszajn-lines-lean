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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank.Quot
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# [MR] Definition 4.2: the iterated condensation maps `c_α`

For a linear order `A` (and a fixed nonempty line `C`), `stage C A α` is the equivalence relation
"`y ∈ c_α(x)`" of [MR] Definition 4.2, defined by transfinite recursion on `α`:

* `stage 0 = ⊥` (equality: `c_0 = Id`);
* `stage (β + 1) = condSetoid C (stage β)`: `y ∈ c_{β+1}(x)` iff `c(c_β(x)) = c(c_β(y))`, i.e. iff
  `c_β(x) ∼ c_β(y)` in `A_β = A / stage β`;
* `stage α = ⨆ β < α, stage β` at limits (the union, since the stages increase).

(The successor step is guarded by `if IsConvexSetoid (stage β)`, which always holds,
`instIsConvexSetoidStage`.) `c C α x` is the class of `x` and `Aα C A α` the quotient
`A / stage α` with its induced order.

## Main declarations

- `stage`, `c`, `Aα`.
- `c_zero`, `mem_c_add_one`, `c_limit`: the three clauses of [MR] Definition 4.2.
- `stage_mono`, `c_mono`: `c_α(x) ⊆ c_β(x)` for `α ≤ β`.
- `c_ordConnected`: each `c_α(x)` is convex.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Definition 4.2.
-/

@[expose] public section

universe u w

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank

open Order

variable (C : Type u) [LinearOrder C] [Nonempty C] {A : Type u} [LinearOrder A]

/-- The successor step of [MR] Definition 4.2: one condensation step if `r` is convex (always
the case for the stages), and `r` itself otherwise. -/
noncomputable def succStep (r : Setoid A) : Setoid A :=
  open Classical in if h : IsConvexSetoid r then (haveI := h; condSetoid C r) else r

variable {C} in
theorem le_succStep (r : Setoid A) : r ≤ succStep C r := by
  unfold succStep
  split_ifs with h
  · exact le_condSetoid r
  · exact le_rfl

variable (A) in
/-- **The stages of [MR] Definition 4.2**: `stage C A α x y` means `y ∈ c_α(x)`. -/
noncomputable def stage (α : Ordinal.{w}) : Setoid A :=
  Ordinal.limitRecOn α ⊥ (fun _ r ↦ succStep C r) fun α _ IH ↦ ⨆ β : Set.Iio α, IH β.1 β.2

theorem stage_zero : stage C A 0 = ⊥ := Ordinal.limitRecOn_zero ..

theorem stage_add_one (α : Ordinal.{w}) : stage C A (α + 1) = succStep C (stage C A α) :=
  Ordinal.limitRecOn_add_one ..

theorem stage_limit {α : Ordinal.{w}} (hα : IsSuccLimit α) :
    stage C A α = ⨆ β : Set.Iio α, stage C A β.1 :=
  Ordinal.limitRecOn_limit _ _ _ _ hα

/-- The stages increase. -/
theorem stage_mono : Monotone (stage C A : Ordinal.{w} → Setoid A) := by
  suffices h : ∀ γ : Ordinal.{w}, ∀ β ≤ γ, stage C A β ≤ stage C A γ from fun β γ h' ↦ h γ β h'
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero => intro β hβ; rw [nonpos_iff_eq_zero.mp hβ]
  | add_one γ ih =>
    intro β hβ
    rcases hβ.lt_or_eq with hβ | rfl
    · rw [stage_add_one]
      exact (ih β (Order.lt_add_one_iff.mp hβ)).trans (le_succStep _)
    · exact le_rfl
  | limit γ hγ ih =>
    intro β hβ
    rcases hβ.lt_or_eq with hβ | rfl
    · rw [stage_limit C hγ]
      exact le_iSup_of_le (⟨β, hβ⟩ : Set.Iio γ) le_rfl
    · exact le_rfl

/-- Every stage is a convex setoid. -/
instance instIsConvexSetoidStage (α : Ordinal.{w}) : IsConvexSetoid (stage C A α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [stage_zero]
    exact ⟨fun x y z hxy hyz (h : x = z) ↦ le_antisymm hxy (h ▸ hyz)⟩
  | add_one β ih =>
    rw [stage_add_one, succStep, dite_eq_left_of_eq_true (eq_true ih)]
    infer_instance
  | limit γ hγ ih =>
    rw [stage_limit C hγ]
    have : Nonempty (Set.Iio γ) := ⟨⟨0, hγ.bot_lt⟩⟩
    exact isConvexSetoid_iSup_of_directed
      (Monotone.directed_le fun a b h ↦ stage_mono C h) fun β ↦ ih β.1 β.2

/-- At a limit, the stage is the union of the earlier stages. -/
theorem stage_limit_apply {α : Ordinal.{w}} (hα : IsSuccLimit α) {x y : A} :
    stage C A α x y ↔ ∃ β < α, stage C A β x y := by
  have : Nonempty (Set.Iio α) := ⟨⟨0, hα.bot_lt⟩⟩
  rw [stage_limit C hα, iSup_apply_of_directed (f := fun β : Set.Iio α ↦ stage C A β.1)
    (Monotone.directed_le fun a b h ↦ stage_mono C h)]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h⟩⟩

/-- At a successor, the stage is one condensation step of the previous stage. -/
theorem stage_add_one_eq (β : Ordinal.{w}) : stage C A (β + 1) = condSetoid C (stage C A β) := by
  rw [stage_add_one, succStep, dite_eq_left_of_eq_true (eq_true (instIsConvexSetoidStage C β))]

/-- **The condensation maps** of [MR] Definition 4.2: `c C α x = c_α(x)`, the class of `x` in
the `α`-th stage. -/
def c (α : Ordinal.{w}) (x : A) : Set A := {y | stage C A α x y}

variable (A) in
/-- The `α`-th condensation `A_α = {c_α(x) : x ∈ A}` of [MR] Definition 4.2, as the quotient
of `A` by `stage C A α`, with the induced linear order. -/
abbrev Aα (α : Ordinal.{w}) : Type u := Quotient (stage C A α)

/-- [MR] Definition 4.2 (1): `c_0 = Id`, i.e. `c_0(x) = {x}`. -/
theorem c_zero (x : A) : c C (0 : Ordinal.{w}) x = {x} := by
  ext y
  change stage C A 0 x y ↔ y = x
  rw [stage_zero, Setoid.bot_def]
  exact eq_comm

/-- [MR] Definition 4.2 (2): `y ∈ c_{β+1}(x)` iff `c(c_β(x)) = c(c_β(y))`, i.e. iff the points
`c_β(x)` and `c_β(y)` of `A_β` are related by `∼`. -/
theorem mem_c_add_one (β : Ordinal.{w}) (x y : A) :
    y ∈ c C (β + 1) x ↔
      condRel C (Aα C A β) (Quotient.mk (stage C A β) x) (Quotient.mk (stage C A β) y) := by
  change stage C A (β + 1) x y ↔ _
  rw [stage_add_one_eq]
  rfl

/-- [MR] Definition 4.2 (3): at a limit `α`, `c_α(x) = ⋃_{β<α} c_β(x)`. -/
theorem c_limit {α : Ordinal.{w}} (hα : IsSuccLimit α) (x : A) :
    c C α x = ⋃ β < α, c C β x := by
  ext y
  simp only [Set.mem_iUnion, exists_prop]
  exact stage_limit_apply C hα

/-- `c_α(x) ⊆ c_β(x)` for `α ≤ β` (proof of [MR] Theorem 4.3, first sentence). -/
theorem c_mono {α β : Ordinal.{w}} (h : α ≤ β) (x : A) : c C α x ⊆ c C β x :=
  fun _ hy ↦ stage_mono C h hy

/-- `x ∈ c_α(x)`. -/
theorem mem_c_self (α : Ordinal.{w}) (x : A) : x ∈ c C α x := (stage C A α).refl x

/-- `c_α(x) = c_α(y)` iff `y ∈ c_α(x)`. -/
theorem c_eq_c_iff {α : Ordinal.{w}} {x y : A} : c C α x = c C α y ↔ y ∈ c C α x := by
  refine ⟨fun h ↦ h ▸ mem_c_self C α y, fun h ↦ ?_⟩
  ext z
  exact ⟨fun hz ↦ (stage C A α).trans ((stage C A α).symm h) hz,
    fun hz ↦ (stage C A α).trans h hz⟩

/-- Each `c_α(x)` is convex. -/
theorem c_ordConnected (α : Ordinal.{w}) (x : A) : (c C α x).OrdConnected := by
  refine ⟨fun a ha b hb m hm ↦ ?_⟩
  have hab : stage C A α a b := (stage C A α).trans ((stage C A α).symm ha) hb
  exact (stage C A α).trans ha
    ((instIsConvexSetoidStage C α).convex a m b hm.1 hm.2 hab)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank
