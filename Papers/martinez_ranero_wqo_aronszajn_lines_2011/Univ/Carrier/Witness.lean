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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Levels

/-!
# Carrier B4-Z, part 19: witness functions (elementarity for one formula)

G3 §5.1: "Every 'elementarity' step in §3 is one closure property in this list." In the ledger
(G3 §3.7) most elementarity steps have one form: the parameters `x⃗` lie in the model `M`, some `y`
in the ambient level satisfies `R(x⃗, y)`, hence some `y ∈ M` does (EL-1 `w_D`, EL-2 `w_refl2`,
EL-5 `w_refl`, EL-6 `w_α`, EL-9 `w_ns`, EL-12 `w_ns2`, EL-14 `w_Z`, EL-24 `w_choice`, ...). For a
relation `R` and a set `S` (the level), the **witness function** chooses a witness in `S` (`∅` if
there is none). Closure of `M` under it is this one instance of the Tarski–Vaught criterion.

* `witIn S R l` and `skWit S R` for relations `R` of a list of parameters; `wit1`, `skWit1` and
  `wit2`, `skWit2` for one or two parameters.
* `Closed.exists_mem_of_exists` (and `exists_mem_of_exists₁`, `exists_mem_of_exists₂`): a witness
  in `S` gives a witness in `M ∩ S`. `Closed.forall_of_forall_mem`: the universal form.
* `closed_skWit` (and `closed_skWit1`, `closed_skWit2`): the witness function maps `S` into `S`
  when `∅ ∈ S`. So it may be put into the `H(κ)`-bounded witness list of a level
  (`closed_skWit_hereditarilyLt`), and traces `M ∩ H(κ)` stay closed under it
  (`Closed.inter_of_bounded`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

variable {S M : Set ZFSet.{u}}

/-! ### Relations of a list of parameters -/

section List

variable {R : List ZFSet.{u} → ZFSet.{u} → Prop} {l : List ZFSet.{u}}

open scoped Classical in
/-- The **witness function** of `R` in `S`: some `y ∈ S` with `R l y`, if there is one (`∅`
otherwise). -/
noncomputable def witIn (S : Set ZFSet.{u}) (R : List ZFSet.{u} → ZFSet.{u} → Prop)
    (l : List ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ y ∈ S, R l y then h.choose else ∅

theorem witIn_spec (h : ∃ y ∈ S, R l y) : witIn S R l ∈ S ∧ R l (witIn S R l) := by
  simp only [witIn, h, ↓reduceDIte]
  exact h.choose_spec

/-- The witness function of `R` in `S` as a Skolem family (G3 §5.1, "choice functions"). -/
noncomputable def skWit (S : Set ZFSet.{u}) (R : List ZFSet.{u} → ZFSet.{u} → Prop) :
    Skolem.{u} :=
  skList (witIn S R)

/-- **Elementarity for one formula.** If `M` is closed under the witness function of `R` in `S` and
the parameters lie in `M`, a witness in `S` gives a witness in `M ∩ S`. -/
theorem Closed.exists_mem_of_exists (hM : Closed (skWit S R) M) (hl : ∀ x ∈ l, x ∈ M)
    (h : ∃ y ∈ S, R l y) : ∃ y ∈ M, y ∈ S ∧ R l y :=
  ⟨witIn S R l, closed_skList.mp hM l hl, witIn_spec h⟩

/-- **Elementarity for one formula, universal form.** If `M` is closed under the witness function
of `¬R` in `S`, the parameters lie in `M` and `R l y` holds for all `y ∈ M ∩ S`, then it holds for
all `y ∈ S`. -/
theorem Closed.forall_of_forall_mem (hM : Closed (skWit S fun l y ↦ ¬R l y) M)
    (hl : ∀ x ∈ l, x ∈ M) (h : ∀ y ∈ M, y ∈ S → R l y) : ∀ y ∈ S, R l y := by
  intro y hyS
  by_contra hy
  obtain ⟨y', hy'M, hy'S, hy'⟩ := hM.exists_mem_of_exists hl ⟨y, hyS, hy⟩
  exact hy' (h y' hy'M hy'S)

/-- The witness function of `R` in `S` maps `S` into `S` if `∅ ∈ S`. -/
theorem closed_skWit (hempty : (∅ : ZFSet.{u}) ∈ S) : Closed (skWit S R) S := by
  refine closed_skList.mpr fun l _ ↦ ?_
  by_cases h : ∃ y ∈ S, R l y
  · exact (witIn_spec h).1
  · simp only [witIn, h, ↓reduceDIte]
    exact hempty

/-- Witness functions in `H(κ)` (`κ ≥ ℵ₀`) are `H(κ)`-bounded: they may be put into the witness
list of the level `κ`. -/
theorem closed_skWit_hereditarilyLt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Closed (skWit (H_ κ : Set ZFSet.{u}) R) (H_ κ : Set ZFSet.{u}) :=
  closed_skWit (empty_mem_hereditarilyLt hκ)

end List

/-! ### One parameter -/

section One

variable {R : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}

open scoped Classical in
/-- The witness function of a binary relation `R` in `S`: some `y ∈ S` with `R x y`, if there is
one (`∅` otherwise). -/
noncomputable def wit1 (S : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    ZFSet.{u} :=
  if h : ∃ y ∈ S, R x y then h.choose else ∅

theorem wit1_spec (h : ∃ y ∈ S, R x y) : wit1 S R x ∈ S ∧ R x (wit1 S R x) := by
  simp only [wit1, h, ↓reduceDIte]
  exact h.choose_spec

/-- `wit1 S R` as a Skolem family. -/
noncomputable def skWit1 (S : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) : Skolem.{u} :=
  skFn1 (wit1 S R)

/-- **Elementarity for one formula with one parameter.** -/
theorem Closed.exists_mem_of_exists₁ (hM : Closed (skWit1 S R) M) (hx : x ∈ M)
    (h : ∃ y ∈ S, R x y) : ∃ y ∈ M, y ∈ S ∧ R x y :=
  ⟨wit1 S R x, closed_skFn1.mp hM x hx, wit1_spec h⟩

theorem closed_skWit1 (hempty : (∅ : ZFSet.{u}) ∈ S) : Closed (skWit1 S R) S := by
  refine closed_skFn1.mpr fun x _ ↦ ?_
  by_cases h : ∃ y ∈ S, R x y
  · exact (wit1_spec h).1
  · simp only [wit1, h, ↓reduceDIte]
    exact hempty

end One

/-! ### Two parameters -/

section Two

variable {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {x z : ZFSet.{u}}

open scoped Classical in
/-- The witness function of a ternary relation `R` in `S`: some `y ∈ S` with `R x z y`, if there
is one (`∅` otherwise). -/
noncomputable def wit2 (S : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (x z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ y ∈ S, R x z y then h.choose else ∅

theorem wit2_spec (h : ∃ y ∈ S, R x z y) : wit2 S R x z ∈ S ∧ R x z (wit2 S R x z) := by
  simp only [wit2, h, ↓reduceDIte]
  exact h.choose_spec

/-- `wit2 S R` as a Skolem family. -/
noncomputable def skWit2 (S : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) :
    Skolem.{u} :=
  skFn2 (wit2 S R)

/-- **Elementarity for one formula with two parameters.** -/
theorem Closed.exists_mem_of_exists₂ (hM : Closed (skWit2 S R) M) (hx : x ∈ M) (hz : z ∈ M)
    (h : ∃ y ∈ S, R x z y) : ∃ y ∈ M, y ∈ S ∧ R x z y :=
  ⟨wit2 S R x z, closed_skFn2.mp hM x hx z hz, wit2_spec h⟩

theorem closed_skWit2 (hempty : (∅ : ZFSet.{u}) ∈ S) : Closed (skWit2 S R) S := by
  refine closed_skFn2.mpr fun x _ z _ ↦ ?_
  by_cases h : ∃ y ∈ S, R x z y
  · exact (wit2_spec h).1
  · simp only [wit2, h, ↓reduceDIte]
    exact hempty

end Two

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
