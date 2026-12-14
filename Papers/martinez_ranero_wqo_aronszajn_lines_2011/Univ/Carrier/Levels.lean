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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Hull
public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily

/-!
# Carrier B4-Z, part 5: the levels `H(ℵ₂) ⊆ H(θ₁) ⊆ H(θ₂) ⊆ H(λ)`

G3 §5.2 (C1) asks for levels `H_ℵ₂ ⊆ H_θ₁ ⊆ H_θ₂ ⊆ H_λ`, each transitive and closed under small
subsets. On the ZFSet carrier these are PaperLib's `H_ κ` (`ZFSet.hereditarilyLt`).

* General regular uncountable `κ`: `mem_hereditarilyLt_of_subset_of_card_lt` (small-subset closure,
  (C1)), `mem_hereditarilyLt_of_countable`, `code_mem_hereditarilyLt` (countable subsets are
  members; this is what makes `∈`-chains of side models possible), `toZFSet_mem_hereditarilyLt`,
  `delta_lt_ord_of_mem_hereditarilyLt`, `isBasic_hereditarilyLt` (every level is closed under the
  basic witness list), and traces: `IsBasic.inter_hereditarilyLt` (G3 Z4(b)),
  `IsBasic.subset_inter_of_mem_inter` and `IsBasic.delta_lt_delta_inter` (G3 Z4(c)).
* The cardinals of G3 §1.1: `theta1 = (2^ℵ₁)⁺`, `theta2 = (2^{2^ℵ₁})⁺`, `lam = (2^{2^{2^ℵ₁}})⁺`,
  their regularity, the nesting of the levels, their sizes (`card_hereditarilyLt_aleph_two` etc.),
  and the size facts of G3 Z4(e): every subset of `H(ℵ₂)` lies in `H(θ₁)`
  (`mem_theta1_of_subset_aleph_two`), every subset of `H(θ₁)` lies in `H(θ₂)`, every subset of
  `H(θ₂)` lies in `H(λ)`; in particular `H(ℵ₂) ∈ H(θ₁)`, `H(θ₁) ∈ H(θ₂)`, `H(θ₂) ∈ H(λ)`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Ordinal ZFSet

/-! ### General levels -/

section General

variable {κ : Cardinal.{u}}

/-- A ZFSet with countably many members has `card ≤ ℵ₀`. -/
theorem card_le_aleph0_of_countable {x : ZFSet.{u}} (hc : (x : Set ZFSet.{u}).Countable) :
    x.card ≤ ℵ₀ := by
  have h : #x ≤ ℵ₀ := hc.le_aleph0
  rwa [cardinalMk_coe_sort, lift_le_aleph0] at h

/-- **G3 §5.2 (C1), small-subset closure.** For regular `κ`, a set `x ⊆ H_κ` with fewer than `κ`
members lies in `H_κ`. -/
theorem mem_hereditarilyLt_of_subset_of_card_lt (hκ : κ.IsRegular) {x : ZFSet.{u}}
    (hx : x ⊆ H_ κ) (hcard : x.card < κ) : x ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff_hereditarily hκ, hereditarily_iff]
  exact ⟨hcard, fun _ hy ↦ (mem_hereditarilyLt_iff_hereditarily hκ).mp (hx hy)⟩

/-- Countable subsets of `H_κ` are members of `H_κ` (`κ` regular uncountable). -/
theorem mem_hereditarilyLt_of_countable (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) {x : ZFSet.{u}}
    (hx : x ⊆ H_ κ) (hc : (x : Set ZFSet.{u}).Countable) : x ∈ H_ κ :=
  mem_hereditarilyLt_of_subset_of_card_lt hκ hx ((card_le_aleph0_of_countable hc).trans_lt h1)

/-- The code of a countable subset of `H_κ` is a member of `H_κ` (`κ` regular uncountable). For
`κ = θ₁` this is what makes `∈`-chains of side models possible (G3 §5.2 (C1)). -/
theorem code_mem_hereditarilyLt (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    {a : Set.CountableSubset ZFSet.{u}} (ha : (a : Set ZFSet.{u}) ⊆ H_ κ) : code a ∈ H_ κ :=
  mem_hereditarilyLt_of_countable hκ h1 (fun _ hy ↦ ha (mem_code.mp hy)) (countable_coe_code a)

/-- Ordinals below `κ` lie in `H_κ`. -/
theorem toZFSet_mem_hereditarilyLt {α : Ordinal.{u}} (hα : α < κ.ord) : α.toZFSet ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff, (isOrdinal_toZFSet α).isTransitive.transitiveClosure_eq,
    card_toZFSet]
  exact lt_ord.mp hα

/-- `δ_x < κ` for every `x ∈ H_κ`. -/
theorem delta_lt_ord_of_mem_hereditarilyLt {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    delta (x : Set ZFSet.{u}) < κ.ord := by
  by_contra! H
  have hinj : Function.Injective fun α : Set.Iio κ.ord ↦
      (⟨α.1.toZFSet, toZFSet_mem_of_lt_delta (α.2.trans_le H)⟩ : x) := fun α β hαβ ↦
    Subtype.ext (toZFSet_injective (congrArg Subtype.val hαβ))
  have hle := Cardinal.mk_le_of_injective hinj
  rw [cardinalMk_Iio, card_ord, cardinalMk_coe_sort, Cardinal.lift_le] at hle
  exact absurd (card_lt_of_mem_hereditarilyLt hx) (not_lt.mpr hle)

/-- **Every level is closed under the basic witness list** (`κ` regular uncountable). -/
theorem isBasic_hereditarilyLt (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    IsBasic (H_ κ : Set ZFSet.{u}) where
  subset_of_mem _ hx _ _ hy := (isTransitive_hereditarilyLt κ).mem_trans hy hx
  code_ofList_mem l hl :=
    code_mem_hereditarilyLt hκ h1 fun y hy ↦ hl y (Set.CountableSubset.mem_ofList_iff.mp hy)
  sUnion_mem _ hx := sUnion_mem_hereditarilyLt hx
  inter_mem _ hx _ _ := inter_mem_hereditarilyLt hx
  omega0_mem := toZFSet_mem_hereditarilyLt (lt_ord.mpr (by rwa [card_omega0]))
  delta_mem _ hx := toZFSet_mem_hereditarilyLt (delta_lt_ord_of_mem_hereditarilyLt hx)

/-- `ω₁ ≤ κ` as ordinals, for uncountable `κ`. -/
theorem omega_one_le_ord (h1 : ℵ₀ < κ) : ω₁ ≤ κ.ord := by
  rw [← ord_aleph]
  exact ord_le_ord.mpr (aleph_one_le_iff.mpr h1)

/-- Countable ordinals lie in every uncountable level. -/
theorem toZFSet_mem_hereditarilyLt_of_lt_omega_one (h1 : ℵ₀ < κ) {α : Ordinal.{u}}
    (hα : α < ω₁) : α.toZFSet ∈ H_ κ :=
  toZFSet_mem_hereditarilyLt (hα.trans_le (omega_one_le_ord h1))

/-- **G3 Z4(b).** The trace `M ∩ H_κ` of a basic-closed set at a regular uncountable level is
basic-closed. -/
theorem IsBasic.inter_hereditarilyLt {M : Set ZFSet.{u}} (hM : IsBasic M) (hκ : κ.IsRegular)
    (h1 : ℵ₀ < κ) : IsBasic (M ∩ (H_ κ : Set ZFSet.{u})) :=
  closed_basic_iff.mp
    ((closed_basic_iff.mpr hM).inter (closed_basic_iff.mpr (isBasic_hereditarilyLt hκ h1)))

/-- **G3 Z4(c), first part.** If `M″` is basic-closed, `N′ = M″ ∩ H_κ`, and `N ∈ N′` is countable,
then `N ⊆ N′`. -/
theorem IsBasic.subset_inter_of_mem_inter {M : Set ZFSet.{u}} (hM : IsBasic M) {N : ZFSet.{u}}
    (hN : N ∈ M ∩ (H_ κ : Set ZFSet.{u})) (hNc : (N : Set ZFSet.{u}).Countable) :
    (N : Set ZFSet.{u}) ⊆ M ∩ (H_ κ : Set ZFSet.{u}) := fun _ hy ↦
  ⟨hM.subset_of_mem N hN.1 hNc hy, (isTransitive_hereditarilyLt κ).mem_trans hy hN.2⟩

/-- **G3 Z4(c), heights.** If `M″` is countable and basic-closed, `N′ = M″ ∩ H_κ` (`κ` regular
uncountable) and `N ∈ N′` is countable, then `δ_N < δ_{N′}`. -/
theorem IsBasic.delta_lt_delta_inter {M : Set ZFSet.{u}} (hM : IsBasic M) (hMc : M.Countable)
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) {N : ZFSet.{u}} (hN : N ∈ M ∩ (H_ κ : Set ZFSet.{u}))
    (hNc : (N : Set ZFSet.{u}).Countable) :
    delta (N : Set ZFSet.{u}) < delta (M ∩ (H_ κ : Set ZFSet.{u})) :=
  (hM.inter_hereditarilyLt hκ h1).delta_lt_delta_of_mem (hMc.mono Set.inter_subset_left) hN hNc

end General

/-! ### The cardinals of G3 §1.1 -/

section Cardinals

/-- `2^ℵ₁`. -/
noncomputable abbrev twoPow1 : Cardinal.{u} :=
  (2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u})

/-- `2^{2^ℵ₁}`. -/
noncomputable abbrev twoPow2 : Cardinal.{u} :=
  (2 : Cardinal.{u}) ^ (twoPow1 : Cardinal.{u})

/-- `2^{2^{2^ℵ₁}}`. -/
noncomputable abbrev twoPow3 : Cardinal.{u} :=
  (2 : Cardinal.{u}) ^ (twoPow2 : Cardinal.{u})

/-- `θ₁ = (2^ℵ₁)⁺` (G3 §1.1). -/
noncomputable def theta1 : Cardinal.{u} :=
  Order.succ twoPow1

/-- `θ₂ = (2^{2^ℵ₁})⁺` (G3 §1.1). -/
noncomputable def theta2 : Cardinal.{u} :=
  Order.succ twoPow2

/-- `λ = (2^{2^{2^ℵ₁}})⁺` (G3 §1.1). -/
noncomputable def lam : Cardinal.{u} :=
  Order.succ twoPow3

theorem aleph0_le_two_power {c : Cardinal.{u}} (h : ℵ₀ ≤ c) : ℵ₀ ≤ 2 ^ c :=
  h.trans (cantor c).le

theorem aleph0_le_twoPow1 : ℵ₀ ≤ (twoPow1 : Cardinal.{u}) :=
  aleph0_le_two_power (aleph0_le_aleph 1)

theorem aleph0_le_twoPow2 : ℵ₀ ≤ (twoPow2 : Cardinal.{u}) :=
  aleph0_le_two_power aleph0_le_twoPow1

theorem aleph0_le_twoPow3 : ℵ₀ ≤ (twoPow3 : Cardinal.{u}) :=
  aleph0_le_two_power aleph0_le_twoPow2

theorem aleph_two_eq_succ : aleph 2 = Order.succ (ℵ₁ : Cardinal.{u}) := by
  rw [succ_aleph, one_add_one_eq_two]

theorem isRegular_aleph_two : (aleph 2 : Cardinal.{u}).IsRegular := by
  rw [aleph_two_eq_succ]
  exact isRegular_succ (aleph0_le_aleph 1)

theorem aleph0_lt_aleph_two : ℵ₀ < (aleph 2 : Cardinal.{u}) :=
  aleph0_lt_aleph_one.trans (aleph_lt_aleph.mpr one_lt_two)

theorem isRegular_theta1 : (theta1 : Cardinal.{u}).IsRegular :=
  isRegular_succ aleph0_le_twoPow1

theorem isRegular_theta2 : (theta2 : Cardinal.{u}).IsRegular :=
  isRegular_succ aleph0_le_twoPow2

theorem isRegular_lam : (lam : Cardinal.{u}).IsRegular :=
  isRegular_succ aleph0_le_twoPow3

theorem aleph_two_le_twoPow1 : aleph 2 ≤ (twoPow1 : Cardinal.{u}) := by
  rw [aleph_two_eq_succ, Order.succ_le_iff]
  exact cantor _

theorem aleph_two_lt_theta1 : aleph 2 < (theta1 : Cardinal.{u}) :=
  aleph_two_le_twoPow1.trans_lt (Order.lt_succ _)

theorem theta1_le_theta2 : (theta1 : Cardinal.{u}) ≤ theta2 :=
  Order.succ_le_succ (cantor _).le

theorem theta2_le_lam : (theta2 : Cardinal.{u}) ≤ lam :=
  Order.succ_le_succ (cantor _).le

theorem aleph0_lt_theta1 : ℵ₀ < (theta1 : Cardinal.{u}) :=
  aleph0_lt_aleph_two.trans aleph_two_lt_theta1

theorem aleph0_lt_theta2 : ℵ₀ < (theta2 : Cardinal.{u}) :=
  aleph0_lt_theta1.trans_le theta1_le_theta2

theorem aleph0_lt_lam : ℵ₀ < (lam : Cardinal.{u}) :=
  aleph0_lt_theta2.trans_le theta2_le_lam

/-- The levels are nested (G3 §5.2 (C1)). -/
theorem hereditarilyLt_aleph_two_subset_theta1 : H_ (aleph 2 : Cardinal.{u}) ⊆ H_ theta1 :=
  hereditarilyLt_mono aleph_two_lt_theta1.le

theorem hereditarilyLt_theta1_subset_theta2 : H_ (theta1 : Cardinal.{u}) ⊆ H_ theta2 :=
  hereditarilyLt_mono theta1_le_theta2

theorem hereditarilyLt_theta2_subset_lam : H_ (theta2 : Cardinal.{u}) ⊆ H_ lam :=
  hereditarilyLt_mono theta2_le_lam

/-- `|H(ℵ₂)| = 2^ℵ₁`. -/
theorem card_hereditarilyLt_aleph_two : (H_ (aleph 2 : Cardinal.{u})).card = twoPow1 := by
  rw [aleph_two_eq_succ]
  exact card_hereditarilyLt_succ (aleph0_le_aleph 1)

/-- `|H(θ₁)| = 2^{2^ℵ₁}`. -/
theorem card_hereditarilyLt_theta1 : (H_ (theta1 : Cardinal.{u})).card = twoPow2 :=
  card_hereditarilyLt_succ aleph0_le_twoPow1

/-- `|H(θ₂)| = 2^{2^{2^ℵ₁}}`. -/
theorem card_hereditarilyLt_theta2 : (H_ (theta2 : Cardinal.{u})).card = twoPow3 :=
  card_hereditarilyLt_succ aleph0_le_twoPow2

/-- **G3 Z4(e).** Every subset of `H(ℵ₂)` lies in `H(θ₁)`: tilde objects, sets of them, clubs in
`[H(ℵ₂)]^ℵ₀`. -/
theorem mem_theta1_of_subset_aleph_two {x : ZFSet.{u}} (hx : x ⊆ H_ (aleph 2)) : x ∈ H_ theta1 :=
  mem_hereditarilyLt_of_subset_of_card_lt isRegular_theta1
    (fun _ hy ↦ hereditarilyLt_aleph_two_subset_theta1 (hx hy))
    ((card_mono hx).trans_lt (card_hereditarilyLt_aleph_two ▸ Order.lt_succ _))

/-- **G3 Z4(e).** Every subset of `H(θ₁)` lies in `H(θ₂)`: sets of side models. -/
theorem mem_theta2_of_subset_theta1 {x : ZFSet.{u}} (hx : x ⊆ H_ theta1) : x ∈ H_ theta2 :=
  mem_hereditarilyLt_of_subset_of_card_lt isRegular_theta2
    (fun _ hy ↦ hereditarilyLt_theta1_subset_theta2 (hx hy))
    ((card_mono hx).trans_lt (card_hereditarilyLt_theta1 ▸ Order.lt_succ _))

/-- **G3 Z4(e).** Every subset of `H(θ₂)` lies in `H(λ)`: clubs in `[H(θ₂)]^ℵ₀` and subsets of
`[H(θ₂)]^ℵ₀`. -/
theorem mem_lam_of_subset_theta2 {x : ZFSet.{u}} (hx : x ⊆ H_ theta2) : x ∈ H_ lam :=
  mem_hereditarilyLt_of_subset_of_card_lt isRegular_lam
    (fun _ hy ↦ hereditarilyLt_theta2_subset_lam (hx hy))
    ((card_mono hx).trans_lt (card_hereditarilyLt_theta2 ▸ Order.lt_succ _))

theorem hereditarilyLt_aleph_two_mem_theta1 : H_ (aleph 2 : Cardinal.{u}) ∈ H_ theta1 :=
  mem_theta1_of_subset_aleph_two fun _ h ↦ h

theorem hereditarilyLt_theta1_mem_theta2 : H_ (theta1 : Cardinal.{u}) ∈ H_ theta2 :=
  mem_theta2_of_subset_theta1 fun _ h ↦ h

theorem hereditarilyLt_theta2_mem_lam : H_ (theta2 : Cardinal.{u}) ∈ H_ lam :=
  mem_lam_of_subset_theta2 fun _ h ↦ h

/-- `ω₁ ∈ H(ℵ₂)`. -/
theorem toZFSet_omega_one_mem_aleph_two : (ω₁ : Ordinal.{u}).toZFSet ∈ H_ (aleph 2) :=
  toZFSet_mem_hereditarilyLt (by rw [ord_aleph]; exact omega_lt_omega.mpr one_lt_two)

end Cardinals

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
