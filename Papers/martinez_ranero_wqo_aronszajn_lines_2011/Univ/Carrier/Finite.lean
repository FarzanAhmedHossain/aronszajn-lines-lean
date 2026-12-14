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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.THull

/-!
# Carrier B4-Z, part 12: finite codes and their membership in models

G3 Z4(a), (b): "finite subsets of `M` are elements of `M`". G3 22.11: "`q_η`, a pair of finite
subsets of `N(q_ξ)`, lies in `N(q_ξ)`". This file gives the membership criteria behind these
steps, for basic-closed sets (`IsBasic`, `Hull.lean`).

* `IsBasic.mem_iff_subset_of_finite`: a ZFSet with finitely many members lies in `M` iff all its
  members do.
* `IsBasic.pair_mem_iff`: `⟨x, y⟩ ∈ M ↔ x ∈ M ∧ y ∈ M`.
* `ccode s hs`: the ZFSet with the members of a countable set `s` of ZFSets (for instance a finite
  chain of side models); `ccode_injective`, `IsBasic.ccode_mem_iff` (for finite `s`).
* `IsBasic.setCode_mem_iff_of_finite`: a finite set of nodes is coded in `M` iff each of its nodes
  is.
* Sizes (G3 Z4(e)): `ccode_mem_hereditarilyLt`, `setCode_mem_aleph_one_of_countable`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-! ### Membership of finite ZFSets in basic-closed sets -/

section Finite

variable {M : Set ZFSet.{u}}

theorem finite_coe_pair (x y : ZFSet.{u}) : (ZFSet.pair x y : Set ZFSet.{u}).Finite := by
  rw [ZFSet.coe_pair]
  exact Set.toFinite _

theorem finite_coe_upair (x y : ZFSet.{u}) : (({x, y} : ZFSet.{u}) : Set ZFSet.{u}).Finite := by
  rw [ZFSet.coe_insert, ZFSet.coe_singleton]
  exact Set.toFinite _

theorem finite_coe_singleton (x : ZFSet.{u}) : (({x} : ZFSet.{u}) : Set ZFSet.{u}).Finite := by
  rw [ZFSet.coe_singleton]
  exact Set.toFinite _

/-- **G3 Z4(a), (b).** A ZFSet with finitely many members lies in a basic-closed `M` iff all its
members do. -/
theorem IsBasic.mem_iff_subset_of_finite (hM : IsBasic M) {x : ZFSet.{u}}
    (hx : (x : Set ZFSet.{u}).Finite) : x ∈ M ↔ (x : Set ZFSet.{u}) ⊆ M := by
  refine ⟨fun h ↦ hM.subset_of_mem x h hx.countable, fun h ↦ ?_⟩
  rw [← code_toCountableSubset x hx.countable]
  exact hM.code_mem_of_finite hx h

/-- Kuratowski pairs: `⟨x, y⟩ ∈ M ↔ x ∈ M ∧ y ∈ M` for basic-closed `M`. -/
theorem IsBasic.pair_mem_iff (hM : IsBasic M) {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ M ↔ x ∈ M ∧ y ∈ M := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ hM.pair_mem hx hy⟩
  have hxy : ({x, y} : ZFSet.{u}) ∈ M :=
    hM.mem_of_mem h (finite_coe_pair x y).countable (by simp [ZFSet.pair])
  exact ⟨hM.mem_of_mem hxy (finite_coe_upair x y).countable (by simp),
    hM.mem_of_mem hxy (finite_coe_upair x y).countable (by simp)⟩

end Finite

/-! ### Codes of countable sets of ZFSets -/

section CCode

/-- The **code of a countable set** `s` of ZFSets: the ZFSet with the same members. It is used for
the finite `∈`-chains of side models of G3 Def 5.18′. -/
noncomputable def ccode (s : Set ZFSet.{u}) (hs : s.Countable) : ZFSet.{u} :=
  code ⟨s, hs⟩

variable {s t : Set ZFSet.{u}} {hs : s.Countable} {ht : t.Countable}

@[simp]
theorem mem_ccode {x : ZFSet.{u}} : x ∈ ccode s hs ↔ x ∈ s :=
  mem_code

@[simp]
theorem coe_ccode : (ccode s hs : Set ZFSet.{u}) = s :=
  Set.ext fun _ ↦ mem_ccode

theorem ccode_inj : ccode s hs = ccode t ht ↔ s = t :=
  ⟨fun h ↦ by rw [← coe_ccode (hs := hs), h, coe_ccode], fun h ↦ by subst h; rfl⟩

theorem ccode_injective {s t : Set ZFSet.{u}} (hs : s.Countable) (ht : t.Countable)
    (h : ccode s hs = ccode t ht) : s = t :=
  ccode_inj.mp h

@[simp]
theorem ccode_subset_ccode : ccode s hs ⊆ ccode t ht ↔ s ⊆ t :=
  ⟨fun h _ hx ↦ mem_ccode.mp (h (mem_ccode.mpr hx)),
    fun h _ hx ↦ mem_ccode.mpr (h (mem_ccode.mp hx))⟩

theorem code_eq_ccode (a : Set.CountableSubset ZFSet.{u}) :
    code a = ccode (a : Set ZFSet.{u}) (Set.CountableSubset.countable_coe a) :=
  rfl

/-- **G3 Z4(a), (b)** for codes of finite sets: `⌜s⌝ ∈ M` iff `s ⊆ M`. -/
theorem IsBasic.ccode_mem_iff {M : Set ZFSet.{u}} (hM : IsBasic M) (hsf : s.Finite) :
    ccode s hs ∈ M ↔ s ⊆ M := by
  rw [hM.mem_iff_subset_of_finite (by rw [coe_ccode]; exact hsf), coe_ccode]

/-- **G3 Z4(e)**: countable subsets of `H(κ)` (`κ` regular uncountable) have codes in `H(κ)`. For
`κ = θ₁`: a finite chain of side models is an element of `H(θ₁)`. -/
theorem ccode_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hsub : s ⊆ H_ κ) : ccode s hs ∈ H_ κ :=
  code_mem_hereditarilyLt hκ h1 hsub

end CCode

/-! ### Finite sets of nodes -/

section Nodes

variable {β : Type} [Encodable β]

theorem coe_setCode (Z : Set (Node.{u} β)) : (setCode Z : Set ZFSet.{u}) = nodeCode '' Z := by
  ext x
  simp [eq_comm]

theorem finite_setCode {Z : Set (Node.{u} β)} (hZ : Z.Finite) :
    (setCode Z : Set ZFSet.{u}).Finite := by
  rw [coe_setCode]
  exact hZ.image _

/-- **G3 Z4(a), (b)** for finite sets of nodes: `⌜Z⌝ ∈ M` iff `⌜t⌝ ∈ M` for every `t ∈ Z`. -/
theorem IsBasic.setCode_mem_iff_of_finite {M : Set ZFSet.{u}} (hM : IsBasic M)
    {Z : Set (Node.{u} β)} (hZ : Z.Finite) : setCode Z ∈ M ↔ ∀ t ∈ Z, nodeCode t ∈ M := by
  rw [hM.mem_iff_subset_of_finite (finite_setCode hZ), coe_setCode, Set.image_subset_iff]
  rfl

/-- Countable sets of nodes are hereditarily countable. -/
theorem setCode_mem_aleph_one_of_countable {Z : Set (Node.{u} β)} (hZ : Z.Countable) :
    setCode Z ∈ H_ (ℵ₁ : Cardinal.{u}) :=
  mem_hereditarilyLt_of_countable isRegular_aleph_one aleph0_lt_aleph_one
    (setCode_subset_aleph_one Z) (countable_setCode hZ)

end Nodes

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
