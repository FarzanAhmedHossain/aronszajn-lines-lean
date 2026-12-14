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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Seq

/-!
# Positions and blocks (GB1b Step 1; L2)

We fix an order isomorphism `ι : ω₁ ×ₗ ω ≅ ω₁` (`CohTree.blockPos`). It exists because
`ω₁ ×ₗ ω` is an uncountable well-order all of whose proper initial segments are countable
(GB1b Step 1, "Abstractly"; D5); in Lean we compare the two well-orders with
`PrincipalSeg.trichotomy` and rule out both proper-initial-segment cases by countability.

`pos η n = ι(η,n)` is position `n` of block `η`; `blk p = ξ_p` and `off p = k_p` invert it
(GB1b (ι2)). The facts (ι1), (ι2) are `lt_pos_zero_iff` and `lt_pos_succ_blk`.

`blockLen γ` is the number `ξ_γ + [k_γ > 0]` of nonempty blocks of a node of height `γ`
(GB1b Step 7); it is characterized by `lt_blockLen_iff : η < blockLen γ ↔ ι(η,0) < γ`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

namespace CohTree

open Set Order

/-- Every proper initial segment of `ω₁ ×ₗ ℕ` is countable. -/
theorem countable_Iio_lex (w : Omega1.{u} ×ₗ ℕ) : (Iio w).Countable := by
  refine (((Omega1.countable_Iic (ofLex w).1).prod countable_univ).image toLex).mono ?_
  intro x hx
  refine ⟨ofLex x, ⟨?_, mem_univ _⟩, rfl⟩
  rcases Prod.Lex.lt_iff.mp hx with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- `ω₁ ×ₗ ω ≅ ω₁` (GB1b Step 1, D5). -/
theorem nonempty_orderIso_lex : Nonempty (Omega1.{u} ×ₗ ℕ ≃o Omega1.{u}) := by
  rcases PrincipalSeg.trichotomy (α := Omega1.{u} ×ₗ ℕ) (β := Omega1.{u}) (· < ·) (· < ·)
    with f | f | f
  · -- `ω₁ ×ₗ ω` would be countable, hence so would `ω₁`.
    exfalso
    have : Countable (Iio f.top) := (Omega1.countable_Iio f.top).to_subtype
    refine not_countable_omega1 (Function.Injective.countable
      (f := fun η : Omega1.{u} ↦ (⟨f (toLex (η, 0)), f.lt_top _⟩ : Iio f.top)) ?_)
    intro η η' h
    have h' := f.injective (congrArg Subtype.val h)
    simpa using h'
  · exact ⟨OrderIso.ofRelIsoLT f⟩
  · -- `ω₁` would embed into a countable initial segment of `ω₁ ×ₗ ω`.
    exfalso
    have : Countable (Iio f.top) := (countable_Iio_lex f.top).to_subtype
    refine not_countable_omega1 (Function.Injective.countable
      (f := fun η : Omega1.{u} ↦ (⟨f η, f.lt_top η⟩ : Iio f.top)) ?_)
    intro η η' h
    exact f.injective (congrArg Subtype.val h)

/-- **The position isomorphism** `ι : ω₁ ×ₗ ω ≅ ω₁` (GB1b Step 1). -/
noncomputable def blockPos : Omega1.{u} ×ₗ ℕ ≃o Omega1.{u} :=
  Classical.choice nonempty_orderIso_lex

/-- `ι(η,n)`: position `n` of block `η` (GB1b Step 1). -/
noncomputable def pos (η : Omega1.{u}) (n : ℕ) : Omega1.{u} :=
  blockPos (toLex (η, n))

/-- `ξ_p`: the block of the position `p` (GB1b (ι2)). -/
noncomputable def blk (p : Omega1.{u}) : Omega1.{u} :=
  (ofLex (blockPos.symm p)).1

/-- `k_p`: the offset of the position `p` inside its block (GB1b (ι2)). -/
noncomputable def off (p : Omega1.{u}) : ℕ :=
  (ofLex (blockPos.symm p)).2

@[simp] theorem blk_pos (η : Omega1.{u}) (n : ℕ) : blk (pos η n) = η := by
  simp [blk, pos]

@[simp] theorem off_pos (η : Omega1.{u}) (n : ℕ) : off (pos η n) = n := by
  simp [off, pos]

/-- (ι2): every position is `ι(ξ_p, k_p)`. -/
@[simp] theorem pos_blk_off (p : Omega1.{u}) : pos (blk p) (off p) = p := by
  simp [pos, blk, off]

theorem pos_lt_pos_iff {η η' : Omega1.{u}} {n n' : ℕ} :
    pos η n < pos η' n' ↔ η < η' ∨ η = η' ∧ n < n' := by
  rw [pos, pos, blockPos.lt_iff_lt, Prod.Lex.toLex_lt_toLex]

theorem pos_le_pos_iff {η η' : Omega1.{u}} {n n' : ℕ} :
    pos η n ≤ pos η' n' ↔ η < η' ∨ η = η' ∧ n ≤ n' := by
  rw [pos, pos, blockPos.le_iff_le, Prod.Lex.toLex_le_toLex]

theorem pos_lt_pos_of_lt {η η' : Omega1.{u}} (h : η < η') (n n' : ℕ) : pos η n < pos η' n' :=
  pos_lt_pos_iff.mpr (Or.inl h)

/-- Positions inside one block are strictly increasing. -/
theorem pos_strictMono (η : Omega1.{u}) : StrictMono (pos η) :=
  fun _ _ h ↦ pos_lt_pos_iff.mpr (Or.inr ⟨rfl, h⟩)

theorem pos_injective (η : Omega1.{u}) : Function.Injective (pos η) :=
  (pos_strictMono η).injective

theorem pos_zero_le (η : Omega1.{u}) (n : ℕ) : pos η 0 ≤ pos η n :=
  (pos_strictMono η).monotone (Nat.zero_le n)

/-- `blk` is monotone. -/
theorem blk_mono : Monotone (blk : Omega1.{u} → Omega1.{u}) := by
  intro p q h
  have h' := pos_le_pos_iff.mp (by rwa [pos_blk_off, pos_blk_off] : pos (blk p) (off p) ≤
    pos (blk q) (off q))
  rcases h' with h' | ⟨h', -⟩
  · exact h'.le
  · exact h'.le

/-- **(ι1)** (GB1b Step 1): `p < ι(α,0) ↔ ξ_p < α`. -/
theorem lt_pos_zero_iff {p α : Omega1.{u}} : p < pos α 0 ↔ blk p < α := by
  conv_lhs => rw [← pos_blk_off p]
  rw [pos_lt_pos_iff]
  simp

/-- (ι1): `α ↦ ι(α,0)` is monotone. -/
theorem pos_zero_mono : Monotone (fun α : Omega1.{u} ↦ pos α 0) := by
  intro α α' h
  rw [pos_le_pos_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

/-- **(ι2)** (GB1b Step 1): `γ < ι(ξ_γ + 1, 0)`. -/
theorem lt_pos_succ_blk (p : Omega1.{u}) : p < pos (succ (blk p)) 0 :=
  lt_pos_zero_iff.mpr (lt_succ _)

/-- (ι2): every `γ` lies below some `ι(α,0)`. -/
theorem exists_le_pos (γ : Omega1.{u}) : ∃ α, γ ≤ pos α 0 :=
  ⟨succ (blk γ), (lt_pos_succ_blk γ).le⟩

/-- A position between `ι(η,0)` and `ι(η,n)` lies in block `η`. -/
theorem blk_eq_of_le_of_le {η p : Omega1.{u}} {n : ℕ} (h1 : pos η 0 ≤ p) (h2 : p ≤ pos η n) :
    blk p = η :=
  le_antisymm (by simpa using blk_mono h2) (by simpa using blk_mono h1)

/-! ### The number of nonempty blocks -/

theorem nonempty_setOf_le_pos (γ : Omega1.{u}) : {η | γ ≤ pos η 0}.Nonempty :=
  exists_le_pos γ

/-- `ξ_γ + [k_γ > 0]`: the number of nonempty blocks of a node of height `γ` (GB1b Step 7), i.e.
the least `η` with `γ ≤ ι(η,0)`. -/
noncomputable def blockLen (γ : Omega1.{u}) : Omega1.{u} :=
  sInf {η | γ ≤ pos η 0}

/-- `η < ht Ψ(u)` iff block `η` of `u` is nonempty (GB1b Step 7). -/
theorem lt_blockLen_iff {γ η : Omega1.{u}} : η < blockLen γ ↔ pos η 0 < γ := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact absurd (csInf_le (OrderBot.bddBelow _) hle) (not_le.mpr h)
  · intro h
    by_contra hle
    push Not at hle
    have hmem : γ ≤ pos (blockLen γ) 0 := csInf_mem (nonempty_setOf_le_pos γ)
    exact absurd (hmem.trans (pos_zero_mono hle)) (not_le.mpr h)

theorem blockLen_mono : Monotone (blockLen : Omega1.{u} → Omega1.{u}) := by
  intro γ γ' h
  by_contra hlt
  push Not at hlt
  have h1 := lt_blockLen_iff.mp hlt
  exact absurd (lt_blockLen_iff.mpr (h1.trans_le h)) (lt_irrefl _)

/-- A nonempty block of a node of height `γ` has index `≤ ξ_γ`. -/
theorem le_blk_of_lt_blockLen {γ η : Omega1.{u}} (h : η < blockLen γ) : η ≤ blk γ := by
  have h' := lt_blockLen_iff.mp h
  simpa using blk_mono h'.le

/-- Blocks below `ξ_γ` are complete in a node of height `γ`. -/
theorem pos_lt_of_lt_blk {γ η : Omega1.{u}} (h : η < blk γ) (n : ℕ) : pos η n < γ := by
  calc pos η n < pos (blk γ) 0 := pos_lt_pos_of_lt h n 0
    _ ≤ pos (blk γ) (off γ) := pos_zero_le _ _
    _ = γ := pos_blk_off γ

end CohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
