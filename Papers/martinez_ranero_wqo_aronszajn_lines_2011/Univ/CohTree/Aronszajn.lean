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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Basic

/-!
# `cohTree` has no uncountable chain (GB1b Step 5; L5) and Theorem 1

* `countable_of_isChain_cohTree` (GB1b Step 5): an uncountable chain would give a branch
  `B : ω₁ → 2` whose leading-ones decoding `d` satisfies `d↾α =* e_α` for all `α`; a value of `d`
  taken uncountably often contradicts (F). Fodor's lemma is not needed.
* **Theorem 1** (GB1b §1.5): `isATree_cohTree` ((H1), (H2)) and `isStandingTree_cohTree`
  ((H1)–(H4)); `cohTree_theorem1` bundles all clauses of Theorem 1. The single clauses (nonempty
  levels, both successors, pruned, ...) are in `Univ/CohTree/Basic.lean`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order CohTree

namespace CohTree

/-- A finite set of natural numbers is avoided from some point on. -/
theorem exists_forall_ge_notMem {S : Set ℕ} (hS : S.Finite) : ∃ N, ∀ n ≥ N, n ∉ S := by
  obtain ⟨M, hM⟩ := hS.bddAbove
  exact ⟨M + 1, fun n hn hnS ↦ absurd (hM hnS) (by omega)⟩

end CohTree

/-- **No uncountable chain** (GB1b Step 5). -/
theorem countable_of_isChain_cohTree {C : Set (Node.{u} Bool)} (hCT : C ⊆ cohTree)
    (hC : IsChain (· ≤ ·) C) : C.Countable := by
  by_contra hunc
  -- Step 5.1: the heights of the members of `C` are unbounded.
  have hlong : ∀ p : Omega1.{u}, ∃ c ∈ C, p < c.len := by
    intro p
    by_contra h
    push Not at h
    refine hunc ((countable_setOf_len_lt countable_level_cohTree (succ p)).mono fun c hc ↦ ?_)
    exact ⟨hCT hc, (h c hc).trans_lt (lt_succ p)⟩
  choose c hcC hpc using hlong
  -- Step 5.2: the branch `B`, well defined because `C` is a chain.
  let B : Omega1.{u} → Bool := fun p ↦ (c p).val ⟨p, hpc p⟩
  have hagree : ∀ d ∈ C, ∀ p (hp : p < d.len), d.val ⟨p, hp⟩ = B p := by
    intro d hd p hp
    rcases eq_or_ne d (c p) with rfl | hne
    · rfl
    rcases hC hd (hcC p) hne with h | h
    · exact EndExtensionTree.val_eq_of_le h hp
    · exact (EndExtensionTree.val_eq_of_le h (hpc p)).symm
  have hBr : ∀ γ : Omega1.{u}, (⟨γ, fun p ↦ B p.1⟩ : Node.{u} Bool) ∈ cohTree := by
    intro γ
    have hle : (⟨γ, fun p ↦ B p.1⟩ : Node.{u} Bool) ≤ c γ :=
      ⟨(hpc γ).le, fun i hi ↦ (hagree (c γ) (hcC γ) i (hi.trans (hpc γ))).symm⟩
    exact isLowerSet_cohTree hle (hCT (hcC γ))
  -- Step 5.3: the Claim `B↾ι(α,0) =* b_α`.
  have hclaim : ∀ α, {p | p < pos α 0 ∧ B p ≠ code α p}.Finite := by
    intro α
    refine (finite_diffSet_of_mem (hBr (pos α 0)) le_rfl).subset ?_
    rintro p ⟨hp, hne⟩
    exact ⟨hp, hne⟩
  -- Step 5.4: decoding; every block `β_η` of `B` is eventually `0`.
  have hev : ∀ η, ∃ n, B (pos η n) = false := by
    intro η
    have hfin := (hclaim (succ η)).preimage (pos_injective η).injOn
    obtain ⟨N, hN⟩ := exists_forall_ge_notMem hfin
    refine ⟨max N (eSeq (succ η) η), ?_⟩
    have h1 := hN (max N (eSeq (succ η) η)) (le_max_left _ _)
    simp only [mem_preimage, mem_ofPred_eq, not_and, not_not] at h1
    rw [h1 (lt_pos_zero_iff.mpr (by simp)), code_pos]
    simp
  let d : Omega1.{u} → ℕ := fun η ↦ Nat.find (hev η)
  -- Step 5.5: `d↾α =* e_α` for every `α`.
  have hdα : ∀ α, {η | η < α ∧ d η ≠ eSeq α η}.Finite := by
    intro α
    refine ((hclaim α).image blk).subset ?_
    rintro η ⟨hηα, hne⟩
    by_contra hnot
    apply hne
    have hall : ∀ n, B (pos η n) = decide (n < eSeq α η) := by
      intro n
      by_contra hn
      exact hnot ⟨pos η n, ⟨lt_pos_zero_iff.mpr (by simpa using hηα), by simpa using hn⟩,
        blk_pos η n⟩
    change Nat.find (hev η) = eSeq α η
    rw [Nat.find_eq_iff]
    exact ⟨by simp [hall], fun n hn ↦ by simp [hall, hn]⟩
  -- Step 5.6: some value `n` of `d` is taken uncountably often; contradiction with (F).
  obtain ⟨n, hn⟩ : ∃ n, ¬ (d ⁻¹' {n}).Countable := by
    by_contra h
    push Not at h
    refine Omega1.not_countable_univ ((countable_iUnion h).mono fun η _ ↦ ?_)
    exact mem_iUnion.mpr ⟨d η, rfl⟩
  have hinf : (d ⁻¹' {n}).Infinite := fun hfin ↦ hn hfin.countable
  let g := Set.Infinite.natEmbedding _ hinf
  have hAinf : (range fun k ↦ (g k : Omega1.{u})).Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp g.injective)
  obtain ⟨α, hα⟩ := Omega1.exists_gt_of_countable (countable_range fun k ↦ (g k : Omega1.{u}))
  refine hAinf (((hdα α).union (eSeq_finite α n)).subset ?_)
  rintro η ⟨k, rfl⟩
  have hdη : d (g k) = n := (g k).2
  by_cases h : d (g k) = eSeq α (g k)
  · exact Or.inr ⟨hα _ ⟨k, rfl⟩, by rw [← h, hdη]⟩
  · exact Or.inl ⟨hα _ ⟨k, rfl⟩, h⟩

/-- **Theorem 1, (H1) and (H2)** (GB1b §1.5, Steps 4.1, 4.4, 4.5, 5): `cohTree` is an
Aronszajn tree. -/
theorem isATree_cohTree : IsATree (cohTree.{u}) where
  isLowerSet := isLowerSet_cohTree
  not_countable := not_countable_cohTree
  countable_level := countable_level_cohTree
  countable_of_isChain := fun _ hCT hC ↦ countable_of_isChain_cohTree hCT hC

/-- **Theorem 1, (H1)–(H4)** (GB1b §1.5): `cohTree` satisfies the standing hypotheses (H1)–(H4)
of [M06] §5 (G1b §1.1): an Aronszajn tree in `2^{<ω₁}`, coherent and closed under finite changes. -/
theorem isStandingTree_cohTree : IsStandingTree (cohTree.{u}) where
  aTree := isATree_cohTree
  coherent := fun _ hs _ ht ↦ coherent_cohTree hs ht
  flip_mem := fun _ hs ξ ↦ flip_mem_cohTree hs ξ

/-- **Theorem 1** (GB1b §1.5, Steps 4, 5), all clauses: `cohTree ⊆ 2^{<ω₁}` is a lower set, an
Aronszajn tree, coherent, closed under finite changes and pruned, and every node has both one-point
extensions in `cohTree`. -/
theorem cohTree_theorem1 :
    IsLowerSet (cohTree.{u}) ∧ IsATree (cohTree.{u}) ∧
      (∀ s ∈ cohTree.{u}, ∀ t ∈ cohTree.{u}, (Node.diff s t).Finite) ∧
      (∀ s ∈ cohTree.{u}, ∀ s' : Node.{u} Bool, s'.len = s.len → (Node.diff s s').Finite →
        s' ∈ cohTree.{u}) ∧
      IsPruned (cohTree.{u}) ∧ (∀ s ∈ cohTree.{u}, ∀ b : Bool, s.snoc b ∈ cohTree.{u}) :=
  ⟨isLowerSet_cohTree, isATree_cohTree, fun _ hs _ ht ↦ coherent_cohTree hs ht,
    fun _ hs _ hlen hfin ↦ finiteChange_cohTree hs hlen hfin, isPruned_cohTree,
    fun _ hs b ↦ snoc_mem_cohTree hs b⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
