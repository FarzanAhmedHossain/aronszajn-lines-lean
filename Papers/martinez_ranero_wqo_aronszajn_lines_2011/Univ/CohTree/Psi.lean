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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Aronszajn
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Key
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Block

/-!
# The block map `Ψ : T → V^{<ω₁}` (GB1b Step 7; L7)

For `u ∈ T` of height `γ = ι(ξ,k)`, `Ψ(u)` has height `ξ + [k > 0]` (`blockLen γ`), and
`Ψ(u)(η) = (u(ι(η,n)))_n`: a complete block (`η < ξ`) is an infinite, eventually-`0` sequence, and
the partial block `ξ` (if `k > 0`) is the string of its first `k` bits. Following the GB1b §5 tip,
block `η` of `u` is the window function `n ↦ u.key (ι(η,n))` (`rawBlock`), which is uniformly `⊥`
past `ht u`; it has block shape for `u ∈ T` (`isBlockShape_rawBlock`), and `Ψ` is made total with a
junk value off the block shapes.

## Main declarations

* `CohTree.blocks`: `Ψ`.
* `CohTree.key_blocks_lt_key_blocks`: **Lemma 7.1** (`Ψ` is strictly lex-increasing on `T`).
* `CohTree.finite_diff_blocks`: **Lemma 7.2** (`Ψ[T]` is coherent).
* `CohTree.finite_lead_blocks`: **Lemma 7.3** (`Ψ[T]` is finite-to-one through `π`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order

namespace CohTree

/-- Block `η` of `u` as a window function (GB1b Step 7 and §5 tip): `n ↦ u(ι(η,n))`, and `⊥` past
`ht u`. -/
noncomputable def rawBlock (u : Node.{u} Bool) (η : Omega1.{u}) : ℕ → WithBot Bool :=
  fun n ↦ u.key (pos η n)

/-- `f` as an element of `V`, with the junk value `Block.nil` off the block shapes. -/
noncomputable def toBlock (f : ℕ → WithBot Bool) : Block := by
  classical
  exact if h : IsBlockShape f then ⟨toLex f, h⟩ else Block.nil

theorem toBlock_val {f : ℕ → WithBot Bool} (h : IsBlockShape f) : (toBlock f).1 = toLex f := by
  simp [toBlock, h]

/-- The values of `Ψ` lie in `V` (GB1b Step 7): for `u ∈ T`, block `η` of `u` is a finite string or
an eventually-`0` infinite sequence (`u` differs from `b_α↾ht u` at finitely many places). -/
theorem isBlockShape_rawBlock {u : Node.{u} Bool} (hu : u ∈ cohTree) (η : Omega1.{u}) :
    IsBlockShape (rawBlock u η) := by
  classical
  by_cases hc : ∃ n, u.len ≤ pos η n
  · refine Or.inl ⟨Nat.find hc, fun n ↦ ?_⟩
    rw [rawBlock, Node.key_eq_bot_iff]
    exact ⟨fun h ↦ Nat.find_min' hc h,
      fun h ↦ (Nat.find_spec hc).trans ((pos_strictMono η).monotone h)⟩
  · push Not at hc
    obtain ⟨α, -, hfin⟩ := hu
    refine Or.inr ⟨fun n ↦ Node.key_ne_bot_iff.mpr (hc n), ?_⟩
    obtain ⟨N, hN⟩ := exists_forall_ge_notMem (hfin.preimage (pos_injective η).injOn)
    refine ⟨max N (eSeq α η), fun n hn ↦ ?_⟩
    have h1 : pos η n ∉ diffSet u (code α) := hN n ((le_max_left _ _).trans hn)
    have h2 : u.val ⟨pos η n, hc n⟩ = code α (pos η n) := by
      by_contra h
      exact h1 ⟨hc n, h⟩
    rw [rawBlock, Node.key_of_lt (hc n), h2, code_pos,
      decide_eq_false (not_lt.mpr ((le_max_right _ _).trans hn))]

/-- `Ψ(u)(η)` (GB1b Step 7). -/
noncomputable def blockVal (u : Node.{u} Bool) (η : Omega1.{u}) : Block :=
  toBlock (rawBlock u η)

theorem blockVal_val {u : Node.{u} Bool} (hu : u ∈ cohTree) (η : Omega1.{u}) :
    (blockVal u η).1 = toLex (rawBlock u η) :=
  toBlock_val (isBlockShape_rawBlock hu η)

/-- **The block map `Ψ`** (GB1b Step 7): `Ψ(u)` has height `blockLen (ht u)` (that is, `ξ + [k > 0]`
for `ht u = ι(ξ,k)`) and `Ψ(u)(η) = (u(ι(η,n)))_n`. -/
noncomputable def blocks (u : Node.{u} Bool) : Node.{u} Block :=
  ⟨blockLen u.len, fun η ↦ blockVal u η.1⟩

@[simp] theorem len_blocks (u : Node.{u} Bool) : (blocks u).len = blockLen u.len :=
  rfl

theorem key_blocks_of_lt {u : Node.{u} Bool} {η : Omega1.{u}} (h : η < blockLen u.len) :
    (blocks u).key η = ↑(blockVal u η) :=
  Node.key_of_lt (s := blocks u) h

theorem key_blocks_of_le {u : Node.{u} Bool} {η : Omega1.{u}} (h : blockLen u.len ≤ η) :
    (blocks u).key η = ⊥ :=
  Node.key_of_le (s := blocks u) h

/-- **Lemma 7.1** (GB1b Step 7), in key form: `Ψ` is strictly lex-increasing on `T`. With keys the
cases "(a) initial segment" and "(b) first difference" of the gate are uniform: if the keys of `u`
and `v` first differ at `p = ι(η,n)`, then the blocks agree below `η`, and at `η` the window
functions first differ at `n`. -/
theorem key_blocks_lt_key_blocks {u v : Node.{u} Bool} (hu : u ∈ cohTree) (hv : v ∈ cohTree)
    (h : toLex u.key < toLex v.key) : toLex (blocks u).key < toLex (blocks v).key := by
  obtain ⟨p, hag, hp⟩ := Node.key_lt_iff.mp h
  have hpη : pos (blk p) (off p) = p := pos_blk_off p
  have hp' : u.key (pos (blk p) (off p)) < v.key (pos (blk p) (off p)) := by
    rw [hpη]
    exact hp
  -- The blocks agree below `blk p`.
  have hagB : ∀ η' < blk p, (blocks u).key η' = (blocks v).key η' := by
    intro η' hη'
    have hraw : rawBlock u η' = rawBlock v η' :=
      funext fun m ↦ hag _ (lt_of_lt_of_eq (pos_lt_pos_of_lt hη' m (off p)) hpη)
    have hlen : η' < blockLen u.len ↔ η' < blockLen v.len := by
      rw [lt_blockLen_iff, lt_blockLen_iff, ← Node.key_ne_bot_iff, ← Node.key_ne_bot_iff]
      exact Iff.of_eq (congrArg (· ≠ ⊥) (congrFun hraw 0))
    by_cases h1 : η' < blockLen u.len
    · rw [key_blocks_of_lt h1, key_blocks_of_lt (hlen.mp h1), blockVal, blockVal, hraw]
    · rw [key_blocks_of_le (not_lt.mp h1), key_blocks_of_le (not_lt.mp (mt hlen.mpr h1))]
  -- At `blk p` the window functions first differ at `off p`.
  have hvp : p < v.len := Node.key_ne_bot_iff.mp (ne_bot_of_gt hp)
  have hηv : blk p < blockLen v.len :=
    lt_blockLen_iff.mpr ((pos_zero_le (blk p) (off p)).trans_lt (lt_of_eq_of_lt hpη hvp))
  have hraw_lt : toLex (rawBlock u (blk p)) < toLex (rawBlock v (blk p)) :=
    ⟨off p, fun m hm ↦ hag _ (lt_of_lt_of_eq (pos_strictMono (blk p) hm) hpη), hp'⟩
  have hlt : (blocks u).key (blk p) < (blocks v).key (blk p) := by
    rw [key_blocks_of_lt hηv]
    by_cases h1 : blk p < blockLen u.len
    · rw [key_blocks_of_lt h1]
      refine WithBot.coe_lt_coe.mpr ?_
      change (blockVal u (blk p)).1 < (blockVal v (blk p)).1
      rw [blockVal_val hu, blockVal_val hv]
      exact hraw_lt
    · rw [key_blocks_of_le (not_lt.mp h1)]
      exact WithBot.bot_lt_coe _
  exact Node.key_lt_iff.mpr ⟨blk p, hagB, hlt⟩

/-- **Lemma 7.2** (GB1b Step 7): a block where `Ψ(u)` and `Ψ(v)` differ contains a point of
`diff(u,v)`, or is the block of `ht u` or of `ht v`. -/
theorem diff_blocks_subset (u v : Node.{u} Bool) :
    Node.diff (blocks u) (blocks v) ⊆ blk '' Node.diff u v ∪ {blk u.len, blk v.len} := by
  rintro η ⟨hu, hv, hne⟩
  have hraw : rawBlock u η ≠ rawBlock v η := fun h ↦ hne (by
    change toBlock (rawBlock u η) = toBlock (rawBlock v η)
    rw [h])
  obtain ⟨n, hn⟩ : ∃ n, u.key (pos η n) ≠ v.key (pos η n) := by
    by_contra hall
    push Not at hall
    exact hraw (funext hall)
  have hu0 : pos η 0 < u.len := lt_blockLen_iff.mp hu
  have hv0 : pos η 0 < v.len := lt_blockLen_iff.mp hv
  by_cases h1 : pos η n < u.len
  · by_cases h2 : pos η n < v.len
    · refine Or.inl ⟨pos η n, ⟨h1, h2, fun h ↦ hn ?_⟩, blk_pos η n⟩
      rw [Node.key_of_lt h1, Node.key_of_lt h2, h]
    · exact Or.inr (Or.inr (blk_eq_of_le_of_le hv0.le (not_lt.mp h2)).symm)
  · exact Or.inr (Or.inl (blk_eq_of_le_of_le hu0.le (not_lt.mp h1)).symm)

/-- **Lemma 7.2** (GB1b Step 7): `Ψ[T]` is coherent. -/
theorem finite_diff_blocks {u v : Node.{u} Bool} (hu : u ∈ cohTree) (hv : v ∈ cohTree) :
    (Node.diff (blocks u) (blocks v)).Finite :=
  (((coherent_cohTree hu hv).image blk).union ((finite_singleton _).insert _)).subset
    (diff_blocks_subset u v)

/-- **Lemma 7.3** (GB1b Step 7): `Ψ(u)` is finite-to-one through `π`. With `ht u ≤ ι(α,0)` and
`X` the (finite) set of blocks of `u` containing a point of `diffSet u b_α`, the set is contained in
`X ∪ {η < α : e α η ≤ N} ∪ {blk (ht u)}`; on the other complete blocks, `π(Ψ(u)(η)) = e α η` by
Lemma 6.2. -/
theorem finite_lead_blocks {u : Node.{u} Bool} (hu : u ∈ cohTree) (N : ℕ) :
    {η | ∃ h : η < (blocks u).len, Block.lead ((blocks u).val ⟨η, h⟩) ≤ N}.Finite := by
  obtain ⟨α, hα, hfin⟩ := hu
  refine (((hfin.image blk).union (eSeq_finite α N)).union (finite_singleton (blk u.len))).subset ?_
  rintro η ⟨hη, hle⟩
  have hη0 : pos η 0 < u.len := lt_blockLen_iff.mp hη
  by_cases hc : ∀ n, pos η n < u.len
  · by_cases hd : ∃ n, pos η n ∈ diffSet u (code α)
    · obtain ⟨n, hn⟩ := hd
      exact Or.inl (Or.inl ⟨pos η n, hn, blk_pos η n⟩)
    · push Not at hd
      have hraw : ∀ n, rawBlock u η n = ↑(decide (n < eSeq α η)) := by
        intro n
        rw [rawBlock, Node.key_of_lt (hc n), ← code_pos]
        by_contra h
        exact hd n ⟨hc n, fun h' ↦ h (by rw [h'])⟩
      have hlead : Block.lead ((blocks u).val ⟨η, hη⟩) = eSeq α η := by
        refine Block.lead_eq fun n ↦ ?_
        change ofLex (toBlock (rawBlock u η)).1 n = _
        rw [toBlock_val (isBlockShape_rawBlock ⟨α, hα, hfin⟩ η)]
        exact hraw n
      have hηα : η < α := by
        have h := lt_pos_zero_iff.mp (hη0.trans_le hα)
        rwa [blk_pos] at h
      exact Or.inl (Or.inr ⟨hηα, hlead ▸ hle⟩)
  · push Not at hc
    obtain ⟨n, hn⟩ := hc
    exact Or.inr (blk_eq_of_le_of_le hη0.le hn).symm

end CohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
