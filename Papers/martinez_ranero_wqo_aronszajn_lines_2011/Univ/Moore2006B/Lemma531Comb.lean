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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.ReadOff522

/-!
# Tree combinatorics of Claim 5.32′ (G3 32.6, 32.10, 32.11)

The elements of the family `F` of G3 31.5 are handled as `n`-tuples `x : Fin n → T` of nodes of
one height (the coordinate `j` of `x` is the node of `x` above `w0(j)`, G3 31.3); the elements of
a condition `F_ξ` of `Q` are enumerated by `Fin m` (any enumeration, G3 32.1).

* `Bad K x x′` (`bad(X,X′)`, G3 31.6): some coordinate `j` with `x j ⊥ x′ j` and
  `x j ∧ x′ j ∉ K`.
* `trunc_eq_trunc_of_trunc_eq`: **(U\*\*)** of G3 32.6.
* `delta_eq_of_pattern`: **G3 32.10 (ii)**.
* `bad_cross`: **G3 32.10–32.11**: for the pair `(F_α, F_β)` found in 32.9–32.10, every cross pair
  `(F_α(i), F_β(i′))` is bad.

Deviation (strength-preserving): the pattern of `F_α` at `ξ` is
compared with `F_β` only through (P2) `F_α(i,j) ↾ ζ = F_β(i,j) ↾ ζ` and
`diff(F_α(i,j) ↾ ξ, F_α(i₀,j₀) ↾ ξ) ⊆ ζ` (a consequence of (P3) and `d ⊆ ζ`), which is all that
32.10 (ii) and 32.11 use.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

section Comb

variable {n m : ℕ}

/-- **`bad(x, x′)`** (G3 31.6), for tuples: some coordinate `j` has `x j ⊥ x′ j` and
`x j ∧ x′ j ∉ K`. -/
def Bad (K : Set (Node.{u} Bool)) (x x' : Fin n → Node.{u} Bool) : Prop :=
  ∃ j, IsTreeIncompatible (x j) (x' j) ∧ Node.meet (x j) (x' j) ∉ K

theorem Bad.symm {K : Set (Node.{u} Bool)} {x x' : Fin n → Node.{u} Bool} (h : Bad K x x') :
    Bad K x' x := by
  obtain ⟨j, hinc, hK⟩ := h
  exact ⟨j, hinc.symm, by rwa [meet_comm_of_isTreeIncompatible hinc.symm]⟩

/-- Restrictions of restrictions. -/
theorem trunc_trunc_of_le {t : Node.{u} Bool} {γ δ : Omega1.{u}} (h : δ ≤ γ) :
    (t.trunc γ).trunc δ = t.trunc δ := by
  rw [Univ.Node.trunc_trunc, min_eq_right h]

/-- If `t ↾ ν` and `t′ ↾ ν` (`ν ≤ len t, len t′`) differ only below `ζ ≤ ν` and agree below
`ζ`, they are equal. -/
theorem trunc_eq_of_diff_subset {t t' : Node.{u} Bool} {ζ ν : Omega1.{u}} (hζν : ζ ≤ ν)
    (ht : ν ≤ t.len) (ht' : ν ≤ t'.len)
    (hd : Node.diff (t.trunc ν) (t'.trunc ν) ⊆ Iio ζ) (hζ : t.trunc ζ = t'.trunc ζ) :
    t.trunc ν = t'.trunc ν := by
  have hl : (t.trunc ν).len = ν := Univ.Node.len_trunc_of_le ht
  have hl' : (t'.trunc ν).len = ν := Univ.Node.len_trunc_of_le ht'
  refine Node.eq_of_diff_eq_empty (hl.trans hl'.symm) (eq_empty_of_forall_notMem fun η hη ↦ ?_)
  have h' : (t.trunc ν).trunc ζ = (t'.trunc ν).trunc ζ := by
    rw [trunc_trunc_of_le hζν, trunc_trunc_of_le hζν]
    exact hζ
  rw [Node.trunc_eq_trunc_iff (by rw [hl]; exact hζν) (by rw [hl']; exact hζν)] at h'
  exact (eq_empty_iff_forall_notMem.mp h') η ⟨hη, hd hη⟩

/-- **(U\*\*)** (G3 32.6). Let `x, x′` be tuples of heights `≥ ν ≥ ζ0`, agreeing with `w0` below
`ζ0` and with all their differences below `ζ0`. If `x j₀ ↾ ν = x′ j₀ ↾ ν` for one `j₀`, then
`x j ↾ ν = x′ j ↾ ν` for every `j`. -/
theorem trunc_eq_trunc_of_trunc_eq {ζ0 ν : Omega1.{u}} {w0 : Fin n → Node.{u} Bool}
    {x x' : Fin n → Node.{u} Bool} (hζν : ζ0 ≤ ν) (hx : ∀ j, ν ≤ (x j).len)
    (hx' : ∀ j, ν ≤ (x' j).len) (hw : ∀ j, (x j).trunc ζ0 = w0 j)
    (hw' : ∀ j, (x' j).trunc ζ0 = w0 j) (hd : ∀ j j', Node.diff (x j) (x j') ⊆ Iio ζ0)
    (hd' : ∀ j j', Node.diff (x' j) (x' j') ⊆ Iio ζ0) {j0 : Fin n}
    (h0 : (x j0).trunc ν = (x' j0).trunc ν) (j : Fin n) :
    (x j).trunc ν = (x' j).trunc ν := by
  rw [Node.trunc_eq_trunc_iff (hx j) (hx' j)]
  rw [Node.trunc_eq_trunc_iff (hx j0) (hx' j0)] at h0
  refine eq_empty_of_forall_notMem fun η ⟨hη, hην⟩ ↦ ?_
  have hην' : η < ν := hην
  by_cases hηζ : η < ζ0
  · -- below `ζ0` both coordinates agree with `w0 j`
    have h1 : (x j).trunc ζ0 = (x' j).trunc ζ0 := (hw j).trans (hw' j).symm
    rw [Node.trunc_eq_trunc_iff (hζν.trans (hx j)) (hζν.trans (hx' j))] at h1
    exact (eq_empty_iff_forall_notMem.mp h1) η ⟨hη, hηζ⟩
  · -- at or above `ζ0`, the coordinate `j` agrees with the coordinate `j₀`
    have h1 : η ∉ Node.diff (x j) (x j0) := fun h ↦ hηζ (hd j j0 h)
    have h2 : η ∉ Node.diff (x' j) (x' j0) := fun h ↦ hηζ (hd' j j0 h)
    have h3 := (mem_diff_iff_of_notMem_diff (hην'.trans_le (hx j)) (hην'.trans_le (hx j0))
      (hην'.trans_le (hx' j)) (hην'.trans_le (hx' j0)) h1 h2).mp hη
    exact (eq_empty_iff_forall_notMem.mp h0) η ⟨h3, hην⟩

/-- **G3 32.10 (ii)**. Let `s = a0 ↾ ξ ⊥ t = b0 ↾ ν` with `ζ ≤ γ := Δ(s,t)`. If `a ↾ ζ = b ↾ ζ`,
and `a ↾ ξ`, `a0 ↾ ξ` (resp. `b ↾ ν`, `b0 ↾ ν`) differ only below `ζ`, then `a ⊥ b` and
`Δ(a,b) = γ`. -/
theorem delta_eq_of_pattern {ζ ξ ν : Omega1.{u}} {a b a0 b0 : Node.{u} Bool}
    (ha : ξ ≤ a.len) (ha0 : ξ ≤ a0.len) (hb : ν ≤ b.len) (hb0 : ν ≤ b0.len)
    (hζ : a.trunc ζ = b.trunc ζ)
    (hda : Node.diff (a.trunc ξ) (a0.trunc ξ) ⊆ Iio ζ)
    (hdb : Node.diff (b.trunc ν) (b0.trunc ν) ⊆ Iio ζ)
    (hinc : IsTreeIncompatible (a0.trunc ξ) (b0.trunc ν))
    (hγ : ζ ≤ Node.delta (a0.trunc ξ) (b0.trunc ν)) :
    IsTreeIncompatible a b ∧ Node.delta a b = Node.delta (a0.trunc ξ) (b0.trunc ν) := by
  set γ := Node.delta (a0.trunc ξ) (b0.trunc ν) with hγdef
  have hγξ : γ < ξ := by
    have := Node.delta_lt_len_left hinc
    rwa [Univ.Node.len_trunc_of_le ha0] at this
  have hγν : γ < ν := by
    have := Node.delta_lt_len_right hinc
    rwa [Univ.Node.len_trunc_of_le hb0] at this
  have key : ∀ η, ζ ≤ η → η < ξ → η < ν →
      (η ∈ Node.diff a b ↔ η ∈ Node.diff (a0.trunc ξ) (b0.trunc ν)) := by
    intro η hζη hηξ hην
    have hl1 : η < (a.trunc ξ).len := by rw [Univ.Node.len_trunc_of_le ha]; exact hηξ
    have hl2 : η < (a0.trunc ξ).len := by rw [Univ.Node.len_trunc_of_le ha0]; exact hηξ
    have hl3 : η < (b.trunc ν).len := by rw [Univ.Node.len_trunc_of_le hb]; exact hην
    have hl4 : η < (b0.trunc ν).len := by rw [Univ.Node.len_trunc_of_le hb0]; exact hην
    have h1 : η ∉ Node.diff (a.trunc ξ) (a0.trunc ξ) := fun h ↦ not_lt.mpr hζη (hda h)
    have h2 : η ∉ Node.diff (b.trunc ν) (b0.trunc ν) := fun h ↦ not_lt.mpr hζη (hdb h)
    rw [← mem_diff_iff_of_notMem_diff hl1 hl2 hl3 hl4 h1 h2]
    exact (mem_diff_iff_of_le (Univ.Node.trunc_le a ξ) (Univ.Node.trunc_le b ν) hl1 hl3).symm
  have hζa : ζ ≤ a.len := hγ.trans (hγξ.le.trans ha)
  have hζb : ζ ≤ b.len := hγ.trans (hγν.le.trans hb)
  have hbelow : Node.diff a b ∩ Iio ζ = ∅ := (Node.trunc_eq_trunc_iff hζa hζb).mp hζ
  have hmem : γ ∈ Node.diff a b := (key γ hγ hγξ hγν).mpr (Univ.Node.delta_mem_diff hinc)
  have hmin : Node.diff a b ∩ Iio γ = ∅ := by
    refine eq_empty_of_forall_notMem fun η ⟨hη, hηγ⟩ ↦ ?_
    have hηγ' : η < γ := hηγ
    by_cases hηζ : η < ζ
    · exact (eq_empty_iff_forall_notMem.mp hbelow) η ⟨hη, hηζ⟩
    · have hη' := (key η (not_lt.mp hηζ) (hηγ'.trans hγξ) (hηγ'.trans hγν)).mp hη
      exact absurd (Univ.Node.delta_le hη') (not_le.mpr hηγ')
  exact ⟨Node.isTreeIncompatible_of_mem_diff hmem, Node.delta_eq_of_mem_diff hmem hmin⟩

/-- **G3 32.10–32.11** (combinatorial core). Let `eb = F_β` (heights `≥ ν`, agreeing with `w0` below
`ζ0`, differences below `ζ0`, and `diff(U) ⊆ ζ` for `U = {F_β(i,j) ↾ ν}`), and let `ea = F_α`
satisfy the pattern clauses at `ξ ≥ ζ` (heights `≥ ξ`; (P2): `F_α(i,j) ↾ ζ = F_β(i,j) ↾ ζ`;
`diff(F_α(i,j) ↾ ξ, F_α(i₀,j₀) ↾ ξ) ⊆ ζ`) with `F_α ∈ Q`. Let `s = F_α(i₀,j₀) ↾ ξ ⊥
t = F_β(i₀,j₀) ↾ ν` and `γ = Δ(s,t)`, and suppose (32.10 (iii)) that every `i` has a `j` with
`F_β(i,j) ↾ γ ∉ K`. Then every cross pair `(F_α(i), F_β(i′))` is bad (32.11, Cases A and B). -/
theorem bad_cross {K : Set (Node.{u} Bool)} {ζ0 ζ ξ ν : Omega1.{u}} {w0 : Fin n → Node.{u} Bool}
    {ea eb : Fin m → Fin n → Node.{u} Bool} {i0 : Fin m} {j0 : Fin n}
    (hζ0 : ζ0 ≤ ζ) (hζν : ζ < ν) (hζξ : ζ ≤ ξ)
    (hb : ∀ i j, ν ≤ (eb i j).len) (hbw : ∀ i j, (eb i j).trunc ζ0 = w0 j)
    (hbd : ∀ i j j', Node.diff (eb i j) (eb i j') ⊆ Iio ζ0)
    (hU : ∀ i j i' j', Node.diff ((eb i j).trunc ν) ((eb i' j').trunc ν) ⊆ Iio ζ)
    (ha : ∀ i j, ξ ≤ (ea i j).len) (haζ : ∀ i j, (ea i j).trunc ζ = (eb i j).trunc ζ)
    (had : ∀ i j, Node.diff ((ea i j).trunc ξ) ((ea i0 j0).trunc ξ) ⊆ Iio ζ)
    (haQ : ∀ i i', i ≠ i' → Bad K (ea i) (ea i'))
    (hst : IsTreeIncompatible ((ea i0 j0).trunc ξ) ((eb i0 j0).trunc ν))
    (hK : ∀ i, ∃ j,
      (eb i j).trunc (Node.delta ((ea i0 j0).trunc ξ) ((eb i0 j0).trunc ν)) ∉ K) :
    ∀ i i', Bad K (ea i) (eb i') := by
  set γ := Node.delta ((ea i0 j0).trunc ξ) ((eb i0 j0).trunc ν) with hγdef
  have hs : ζ ≤ ((ea i0 j0).trunc ξ).len := by
    rw [Univ.Node.len_trunc_of_le (ha i0 j0)]; exact hζξ
  have ht : ζ ≤ ((eb i0 j0).trunc ν).len := by
    rw [Univ.Node.len_trunc_of_le (hb i0 j0)]; exact hζν.le
  -- `ζ ≤ γ` (32.10 (i))
  have hγζ : ζ ≤ γ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((ea i0 j0).trunc ξ).trunc ζ = ((eb i0 j0).trunc ν).trunc ζ := by
      rw [trunc_trunc_of_le hζξ, trunc_trunc_of_le hζν.le]
      exact haζ i0 j0
    rw [Node.trunc_eq_trunc_iff hs ht] at h1
    exact (eq_empty_iff_forall_notMem.mp h1) γ ⟨Univ.Node.delta_mem_diff hst, hlt⟩
  have hγν : γ < ν := by
    have := Node.delta_lt_len_right hst
    rwa [Univ.Node.len_trunc_of_le (hb i0 j0)] at this
  -- 32.10 (ii): the diagonal pairs split at `γ`
  have hii : ∀ i j, IsTreeIncompatible (ea i j) (eb i j) ∧ Node.delta (ea i j) (eb i j) = γ :=
    fun i j ↦ delta_eq_of_pattern (ha i j) (ha i0 j0) (hb i j) (hb i0 j0) (haζ i j) (had i j)
      (hU i j i0 j0) hst hγζ
  have hmeet : ∀ i j, Node.meet (ea i j) (eb i j) = (eb i j).trunc γ := by
    intro i j
    obtain ⟨hinc, hΔ⟩ := hii i j
    rw [Univ.Node.meet_eq_trunc_delta hinc, ← hΔ]
    exact Node.trunc_delta_eq_trunc_delta hinc
  intro i i'
  by_cases hτ : ∀ j, (eb i j).trunc ν = (eb i' j).trunc ν
  · -- Case B: `τ(i,·) = τ(i′,·)`
    obtain ⟨j, hj⟩ := hK i
    refine ⟨j, ?_⟩
    obtain ⟨hinc, hΔ⟩ := hii i j
    have hv : (eb i j).trunc ν ≤ eb i' j := (hτ j) ▸ Univ.Node.trunc_le _ _
    have htr := Node.diff_inter_Iio_eq_of_le (Univ.Node.trunc_le (eb i j) ν) hv (ea i j)
    rw [Univ.Node.len_trunc_of_le (hb i j)] at htr
    have hmem : γ ∈ Node.diff (ea i j) (eb i' j) := by
      have h1 : γ ∈ Node.diff (eb i j) (ea i j) ∩ Iio ν := by
        refine ⟨?_, hγν⟩
        rw [Univ.Node.diff_comm, ← hΔ]
        exact Univ.Node.delta_mem_diff hinc
      rw [htr] at h1
      rw [Univ.Node.diff_comm]
      exact h1.1
    have hmin : Node.diff (ea i j) (eb i' j) ∩ Iio γ = ∅ := by
      refine eq_empty_of_forall_notMem fun η ⟨hη, hηγ⟩ ↦ ?_
      have hηγ' : η < γ := hηγ
      have h1 : η ∈ Node.diff (eb i' j) (ea i j) ∩ Iio ν := by
        refine ⟨?_, hηγ'.trans hγν⟩
        rw [Univ.Node.diff_comm]
        exact hη
      rw [← htr] at h1
      have h2 : η ∈ Node.diff (ea i j) (eb i j) := by
        rw [Univ.Node.diff_comm]
        exact h1.1
      exact absurd (Univ.Node.delta_le h2) (by rw [hΔ]; exact not_le.mpr hηγ')
    have hinc' := Node.isTreeIncompatible_of_mem_diff hmem
    refine ⟨hinc', ?_⟩
    rw [Univ.Node.meet_eq_trunc_delta hinc', Node.delta_eq_of_mem_diff hmem hmin]
    rw [← hmeet i j, Univ.Node.meet_eq_trunc_delta hinc, hΔ] at hj
    exact hj
  · -- Case A: `τ(i,·) ≠ τ(i′,·)`, hence (U**) `τ(i,j) ≠ τ(i′,j)` for all `j`
    obtain ⟨j1, hj1⟩ := not_forall.mp hτ
    have hall : ∀ j, (eb i j).trunc ν ≠ (eb i' j).trunc ν := fun j h ↦
      hj1 (trunc_eq_trunc_of_trunc_eq (hζ0.trans hζν.le) (hb i) (hb i') (hbw i) (hbw i')
        (hbd i) (hbd i') h j1)
    have hii' : i ≠ i' := by
      rintro rfl
      exact hall j1 rfl
    obtain ⟨j, -, hKj⟩ := haQ i i' hii'
    refine ⟨j, ?_⟩
    have hneζ : (eb i j).trunc ζ ≠ (eb i' j).trunc ζ := fun h ↦
      hall j (trunc_eq_of_diff_subset hζν.le (hb i j) (hb i' j) (hU i j i' j) h)
    have hζa : ζ ≤ (ea i j).len := hζξ.trans (ha i j)
    have hζa' : ζ ≤ (ea i' j).len := hζξ.trans (ha i' j)
    have hζb' : ζ ≤ (eb i' j).len := hζν.le.trans (hb i' j)
    have h1 : (ea i j).trunc ζ ≠ (eb i' j).trunc ζ := by
      rw [haζ]
      exact hneζ
    have h2 : (ea i j).trunc ζ ≠ (ea i' j).trunc ζ := by
      rw [haζ, haζ]
      exact hneζ
    obtain ⟨hinc1, hm1⟩ := meet_eq_meet_trunc_of_trunc_ne hζa hζb' h1
    obtain ⟨-, hm2⟩ := meet_eq_meet_trunc_of_trunc_ne hζa hζa' h2
    refine ⟨hinc1, ?_⟩
    rw [hm1, ← haζ i' j, ← hm2]
    exact hKj

end Comb

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
