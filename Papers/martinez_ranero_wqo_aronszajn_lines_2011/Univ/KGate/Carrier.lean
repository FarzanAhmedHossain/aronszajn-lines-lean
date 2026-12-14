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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsSanity

/-!
# K-gate, part 1: the carrier, `gap`, `Perp`, `Σ^i` and Lemma K2.1 (K §1.4, §3.2, §3.4)

* `KX β := ω₁ ⊕ Set (Node β)` (K §1.4): ordinal codes `o(α) = Sum.inl α` and set codes
  `c(A) = Sum.inr A`. It lives in `Type u`, like `Node.{u} β`.
* `gap Q`: the least `α` with `o(α) ∉ Q` (K §1.4, §3.2), with (G1) `inl_mem_of_lt_gap`,
  `inl_gap_notMem`, (G2) `gap_mono` and (G3) `gap_eq_of`.
* `Perp T F τ i M` and `SigmaK T F τ i M` (K §1.4): the carrier form of [KLMV]'s `Σ^i_F`, with
  `t_M := τ (gap M) i`.
* Lemma K2.1 (openness, K §3.4): `sigmaK_of_witness`, and the Ellentuck-openness statement
  `sigmaK_isOpen`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset

variable {β : Type}

/-- The carrier `X := ω₁ ⊕ Set (Node β)` of the K-gate (K §1.4, §5.1): `Sum.inl α` is the ordinal
code `o(α)` and `Sum.inr A` is the set code `c(A)`. It plays the role of [KLMV]'s `H(ω₂)`. -/
abbrev KX (β : Type) : Type u := Omega1.{u} ⊕ Set (Node.{u} β)

/-! ### `gap` (K §1.4, §3.2) -/

/-- Some ordinal is not coded in a countable `Q ⊆ X` (K §3.2). -/
theorem gap_nonempty (Q : CountableSubset (KX.{u} β)) :
    {α : Omega1.{u} | (Sum.inl α : KX.{u} β) ∉ Q}.Nonempty := by
  have hc : (Sum.inl ⁻¹' (Q : Set (KX.{u} β)) : Set Omega1.{u}).Countable :=
    Q.countable_coe.preimage Sum.inl_injective
  obtain ⟨x, hx⟩ := Omega1.exists_gt_of_countable hc
  exact ⟨x, fun hxQ ↦ lt_irrefl x (hx x hxQ)⟩

/-- `gap(Q) := min {α : o(α) ∉ Q}`, the least uncoded ordinal (K §1.4). It replaces [KLMV]'s
`Q ∩ ω₁`; it must be the least uncoded ordinal and not an order type (K §4.2 item 2). -/
noncomputable def gap (Q : CountableSubset (KX.{u} β)) : Omega1.{u} :=
  sInf {α : Omega1.{u} | (Sum.inl α : KX.{u} β) ∉ Q}

/-- (G1), first half (K §1.4): `o(α) ∈ Q` for every `α < gap Q`. -/
theorem inl_mem_of_lt_gap {Q : CountableSubset (KX.{u} β)} {α : Omega1.{u}} (h : α < gap Q) :
    (Sum.inl α : KX.{u} β) ∈ Q := by
  by_contra hα
  exact notMem_of_lt_csInf h (OrderBot.bddBelow _) hα

/-- (G1), second half (K §1.4): `o(gap Q) ∉ Q`. -/
theorem inl_gap_notMem (Q : CountableSubset (KX.{u} β)) : (Sum.inl (gap Q) : KX.{u} β) ∉ Q :=
  csInf_mem (gap_nonempty Q)

/-- Minimality of `gap` (K §3.2): if `o(α) ∉ Q`, then `gap Q ≤ α`. -/
theorem gap_le_of_inl_notMem {Q : CountableSubset (KX.{u} β)} {α : Omega1.{u}}
    (h : (Sum.inl α : KX.{u} β) ∉ Q) : gap Q ≤ α :=
  csInf_le (OrderBot.bddBelow _) h

/-- (G2) (K §1.4): `Q' ⊆ Q → gap Q' ≤ gap Q`. -/
theorem gap_mono {Q' Q : CountableSubset (KX.{u} β)} (h : Q' ≤ Q) : gap Q' ≤ gap Q :=
  gap_le_of_inl_notMem fun hQ' ↦ inl_gap_notMem Q (h hQ')

/-- (G3) (K §1.4): if the coded ordinals of `Q` are exactly `Iio ν`, then `gap Q = ν`. -/
theorem gap_eq_of {Q : CountableSubset (KX.{u} β)} {ν : Omega1.{u}}
    (h : ∀ α, (Sum.inl α : KX.{u} β) ∈ Q ↔ α < ν) : gap Q = ν := by
  refine le_antisymm (gap_le_of_inl_notMem fun hν ↦ lt_irrefl ν ((h ν).mp hν)) ?_
  by_contra hlt
  exact inl_gap_notMem Q ((h _).mpr (not_le.mp hlt))

/-! ### `Perp` and `Σ^i` (K §1.4) -/

variable (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) (τ : Omega1.{u} → ℕ → Node.{u} β)
  (i : ℕ)

/-- `Perp(M) :⟺ ∃ S ∈ F^⊥, c(S) ∈ M ∧ t_M ∈ S`, where `t_M := τ (gap M) i` (K §1.4). -/
def Perp (M : CountableSubset (KX.{u} β)) : Prop :=
  ∃ S ∈ perp T F, (Sum.inr S : KX.{u} β) ∈ M ∧ τ (gap M) i ∈ S

/-- `Σ^i(M) := {P : Perp(M) ∨ ∃ A ∈ F, c(A) ∈ P ∧ t_M ↾ gap(P) ∈ A}` (K §1.4), the carrier form of
[KLMV]'s `Σ^i_F` (proof of Theorem 3.7): no domain restriction and no escape clause. -/
def SigmaK (M : CountableSubset (KX.{u} β)) : Set (CountableSubset (KX.{u} β)) :=
  {P | Perp T F τ i M ∨ ∃ A ∈ F, (Sum.inr A : KX.{u} β) ∈ P ∧ (τ (gap M) i).trunc (gap P) ∈ A}

variable {T F τ i}

theorem mem_sigmaK_iff {M P : CountableSubset (KX.{u} β)} :
    P ∈ SigmaK T F τ i M ↔
      Perp T F τ i M ∨ ∃ A ∈ F, (Sum.inr A : KX.{u} β) ∈ P ∧ (τ (gap M) i).trunc (gap P) ∈ A :=
  Iff.rfl

/-- If `Perp(M)`, then `Σ^i(M)` is everything (K §1.4). -/
theorem mem_sigmaK_of_perp {M : CountableSubset (KX.{u} β)} (hM : Perp T F τ i M)
    (P : CountableSubset (KX.{u} β)) : P ∈ SigmaK T F τ i M :=
  Or.inl hM

/-- **Lemma K2.1** (openness; K §1.7, §3.4). If `A ∈ F` witnesses `P ∈ Σ^i(M)` (that is,
`t_M ↾ gap(P) ∈ A`) and `c(A) ∈ P' ⊆ P`, then `A` witnesses `P' ∈ Σ^i(M)`. Only the lowerness of
the members of `F` is used. -/
theorem sigmaK_of_witness (hFl : ∀ A ∈ F, IsLowerSet A) {M P P' : CountableSubset (KX.{u} β)}
    {A : Set (Node.{u} β)} (hA : A ∈ F) (hAP' : (Sum.inr A : KX.{u} β) ∈ P') (hP' : P' ≤ P)
    (hw : (τ (gap M) i).trunc (gap P) ∈ A) : P' ∈ SigmaK T F τ i M :=
  Or.inr ⟨A, hA, hAP', hFl A hA (Node.trunc_mono _ (gap_mono hP')) hw⟩

/-- Lemma K2.1, Ellentuck form (K §1.6, §3.4): every `P ∈ Σ^i(M)` has a finite (at most one-point)
`x ⊆ P` with `[x, P] ⊆ Σ^i(M)`. -/
theorem sigmaK_isOpen (hFl : ∀ A ∈ F, IsLowerSet A) {M P : CountableSubset (KX.{u} β)}
    (hP : P ∈ SigmaK T F τ i M) :
    ∃ x : Finset (KX.{u} β), (∀ z ∈ x, z ∈ P) ∧
      ∀ P' : CountableSubset (KX.{u} β), (∀ z ∈ x, z ∈ P') → P' ≤ P → P' ∈ SigmaK T F τ i M := by
  rcases hP with hperp | ⟨A, hA, hAP, hw⟩
  · exact ⟨∅, by simp, fun P' _ _ ↦ Or.inl hperp⟩
  · refine ⟨{Sum.inr A}, by simpa using hAP, fun P' hx hP' ↦ ?_⟩
    exact sigmaK_of_witness hFl hA (hx _ (Finset.mem_singleton_self _)) hP' hw

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
