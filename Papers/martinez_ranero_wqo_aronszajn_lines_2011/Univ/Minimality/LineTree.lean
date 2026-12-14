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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Club
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Branch
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.TreeLex

/-!
# Lemma F3 (Fact 2.2 corrected; GF6 §3.2): the tree `T_A` of an Aronszajn line

Let `A` be an Aronszajn line and `ι : A ≃ ω₁`; put `a_x(ζ) = 1` iff `ι⁻¹(ζ) <_A x`.

* (a) `exists_club_delta_lt`: there is a club `E` with `Δ_A(x,y) < next_E(min(‖x‖,‖y‖))` for
  `x ≠ y` (Step F3.2; RM-8: the printed `min(E ∖ α)` is off by one when `α ∈ E`).
* (b) `isATree_lineTree`: `T_A = {a_x ↾ η : x ∈ A, η ≤ next_E(‖x‖)}` (`lineTree`) is an A-tree
  (Step F3.3).
* (c) `lineNode_strictMono`, `lineNodeEmb`: `x ↦ a_x ↾ next_E(‖x‖)` (`lineNode`) is an order
  embedding `A ↪o (T_A, <_lex)` (Step F3.4).
* Step F3.4 itself: `firstDiffLt_lineSeq` (for `x < y` the nodes agree below `Δ(x,y)`, both are
  longer than `Δ(x,y)`, and `a_x(Δ) = 0 < 1 = a_y(Δ)`), `lineNode_firstDiff` (the same for
  `lineNode`, stated with truncations at `Δ` and `Δ + 1`, as used in G1c D1), and
  `isTreeIncompatible_lineNode` (distinct points give incomparable nodes).

Clauses (b) and (c) are stated for any club `E` with property (a).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Minimality

variable {A : Type u} [LinearOrder A]

/-- `a_x ↾ η` (GF6 §3.2): the node of length `η` with `a_x(ζ) = 1` iff `ι⁻¹(ζ) <_A x`. -/
def lineSeq (ι : A ≃ Omega1.{u}) (x : A) (η : Omega1.{u}) : Node.{u} Bool :=
  ⟨η, fun ζ ↦ decide (ι.symm ζ.1 < x)⟩

@[simp] theorem len_lineSeq (ι : A ≃ Omega1.{u}) (x : A) (η : Omega1.{u}) :
    (lineSeq ι x η).len = η :=
  rfl

theorem val_lineSeq (ι : A ≃ Omega1.{u}) (x : A) (η : Omega1.{u}) (ζ : Iio η) :
    (lineSeq ι x η).val ζ = decide (ι.symm ζ.1 < x) :=
  rfl

/-- `T_A = {a_x ↾ η : x ∈ A, η ≤ next_E(‖x‖)}` (GF6 §3.2, Lemma F3(b)). -/
def lineTree (ι : A ≃ Omega1.{u}) (E : Set Omega1.{u}) : Set (Node.{u} Bool) :=
  {t | ∃ x η, η ≤ nextE E (ι x) ∧ lineSeq ι x η = t}

theorem lineSeq_mem_lineTree {ι : A ≃ Omega1.{u}} {E : Set Omega1.{u}} {x : A} {η : Omega1.{u}}
    (h : η ≤ nextE E (ι x)) : lineSeq ι x η ∈ lineTree ι E :=
  ⟨x, η, h, rfl⟩

/-- `x ↦ a_x ↾ next_E(‖x‖)` as a point of `(T_A, <_lex)` (GF6 §3.2, Lemma F3(c)). -/
noncomputable def lineNode (ι : A ≃ Omega1.{u}) (E : Set Omega1.{u}) (x : A) :
    toLexSet (lineTree ι E) :=
  toLexSet.mk (lineSeq ι x (nextE E (ι x))) (lineSeq_mem_lineTree le_rfl)

@[simp] theorem node_lineNode (ι : A ≃ Omega1.{u}) (E : Set Omega1.{u}) (x : A) :
    (lineNode ι E x).node = lineSeq ι x (nextE E (ι x)) :=
  rfl

/-- Step F3.1 (GF6 §3.2): `a_x ↾ γ = a_y ↾ γ` when `x ~_γ y`. -/
theorem lineSeq_eq_of_sim {ι : A ≃ Omega1.{u}} {γ : Omega1.{u}} {x y : A} (h : Sim ι γ x y) :
    lineSeq ι x γ = lineSeq ι y γ := by
  refine EndExtensionTree.ext rfl fun ζ hζ ↦ ?_
  change decide (ι.symm ζ < x) = decide (ι.symm ζ < y)
  exact decide_eq_decide.mpr (h.lt_iff_lt (by rwa [Equiv.apply_symm_apply]))

/-- **Step F3.4** (GF6 §3.2): for `x < y` and lengths `η, η' > Δ(x,y)`, the nodes `a_x ↾ η` and
`a_y ↾ η'` agree below `Δ(x,y)` and `a_x(Δ) = 0 < 1 = a_y(Δ)` (Step F3.1). -/
theorem firstDiffLt_lineSeq {ι : A ≃ Omega1.{u}} {x y : A} (hxy : x < y) {η η' : Omega1.{u}}
    (hη : deltaA ι x y < η) (hη' : deltaA ι x y < η') :
    EndExtensionLex.FirstDiffLt (lineSeq ι x η) (lineSeq ι y η') := by
  have hsim : Sim ι (deltaA ι x y) x y := (le_deltaA_iff hxy.ne).mp le_rfl
  obtain ⟨z, hz, hzΔ⟩ := deltaA_mem ι hxy.ne
  rw [min_eq_left hxy.le, max_eq_right hxy.le] at hz
  refine ⟨deltaA ι x y, hη, hη', fun i hi ↦ ?_, ?_⟩
  · change decide (ι.symm i < x) = decide (ι.symm i < y)
    exact decide_eq_decide.mpr (hsim.lt_iff_lt (by rwa [Equiv.apply_symm_apply]))
  · change decide (ι.symm (deltaA ι x y) < x) < decide (ι.symm (deltaA ι x y) < y)
    rw [← hzΔ, Equiv.symm_apply_apply, decide_eq_false (not_lt.mpr hz.1), decide_eq_true hz.2]
    exact Bool.false_lt_true

/-- **Lemma F3(a)** (GF6 §3.2, Step F3.2; RM-8): a club `E` with
`Δ_A(x,y) < next_E(min(‖x‖,‖y‖))` for all `x ≠ y`. It is the club of closure points of
`ζ ↦ h_A(ι⁻¹ζ)`, where `h_A(x)` bounds `Δ_A(x,·)` (G2 L4). -/
theorem exists_club_delta_lt (ι : A ≃ Omega1.{u}) (hA : Order.IsAronszajnLine A) :
    ∃ E, IsClub E ∧ ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)) := by
  choose h hh using exists_deltaA_bound hA ι
  obtain ⟨C, hC, hCP⟩ := clubMany_closed₁' (fun ζ ↦ h (ι.symm ζ))
  have key : ∀ x y, x ≠ y → deltaA ι x y < nextE C (ι x) := by
    intro x y hxy
    have hε := hCP _ (nextE_mem hC.isCofinal (ι x))
    have hx : h x < nextE C (ι x) := by
      simpa using hε.2 (ι x) (lt_nextE hC.isCofinal (ι x))
    exact (hh x y hxy.symm).trans hx
  refine ⟨C, hC, fun x y hxy ↦ ?_⟩
  rcases le_total (ι x) (ι y) with hle | hle
  · rw [min_eq_left hle]
    exact key x y hxy
  · rw [min_eq_right hle, deltaA_symm]
    exact key y x hxy.symm

section Tree

variable {ι : A ≃ Omega1.{u}} {E : Set Omega1.{u}}

/-- **Lemma F3(c)** (GF6 §3.2, Step F3.4): under (a), `x ↦ a_x ↾ next_E(‖x‖)` is strictly
increasing into `(T_A, <_lex)`. -/
theorem lineNode_strictMono (hE : IsCofinal E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) :
    StrictMono (lineNode ι E) := by
  intro x y hxy
  refine toLexSet.lt_iff.mpr (Or.inr ?_)
  have h := hΔ x y hxy.ne
  exact firstDiffLt_lineSeq hxy (h.trans_le (nextE_mono hE (min_le_left _ _)))
    (h.trans_le (nextE_mono hE (min_le_right _ _)))

/-- **Lemma F3(c)** (GF6 §3.2): the order embedding `A ↪o (T_A, <_lex)`. -/
noncomputable def lineNodeEmb (hE : IsCofinal E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) :
    A ↪o toLexSet (lineTree ι E) :=
  OrderEmbedding.ofStrictMono (lineNode ι E) (lineNode_strictMono hE hΔ)

@[simp] theorem lineNodeEmb_apply (hE : IsCofinal E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) (x : A) :
    lineNodeEmb hE hΔ x = lineNode ι E x :=
  rfl

/-- **Step F3.4** (GF6 §3.2): under (a), distinct points give incomparable nodes. -/
theorem isTreeIncompatible_lineNode (hE : IsCofinal E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) {x y : A} (hxy : x ≠ y) :
    IsTreeIncompatible (lineNode ι E x).node (lineNode ι E y).node := by
  have key : ∀ x y : A, x < y →
      IsTreeIncompatible (lineNode ι E x).node (lineNode ι E y).node := by
    intro x y hxy
    have h := hΔ x y hxy.ne
    exact isTreeIncompatible_of_firstDiffLt (firstDiffLt_lineSeq hxy
      (h.trans_le (nextE_mono hE (min_le_left _ _)))
      (h.trans_le (nextE_mono hE (min_le_right _ _))))
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h
  · exact (key y x h).symm

/-- `(a_x ↾ η) ↾ γ = a_x ↾ γ` for `γ ≤ η`. -/
theorem trunc_lineSeq (ι : A ≃ Omega1.{u}) (x : A) {γ η : Omega1.{u}} (h : γ ≤ η) :
    Node.trunc (lineSeq ι x η) γ = lineSeq ι x γ := by
  rw [Node.trunc_of_le (by rwa [len_lineSeq])]
  rfl

/-- **Step F3.4** (GF6 §3.2; used in G1c D1): under (a), for `x ≠ y` the nodes `lineNode x` and
`lineNode y` both have length `> Δ_A(x,y)`, agree below `Δ_A(x,y)` (equal truncations at `Δ`)
and differ at `Δ_A(x,y)` (different truncations at `Δ + 1`). -/
theorem lineNode_firstDiff (hE : IsCofinal E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) {x y : A} (hxy : x ≠ y) :
    deltaA ι x y < (lineNode ι E x).node.len ∧ deltaA ι x y < (lineNode ι E y).node.len ∧
      Node.trunc (lineNode ι E x).node (deltaA ι x y) =
        Node.trunc (lineNode ι E y).node (deltaA ι x y) ∧
      Node.trunc (lineNode ι E x).node (Order.succ (deltaA ι x y)) ≠
        Node.trunc (lineNode ι E y).node (Order.succ (deltaA ι x y)) := by
  have hx : deltaA ι x y < nextE E (ι x) :=
    (hΔ x y hxy).trans_le (nextE_mono hE (min_le_left _ _))
  have hy : deltaA ι x y < nextE E (ι y) :=
    (hΔ x y hxy).trans_le (nextE_mono hE (min_le_right _ _))
  simp only [node_lineNode, len_lineSeq]
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [trunc_lineSeq ι x hx.le, trunc_lineSeq ι y hy.le]
    exact lineSeq_eq_of_sim ((le_deltaA_iff hxy).mp le_rfl)
  · rw [trunc_lineSeq ι x (Order.succ_le_of_lt hx), trunc_lineSeq ι y (Order.succ_le_of_lt hy)]
    intro heq
    have hs : deltaA ι y x < Order.succ (deltaA ι x y) := by
      rw [deltaA_symm]
      exact Order.lt_succ _
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (isTreeIncompatible_of_firstDiffLt
        (firstDiffLt_lineSeq (ι := ι) h (Order.lt_succ _) (Order.lt_succ _))).1 heq.le
    · exact (isTreeIncompatible_of_firstDiffLt
        (firstDiffLt_lineSeq (ι := ι) h hs hs)).1 heq.symm.le

/-- **Lemma F3(b)** (GF6 §3.2, Step F3.3): under (a), `T_A` is an A-tree: a lower set, uncountable
(F3.4), with countable levels (F3.1 and G2 L2), and without a cofinal branch (limit points of `E`
and G2 L6). -/
theorem isATree_lineTree (hA : Order.IsAronszajnLine A) (hE : IsClub E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) :
    IsATree (lineTree ι E) := by
  refine isATree_iff.mpr ⟨?_, ?_, fun η ↦ ?_, ?_⟩
  · rintro t s hst ⟨x, η, hη, rfl⟩
    exact ⟨x, s.len, hst.1.trans hη, EndExtensionTree.ext rfl fun i hi ↦ (hst.2 i hi).symm⟩
  · intro hc
    have : Uncountable A := hA.1
    have : Countable (lineTree ι E) := hc.to_subtype
    have hinj : Function.Injective fun x : A ↦
        (⟨lineSeq ι x (nextE E (ι x)), lineSeq_mem_lineTree le_rfl⟩ : lineTree ι E) :=
      fun x y h ↦ (lineNode_strictMono hE.isCofinal hΔ).injective
        (toLexSet.ext (congrArg Subtype.val h))
    exact not_countable (α := A) hinj.countable
  · have := countable_quotient_sim hA ι η
    refine (countable_range (Quotient.lift (s := simSetoid ι η) (fun x ↦ lineSeq ι x η)
      fun x y h ↦ lineSeq_eq_of_sim (simSetoid_r.mp h))).mono ?_
    rintro t ⟨⟨x, η', -, rfl⟩, hlen⟩
    change η' = η at hlen
    subst hlen
    exact ⟨Quotient.mk _ x, rfl⟩
  · rintro ⟨b, hbT, hbc, hlen⟩
    let B : Omega1.{u} → Prop := fun ζ ↦ ∃ t ∈ b, ∃ h : ζ < t.len, t.val ⟨ζ, h⟩ = true
    have hB : ∀ t ∈ b, ∀ ζ (h : ζ < t.len), (B ζ ↔ t.val ⟨ζ, h⟩ = true) := by
      intro t ht ζ h
      refine ⟨?_, fun hv ↦ ⟨t, ht, h, hv⟩⟩
      rintro ⟨t', ht', h', hv⟩
      rcases eq_or_ne t t' with rfl | hne
      · exact hv
      rcases hbc ht ht' hne with hle | hle
      · exact (EndExtensionTree.val_eq_of_le hle h).trans hv
      · exact (EndExtensionTree.val_eq_of_le hle h').symm.trans hv
    refine no_cofinal_branch hA ι B fun γ ↦ ?_
    obtain ⟨η, hηacc, hγη⟩ := (isClub_acc hE).isCofinal γ
    obtain ⟨t, htb, htlen⟩ := hlen η
    obtain ⟨x, η', hη', rfl⟩ := hbT htb
    change η' = η at htlen
    subst htlen
    have hxη : η' ≤ ι x := by
      by_contra hlt
      obtain ⟨ξ, hξE, hxξ, hξη⟩ := (mem_acc.mp hηacc).2 (ι x) (not_le.mp hlt)
      exact absurd (hη'.trans (nextE_le hξE hxξ)) (not_le.mpr hξη)
    refine ⟨x, hγη.trans hxη, fun ζ hζ ↦ ?_⟩
    rw [hB _ htb ζ (hζ.trans_le hγη)]
    change ι.symm ζ < x ↔ decide (ι.symm ζ < x) = true
    exact decide_eq_true_iff.symm

end Tree

/-- **Lemma F3** (GF6 §1.3, §3.2), packaged: for an Aronszajn line `A` and `ι : A ≃ ω₁` there is a
club `E` with (a), such that `T_A = lineTree ι E` is an A-tree (b) and `A ↪o (T_A, <_lex)` via
`lineNode` (c). -/
theorem exists_lineTree (ι : A ≃ Omega1.{u}) (hA : Order.IsAronszajnLine A) :
    ∃ E, IsClub E ∧ (∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) ∧
      IsATree (lineTree ι E) ∧ StrictMono (lineNode ι E) := by
  obtain ⟨E, hE, hΔ⟩ := exists_club_delta_lt ι hA
  exact ⟨E, hE, hΔ, isATree_lineTree hA hE hΔ, lineNode_strictMono hE.isCofinal hΔ⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
