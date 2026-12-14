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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsProps

/-!
# Shared definitions, part 5: sanity lemmas

Lemmas showing that the shared definitions are not degenerate: each notion is satisfiable, and the
clauses that carry the content of a definition have teeth. Several of them are also basic API for
the units (e.g. `cl_empty`, `Node.meet_eq_trunc_delta`, `Node.meet_le_right`, `Node.diff_flip`).

* `ω₁` layer: `closurePoints_empty`, `isClub_not_isMin`, `acc_univ`, `succ_notMem_acc` with
  `succ_mem_weakAcc` (the strict reading of Decision D-acc really differs from the weak one),
  `exists_mem_acc_gt`, `nextE_univ`.
* Trees: `cl_empty` (GF6 §1.1), `subset_cl`, `cl_subset`, `mem_cl_of_isSuccLimit`,
  `not_isATree_of_countable`, `not_isATree_univ` (the full tree has a cofinal branch),
  `IsATree.isSubtree_self`, `perp_empty`, `notMem_perp_of_mem`, `isPruned_univ`,
  `isSpecialTree_of_countable`, `IsSpecialTree.countable_of_isChain`, `not_isSpecialTree_univ`.
* Meets and flips: `Node.diff_comm`, `Node.diff_self`, `Node.isTreeIncompatible_iff_diff_nonempty`,
  `Node.delta_mem_diff`, `Node.meet_eq_trunc_delta`, `Node.len_meet`, `Node.meet_le_left`,
  `Node.meet_le_right`, `meets_subset`, `Node.flip_flip`, `Node.flip_of_len_le`, `Node.diff_flip`.
* Lines: `not_isAleph1Dense_of_countable`, `not_isAleph1Dense_omega1`,
  `IsAleph1Dense.noMinOrder`, `IsAleph1Dense.noMaxOrder`, `IsAleph1Dense.denselyOrdered`,
  `isNonStationary_of_countable`, `not_isNonStationary_omega1`, `deltaA_comm`, `deltaA_le`,
  `deltaA_mem`, `respects_empty`, `respects_singleton`.
* Interface propositions: `IsATree.phiProp_empty`, `IsATree.klmvPhi_empty`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

/-! ### Closure points, strict accumulation points, `nextE` -/

/-- With no maps, the nonzero closure points are the nonzero ordinals. -/
theorem closurePoints_empty :
    closurePoints (∅ : Set (Omega1.{u} → Omega1.{u})) = {ν | ¬ IsMin ν} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hh ↦ (notMem_empty _ hh).elim⟩⟩

/-- The nonzero ordinals form a club (F1′ with no maps). -/
theorem isClub_not_isMin : IsClub {ν : Omega1.{u} | ¬ IsMin ν} :=
  closurePoints_empty ▸ isClub_closurePoints countable_empty

/-- The strict accumulation points of `ω₁` itself are exactly the (nonzero) limits. -/
theorem acc_univ : acc (univ : Set Omega1.{u}) = {ν | Order.IsSuccLimit ν} := by
  ext ν
  refine ⟨isSuccLimit_of_mem_acc, fun hν ↦ ⟨hν.1, fun η hη ↦ ?_⟩⟩
  exact ⟨Order.succ η, mem_univ _, Order.lt_succ η, hν.succ_lt hη⟩

/-- Strictness of `acc` (Decision D-acc): a successor is never a strict accumulation point. -/
theorem succ_notMem_acc (E : Set Omega1.{u}) (ζ : Omega1.{u}) : Order.succ ζ ∉ acc E :=
  fun h ↦ Order.not_isSuccLimit_succ ζ (isSuccLimit_of_mem_acc h)

/-- Under the weak reading of "cofinal" (`η ≤ ξ < ν`), `succ ζ` would be an accumulation point of
every `E ∋ ζ`; this is why `acc` is strict (K §1.1, §3.10.2). Compare `succ_notMem_acc`. -/
theorem succ_mem_weakAcc {E : Set Omega1.{u}} {ζ : Omega1.{u}} (hζ : ζ ∈ E) :
    Order.succ ζ ∈ {ν : Omega1.{u} | ¬ IsMin ν ∧ ∀ η < ν, ∃ ξ ∈ E, η ≤ ξ ∧ ξ < ν} :=
  ⟨not_isMin_of_lt (Order.lt_succ ζ), fun _ hη ↦
    ⟨ζ, hζ, Order.le_of_lt_succ hη, Order.lt_succ ζ⟩⟩

/-- The strict accumulation points of a club are unbounded. -/
theorem exists_mem_acc_gt {E : Set Omega1.{u}} (hE : IsClub E) (α : Omega1.{u}) :
    ∃ ν ∈ acc E, α < ν := by
  obtain ⟨ν, hν, hle⟩ := (isClub_acc hE).isCofinal (Order.succ α)
  exact ⟨ν, hν, (Order.lt_succ α).trans_le hle⟩

/-- `nextE univ ξ = succ ξ`. -/
theorem nextE_univ (ξ : Omega1.{u}) : nextE univ ξ = Order.succ ξ :=
  le_antisymm (nextE_le (mem_univ _) (Order.lt_succ ξ))
    (Order.succ_le_of_lt (lt_nextE IsCofinal.univ ξ))

/-! ### Trees -/

variable {β : Type}

/-- `cl T ∅ = ∅`: the root is never added (GF6 §1.1, needed by GF6 §3.12 U4). -/
theorem cl_empty (T : Set (Node.{u} β)) : cl T ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht ↦ ?_
  rcases ht with ht | ⟨-, hlim, hall⟩
  · exact notMem_empty t ht
  · obtain ⟨ν, hν⟩ := not_isMin_iff.mp hlim.1
    exact notMem_empty _ (hall ν hν)

theorem subset_cl (T U : Set (Node.{u} β)) : U ⊆ cl T U :=
  subset_union_left

theorem cl_subset {T U : Set (Node.{u} β)} (hU : U ⊆ T) : cl T U ⊆ T :=
  union_subset hU fun _ ht ↦ ht.1

/-- `cl` adds the nodes of nonzero limit length all of whose proper restrictions lie in `U`. -/
theorem mem_cl_of_isSuccLimit {T U : Set (Node.{u} β)} {t : Node.{u} β} (ht : t ∈ T)
    (hlim : Order.IsSuccLimit t.len) (hU : ∀ ν < t.len, t.trunc ν ∈ U) : t ∈ cl T U :=
  Or.inr ⟨ht, hlim, hU⟩

theorem not_isATree_of_countable {T : Set (Node.{u} β)} (hT : T.Countable) : ¬ IsATree T :=
  fun h ↦ h.not_countable hT

/-- The constant sequence of length `α` with value `b`. -/
def Node.const (b : β) (α : Omega1.{u}) : Node.{u} β :=
  ⟨α, fun _ ↦ b⟩

theorem Node.const_mono (b : β) : Monotone (Node.const.{u} b) :=
  fun _ _ h ↦ ⟨h, fun _ _ ↦ rfl⟩

/-- The full tree `β^{<ω₁}` (`β` nonempty) is not an A-tree: the constant sequences form a cofinal
branch. So the chain clause of `IsATree` has teeth. -/
theorem not_isATree_univ [Nonempty β] : ¬ IsATree (univ : Set (Node.{u} β)) := by
  intro hT
  obtain ⟨b⟩ := ‹Nonempty β›
  exact hT.not_exists_isCofinalBranch ⟨range (Node.const b), subset_univ _,
    (Node.const_mono b).isChain_range, fun α ↦ ⟨Node.const b α, mem_range_self α, rfl⟩⟩

theorem IsATree.isSubtree_self {T : Set (Node.{u} β)} (hT : IsATree T) : IsSubtree T T :=
  ⟨subset_rfl, hT.isLowerSet, hT.not_countable⟩

theorem perp_empty (T : Set (Node.{u} β)) : perp T ∅ = {U | IsSubtree T U} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hV ↦ (notMem_empty _ hV).elim⟩⟩

theorem IsATree.self_mem_perp_empty {T : Set (Node.{u} β)} (hT : IsATree T) : T ∈ perp T ∅ :=
  (perp_empty T).symm ▸ hT.isSubtree_self

theorem not_isSubtree_of_countable {T U : Set (Node.{u} β)} (hU : U.Countable) :
    ¬ IsSubtree T U :=
  fun h ↦ h.2.2 hU

/-- `F ∩ F^⊥ = ∅`: subtrees are uncountable. -/
theorem notMem_perp_of_mem {T U : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))} (hU : U ∈ F) :
    U ∉ perp T F := by
  intro h
  have := h.2 U hU
  rw [inter_self] at this
  exact h.1.2.2 this

/-- The full tree is pruned (for nonempty `β`). -/
theorem isPruned_univ [Nonempty β] : IsPruned (univ : Set (Node.{u} β)) := by
  intro s _ γ hγ
  obtain ⟨b⟩ := ‹Nonempty β›
  classical
  refine ⟨⟨γ, fun i ↦ if h : i.1 < s.len then s.val ⟨i.1, h⟩ else b⟩, mem_univ _,
    ⟨hγ, fun i hi ↦ ?_⟩, rfl⟩
  simp [hi]

/-- Every countable set of nodes is special. -/
theorem isSpecialTree_of_countable {S : Set (Node.{u} β)} (hS : S.Countable) :
    IsSpecialTree S := by
  obtain ⟨g, hg⟩ := countable_iff_exists_injOn.mp hS
  exact ⟨g, fun s hs t ht hst h ↦ hst.ne (hg hs ht h)⟩

/-- Chains in a special set are countable. -/
theorem IsSpecialTree.countable_of_isChain {S c : Set (Node.{u} β)} (hS : IsSpecialTree S)
    (hcS : c ⊆ S) (hc : IsChain (· ≤ ·) c) : c.Countable := by
  obtain ⟨g, hg⟩ := hS
  refine countable_iff_exists_injOn.mpr ⟨g, fun s hs t ht hgst ↦ ?_⟩
  by_contra hne
  rcases hc hs ht hne with h | h
  · exact hg s (hcS hs) t (hcS ht) (lt_of_le_of_ne h hne) hgst
  · exact hg t (hcS ht) s (hcS hs) (lt_of_le_of_ne h (Ne.symm hne)) hgst.symm

/-- The full tree is not special (for nonempty `β`): `IsSpecialTree` is not trivially true. -/
theorem not_isSpecialTree_univ [Nonempty β] : ¬ IsSpecialTree (univ : Set (Node.{u} β)) := by
  intro hS
  obtain ⟨b⟩ := ‹Nonempty β›
  have hc := hS.countable_of_isChain (subset_univ (range (Node.const.{u} b)))
    (Node.const_mono b).isChain_range
  refine Omega1.not_countable_univ ((hc.image Order.EndExtensionTree.len).mono ?_)
  intro α _
  exact ⟨Node.const b α, mem_range_self α, rfl⟩

/-! ### Meets and flips -/

namespace Node

theorem diff_comm (s t : Node.{u} β) : diff s t = diff t s :=
  Set.ext fun _ ↦ ⟨fun ⟨hs, ht, h⟩ ↦ ⟨ht, hs, Ne.symm h⟩, fun ⟨ht, hs, h⟩ ↦ ⟨hs, ht, Ne.symm h⟩⟩

theorem diff_self (s : Node.{u} β) : diff s s = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ ↦ h rfl

/-- Two nodes are incomparable iff they differ at a common coordinate. -/
theorem isTreeIncompatible_iff_diff_nonempty {s t : Node.{u} β} :
    IsTreeIncompatible s t ↔ (diff s t).Nonempty := by
  rw [EndExtensionTree.isTreeIncompatible_iff_exists_diff]
  exact ⟨fun ⟨i, hs, ht, h⟩ ↦ ⟨i, hs, ht, h⟩, fun ⟨i, hs, ht, h⟩ ↦ ⟨i, hs, ht, h⟩⟩

theorem delta_mem_diff {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    delta s t ∈ diff s t :=
  csInf_mem (isTreeIncompatible_iff_diff_nonempty.mp h)

theorem delta_le {s t : Node.{u} β} {ξ : Omega1.{u}} (h : ξ ∈ diff s t) : delta s t ≤ ξ :=
  csInf_le (OrderBot.bddBelow _) h

theorem delta_comm (s t : Node.{u} β) : delta s t = delta t s := by
  rw [delta, delta, diff_comm]

/-- For incomparable nodes, `s ⊓ t = s ↾ Δ(s,t)` (Moore's meet `s ∧ t`; G1b §1.2). -/
theorem meet_eq_trunc_delta {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    meet s t = s.trunc (delta s t) := by
  have hne := isTreeIncompatible_iff_diff_nonempty.mp h
  have hlt : delta s t < min s.len t.len :=
    lt_min (delta_mem_diff h).1 (delta_mem_diff h).2.1
  unfold meet
  rw [csInf_insert (OrderBot.bddBelow _) hne]
  exact congrArg s.trunc (inf_eq_right.mpr hlt.le)

/-- For incomparable nodes, `len (s ∧ t) = Δ(s,t)`. -/
theorem len_meet {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    (meet s t).len = delta s t := by
  rw [meet_eq_trunc_delta h, len_trunc_of_le (delta_mem_diff h).1.le]

theorem meet_le_left (s t : Node.{u} β) : meet s t ≤ s :=
  trunc_le _ _

/-- `s ⊓ t` is a common initial segment of `s` and `t`. -/
theorem meet_le_right (s t : Node.{u} β) : meet s t ≤ t := by
  have hζm : sInf (insert (min s.len t.len) (diff s t)) ≤ min s.len t.len :=
    csInf_le (OrderBot.bddBelow _) (mem_insert _ _)
  have hζs := hζm.trans (min_le_left _ _)
  have hζt := hζm.trans (min_le_right _ _)
  unfold meet
  rw [trunc_of_le hζs]
  refine ⟨hζt, fun i hi ↦ ?_⟩
  by_contra hne
  have hmem : i ∈ diff s t := ⟨hi.trans_le hζs, hi.trans_le hζt, hne⟩
  exact absurd (csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem _ hmem)) (not_le.mpr hi)

@[simp] theorem len_flip (ξ : Omega1.{u}) (s : Node.{u} Bool) : (flip ξ s).len = s.len :=
  rfl

theorem flip_flip (ξ : Omega1.{u}) (s : Node.{u} Bool) : flip ξ (flip ξ s) = s := by
  refine EndExtensionTree.ext rfl fun i hi ↦ ?_
  by_cases h : i = ξ <;> simp [flip, h]

theorem flip_of_len_le {ξ : Omega1.{u}} {s : Node.{u} Bool} (h : s.len ≤ ξ) : flip ξ s = s := by
  refine EndExtensionTree.ext rfl fun i hi ↦ ?_
  simp [flip, (hi.trans_le h).ne]

/-- `σ_ξ` changes exactly the coordinate `ξ` (when `ξ < len s`). -/
theorem diff_flip {ξ : Omega1.{u}} {s : Node.{u} Bool} (h : ξ < s.len) :
    diff s (flip ξ s) = {ξ} := by
  ext η
  constructor
  · rintro ⟨hs, ht, hne⟩
    by_contra hη
    exact hne (by simp [flip, show η ≠ ξ from hη])
  · rintro rfl
    exact ⟨h, h, by simp [flip]⟩

end Node

/-- In a lower set `X`, `∧(X) ⊆ X`. -/
theorem meets_subset {X : Set (Node.{u} β)} (hX : IsLowerSet X) : meets X ⊆ X := by
  rintro _ ⟨s, hs, t, -, -, rfl⟩
  exact hX (Node.meet_le_left s t) hs

/-! ### Lines -/

/-- An uncountable set is nonempty. -/
theorem nonempty_of_not_countable {α : Type*} {s : Set α} (hs : ¬ s.Countable) : s.Nonempty :=
  nonempty_iff_ne_empty.mpr fun he ↦ hs (he ▸ countable_empty)

section Lines

variable {L : Type*} [LinearOrder L]

theorem not_isAleph1Dense_of_countable [Countable L] : ¬ IsAleph1Dense L :=
  fun h ↦ h.1.not_countable ‹_›

/-- `ω₁` is not `ℵ₁`-dense: its initial segments are countable. -/
theorem not_isAleph1Dense_omega1 : ¬ IsAleph1Dense Omega1.{u} :=
  fun h ↦ h.2.2.1 ⊥ (Omega1.countable_Iio ⊥)

theorem IsAleph1Dense.noMinOrder (h : IsAleph1Dense L) : NoMinOrder L :=
  ⟨fun b ↦ nonempty_of_not_countable (h.2.2.1 b)⟩

theorem IsAleph1Dense.noMaxOrder (h : IsAleph1Dense L) : NoMaxOrder L :=
  ⟨fun a ↦ nonempty_of_not_countable (h.2.2.2 a)⟩

theorem IsAleph1Dense.denselyOrdered (h : IsAleph1Dense L) : DenselyOrdered L :=
  ⟨fun a b hab ↦ nonempty_of_not_countable (h.2.1 a b hab)⟩

/-- Every countable line is non-stationary (`D ξ = univ`). -/
theorem isNonStationary_of_countable {L : Type u} [LinearOrder L] [Countable L] :
    IsNonStationary L := by
  refine ⟨fun _ ↦ univ, fun _ ↦ countable_univ, monotone_const, fun l hl ↦ ?_,
    iUnion_const univ, fun _ x hx ↦ (hx (mem_univ x)).elim⟩
  obtain ⟨ξ, hξ⟩ := not_isMin_iff.mp hl.1
  exact (eq_univ_of_forall fun x ↦ mem_iUnion₂.mpr ⟨ξ, hξ, mem_univ x⟩).symm

/-- `ω₁` is not non-stationary: in a well-order every convex component has a least element. So
the "no least element" clause of `IsNonStationary` has teeth. -/
theorem not_isNonStationary_omega1 : ¬ IsNonStationary Omega1.{u} := by
  rintro ⟨D, hcount, -, -, -, hcomp⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D ⊥ := by
    by_contra h
    push Not at h
    exact Omega1.not_countable_univ ((hcount ⊥).mono fun x _ ↦ h x)
  have hC : (ordConnectedComponent (D ⊥)ᶜ x).Nonempty :=
    ⟨x, self_mem_ordConnectedComponent.mpr hx⟩
  exact (hcomp ⊥ x hx).1 ⟨_, isLeast_csInf hC⟩

theorem deltaA_comm (ι : L ≃ Omega1.{u}) (x y : L) : deltaA ι x y = deltaA ι y x := by
  rw [deltaA, deltaA, min_comm, max_comm]

theorem deltaA_le (ι : L ≃ Omega1.{u}) {x y z : L} (hz : z ∈ Ico (min x y) (max x y)) :
    deltaA ι x y ≤ ι z :=
  csInf_le (OrderBot.bddBelow _) (mem_image_of_mem ι hz)

/-- For `x ≠ y`, `Δ(x,y)` is attained: it is `‖z‖` for some `z ∈ [min(x,y), max(x,y))`. -/
theorem deltaA_mem (ι : L ≃ Omega1.{u}) {x y : L} (hxy : x ≠ y) :
    ∃ z ∈ Ico (min x y) (max x y), ι z = deltaA ι x y := by
  have hne : (ι '' Ico (min x y) (max x y)).Nonempty :=
    ⟨ι (min x y), mem_image_of_mem ι ⟨le_rfl, min_lt_max.mpr hxy⟩⟩
  exact csInf_mem hne

theorem respects_empty {A D : Type*} [LinearOrder A] [LinearOrder D] (ιA : A ≃ Omega1.{u})
    (ιD : D ≃ Omega1.{u}) (ε : Omega1.{u}) : Respects ιA ιD ∅ ε :=
  ⟨fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩

/-- A single pair respects `ε` iff (R1) holds for it. -/
theorem respects_singleton {A D : Type*} [LinearOrder A] [LinearOrder D] (ιA : A ≃ Omega1.{u})
    (ιD : D ≃ Omega1.{u}) (a : A) (d : D) (ε : Omega1.{u}) :
    Respects ιA ιD {(a, d)} ε ↔ (ιA a < ε ↔ ιD d < ε) := by
  refine ⟨fun h ↦ h.1 (a, d) (Finset.mem_singleton_self _), fun h ↦ ⟨?_, ?_⟩⟩
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact h
  · intro p hp p' hp' hne
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hp'] at hne
    exact (hne rfl).elim

end Lines

/-! ### The interface propositions are satisfiable -/

/-- `PhiProp T ∅` holds for every A-tree (`U ξ = ∅`, `V ξ = T`, `E` the nonzero ordinals). -/
theorem IsATree.phiProp_empty {T : Set (Node.{u} β)} (hT : IsATree T) : PhiProp T ∅ := by
  refine ⟨fun _ ↦ ∅, fun _ ↦ T, {ν | ¬ IsMin ν}, isClub_not_isMin, fun _ ↦ Or.inr rfl,
    fun _ ↦ Or.inl hT.self_mem_perp_empty, fun t htT ht ↦ Or.inl ?_⟩
  obtain ⟨ξ, hξ⟩ := not_isMin_iff.mp ht
  exact ⟨ξ, hξ, htT⟩

/-- `KLMVPhi T ∅` holds for every A-tree (`E = ω₁`, `N ν = {T}`). -/
theorem IsATree.klmvPhi_empty {T : Set (Node.{u} β)} (hT : IsATree T) : KLMVPhi T ∅ := by
  refine ⟨univ, fun _ ↦ {T}, IsClub.univ, fun _ _ ↦ ⟨countable_singleton T, ?_⟩,
    fun ν hν ↦ ?_, fun _ _ t ht _ ↦ Or.inr ⟨T, ⟨hT.self_mem_perp_empty, mem_singleton T⟩, ht⟩⟩
  · rintro _ rfl
    exact Or.inr hT.self_mem_perp_empty
  · obtain ⟨η, hη⟩ := not_isMin_iff.mp hν.1
    exact (biUnion_const (s := univ ∩ Iio ν) ⟨η, mem_univ η, hη⟩ {T}).symm

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
