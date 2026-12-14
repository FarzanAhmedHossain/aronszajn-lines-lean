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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Special
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Generic
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Proper

/-!
# G1a Theorem A, Lemma 11 and Lemma 12

G1a Steps 11 and 12.

* **Theorem A** `exists_clubIso` (blueprint B9): under PFA, any two pruned Aronszajn trees
  `S ⊆ β^{<ω₁}`, `T ⊆ β'^{<ω₁}` are club isomorphic by a length-preserving isomorphism.
  `exists_clubIso'` is the blueprint's `Nonempty (restrictClub S E ≃o restrictClub T E)` form.
* **Lemma 11** `isATree_prunedPart`, `isPruned_prunedPart` (ZFC): the pruned part `T^X` of an
  A-tree `T` along an uncountable `X ⊆ T` is a pruned A-tree.
* **Lemma 12** `isPruned_of_coherent` (ZFC): an A-tree that is coherent on levels and closed under
  finite changes is pruned; `IsStandingTree.isPruned` is the case of the standing hypotheses
  (H1)–(H4) (finite changes as iterated flips).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β β' : Type}

/-! ### Theorem A -/

/-- **G1a Theorem A** (blueprint B9; Step 11): assume PFA. If `S ⊆ β^{<ω₁}` and `T ⊆ β'^{<ω₁}` are
pruned Aronszajn trees, there are a club `E ⊆ ω₁` and an order isomorphism
`F̄ : S ↾ E ≃o T ↾ E` with `len F̄(s) = len s`. -/
theorem exists_clubIso (hPFA : Forcing.ProperForcingAxiom.{u}) {S : Set (Node.{u} β)}
    {T : Set (Node.{u} β')} (hS : IsATree S) (hT : IsATree T) (hSp : IsPruned S)
    (hTp : IsPruned T) :
    ∃ E : Set Omega1.{u}, IsClub E ∧
      ∃ F : restrictClub S E ≃o restrictClub T E, ∀ s, (F s).1.len = s.1.len := by
  -- 1. Theorem B: specializing maps
  obtain ⟨gS, hgS⟩ := isSpecialTree_of_pfa hPFA hS
  obtain ⟨gT, hgT⟩ := isSpecialTree_of_pfa hPFA hT
  -- 2. Lemma 1: the splitting club
  obtain ⟨C₀, hC₀, hC₀lim, hsplS, hsplT⟩ := exists_splitting_club hS hSp hT hTp
  -- 3. Lemma 7: `P(S, T, C₀)` is proper
  have : Forcing.IsProper (ClubIsoCond S T C₀) :=
    ClubIsoCond.isProper hS hT hC₀ hC₀lim hgS hgT
  -- 4. Lemma 8 and PFA
  obtain ⟨G, hG⟩ := hPFA (ClubIsoCond S T C₀) (ClubIsoCond.denseFamily S T C₀)
    (ClubIsoCond.isDense_of_mem_denseFamily hS hSp hT hTp hC₀.isCofinal hC₀lim hsplS hsplT)
    (ClubIsoCond.mk_denseFamily_le hS.countable_level hT.countable_level)
  -- 5. Lemma 9: the read-off
  obtain ⟨hCcof, hR⟩ := ClubIsoCond.isLevelIso_of_generic G hG
  -- 6. Lemma 10: closing up
  obtain ⟨F, hFlen, -⟩ := hR.exists_orderIso hS.isLowerSet hT.isLowerSet hSp hTp hCcof
  exact ⟨_, isClub_clubClosure hCcof, F, hFlen⟩

/-- Theorem A in the blueprint's B9 form. -/
theorem exists_clubIso' (hPFA : Forcing.ProperForcingAxiom.{u}) {S : Set (Node.{u} β)}
    {T : Set (Node.{u} β')} (hS : IsATree S) (hT : IsATree T) (hSp : IsPruned S)
    (hTp : IsPruned T) :
    ∃ E : Set Omega1.{u}, IsClub E ∧ Nonempty (restrictClub S E ≃o restrictClub T E) := by
  obtain ⟨E, hE, F, -⟩ := exists_clubIso hPFA hS hT hSp hTp
  exact ⟨E, hE, ⟨F⟩⟩

/-! ### Lemma 11: the pruned part -/

section PrunedPart

variable {T X : Set (Node.{u} β)}

theorem prunedPart_subset (T X : Set (Node.{u} β)) : prunedPart T X ⊆ T :=
  fun _ hs ↦ hs.1

/-- **G1a Lemma 11**, pruned half: the pruned part `T^X` is pruned (pigeonhole on `T_γ`). -/
theorem isPruned_prunedPart (hT : IsATree T) (hXT : X ⊆ T) : IsPruned (prunedPart T X) := by
  rintro s ⟨hsT, hsX⟩ γ hsγ
  -- uncountably many `x ∈ X` above `s` have length `≥ γ`
  have hlong : ¬ {x | x ∈ X ∧ s ≤ x ∧ γ ≤ x.len}.Countable := by
    intro hc
    have hshort : {x | x ∈ X ∧ s ≤ x ∧ x.len < γ}.Countable := by
      refine (countable_setOf_len_lt hT.countable_level γ).mono ?_
      intro x hx
      exact ⟨hXT hx.1, hx.2.2⟩
    refine hsX ((hc.union hshort).mono ?_)
    rintro x ⟨hx, hsx⟩
    rcases le_or_gt γ x.len with h | h
    · exact Or.inl ⟨hx, hsx, h⟩
    · exact Or.inr ⟨hx, hsx, h⟩
  have hmaps : MapsTo (fun x ↦ x.trunc γ) {x | x ∈ X ∧ s ≤ x ∧ γ ≤ x.len} (level T γ) :=
    fun x hx ↦ ⟨hT.trunc_mem (hXT hx.1) γ, Node.len_trunc_of_le hx.2.2⟩
  obtain ⟨s', hs'T, hs'⟩ :=
    exists_not_countable_fiber_of_mapsTo hlong (hT.countable_level γ) hmaps
  obtain ⟨x, ⟨hx, hsx, hγx⟩, hxs'⟩ := nonempty_of_not_countable hs'
  refine ⟨s', ⟨hs'T.1, fun hc ↦ hs' (hc.mono ?_)⟩, ?_, hs'T.2⟩
  · rintro y ⟨⟨hy, -, hγy⟩, rfl⟩
    exact ⟨hy, Node.trunc_le y γ⟩
  · rw [← hxs']
    exact Node.le_trunc_of_le hsx hsγ

/-- **G1a Lemma 11**: for an A-tree `T` and an uncountable `X ⊆ T`, the pruned part `T^X` is an
A-tree. -/
theorem isATree_prunedPart (hT : IsATree T) (hXT : X ⊆ T) (hX : ¬ X.Countable) :
    IsATree (prunedPart T X) where
  isLowerSet := by
    rintro s' s hss' ⟨hsT, hsX⟩
    refine ⟨hT.isLowerSet hss' hsT, fun hc ↦ hsX (hc.mono ?_)⟩
    rintro x ⟨hx, hsx⟩
    exact ⟨hx, hss'.trans hsx⟩
  not_countable := by
    intro hc
    have hbot : (⊥ : Node.{u} β) ∈ prunedPart T X := by
      refine ⟨IsATree.bot_mem hT, fun hc' ↦ hX (hc'.mono ?_)⟩
      intro x hx
      exact ⟨hx, bot_le⟩
    refine Omega1.not_countable_univ ((hc.image fun t ↦ t.len).mono ?_)
    intro γ _
    obtain ⟨t, ht, -, hlen⟩ := isPruned_prunedPart hT hXT ⊥ hbot γ (by simp)
    exact ⟨t, ht, hlen⟩
  countable_level α := by
    refine (hT.countable_level α).mono ?_
    intro s hs
    exact ⟨hs.1.1, hs.2⟩
  countable_of_isChain c hc hchain :=
    hT.countable_of_isChain c (hc.trans (prunedPart_subset T X)) hchain

end PrunedPart

/-! ### Lemma 12: coherent trees closed under finite changes are pruned -/

/-- **G1a Lemma 12**: an A-tree `T` that is coherent on levels (`s, t ∈ T_γ` differ at finitely many
places) and closed under finite changes is pruned. -/
theorem isPruned_of_coherent {T : Set (Node.{u} β)} (hT : IsATree T)
    (hcoh : ∀ s ∈ T, ∀ t ∈ T, s.len = t.len → (Node.diff s t).Finite)
    (hfin : ∀ s ∈ T, ∀ t : Node.{u} β, t.len = s.len → (Node.diff s t).Finite → t ∈ T) :
    IsPruned T := by
  intro s hs γ hsγ
  obtain ⟨t, htT, htlen⟩ := hT.nonempty_level γ
  -- `t'` agrees with `s` below `len s` and with `t` on `[len s, γ)`
  let t' : Node.{u} β := ⟨γ, fun i ↦ if h : i.1 < s.len then s.val ⟨i.1, h⟩ else
    t.val ⟨i.1, lt_of_lt_of_eq i.2 htlen.symm⟩⟩
  have hst' : s ≤ t' := by
    refine EndExtensionTree.le_iff.mpr ⟨hsγ, fun i hi ↦ ?_⟩
    change s.val ⟨i, hi⟩ = dite (i < s.len) _ _
    rw [dite_eq_left hi]
  have hdiff : Node.diff t t' ⊆ Node.diff (t.trunc s.len) s := by
    rintro ξ ⟨hξt, hξt', hne⟩
    have hξs : ξ < s.len := by
      by_contra h
      apply hne
      change _ = dite (ξ < s.len) _ _
      rw [dite_eq_right h]
    have hle : s.len ≤ t.len := htlen ▸ hsγ
    refine ⟨by rw [Node.len_trunc_of_le hle]; exact hξs, hξs, ?_⟩
    have h1 : (t.trunc s.len).val ⟨ξ, by rw [Node.len_trunc_of_le hle]; exact hξs⟩ =
        t.val ⟨ξ, hξt⟩ := by
      have := (EndExtensionTree.le_iff.mp (Node.trunc_le t s.len)).2 ξ
        (by rw [Node.len_trunc_of_le hle]; exact hξs)
      exact this
    have h2 : t'.val ⟨ξ, hξt'⟩ = s.val ⟨ξ, hξs⟩ := by
      change dite (ξ < s.len) _ _ = _
      rw [dite_eq_left hξs]
    rw [h1]
    rw [h2] at hne
    exact hne
  have hcohs : (Node.diff (t.trunc s.len) s).Finite :=
    hcoh _ (hT.trunc_mem htT _) s hs (Node.len_trunc_of_le (htlen ▸ hsγ))
  exact ⟨t', hfin t htT t' htlen.symm (hcohs.subset hdiff), hst', rfl⟩

/-- Closure under single flips gives closure under finite changes (for `β = Bool`). -/
theorem mem_of_diff_finite_of_flip_mem {T : Set (Node.{u} Bool)}
    (hflip : ∀ ⦃s⦄, s ∈ T → ∀ ξ, Node.flip ξ s ∈ T) (F : Finset Omega1.{u}) :
    ∀ s ∈ T, ∀ t : Node.{u} Bool, t.len = s.len → Node.diff s t ⊆ F → t ∈ T := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro s hs t hlen hsub
    have : s = t := by
      refine EndExtensionTree.ext hlen.symm fun i hi ↦ ?_
      by_contra hne
      exact absurd (hsub ⟨hi, hlen ▸ hi, hne⟩) (Finset.notMem_empty i)
    exact this ▸ hs
  | insert ξ F hξF ih =>
    intro s hs t hlen hsub
    by_cases hξ : ξ ∈ Node.diff s t
    · refine ih (Node.flip ξ s) (hflip hs ξ) t hlen ?_
      rintro η ⟨hη1, hη2, hne⟩
      have hηξ : η ≠ ξ := by
        rintro rfl
        obtain ⟨h1, h2, hne'⟩ := hξ
        apply hne
        change (if η = η then !(s.val ⟨η, h1⟩) else s.val ⟨η, h1⟩) = t.val ⟨η, h2⟩
        rw [ite_eq_left rfl]
        revert hne'
        cases s.val ⟨η, h1⟩ <;> cases t.val ⟨η, h2⟩ <;> simp
      have hη : η ∈ Node.diff s t := by
        refine ⟨hη1, hη2, fun h ↦ hne ?_⟩
        change (if η = ξ then !(s.val ⟨η, hη1⟩) else s.val ⟨η, hη1⟩) = t.val ⟨η, hη2⟩
        rw [ite_eq_right hηξ]
        exact h
      exact (Finset.mem_insert.mp (hsub hη)).resolve_left hηξ
    · refine ih s hs t hlen fun η hη ↦ ?_
      rcases Finset.mem_insert.mp (hsub hη) with rfl | h
      · exact absurd hη hξ
      · exact h

/-- **G1a Lemma 12** for the standing hypotheses (H1)–(H4) (e.g. `cohTree`): such a tree is
pruned. -/
theorem IsStandingTree.isPruned {T : Set (Node.{u} Bool)} (hT : IsStandingTree T) : IsPruned T :=
  isPruned_of_coherent hT.aTree (fun _ hs _ ht _ ↦ hT.coherent hs ht)
    fun s hs t hlen hfin ↦
      mem_of_diff_finite_of_flip_mem hT.flip_mem hfin.toFinset s hs t hlen
        (by simp)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
