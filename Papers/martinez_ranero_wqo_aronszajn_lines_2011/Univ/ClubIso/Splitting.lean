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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Basic

/-!
# G1a Lemma 1: a splitting club (ZFC)

G1a Step 1. For a pruned A-tree `R`:

* `exists_incomparable_ext` is (a)–(b): every `v ∈ R` has two incomparable extensions `w, w'` in
  `R`; hence (pruning) it has two distinct extensions on every level `≥ max (len w, len w')`.
* `exists_club_splitsOn` is (c)–(d): with `spl(v) = max (len w, len w')` and `h(γ)` a strict upper
  bound of `spl` on `R_γ`, the nonzero closure points of `{h, succ}` form a club `C` of nonzero
  limits (F1′) satisfying **(SP)**: for `γ' ∈ C` and `v ∈ R` with `len v < γ'`, the set
  `{w ∈ R_{γ'} : v ≤ w}` is infinite (`SplitsOn R C`).
* `exists_splitting_club`: **Lemma 1** for two pruned A-trees `S`, `T` (intersection of the two
  clubs).

The proof of (d) is a streamlined form of the paper's doubling argument: if `{w ∈ R_{γ'} : v ≤ w}`
were finite, its members would already be separated by their restrictions to some `ζ < γ'` (T3);
but a node `u ≥ v` of length `max (ζ, len v)` has two incomparable extensions below `γ'` (closure
under `h`), whose extensions to level `γ'` have the same restriction `u`. The ingredients are those
of (a)–(d): pruning, no uncountable chains, (T2), (T3) and closure under `h`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β : Type}

/-- **(SP)** of G1a Lemma 1 for the tree `R` on the set of levels `C`: for every `γ' ∈ C` and every
`v ∈ R` with `len v < γ'`, the set `{w ∈ R_{γ'} : v ≤ w}` is infinite. -/
def SplitsOn (R : Set (Node.{u} β)) (C : Set Omega1.{u}) : Prop :=
  ∀ γ' ∈ C, ∀ v ∈ R, v.len < γ' → {w | w ∈ R ∧ v ≤ w ∧ w.len = γ'}.Infinite

theorem SplitsOn.mono {R : Set (Node.{u} β)} {C C' : Set Omega1.{u}} (h : SplitsOn R C)
    (hC : C' ⊆ C) : SplitsOn R C' :=
  fun γ' hγ' ↦ h γ' (hC hγ')

/-- The levels `≥ ν` of `ω₁` form an uncountable set. -/
theorem not_countable_Ici (ν : Omega1.{u}) : ¬ (Ici ν).Countable := by
  intro h
  refine Omega1.not_countable_univ ((h.union (Omega1.countable_Iio ν)).mono fun γ _ ↦ ?_)
  rcases le_or_gt ν γ with hle | hlt
  · exact Or.inl hle
  · exact Or.inr hlt

/-- G1a Lemma 1 (a)–(b): in a pruned A-tree, every node has two incomparable extensions. -/
theorem exists_incomparable_ext {R : Set (Node.{u} β)} (hR : IsATree R) (hRp : IsPruned R)
    {v : Node.{u} β} (hv : v ∈ R) :
    ∃ w ∈ R, ∃ w' ∈ R, v ≤ w ∧ v ≤ w' ∧ ¬ w ≤ w' ∧ ¬ w' ≤ w := by
  set C := {w | w ∈ R ∧ v ≤ w} with hC
  have hCunc : ¬ C.Countable := by
    intro hc
    refine not_countable_Ici v.len ((hc.image fun w : Node.{u} β ↦ w.len).mono ?_)
    intro γ hγ
    obtain ⟨t, htR, hvt, rfl⟩ := hRp v hv γ hγ
    exact mem_image_of_mem _ ⟨htR, hvt⟩
  have hnc : ¬ IsChain (· ≤ ·) C := fun hch ↦
    hCunc (hR.countable_of_isChain C (fun w hw ↦ hw.1) hch)
  simp only [IsChain, Set.Pairwise, not_forall, not_or] at hnc
  obtain ⟨w, hw, w', hw', -, h1, h2⟩ := hnc
  exact ⟨w, hw.1, w', hw'.1, hw.2, hw'.2, h1, h2⟩

/-- G1a Lemma 1 (c)–(d) for one pruned A-tree `R`: a club of nonzero limits on which `R` satisfies
(SP). -/
theorem exists_club_splitsOn {R : Set (Node.{u} β)} (hR : IsATree R) (hRp : IsPruned R) :
    ∃ C : Set Omega1.{u}, IsClub C ∧ (∀ γ ∈ C, IsSuccLimit γ) ∧ SplitsOn R C := by
  classical
  -- (a)–(b): two incomparable extensions `w v`, `w' v` of every `v ∈ R`
  have hext : ∀ v : Node.{u} β, ∃ ww : Node.{u} β × Node.{u} β, v ∈ R →
      ww.1 ∈ R ∧ ww.2 ∈ R ∧ v ≤ ww.1 ∧ v ≤ ww.2 ∧ ¬ ww.1 ≤ ww.2 ∧ ¬ ww.2 ≤ ww.1 := by
    intro v
    by_cases hv : v ∈ R
    · obtain ⟨w, hw, w', hw', h⟩ := exists_incomparable_ext hR hRp hv
      exact ⟨(w, w'), fun _ ↦ ⟨hw, hw', h⟩⟩
    · exact ⟨(v, v), fun h ↦ absurd h hv⟩
  choose ww hww using hext
  -- (c): `spl(v) = max (len w, len w')` and a strict upper bound `H γ` of `spl` on `R_γ`
  set spl : Node.{u} β → Omega1.{u} := fun v ↦ max (ww v).1.len (ww v).2.len with hspl
  have hH : ∀ γ : Omega1.{u}, ∃ η, ∀ ζ ∈ spl '' level R γ, ζ < η := fun γ ↦
    Omega1.exists_gt_of_countable ((hR.countable_level γ).image spl)
  choose H hH using hH
  set ℋ : Set (Omega1.{u} → Omega1.{u}) := {H, Order.succ} with hℋ
  refine ⟨closurePoints ℋ, isClub_closurePoints (toFinite ℋ).countable,
    fun γ hγ ↦ isSuccLimit_of_mem_closurePoints (by simp [hℋ]) hγ, ?_⟩
  -- (d): (SP)
  intro γ' hγ' v hv hvγ' hfin
  have hlim : IsSuccLimit γ' := isSuccLimit_of_mem_closurePoints (by simp [hℋ]) hγ'
  obtain ⟨ζ0, hζ0, hsep⟩ := Node.exists_trunc_injOn hlim hfin.toFinset
    (fun x hx ↦ ((Set.Finite.mem_toFinset hfin).mp hx).2.2)
  set ζ' := max ζ0 v.len with hζ'
  have hζ'γ' : ζ' < γ' := max_lt hζ0 hvγ'
  obtain ⟨u, huR, hvu, hlenu⟩ := hRp v hv ζ' (le_max_right _ _)
  obtain ⟨hw1R, hw2R, hu1, hu2, hinc1, hinc2⟩ := hww u huR
  have hspl_lt : spl u < γ' := by
    have h1 : spl u < H ζ' := hH ζ' (spl u) (mem_image_of_mem spl ⟨huR, hlenu⟩)
    exact h1.trans ((hγ'.2 H (by simp [hℋ]) ζ' hζ'γ'))
  have hlen1 : (ww u).1.len ≤ γ' := ((le_max_left _ _).trans_lt hspl_lt).le
  have hlen2 : (ww u).2.len ≤ γ' := ((le_max_right _ _).trans_lt hspl_lt).le
  obtain ⟨W, hWR, hW, hWlen⟩ := hRp _ hw1R γ' hlen1
  obtain ⟨W', hW'R, hW', hW'len⟩ := hRp _ hw2R γ' hlen2
  have hWE : W ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨hWR, hvu.trans (hu1.trans hW), hWlen⟩
  have hW'E : W' ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨hW'R, hvu.trans (hu2.trans hW'), hW'len⟩
  have htr : W.trunc ζ' = W'.trunc ζ' := by
    rw [← hlenu, Node.eq_trunc_of_le (hu1.trans hW), Node.eq_trunc_of_le (hu2.trans hW')]
  have hWW' : W = W' := hsep ζ' (le_max_left _ _) W hWE W' hW'E htr
  rw [← hWW'] at hW'
  rcases Node.le_total_of_le hW hW' with h | h
  · exact hinc1 h
  · exact hinc2 h

/-- **Lemma 1** (G1a Step 1): for pruned A-trees `S` and `T` there is a club `C₀` of nonzero limit
ordinals on which both trees satisfy (SP). -/
theorem exists_splitting_club {β' : Type} {S : Set (Node.{u} β)} {T : Set (Node.{u} β')}
    (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T) (hTp : IsPruned T) :
    ∃ C₀ : Set Omega1.{u}, IsClub C₀ ∧ (∀ γ ∈ C₀, IsSuccLimit γ) ∧ SplitsOn S C₀ ∧
      SplitsOn T C₀ := by
  obtain ⟨CS, hCS, hCSl, hSS⟩ := exists_club_splitsOn hS hSp
  obtain ⟨CT, hCT, -, hTT⟩ := exists_club_splitsOn hT hTp
  exact ⟨CS ∩ CT, Omega1.isClub_inter hCS hCT, fun γ hγ ↦ hCSl γ hγ.1,
    hSS.mono inter_subset_left, hTT.mono inter_subset_right⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
