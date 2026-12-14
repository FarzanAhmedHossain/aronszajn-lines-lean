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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Cond
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Splitting

/-!
# G1a Lemma 5: adding a node

G1a Step 5. For `p ∈ P(S, T, C₀)` and `s ∈ S` with `len s ∈ x_p` there
is `q ≤ p` with `x_q = x_p` and `s ∈ dom f_q` (`ClubIsoCond.exists_le_fst_eq`); symmetrically for
`u ∈ T` with `len u ∈ x_p` (`ClubIsoCond.exists_le_snd_eq`, via `p⁻¹`, Lemma 4(d)).

The construction is the one of the proof: `γ₁` is the least level `ζ ∈ x_p`, `ζ ≤ len s`, with
`s ↾ ζ ∉ dom f_p`; `w ∈ T_{γ₁} \ ran f_p` extends the image `v₀` of the longest restriction of `s`
below `γ₁` (or the root), by (SP); `u ∈ T_{len s}` extends `w`; and
`f_q = f_p ∪ {(s ↾ ζ, u ↾ ζ) : ζ ∈ x_p, γ₁ ≤ ζ ≤ len s}`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β β' : Type}

namespace ClubIsoCond

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C₀ : Set Omega1.{u}}

/-- **G1a Lemma 5** (adding a node): if `s ∈ S` and `len s ∈ x_p`, there is `q ≤ p` with
`x_q = x_p` and `s ∈ dom f_q`. Uses (SP) for `T` on `C₀` (Lemma 1). -/
theorem exists_le_fst_eq (hS : IsATree S) (hT : IsATree T) (hTp : IsPruned T)
    (hC₀ : ∀ γ ∈ C₀, IsSuccLimit γ) (hspl : SplitsOn T C₀) (p : ClubIsoCond S T C₀)
    {s : Node.{u} β} (hs : s ∈ S) (hlen : s.len ∈ p.lev) :
    ∃ q ≤ p, q.lev = p.lev ∧ ∃ e ∈ q.graph, e.1 = s := by
  classical
  by_cases hin : ∃ e ∈ p.graph, e.1 = s
  · exact ⟨p, le_rfl, rfl, hin⟩
  set γ := s.len with hγdef
  -- `γ₁ = min (x_p ∩ [0, γ] \ L)`
  set M := p.lev.filter (fun ζ ↦ ζ ≤ γ ∧ ¬ ∃ e ∈ p.graph, e.1 = s.trunc ζ) with hM
  have hγM : γ ∈ M := Finset.mem_filter.mpr ⟨hlen, le_rfl, by rwa [hγdef, Node.trunc_len]⟩
  set γ₁ := M.min' ⟨γ, hγM⟩ with hγ₁def
  obtain ⟨hγ₁x, hγ₁γ, hγ₁n⟩ : γ₁ ∈ p.lev ∧ γ₁ ≤ γ ∧ ¬ ∃ e ∈ p.graph, e.1 = s.trunc γ₁ := by
    have := Finset.mem_filter.mp (Finset.min'_mem M ⟨γ, hγM⟩)
    exact ⟨this.1, this.2.1, this.2.2⟩
  -- levels below `γ₁` are in `L`
  have hK1 : ∀ ζ ∈ p.lev, ζ < γ₁ → ∃ e ∈ p.graph, e.1 = s.trunc ζ := by
    intro ζ hζ hlt
    by_contra hn
    have hζM : ζ ∈ M := Finset.mem_filter.mpr ⟨hζ, hlt.le.trans hγ₁γ, hn⟩
    exact absurd (Finset.min'_le M ζ hζM) (not_le.mpr hlt)
  -- new nodes are not in `dom f_p`
  have hK2 : ∀ ζ ∈ p.lev, γ₁ ≤ ζ → ζ ≤ γ → ¬ ∃ e ∈ p.graph, e.1 = s.trunc ζ := by
    rintro ζ hζ h1 h2 ⟨e, he, he1⟩
    apply hγ₁n
    have hle : γ₁ ≤ e.1.len := by rw [he1, Node.len_trunc_of_le h2]; exact h1
    refine ⟨_, p.trunc_mem he hγ₁x hle, ?_⟩
    simp only
    rw [he1, Node.trunc_trunc_of_le s h1]
  -- the image `v₀` of the longest restriction of `s` below `γ₁`
  obtain ⟨v₀, hv₀T, hv₀len, hv₀⟩ : ∃ v₀ ∈ T, v₀.len < γ₁ ∧
      ∀ ζ ∈ p.lev, ζ < γ₁ → ζ ≤ v₀.len ∧ (s.trunc ζ, v₀.trunc ζ) ∈ p.graph := by
    by_cases hne : (p.lev.filter (· < γ₁)).Nonempty
    · set γ₀ := (p.lev.filter (· < γ₁)).max' hne with hγ₀def
      obtain ⟨hγ₀x, hγ₀lt⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      obtain ⟨e₀, he₀, he₀1⟩ := hK1 γ₀ hγ₀x hγ₀lt
      have hlen₀ : e₀.1.len = γ₀ := by
        rw [he₀1, Node.len_trunc_of_le (hγ₀lt.le.trans hγ₁γ)]
      refine ⟨e₀.2, p.snd_mem he₀, by rw [p.len_snd he₀, hlen₀]; exact hγ₀lt,
        fun ζ hζ hlt ↦ ?_⟩
      have hζγ₀ : ζ ≤ γ₀ := Finset.le_max' _ ζ (Finset.mem_filter.mpr ⟨hζ, hlt⟩)
      refine ⟨by rw [p.len_snd he₀, hlen₀]; exact hζγ₀, ?_⟩
      have := p.trunc_mem he₀ hζ (hlen₀ ▸ hζγ₀)
      rwa [he₀1, Node.trunc_trunc_of_le s hζγ₀] at this
    · refine ⟨⊥, IsATree.bot_mem hT, ?_,
        fun ζ hζ hlt ↦ absurd ⟨ζ, Finset.mem_filter.mpr ⟨hζ, hlt⟩⟩ hne⟩
      rw [Node.len_bot, bot_lt_iff_ne_bot]
      rintro hbot
      exact (hC₀ γ₁ (p.lev_sub γ₁ hγ₁x)).not_isMin (hbot ▸ isMin_bot)
  -- `w ∈ T_{γ₁} \ ran f_p` above `v₀`, by (SP)
  obtain ⟨w, ⟨hwT, hv₀w, hwlen⟩, hwran⟩ : ∃ w ∈ {w | w ∈ T ∧ v₀ ≤ w ∧ w.len = γ₁},
      w ∉ ((p.graph.image Prod.snd : Finset (Node.{u} β')) : Set (Node.{u} β')) :=
    ((hspl γ₁ (p.lev_sub γ₁ hγ₁x) v₀ hv₀T hv₀len).sdiff (Finset.finite_toSet _)).nonempty
  have hwran' : ∀ e ∈ p.graph, e.2 ≠ w := fun e he h ↦
    hwran (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, h⟩))
  -- `u ∈ T_γ` above `w`
  obtain ⟨u, huT, hwu, hulen⟩ := hTp w hwT γ (hwlen ▸ hγ₁γ)
  have huγ₁ : u.trunc γ₁ = w := by rw [← hwlen]; exact Node.eq_trunc_of_le hwu
  -- the new pairs
  set N := (p.lev.filter (fun ζ ↦ γ₁ ≤ ζ ∧ ζ ≤ γ)).image (fun ζ ↦ (s.trunc ζ, u.trunc ζ))
    with hNdef
  have hN : ∀ e, e ∈ N ↔ ∃ ζ ∈ p.lev, γ₁ ≤ ζ ∧ ζ ≤ γ ∧ (s.trunc ζ, u.trunc ζ) = e := by
    intro e
    simp only [hNdef, Finset.mem_image, Finset.mem_filter, and_assoc]
  have hsl : ∀ ζ, ζ ≤ γ → (s.trunc ζ).len = ζ := fun ζ h ↦ Node.len_trunc_of_le h
  have hul : ∀ ζ, ζ ≤ γ → (u.trunc ζ).len = ζ := fun ζ h ↦ Node.len_trunc_of_le (hulen ▸ h)
  -- a new pair whose node is old is impossible
  have hnew_fst : ∀ e ∈ p.graph, ∀ ζ ∈ p.lev, γ₁ ≤ ζ → ζ ≤ γ → e.1 ≠ s.trunc ζ :=
    fun e he ζ hζ h1 h2 h ↦ hK2 ζ hζ h1 h2 ⟨e, he, h⟩
  -- a new pair whose value is old is impossible
  have hnew_snd : ∀ e ∈ p.graph, ∀ ζ, γ₁ ≤ ζ → ζ ≤ γ → e.2 ≠ u.trunc ζ := by
    intro e he ζ h1 h2 h
    have hle : γ₁ ≤ e.2.len := by rw [h, hul ζ h2]; exact h1
    have hmem := p.trunc_mem' he hγ₁x hle
    refine hwran' _ hmem ?_
    simp only
    rw [h, Node.trunc_trunc_of_le u h1, huγ₁]
  let q : ClubIsoCond S T C₀ :=
    { lev := p.lev
      graph := p.graph ∪ N
      lev_sub := p.lev_sub
      mem := by
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · exact p.mem e he
        · obtain ⟨ζ, hζ, -, h2, rfl⟩ := (hN e).mp he
          refine ⟨hS.isLowerSet (Node.trunc_le s ζ) hs, hT.isLowerSet (Node.trunc_le u ζ) huT,
            ?_, ?_⟩
          · simp only
            rw [hsl ζ h2]
            exact hζ
          · simp only
            rw [hsl ζ h2, hul ζ h2]
      func := by
        intro e he e' he' h
        rcases Finset.mem_union.mp he with he | he <;>
          rcases Finset.mem_union.mp he' with he' | he'
        · exact p.func e he e' he' h
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e').mp he'
          exact absurd h (hnew_fst e he ζ hζ h1 h2)
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e).mp he
          exact absurd h.symm (hnew_fst e' he' ζ hζ h1 h2)
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e).mp he
          obtain ⟨ζ', hζ', h1', h2', rfl⟩ := (hN e').mp he'
          have : ζ = ζ' := by
            have := congrArg (fun t ↦ t.len) h
            simp only at this
            rwa [hsl ζ h2, hsl ζ' h2'] at this
          rw [this]
      inj := by
        intro e he e' he' h
        rcases Finset.mem_union.mp he with he | he <;>
          rcases Finset.mem_union.mp he' with he' | he'
        · exact p.inj e he e' he' h
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e').mp he'
          exact absurd h (hnew_snd e he ζ h1 h2)
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e).mp he
          exact absurd h.symm (hnew_snd e' he' ζ h1 h2)
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN e).mp he
          obtain ⟨ζ', hζ', h1', h2', rfl⟩ := (hN e').mp he'
          have : ζ = ζ' := by
            have := congrArg (fun t ↦ t.len) h
            simp only at this
            rwa [hul ζ h2, hul ζ' h2'] at this
          rw [this]
      down := by
        intro e he ζ' hζ' hlt
        rcases Finset.mem_union.mp he with he | he
        · exact Finset.mem_union_left _ (p.down e he ζ' hζ' hlt)
        · obtain ⟨ζ, hζ, h1, h2, rfl⟩ := (hN _).mp he
          simp only at hlt
          rw [hsl ζ h2] at hlt
          simp only
          rw [Node.trunc_trunc_of_le s hlt.le, Node.trunc_trunc_of_le u hlt.le]
          by_cases hζ'1 : γ₁ ≤ ζ'
          · exact Finset.mem_union_right _
              ((hN _).mpr ⟨ζ', hζ', hζ'1, hlt.le.trans h2, rfl⟩)
          · obtain ⟨hζ'v, hmem⟩ := hv₀ ζ' hζ' (not_le.mp hζ'1)
            rw [← Node.trunc_eq_trunc_of_le (hv₀w.trans hwu) hζ'v]
            exact Finset.mem_union_left _ hmem }
  refine ⟨q, le_iff.mpr ⟨Finset.Subset.refl _, Finset.subset_union_left⟩, rfl, (s, u), ?_, rfl⟩
  refine Finset.mem_union_right _ ((hN _).mpr ⟨γ, hlen, hγ₁γ, le_rfl, ?_⟩)
  have h2 : u.trunc s.len = u := by rw [← hγdef, ← hulen]; exact Node.trunc_len u
  simp only [hγdef, Node.trunc_len, h2]

/-- **G1a Lemma 5**, range version: if `u ∈ T` and `len u ∈ x_p`, there is `q ≤ p` with
`x_q = x_p` and `u ∈ ran f_q`. Proof: Lemma 5 for `p⁻¹ ∈ P(T, S, C₀)` (Lemma 4(d)). -/
theorem exists_le_snd_eq (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T)
    (hC₀ : ∀ γ ∈ C₀, IsSuccLimit γ) (hspl : SplitsOn S C₀) (p : ClubIsoCond S T C₀)
    {u : Node.{u} β'} (hu : u ∈ T) (hlen : u.len ∈ p.lev) :
    ∃ q ≤ p, q.lev = p.lev ∧ ∃ e ∈ q.graph, e.2 = u := by
  obtain ⟨q, hq, hlev, e, he, rfl⟩ := exists_le_fst_eq hT hS hSp hC₀ hspl p.symm hu hlen
  refine ⟨q.symm, ?_, hlev, e.swap, (q.mem_graph_symm).mpr (by simpa using he), rfl⟩
  have := symm_le_symm_iff.mpr hq
  rwa [symm_symm] at this

end ClubIsoCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
