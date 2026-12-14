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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Extend
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Closure

/-!
# G1a Lemmas 8 and 9: dense sets and the read-off

G1a Steps 8 and 9.

* `levDense ν = E_ν`, `domDense s = E^S_s`, `ranDense u = E^T_u` (with the escape clause, since the
  filters of (D1) need not meet open sets), `denseFamily = 𝒟`; Lemma 8: `isDense_levDense`,
  `isDense_domDense`, `isDense_ranDense`, `mk_denseFamily_le`.
* Lemma 9 (`isLevelIso_of_generic`): for a filter `G` meeting every member of `𝒟`, with
  `C = ⋃_{p ∈ G} x_p` and `F = ⋃_{p ∈ G} f_p`, `C ⊆ C₀` is unbounded and `F` is a length-preserving
  isomorphism `S ↾ C → T ↾ C`. Only pairwise compatibility of `G` is used.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Cardinal Order Set

variable {β β' : Type}

namespace ClubIsoCond

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C₀ : Set Omega1.{u}}

/-! ### Lemma 8 -/

/-- `E_ν = {p : x_p ⊄ ν}` (Step 8). -/
def levDense (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u})
    (ν : Omega1.{u}) : Set (ClubIsoCond S T C₀) :=
  {p | ∃ γ ∈ p.lev, ν ≤ γ}

/-- `E^S_s = {p : s ∈ dom f_p} ∪ {p : ∀ q ≤ p, len s ∉ x_q}` (Step 8). -/
def domDense (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u})
    (s : Node.{u} β) : Set (ClubIsoCond S T C₀) :=
  {p | (∃ e ∈ p.graph, e.1 = s) ∨ ∀ q ≤ p, s.len ∉ q.lev}

/-- `E^T_u = {p : u ∈ ran f_p} ∪ {p : ∀ q ≤ p, len u ∉ x_q}` (Step 8). -/
def ranDense (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u})
    (u : Node.{u} β') : Set (ClubIsoCond S T C₀) :=
  {p | (∃ e ∈ p.graph, e.2 = u) ∨ ∀ q ≤ p, u.len ∉ q.lev}

/-- `𝒟 = {E_ν}_ν ∪ {E^S_s}_{s ∈ S} ∪ {E^T_u}_{u ∈ T}` (Step 8). -/
def denseFamily (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u}) :
    Set (Set (ClubIsoCond S T C₀)) :=
  range (levDense S T C₀) ∪ domDense S T C₀ '' S ∪ ranDense S T C₀ '' T

/-- Lemma 8: `E_ν` is dense (Lemma 4(e), `C₀` unbounded). -/
theorem isDense_levDense (hC₀ : IsCofinal C₀) (ν : Omega1.{u}) :
    Forcing.IsDense (levDense S T C₀ ν) := by
  rw [Forcing.isDense_iff]
  intro p
  have hlt : ∀ ζ ∈ p.lev, ζ < nextE C₀ (max ν (p.lev.sup id)) := fun ζ hζ ↦
    (Finset.le_sup (f := id) hζ).trans_lt ((le_max_right _ _).trans_lt (lt_nextE hC₀ _))
  exact ⟨p.addTop _ (nextE_mem hC₀ _) hlt, p.addTop_le _ _, _, Finset.mem_insert_self _ _,
    (le_max_left _ _).trans (lt_nextE hC₀ _).le⟩

/-- Lemma 8: `E^S_s` is dense (Lemma 5). -/
theorem isDense_domDense (hS : IsATree S) (hT : IsATree T) (hTp : IsPruned T)
    (hC₀lim : ∀ γ ∈ C₀, IsSuccLimit γ) (hspl : SplitsOn T C₀) {s : Node.{u} β} (hs : s ∈ S) :
    Forcing.IsDense (domDense S T C₀ s) := by
  rw [Forcing.isDense_iff]
  intro p
  by_cases h : ∃ q ≤ p, s.len ∈ q.lev
  · obtain ⟨q, hqp, hq⟩ := h
    obtain ⟨q', hq'q, -, hmem⟩ := exists_le_fst_eq hS hT hTp hC₀lim hspl q hs hq
    exact ⟨q', hq'q.trans hqp, Or.inl hmem⟩
  · push Not at h
    exact ⟨p, le_rfl, Or.inr h⟩

/-- Lemma 8: `E^T_u` is dense (Lemma 5, range version). -/
theorem isDense_ranDense (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T)
    (hC₀lim : ∀ γ ∈ C₀, IsSuccLimit γ) (hspl : SplitsOn S C₀) {u : Node.{u} β'} (hu : u ∈ T) :
    Forcing.IsDense (ranDense S T C₀ u) := by
  rw [Forcing.isDense_iff]
  intro p
  by_cases h : ∃ q ≤ p, u.len ∈ q.lev
  · obtain ⟨q, hqp, hq⟩ := h
    obtain ⟨q', hq'q, -, hmem⟩ := exists_le_snd_eq hS hSp hT hC₀lim hspl q hu hq
    exact ⟨q', hq'q.trans hqp, Or.inl hmem⟩
  · push Not at h
    exact ⟨p, le_rfl, Or.inr h⟩

/-- Lemma 8: every member of `𝒟` is dense. -/
theorem isDense_of_mem_denseFamily (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T)
    (hTp : IsPruned T) (hC₀ : IsCofinal C₀) (hC₀lim : ∀ γ ∈ C₀, IsSuccLimit γ)
    (hsplS : SplitsOn S C₀) (hsplT : SplitsOn T C₀) :
    ∀ D ∈ denseFamily S T C₀, Forcing.IsDense D := by
  rintro D ((⟨ν, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨u, hu, rfl⟩)
  · exact isDense_levDense hC₀ ν
  · exact isDense_domDense hS hT hTp hC₀lim hsplT hs
  · exact isDense_ranDense hS hSp hT hC₀lim hsplS hu

/-- Lemma 8: `#𝒟 ≤ ℵ₁` (`ℵ₁ + #S + #T`). -/
theorem mk_denseFamily_le (hS : ∀ α, (level S α).Countable) (hT : ∀ α, (level T α).Countable) :
    #(denseFamily S T C₀) ≤ ℵ₁ := by
  have h1 : #(range (levDense S T C₀)) ≤ ℵ₁ := mk_range_le.trans mk_omega1.le
  have h2 : #(domDense S T C₀ '' S) ≤ ℵ₁ :=
    mk_image_le.trans (mk_le_aleph_one_of_countable_level hS)
  have h3 : #(ranDense S T C₀ '' T) ≤ ℵ₁ :=
    mk_image_le.trans (mk_le_aleph_one_of_countable_level hT)
  have hℵ : ℵ₀ ≤ ℵ₁ := aleph0_le_aleph 1
  exact (mk_union_le _ _).trans
    (add_le_of_le hℵ ((mk_union_le _ _).trans (add_le_of_le hℵ h1 h2)) h3)

/-! ### Lemma 9 -/

/-- `C = ⋃ {x_p : p ∈ G}` (Step 9). -/
def levOf (G : Set (ClubIsoCond S T C₀)) : Set Omega1.{u} :=
  {γ | ∃ p ∈ G, γ ∈ p.lev}

/-- `F = ⋃ {f_p : p ∈ G}`, as a graph (Step 9). -/
def graphOf (G : Set (ClubIsoCond S T C₀)) : Set (Node.{u} β × Node.{u} β') :=
  {e | ∃ p ∈ G, e ∈ p.graph}

theorem levOf_subset (G : Set (ClubIsoCond S T C₀)) : levOf G ⊆ C₀ := by
  rintro γ ⟨p, -, hγ⟩
  exact p.lev_sub γ hγ

/-- **G1a Lemma 9** (read-off): if `G` is a filter meeting every member of `𝒟`, then
`C = ⋃_{p ∈ G} x_p ⊆ C₀` is unbounded and `F = ⋃_{p ∈ G} f_p` is a length-preserving
isomorphism `S ↾ C → T ↾ C`. -/
theorem isLevelIso_of_generic (G : Order.PFilter (ClubIsoCond S T C₀))
    (hG : G.IsGeneric (denseFamily S T C₀)) :
    IsCofinal (levOf (G : Set (ClubIsoCond S T C₀))) ∧
      IsLevelIso S T (levOf (G : Set (ClubIsoCond S T C₀)))
        (graphOf (G : Set (ClubIsoCond S T C₀))) := by
  have hcompat : ∀ p ∈ G, ∀ q ∈ G, ∃ r, r ≤ p ∧ r ≤ q := fun p hp q hq ↦
    Order.PFilter.compat hp hq
  refine ⟨fun ν ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, ⟨γ, hγ, hνγ⟩, hpG⟩ := hG _ (Or.inl (Or.inl ⟨ν, rfl⟩))
    exact ⟨γ, ⟨p, hpG, hγ⟩, hνγ⟩
  · rintro e ⟨p, hpG, he⟩
    obtain ⟨h1, h2, h3, h4⟩ := p.mem e he
    exact ⟨h1, h2, ⟨p, hpG, h3⟩, h4⟩
  · rintro e ⟨p, hpG, he⟩ e' ⟨p', hp'G, he'⟩ h
    obtain ⟨r, hrp, hrp'⟩ := hcompat p hpG p' hp'G
    exact r.func e (graph_subset_of_le hrp he) e' (graph_subset_of_le hrp' he') h
  · rintro e ⟨p, hpG, he⟩ e' ⟨p', hp'G, he'⟩ h
    obtain ⟨r, hrp, hrp'⟩ := hcompat p hpG p' hp'G
    exact r.inj e (graph_subset_of_le hrp he) e' (graph_subset_of_le hrp' he') h
  · rintro s hs ⟨q, hqG, hq⟩
    obtain ⟨p, hp, hpG⟩ := hG _ (Or.inl (Or.inr ⟨s, hs, rfl⟩))
    rcases hp with ⟨e, he, hes⟩ | hp
    · exact ⟨e, ⟨p, hpG, he⟩, hes⟩
    · obtain ⟨r, hrp, hrq⟩ := hcompat p hpG q hqG
      exact absurd (lev_subset_of_le hrq hq) (hp r hrp)
  · rintro v hv ⟨q, hqG, hq⟩
    obtain ⟨p, hp, hpG⟩ := hG _ (Or.inr ⟨v, hv, rfl⟩)
    rcases hp with ⟨e, he, hev⟩ | hp
    · exact ⟨e, ⟨p, hpG, he⟩, hev⟩
    · obtain ⟨r, hrp, hrq⟩ := hcompat p hpG q hqG
      exact absurd (lev_subset_of_le hrq hq) (hp r hrp)
  · rintro e ⟨p, hpG, he⟩ e' ⟨p', hp'G, he'⟩
    obtain ⟨r, hrp, hrp'⟩ := hcompat p hpG p' hp'G
    exact r.le_iff_le (graph_subset_of_le hrp he) (graph_subset_of_le hrp' he')

end ClubIsoCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
