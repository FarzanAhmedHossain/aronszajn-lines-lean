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

/-!
# G1a Lemma 6: amalgamation

G1a Step 6 ([Kr22] Lemma 3.7, re-proved). For `p = (x, f)` and
`r = (y, h)` in `P(S, T, C₀)` and `α < β` satisfying (C1)–(C5), the pair `(x ∪ y, f ∪ h ∪ N)` with
`N = {(a ↾ ζ, h(a) ↾ ζ) : a ∈ dom h ∩ S_β, ζ ∈ x, ζ ≥ α}` is a condition below `p` and `r`
(`ClubIsoCond.exists_amalgam`).

Because conditions carry the strong down-closure (Lemma 4(a)) in place of (P3) and (P5), the checks
are: `f ∪ h ∪ N` is a function (parts (i), (ii) of the proof), injective ((i), (ii)), and closed
under restriction to levels in `x ∪ y` ((iv), with (v) subsumed).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β β' : Type}

namespace ClubIsoCond

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C₀ : Set Omega1.{u}}

/-- **G1a Lemma 6** (amalgamation). Let `p = (x, f)`, `r = (y, h)` and `α < β` with
* (C1) `α ∈ x`, `β ∈ y`;
* (C2) `x ⊆ β` and `x ∩ α = y ∩ β`;
* (C3) `f ↾ {len < α} = h ↾ {len < β}`;
* (C4) `a ↦ a ↾ α` and `v ↦ v ↾ α` are injective on `dom h ∩ S_β` and on `h[dom h ∩ S_β]`;
* (C5) no `c ∈ dom f ∩ S_α` lies below an `a ∈ dom h ∩ S_β`, and no `f(c)` below `h(a)`.

Then `(x ∪ y, f ∪ h ∪ N)` is a condition extending `p` and `r`. -/
theorem exists_amalgam (hSl : IsLowerSet S) (hTl : IsLowerSet T) (p r : ClubIsoCond S T C₀)
    {α β : Omega1.{u}} (hαβ : α < β) (hα : α ∈ p.lev) (hβ : β ∈ r.lev)
    (hxβ : ∀ ζ ∈ p.lev, ζ < β) (hxy : ∀ ζ, ζ ∈ p.lev ∧ ζ < α ↔ ζ ∈ r.lev ∧ ζ < β)
    (hfh : ∀ e, e ∈ p.graph ∧ e.1.len < α ↔ e ∈ r.graph ∧ e.1.len < β)
    (hC4S : ∀ a ∈ r.graph, ∀ a' ∈ r.graph, a.1.len = β → a'.1.len = β →
      a.1.trunc α = a'.1.trunc α → a.1 = a'.1)
    (hC4T : ∀ a ∈ r.graph, ∀ a' ∈ r.graph, a.1.len = β → a'.1.len = β →
      a.2.trunc α = a'.2.trunc α → a.2 = a'.2)
    (hC5S : ∀ c ∈ p.graph, c.1.len = α → ∀ a ∈ r.graph, a.1.len = β → ¬ c.1 ≤ a.1)
    (hC5T : ∀ c ∈ p.graph, c.1.len = α → ∀ a ∈ r.graph, a.1.len = β → ¬ c.2 ≤ a.2) :
    ∃ k : ClubIsoCond S T C₀, k ≤ p ∧ k ≤ r ∧ k.lev = p.lev ∪ r.lev := by
  classical
  -- (F1): `y ∩ [α, β) = ∅`
  have hF1 : ∀ ζ ∈ r.lev, α ≤ ζ → β ≤ ζ := by
    intro ζ hζ hαζ
    by_contra hlt
    exact absurd ((hxy ζ).mpr ⟨hζ, not_le.mp hlt⟩).2 (not_lt.mpr hαζ)
  have hxy' : ∀ ζ ∈ p.lev, ζ ∈ r.lev → ζ < α := fun ζ hx hy ↦ ((hxy ζ).mpr ⟨hy, hxβ ζ hx⟩).2
  -- (F2): a common length puts both pairs into `D₀`
  have hF2 : ∀ e ∈ p.graph, ∀ e' ∈ r.graph, e.1.len = e'.1.len → e ∈ r.graph ∧ e' ∈ p.graph := by
    intro e he e' he' hlen
    have hlt : e.1.len < α := hxy' _ (p.len_mem he) (hlen ▸ r.len_mem he')
    exact ⟨((hfh e).mp ⟨he, hlt⟩).1,
      ((hfh e').mpr ⟨he', hlen ▸ hlt.trans hαβ⟩).1⟩
  -- the new pairs `N`
  set N := ((r.graph.filter (fun a ↦ a.1.len = β)) ×ˢ (p.lev.filter (α ≤ ·))).image
    (fun x ↦ (x.1.1.trunc x.2, x.1.2.trunc x.2)) with hNdef
  have hN : ∀ e, e ∈ N ↔ ∃ a ∈ r.graph, a.1.len = β ∧ ∃ ζ ∈ p.lev, α ≤ ζ ∧
      (a.1.trunc ζ, a.2.trunc ζ) = e := by
    intro e
    rw [hNdef, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ζ⟩, hmem, rfl⟩
      obtain ⟨ha, hζ⟩ := Finset.mem_product.mp hmem
      obtain ⟨ha, haβ⟩ := Finset.mem_filter.mp ha
      obtain ⟨hζ, hαζ⟩ := Finset.mem_filter.mp hζ
      exact ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩
    · rintro ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩
      exact ⟨(a, ζ), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha, haβ⟩, Finset.mem_filter.mpr ⟨hζ, hαζ⟩⟩, rfl⟩
  have hlen1 : ∀ a ∈ r.graph, a.1.len = β → ∀ ζ ∈ p.lev, (a.1.trunc ζ).len = ζ :=
    fun a _ haβ ζ hζ ↦ Node.len_trunc_of_le (haβ ▸ (hxβ ζ hζ).le)
  have hlen2 : ∀ a ∈ r.graph, a.1.len = β → ∀ ζ ∈ p.lev, (a.2.trunc ζ).len = ζ :=
    fun a ha haβ ζ hζ ↦ Node.len_trunc_of_le ((r.len_snd ha).trans haβ ▸ (hxβ ζ hζ).le)
  -- (i): nodes of `N` avoid `dom f`
  have hNf1 : ∀ e ∈ p.graph, ∀ a ∈ r.graph, a.1.len = β → ∀ ζ ∈ p.lev, α ≤ ζ →
      e.1 ≠ a.1.trunc ζ := by
    intro e he a ha haβ ζ hζ hαζ h
    have hle : α ≤ e.1.len := by rw [h, hlen1 a ha haβ ζ hζ]; exact hαζ
    have hc := p.trunc_mem he hα hle
    refine hC5S _ hc (Node.len_trunc_of_le hle) a ha haβ ?_
    rw [h, Node.trunc_trunc_of_le _ hαζ]
    exact Node.trunc_le _ _
  -- (i): values of `N` avoid `ran f`
  have hNf2 : ∀ e ∈ p.graph, ∀ a ∈ r.graph, a.1.len = β → ∀ ζ ∈ p.lev, α ≤ ζ →
      e.2 ≠ a.2.trunc ζ := by
    intro e he a ha haβ ζ hζ hαζ h
    have hle : α ≤ e.2.len := by rw [h, hlen2 a ha haβ ζ hζ]; exact hαζ
    have hc := p.trunc_mem' he hα hle
    refine hC5T _ hc (Node.len_trunc_of_le (p.len_snd he ▸ hle)) a ha haβ ?_
    rw [h, Node.trunc_trunc_of_le _ hαζ]
    exact Node.trunc_le _ _
  -- (i): lengths of `N` avoid `y`
  have hNh : ∀ e ∈ r.graph, ∀ ζ ∈ p.lev, α ≤ ζ → e.1.len ≠ ζ := by
    intro e he ζ hζ hαζ h
    exact absurd (hxβ ζ hζ) (not_lt.mpr (h ▸ hF1 _ (r.len_mem he) (h ▸ hαζ)))
  -- (i): `N` is a function and injective
  have hNN : ∀ a ∈ r.graph, a.1.len = β → ∀ ζ ∈ p.lev, α ≤ ζ →
      ∀ a' ∈ r.graph, a'.1.len = β → ∀ ζ' ∈ p.lev, α ≤ ζ' →
      (a.1.trunc ζ = a'.1.trunc ζ' ∨ a.2.trunc ζ = a'.2.trunc ζ') →
      (a.1.trunc ζ, a.2.trunc ζ) = (a'.1.trunc ζ', a'.2.trunc ζ') := by
    intro a ha haβ ζ hζ hαζ a' ha' ha'β ζ' hζ' hαζ' h
    have hζζ' : ζ = ζ' := by
      rcases h with h | h
      · have := congrArg (fun t ↦ t.len) h
        rwa [hlen1 a ha haβ ζ hζ, hlen1 a' ha' ha'β ζ' hζ'] at this
      · have := congrArg (fun t ↦ t.len) h
        rwa [hlen2 a ha haβ ζ hζ, hlen2 a' ha' ha'β ζ' hζ'] at this
    subst hζζ'
    have haa' : a = a' := by
      rcases h with h | h
      · refine r.func a ha a' ha' (hC4S a ha a' ha' haβ ha'β ?_)
        rw [← Node.trunc_trunc_of_le a.1 hαζ, h, Node.trunc_trunc_of_le a'.1 hαζ]
      · refine r.inj a ha a' ha' (hC4T a ha a' ha' haβ ha'β ?_)
        rw [← Node.trunc_trunc_of_le a.2 hαζ, h, Node.trunc_trunc_of_le a'.2 hαζ]
    rw [haa']
  let k : ClubIsoCond S T C₀ :=
    { lev := p.lev ∪ r.lev
      graph := p.graph ∪ r.graph ∪ N
      lev_sub := by
        intro ζ hζ
        rcases Finset.mem_union.mp hζ with hζ | hζ
        · exact p.lev_sub ζ hζ
        · exact r.lev_sub ζ hζ
      mem := by
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he with he | he
          · obtain ⟨h1, h2, h3, h4⟩ := p.mem e he
            exact ⟨h1, h2, Finset.mem_union_left _ h3, h4⟩
          · obtain ⟨h1, h2, h3, h4⟩ := r.mem e he
            exact ⟨h1, h2, Finset.mem_union_right _ h3, h4⟩
        · obtain ⟨a, ha, haβ, ζ, hζ, -, rfl⟩ := (hN e).mp he
          refine ⟨hSl (Node.trunc_le _ _) (r.fst_mem ha), hTl (Node.trunc_le _ _) (r.snd_mem ha),
            ?_, ?_⟩
          · simp only
            rw [hlen1 a ha haβ ζ hζ]
            exact Finset.mem_union_left _ hζ
          · simp only
            rw [hlen1 a ha haβ ζ hζ, hlen2 a ha haβ ζ hζ]
      func := by
        intro e he e' he' h
        have hl : e.1.len = e'.1.len := by rw [h]
        rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he' with he' | he'
          · rcases Finset.mem_union.mp he with he | he <;>
              rcases Finset.mem_union.mp he' with he' | he'
            · exact p.func e he e' he' h
            · exact r.func e (hF2 e he e' he' hl).1 e' he' h
            · exact r.func e he e' (hF2 e' he' e he hl.symm).1 h
            · exact r.func e he e' he' h
          · obtain ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩ := (hN e').mp he'
            rcases Finset.mem_union.mp he with he | he
            · exact absurd h (hNf1 e he a ha haβ ζ hζ hαζ)
            · exact absurd (hl.trans (hlen1 a ha haβ ζ hζ)) (hNh e he ζ hζ hαζ)
        · obtain ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩ := (hN e).mp he
          rcases Finset.mem_union.mp he' with he' | he'
          · rcases Finset.mem_union.mp he' with he' | he'
            · exact absurd h.symm (hNf1 e' he' a ha haβ ζ hζ hαζ)
            · exact absurd (hl.symm.trans (hlen1 a ha haβ ζ hζ)) (hNh e' he' ζ hζ hαζ)
          · obtain ⟨a', ha', ha'β, ζ', hζ', hαζ', rfl⟩ := (hN e').mp he'
            exact hNN a ha haβ ζ hζ hαζ a' ha' ha'β ζ' hζ' hαζ' (Or.inl h)
      inj := by
        intro e he e' he' h
        have hl2 : e.2.len = e'.2.len := by rw [h]
        rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he' with he' | he'
          · rcases Finset.mem_union.mp he with he | he <;>
              rcases Finset.mem_union.mp he' with he' | he'
            · exact p.inj e he e' he' h
            · have hl : e.1.len = e'.1.len := by rw [← p.len_snd he, ← r.len_snd he', hl2]
              exact r.inj e (hF2 e he e' he' hl).1 e' he' h
            · have hl : e'.1.len = e.1.len := by rw [← p.len_snd he', ← r.len_snd he, hl2]
              exact r.inj e he e' (hF2 e' he' e he hl).1 h
            · exact r.inj e he e' he' h
          · obtain ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩ := (hN e').mp he'
            rcases Finset.mem_union.mp he with he | he
            · exact absurd h (hNf2 e he a ha haβ ζ hζ hαζ)
            · refine absurd ?_ (hNh e he ζ hζ hαζ)
              rw [← r.len_snd he, hl2]
              exact hlen2 a ha haβ ζ hζ
        · obtain ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩ := (hN e).mp he
          rcases Finset.mem_union.mp he' with he' | he'
          · rcases Finset.mem_union.mp he' with he' | he'
            · exact absurd h.symm (hNf2 e' he' a ha haβ ζ hζ hαζ)
            · refine absurd ?_ (hNh e' he' ζ hζ hαζ)
              rw [← r.len_snd he', ← hl2]
              exact hlen2 a ha haβ ζ hζ
          · obtain ⟨a', ha', ha'β, ζ', hζ', hαζ', rfl⟩ := (hN e').mp he'
            exact hNN a ha haβ ζ hζ hαζ a' ha' ha'β ζ' hζ' hαζ' (Or.inr h)
      down := by
        intro e he ζ' hζ' hlt
        rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he with he | he
          · -- `e ∈ f`
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (p.down e he ζ' ?_ hlt))
            rcases Finset.mem_union.mp hζ' with hζ' | hζ'
            · exact hζ'
            · exact ((hxy ζ').mpr ⟨hζ', hlt.trans (hxβ _ (p.len_mem he))⟩).1
          · -- `e ∈ h`
            by_cases hy : ζ' ∈ r.lev
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (r.down e he ζ' hy hlt))
            have hx : ζ' ∈ p.lev := (Finset.mem_union.mp hζ').resolve_right hy
            have hαζ' : α ≤ ζ' := by
              by_contra h'
              exact hy ((hxy ζ').mp ⟨hx, not_le.mp h'⟩).1
            have hβe : β ≤ e.1.len := hF1 _ (r.len_mem he) (hαζ'.trans hlt.le)
            have ha := r.trunc_mem he hβ hβe
            refine Finset.mem_union_right _ ((hN _).mpr ⟨_, ha, Node.len_trunc_of_le hβe, ζ', hx,
              hαζ', ?_⟩)
            simp only
            rw [Node.trunc_trunc_of_le _ (hxβ ζ' hx).le, Node.trunc_trunc_of_le _ (hxβ ζ' hx).le]
        · -- `e ∈ N`
          obtain ⟨a, ha, haβ, ζ, hζ, hαζ, rfl⟩ := (hN _).mp he
          simp only at hlt ⊢
          rw [hlen1 a ha haβ ζ hζ] at hlt
          rw [Node.trunc_trunc_of_le _ hlt.le, Node.trunc_trunc_of_le _ hlt.le]
          by_cases hy : ζ' ∈ r.lev
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (r.down a ha ζ' hy ?_))
            rw [haβ]
            exact hlt.trans (hxβ ζ hζ)
          have hx : ζ' ∈ p.lev := (Finset.mem_union.mp hζ').resolve_right hy
          have hαζ' : α ≤ ζ' := by
            by_contra h'
            exact hy ((hxy ζ').mp ⟨hx, not_le.mp h'⟩).1
          exact Finset.mem_union_right _ ((hN _).mpr ⟨a, ha, haβ, ζ', hx, hαζ', rfl⟩) }
  refine ⟨k, le_iff.mpr ⟨Finset.subset_union_left, ?_⟩, le_iff.mpr ⟨Finset.subset_union_right, ?_⟩,
    rfl⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left

end ClubIsoCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
