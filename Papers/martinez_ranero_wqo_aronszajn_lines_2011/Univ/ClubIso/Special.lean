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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Baumgartner
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# G1a Theorem B: every Aronszajn tree is special (`MA_ℵ₁`, hence PFA)

G1a Step 3 (blueprint node B2).

* `SpecCond R` is the poset `Spec(R)`: finite partial functions `p : R ⇀ ω` with `p(s) ≠ p(t)`
  whenever `s < t` in `dom p`, ordered by reverse inclusion of graphs.
* `SpecCond.hasCCC`: (a) ccc, via the Δ-system lemma (D5)
  `Set.exists_not_countable_pairwise_inter_eq`, pigeonhole on `p ↾ ρ`, and Lemma 2
  (`exists_pair_incomparable`) on the sets `dom p \ ρ`.
* `SpecCond.isDenseSet_domSet`: (b) density of `D_t = {p : t ∈ dom p}`.
* `isSpecialTree_of_martinsAxiom`: (c) extraction, under `MA_ℵ₁` (`Cardinal.MartinsAxiom ℵ₁`) as
  the Remark after Step 3 allows: the proof only uses that `Spec(R)` is ccc and `ℵ₁` dense sets.
* `isSpecialTree_of_pfa`: **Theorem B**, via `ProperForcingAxiom.martinsAxiom_aleph_one`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set Cardinal

variable {β : Type}

/-- The conditions of the specializing poset `Spec(R)` (G1a Step 3): finite partial functions
`p : R ⇀ ω`, given by their graphs, with `p(s) ≠ p(t)` whenever `s < t` in `dom p`. -/
@[ext]
structure SpecCond (R : Set (Node.{u} β)) : Type u where
  /-- The finite graph of `p`. -/
  graph : Finset (Node.{u} β × ℕ)
  /-- `dom p ⊆ R`. -/
  sub : ∀ e ∈ graph, e.1 ∈ R
  /-- `p` is a function. -/
  func : ∀ e ∈ graph, ∀ e' ∈ graph, e.1 = e'.1 → e = e'
  /-- `p(s) ≠ p(t)` whenever `s < t` in `dom p`. -/
  spec : ∀ e ∈ graph, ∀ e' ∈ graph, e.1 < e'.1 → e.2 ≠ e'.2

namespace SpecCond

variable {R : Set (Node.{u} β)}

/-- `q ≤ p` (`q` extends `p`) iff `p ⊆ q` as graphs (G1a Step 3). -/
instance : PartialOrder (SpecCond R) :=
  PartialOrder.lift (fun q ↦ OrderDual.toDual q.graph) fun _ _ h ↦
    SpecCond.ext (OrderDual.toDual.injective h)

theorem le_iff {p q : SpecCond R} : q ≤ p ↔ p.graph ⊆ q.graph :=
  Iff.rfl

/-- The empty condition. -/
def empty : SpecCond R :=
  ⟨∅, by simp, by simp, by simp⟩

instance : Nonempty (SpecCond R) :=
  ⟨empty⟩

/-- Two conditions whose union is a function and is specializing are compatible: `p ∪ p'` is a
common extension. -/
theorem compatible_of (p p' : SpecCond R)
    (hfunc : ∀ e ∈ p.graph, ∀ e' ∈ p'.graph, e.1 = e'.1 → e = e')
    (hspec : ∀ e ∈ p.graph, ∀ e' ∈ p'.graph, e.1 < e'.1 ∨ e'.1 < e.1 → e.2 ≠ e'.2) :
    Order.Compatible p p' := by
  classical
  refine Order.compatible_iff.mpr
    ⟨⟨p.graph ∪ p'.graph, ?_, ?_, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact p.sub e he
    · exact p'.sub e he
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp he' with he' | he'
    · exact p.func e he e' he' h
    · exact hfunc e he e' he' h
    · exact (hfunc e' he' e he h.symm).symm
    · exact p'.func e he e' he' h
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp he' with he' | he'
    · exact p.spec e he e' he' h
    · exact hspec e he e' he' (Or.inl h)
    · exact (hspec e' he' e he (Or.inr h)).symm
    · exact p'.spec e he e' he' h

/-- **(a) ccc** (G1a Step 3 (a)): every forcing antichain of `Spec(R)` is countable, for an A-tree
`R`. -/
theorem hasCCC (hR : IsATree R) : Order.HasCountableChainCondition (SpecCond R) := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  by_contra hAc
  -- the Δ-system lemma (D5) applied to `dom p`
  obtain ⟨J, hJA, ρ, hJc, -, hJpw⟩ := Set.exists_not_countable_pairwise_inter_eq
    (F := fun p : SpecCond R ↦ p.graph.image Prod.fst) hAc
  -- pigeonhole on `p ↾ ρ`
  set g : SpecCond R → Finset (Node.{u} β × ℕ) := fun p ↦ p.graph.filter (fun e ↦ e.1 ∈ ρ)
    with hg
  have hK : {s : Finset (Node.{u} β × ℕ) |
      (s : Set (Node.{u} β × ℕ)) ⊆ (ρ : Set (Node.{u} β)) ×ˢ Set.univ}.Countable :=
    countable_setOf_finset_subset (ρ.countable_toSet.prod Set.countable_univ)
  have hgK : MapsTo g J {s : Finset (Node.{u} β × ℕ) |
      (s : Set (Node.{u} β × ℕ)) ⊆ (ρ : Set (Node.{u} β)) ×ˢ Set.univ} := by
    intro p _ e he
    exact ⟨(Finset.mem_filter.mp he).2, Set.mem_univ _⟩
  obtain ⟨g0, -, hJ'⟩ := exists_not_countable_fiber_of_mapsTo hJc hK hgK
  set J' := {p | p ∈ J ∧ g p = g0} with hJ'def
  -- Lemma 2 on the pairwise disjoint sets `x_p = dom p \ ρ`
  have hdisj : ∀ p ∈ J', ∀ p' ∈ J', p ≠ p' →
      Disjoint (p.graph.image Prod.fst \ ρ) (p'.graph.image Prod.fst \ ρ) := by
    intro p hp p' hp' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    have hρ := hJpw hp.1 hp'.1 hne
    have : v ∈ p.graph.image Prod.fst ∩ p'.graph.image Prod.fst :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv').1⟩
    rw [hρ] at this
    exact (Finset.mem_sdiff.mp hv).2 this
  obtain ⟨p, hp, p', hp', hne, hinc⟩ := exists_pair_incomparable hR hJ'
    (fun p ↦ p.graph.image Prod.fst \ ρ) (fun p _ v hv ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
      exact p.sub e he) hdisj
  refine Order.incompatible_iff.mp (Order.isForcingAntichain_iff.mp hA (hJA hp.1) (hJA hp'.1) hne)
    (compatible_of p p' ?_ ?_)
  -- the union is a function
  · have hρ := hJpw hp.1 hp'.1 hne
    intro e he e' he' h
    have hmem : e.1 ∈ ρ := by
      rw [← hρ]
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he, h ▸ Finset.mem_image_of_mem _ he'⟩
    have he'' : e ∈ g p' := by
      rw [hp'.2, ← hp.2]
      exact Finset.mem_filter.mpr ⟨he, hmem⟩
    exact p'.func e (Finset.mem_filter.mp he'').1 e' he' h
  -- the union is specializing
  · intro e he e' he' h
    by_cases h1 : e.1 ∈ ρ
    · have he'' : e ∈ g p' := by
        rw [hp'.2, ← hp.2]
        exact Finset.mem_filter.mpr ⟨he, h1⟩
      rcases h with h | h
      · exact p'.spec e (Finset.mem_filter.mp he'').1 e' he' h
      · exact (p'.spec e' he' e (Finset.mem_filter.mp he'').1 h).symm
    by_cases h2 : e'.1 ∈ ρ
    · have he'' : e' ∈ g p := by
        rw [hp.2, ← hp'.2]
        exact Finset.mem_filter.mpr ⟨he', h2⟩
      rcases h with h | h
      · exact p.spec e he e' (Finset.mem_filter.mp he'').1 h
      · exact (p.spec e' (Finset.mem_filter.mp he'').1 e he h).symm
    have hx : e.1 ∈ p.graph.image Prod.fst \ ρ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ he, h1⟩
    have hx' : e'.1 ∈ p'.graph.image Prod.fst \ ρ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ he', h2⟩
    obtain ⟨hn1, hn2⟩ := hinc e.1 hx e'.1 hx'
    rcases h with h | h
    · exact absurd h.le hn1
    · exact absurd h.le hn2

/-- The dense set `D_t = {p : t ∈ dom p}` (G1a Step 3 (b)). -/
def domSet (t : Node.{u} β) : Set (SpecCond R) :=
  {p | ∃ m, (t, m) ∈ p.graph}

/-- **(b) Density** (G1a Step 3 (b)): for `t ∈ R`, `D_t` is dense. -/
theorem isDenseSet_domSet {t : Node.{u} β} (ht : t ∈ R) : Order.IsDenseSet (domSet (R := R) t) := by
  classical
  refine Order.isDenseSet_iff.mpr fun p ↦ ?_
  by_cases hdom : ∃ m, (t, m) ∈ p.graph
  · exact ⟨p, hdom, le_rfl⟩
  push Not at hdom
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (p.graph.image Prod.snd)
  refine ⟨⟨insert (t, m) p.graph, ?_, ?_, ?_⟩, ⟨m, Finset.mem_insert_self _ _⟩,
    Finset.subset_insert _ _⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ht
    · exact p.sub e he
  · intro e he e' he' h
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp he' with rfl | he'
    · rfl
    · exact absurd (show (t, e'.2) ∈ p.graph by rw [show t = e'.1 from h]; exact he')
        (hdom e'.2)
    · exact absurd (show (t, e.2) ∈ p.graph by rw [show t = e.1 from h.symm]; exact he)
        (hdom e.2)
    · exact p.func e he e' he' h
  · intro e he e' he' h
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp he' with rfl | he'
    · exact absurd h (lt_irrefl _)
    · exact fun h' ↦ hm (by rw [show m = e'.2 from h']; exact Finset.mem_image_of_mem _ he')
    · exact fun h' ↦ hm (by rw [show m = e.2 from h'.symm]; exact Finset.mem_image_of_mem _ he)
    · exact p.spec e he e' he' h

end SpecCond

/-- **(c) Extraction** (G1a Step 3 (c) and the Remark after it): under `MA_ℵ₁`, every Aronszajn tree
of sequences is special. -/
theorem isSpecialTree_of_martinsAxiom
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) {R : Set (Node.{u} β)}
    (hR : IsATree R) : IsSpecialTree R := by
  classical
  obtain ⟨G, hG⟩ := Cardinal.martinsAxiom_iff.mp hMA (SpecCond R) (SpecCond.hasCCC hR)
    (range fun t : R ↦ SpecCond.domSet (R := R) t.1)
    (by rintro _ ⟨t, rfl⟩; exact SpecCond.isDenseSet_domSet t.2)
    (mk_range_le.trans (mk_le_aleph_one_of_countable_level hR.countable_level))
  have hval : ∀ t : Node.{u} β, ∃ m : ℕ, t ∈ R → ∃ p ∈ G, (t, m) ∈ p.graph := by
    intro t
    by_cases ht : t ∈ R
    · obtain ⟨p, ⟨m, hm⟩, hpG⟩ := hG _ ⟨⟨t, ht⟩, rfl⟩
      exact ⟨m, fun _ ↦ ⟨p, hpG, hm⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose g hg using hval
  refine ⟨g, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨p, hpG, hp⟩ := hg s hs
  obtain ⟨q, hqG, hq⟩ := hg t ht
  obtain ⟨r, hrp, hrq⟩ := Order.compatible_iff.mp (Order.PFilter.compatible_of_mem hpG hqG)
  exact r.spec _ (hrp hp) _ (hrq hq) hst

/-- **Theorem B** (G1a Step 3; blueprint B2): under PFA, every Aronszajn tree of sequences is
special. -/
theorem isSpecialTree_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) {R : Set (Node.{u} β)}
    (hR : IsATree R) : IsSpecialTree R :=
  isSpecialTree_of_martinsAxiom (Forcing.ProperForcingAxiom.martinsAxiom_aleph_one hPFA) hR

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
