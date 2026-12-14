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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Poset
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.HStar
public import Mathlib.Data.Finset.Sort
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Baumgartner

/-!
# G2 E9: the Clique Lemma (G2 §3.6.2)

For a parameter `π = (D_i, r°, γ, k, m, m')` (here `D_i` is passed as a set `Di`):
* `Cond.dom`, `Cond.val` (`q_s(x)`), `Cond.deltaS` (`δ_s = min (c_s ∖ γ)`), `Cond.newDom`
  (`dom q_s ∖ dom q_{r°}`), `Cond.newX` / `Cond.newY` (`x_j(s)`, `y_j(s)`; the listing in increasing
  order uses `Finset.orderEmbOfFin`);
* `candSet` is `𝒮(π)`, with clauses (S0)–(S3);
* `Bowtie` is `s ⋈ s'` ((C1), (C2); without "the points differ"), `Perp` is `⊥`;
* `countable_of_pairwise_perp` is the **Clique Lemma**. Step 1 (thinning) of G2 is replaced by
  `exists_injOn_of_countable_fibers_finset`: each coordinate is countable-to-one on a clique,
  because `δ` is injective there and `‖x_j(s)‖, ‖y_j(s)‖ ≥ δ_s`;
* `maxClique` is a maximal `⊥`-clique `𝒜(π) ⊆ 𝒮(π)` (Zorn).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Set

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {𝔡 : Data A D}

namespace Cond

/-- The domain `dom q_p` of the finite partial map `q_p` of `p` (the first coordinates). -/
def dom (p : Cond 𝔡) : Finset A :=
  p.q.image Prod.fst

theorem mem_dom {p : Cond 𝔡} {a : A} : a ∈ p.dom ↔ ∃ x ∈ p.q, x.1 = a :=
  Finset.mem_image

theorem fst_mem_dom {p : Cond 𝔡} {x : A × D} (hx : x ∈ p.q) : x.1 ∈ p.dom :=
  mem_dom.mpr ⟨x, hx, rfl⟩

/-- The value `q_p(a)` (junk outside `dom q_p`). -/
noncomputable def val (p : Cond 𝔡) (a : A) : D :=
  if h : ∃ x ∈ p.q, x.1 = a then (Classical.choose h).2 else 𝔡.ιD.symm ⊥

theorem val_eq {p : Cond 𝔡} {x : A × D} (hx : x ∈ p.q) : p.val x.1 = x.2 := by
  have h : ∃ y ∈ p.q, y.1 = x.1 := ⟨x, hx, rfl⟩
  rw [val, dite_eq_left h]
  obtain ⟨hy, hy1⟩ := Classical.choose_spec h
  rw [p.isCond.eq_of_fst_eq hy hx hy1]

theorem mk_val_mem {p : Cond 𝔡} {a : A} (ha : a ∈ p.dom) : (a, p.val a) ∈ p.q := by
  obtain ⟨x, hx, rfl⟩ := mem_dom.mp ha
  rw [val_eq hx]
  exact hx

/-- `δ_s = min (c_s ∖ γ)` (G2 §3.6.2, (S1)); junk if `c_s ⊆ γ`. -/
noncomputable def deltaS (γ : Omega1.{u}) (s : Cond 𝔡) : Omega1.{u} :=
  sInf {ε | ε ∈ s.c ∧ γ ≤ ε}

theorem deltaS_mem {γ : Omega1.{u}} {s : Cond 𝔡} (h : ∃ ε ∈ s.c, γ ≤ ε) :
    s.deltaS γ ∈ s.c ∧ γ ≤ s.deltaS γ := by
  obtain ⟨ε, h1, h2⟩ := h
  exact csInf_mem (s := {ε | ε ∈ s.c ∧ γ ≤ ε}) ⟨ε, h1, h2⟩

theorem deltaS_le {γ ε : Omega1.{u}} {s : Cond 𝔡} (hε : ε ∈ s.c) (hγ : γ ≤ ε) :
    s.deltaS γ ≤ ε :=
  csInf_le (OrderBot.bddBelow _) ⟨hε, hγ⟩

/-- The new points `dom q_s ∖ dom q_{r°}` (G2 §3.6.2, (S2)). -/
def newDom (r0 s : Cond 𝔡) : Finset A :=
  s.dom \ r0.dom

/-- `x_j(s)`: the `j`-th new point of `s` in increasing order (G2 §3.6.2, (S2)); junk unless `s`
has exactly `k` new points. -/
noncomputable def newX (r0 : Cond 𝔡) (k : ℕ) (s : Cond 𝔡) (j : Fin k) : A :=
  if h : (newDom r0 s).card = k then (newDom r0 s).orderEmbOfFin h j else 𝔡.ιA.symm ⊥

/-- `y_j(s) = q_s(x_j(s))` (G2 §3.6.2, (S2)). -/
noncomputable def newY (r0 : Cond 𝔡) (k : ℕ) (s : Cond 𝔡) (j : Fin k) : D :=
  s.val (newX r0 k s j)

theorem newX_mem {r0 s : Cond 𝔡} {k : ℕ} (h : (newDom r0 s).card = k) (j : Fin k) :
    newX r0 k s j ∈ newDom r0 s := by
  rw [newX, dite_eq_left h]
  exact Finset.orderEmbOfFin_mem _ h j

theorem exists_newX_eq {r0 s : Cond 𝔡} {k : ℕ} (h : (newDom r0 s).card = k) {a : A}
    (ha : a ∈ newDom r0 s) : ∃ j, newX r0 k s j = a := by
  have ha' : a ∈ Set.range ((newDom r0 s).orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  obtain ⟨j, hj⟩ := ha'
  exact ⟨j, by rw [newX, dite_eq_left h]; exact hj⟩

theorem mk_newY_mem {r0 s : Cond 𝔡} {k : ℕ} (h : (newDom r0 s).card = k) (j : Fin k) :
    (newX r0 k s j, newY r0 k s j) ∈ s.q :=
  mk_val_mem (Finset.sdiff_subset (newX_mem h j))

end Cond

open Cond

/-- The candidate set `𝒮(π)` for `π = (D_i, r°, γ, k, m, m')` (G2 §3.6.2):
(S0) `s ∈ D_i`, `s ≤ r°`; (S1) `c_s ∩ γ = c_{r°}`, `c_s ⊄ γ`; (S2) exactly `k` new points, all of
index `≥ δ_s`; (S3) `x_j(s) ∈ K^A_γ(m_j)` and `y_j(s) ∈ K^D_γ(m'_j)`. -/
def candSet (Di : Set (Cond 𝔡)) (r0 : Cond 𝔡) (γ : Omega1.{u}) (k : ℕ) (m m' : Fin k → ℕ) :
    Set (Cond 𝔡) :=
  {s | (s ∈ Di ∧ s ≤ r0) ∧ (s.c.filter (· < γ) = r0.c ∧ ∃ ε ∈ s.c, γ ≤ ε) ∧
    ((newDom r0 s).card = k ∧ ∀ x ∈ newDom r0 s, s.deltaS γ ≤ 𝔡.ιA x) ∧
    ∀ j, 𝔡.clA γ (newX r0 k s j) = m j ∧ 𝔡.clD γ (newY r0 k s j) = m' j}

/-- `s ⋈ s'` (G2 §3.6.2): (C1) `Δ_A(x_j(s), x_j(s')), Δ_D(y_j(s), y_j(s')) < δ_s` and (C2)
`x_j(s) < x_j(s') ↔ y_j(s) < y_j(s')`, for every `j`. -/
def Bowtie (r0 : Cond 𝔡) (γ : Omega1.{u}) (k : ℕ) (s s' : Cond 𝔡) : Prop :=
  ∀ j, deltaA 𝔡.ιA (newX r0 k s j) (newX r0 k s' j) < s.deltaS γ ∧
    deltaA 𝔡.ιD (newY r0 k s j) (newY r0 k s' j) < s.deltaS γ ∧
    (newX r0 k s j < newX r0 k s' j ↔ newY r0 k s j < newY r0 k s' j)

/-- `s ⊥ s'` (G2 §3.6.2). -/
def Perp (r0 : Cond 𝔡) (γ : Omega1.{u}) (k : ℕ) (s s' : Cond 𝔡) : Prop :=
  (s.deltaS γ < s'.deltaS γ ∧ ¬ Bowtie r0 γ k s s') ∨
    (s'.deltaS γ < s.deltaS γ ∧ ¬ Bowtie r0 γ k s' s)

section Clique

variable {Di : Set (Cond 𝔡)} {r0 : Cond 𝔡} {γ : Omega1.{u}} {k : ℕ} {m m' : Fin k → ℕ}

theorem Perp.symm {s s' : Cond 𝔡} (h : Perp r0 γ k s s') : Perp r0 γ k s' s :=
  Or.symm h

theorem Perp.deltaS_ne {s s' : Cond 𝔡} (h : Perp r0 γ k s s') : s.deltaS γ ≠ s'.deltaS γ := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ne
  · exact h.ne'

theorem le_index_newX {s : Cond 𝔡} (hs : s ∈ candSet Di r0 γ k m m') (j : Fin k) :
    s.deltaS γ ≤ 𝔡.ιA (newX r0 k s j) :=
  hs.2.2.1.2 _ (newX_mem hs.2.2.1.1 j)

/-- `‖y_j(s)‖ ≥ δ_s`, by (R1) at `δ_s` (G2 §3.6.2, (S2)). -/
theorem le_index_newY {s : Cond 𝔡} (hs : s ∈ candSet Di r0 γ k m m') (j : Fin k) :
    s.deltaS γ ≤ 𝔡.ιD (newY r0 k s j) := by
  have hδ := (deltaS_mem hs.2.1.2).1
  have hR1 := (s.isCond.resp _ hδ).1 _ (mk_newY_mem hs.2.2.1.1 j)
  exact not_lt.mp fun h ↦ absurd (hR1.mpr h) (not_lt.mpr (le_index_newX hs j))

/-- **Clique Lemma** (G2 §3.6.2): assuming `(H*)(A, D)`, every `⊥`-clique in `𝒮(π)` is
countable. -/
theorem countable_of_pairwise_perp (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hH : HStar A D) {𝒜 : Set (Cond 𝔡)} (h𝒜 : 𝒜 ⊆ candSet Di r0 γ k m m')
    (hperp : 𝒜.Pairwise (Perp r0 γ k)) : 𝒜.Countable := by
  by_contra hunc
  -- `s ↦ δ_s` is injective on the clique
  have hδinj : InjOn (deltaS γ) 𝒜 := fun s hs s' hs' h ↦ by
    by_contra hne
    exact (hperp hs hs' hne).deltaS_ne h
  have hlev : ∀ ν, {s | s ∈ 𝒜 ∧ s.deltaS γ ≤ ν}.Countable := fun ν ↦
    MapsTo.countable_of_injOn (f := deltaS γ) (t := Iic ν) (fun _ hs ↦ hs.2)
      (hδinj.mono fun _ hs ↦ hs.1) (Omega1.countable_Iic ν)
  -- the coordinates are countable-to-one on the clique
  have hfibX : ∀ j a, {s | s ∈ 𝒜 ∧ newX r0 k s j = a}.Countable := fun j a ↦
    (hlev (𝔡.ιA a)).mono (by
      rintro s ⟨h1, rfl⟩
      exact ⟨h1, le_index_newX (h𝒜 h1) j⟩)
  have hfibY : ∀ j b, {s | s ∈ 𝒜 ∧ newY r0 k s j = b}.Countable := fun j b ↦
    (hlev (𝔡.ιD b)).mono (by
      rintro s ⟨h1, rfl⟩
      exact ⟨h1, le_index_newY (h𝒜 h1) j⟩)
  obtain ⟨S1, hS1, hS1c, hinjX⟩ := exists_injOn_of_countable_fibers_finset hunc
    (fun j s ↦ newX r0 k s j) hfibX Finset.univ
  have hfibY' : ∀ j b, {s | s ∈ S1 ∧ newY r0 k s j = b}.Countable := fun j b ↦
    (hfibY j b).mono (by
      rintro s ⟨h1, h2⟩
      exact ⟨hS1 h1, h2⟩)
  obtain ⟨S2, hS2, hS2c, hinjY⟩ := exists_injOn_of_countable_fibers_finset hS1c
    (fun j s ↦ newY r0 k s j) hfibY' Finset.univ
  -- (H*_k)
  obtain ⟨S3, hS3, hS3c, hal⟩ := hH.exists_finset hS2c (fun j s ↦ newX r0 k s j)
    (fun j s ↦ newY r0 k s j) (fun j ↦ (hinjX j (Finset.mem_univ j)).mono hS2)
    (fun j ↦ hinjY j (Finset.mem_univ j)) Finset.univ
  -- L7 with `e(s) = δ_s`
  obtain ⟨s, hs, s', hs', hne, hΔ⟩ := exists_pair_deltaA_lt (ιA := 𝔡.ιA) (ιD := 𝔡.ιD) hA hD hS3c
    (fun j s ↦ newX r0 k s j) (fun j s ↦ newY r0 k s j)
    (fun j ↦ (hinjX j (Finset.mem_univ j)).mono (hS3.trans hS2))
    (fun j ↦ (hinjY j (Finset.mem_univ j)).mono hS3) (deltaS γ)
    (fun ν ↦ (hlev ν).mono (by
      rintro t ⟨h1, h2⟩
      exact ⟨hS1 (hS2 (hS3 h1)), h2⟩))
  have hs𝒜 : s ∈ 𝒜 := hS1 (hS2 (hS3 hs))
  have hs'𝒜 : s' ∈ 𝒜 := hS1 (hS2 (hS3 hs'))
  rcases hperp hs𝒜 hs'𝒜 hne with ⟨-, hnb⟩ | ⟨-, hnb⟩
  · exact hnb fun j ↦ ⟨(hΔ j).1.1, (hΔ j).2.1, hal j (Finset.mem_univ j) s hs s' hs'⟩
  · refine hnb fun j ↦ ⟨?_, ?_, hal j (Finset.mem_univ j) s' hs' s hs⟩
    · rw [deltaA_comm]
      exact (hΔ j).1.2
    · rw [deltaA_comm]
      exact (hΔ j).2.2

variable (Di r0 γ k m m') in
/-- A maximal `⊥`-clique in `𝒮(π)` exists (Zorn, G2 §3.6.2). -/
theorem exists_maximal_clique :
    ∃ 𝒜 ⊆ candSet Di r0 γ k m m', 𝒜.Pairwise (Perp r0 γ k) ∧
      ∀ s ∈ candSet Di r0 γ k m m', s ∉ 𝒜 → ∃ s' ∈ 𝒜, ¬ Perp r0 γ k s s' := by
  set Cl : Set (Set (Cond 𝔡)) :=
    {𝒜 | 𝒜 ⊆ candSet Di r0 γ k m m' ∧ 𝒜.Pairwise (Perp r0 γ k)} with hCl
  obtain ⟨𝒜, -, h𝒜⟩ := zorn_subset_nonempty Cl (fun c hc hchain _ ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun t ht ↦ (hc ht).1,
      (pairwise_sUnion hchain.directedOn).mpr fun t ht ↦ (hc ht).2⟩,
      fun t ht ↦ subset_sUnion_of_mem ht⟩) ∅ ⟨empty_subset _, pairwise_empty _⟩
  refine ⟨𝒜, h𝒜.prop.1, h𝒜.prop.2, fun s hs hs𝒜 ↦ ?_⟩
  by_contra hall
  push Not at hall
  have hins : insert s 𝒜 ∈ Cl :=
    ⟨insert_subset hs h𝒜.prop.1, h𝒜.prop.2.insert fun s' hs' _ ↦
      ⟨hall s' hs', (hall s' hs').symm⟩⟩
  exact hs𝒜 (h𝒜.2 hins (subset_insert s 𝒜) (mem_insert s 𝒜))

variable (Di r0 γ k m m') in
/-- A fixed maximal `⊥`-clique `𝒜(π) ⊆ 𝒮(π)` (G2 §3.6.2). -/
noncomputable def maxClique : Set (Cond 𝔡) :=
  Classical.choose (exists_maximal_clique Di r0 γ k m m')

theorem maxClique_subset : maxClique Di r0 γ k m m' ⊆ candSet Di r0 γ k m m' :=
  (Classical.choose_spec (exists_maximal_clique Di r0 γ k m m')).1

theorem maxClique_pairwise : (maxClique Di r0 γ k m m').Pairwise (Perp r0 γ k) :=
  (Classical.choose_spec (exists_maximal_clique Di r0 γ k m m')).2.1

/-- Maximality of `𝒜(π)`. -/
theorem exists_not_perp_of_not_mem {s : Cond 𝔡} (hs : s ∈ candSet Di r0 γ k m m')
    (hs' : s ∉ maxClique Di r0 γ k m m') :
    ∃ s' ∈ maxClique Di r0 γ k m m', ¬ Perp r0 γ k s s' :=
  (Classical.choose_spec (exists_maximal_clique Di r0 γ k m m')).2.2 s hs hs'

/-- `𝒜(π)` is countable (Clique Lemma). -/
theorem countable_maxClique (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hH : HStar A D) : (maxClique Di r0 γ k m m').Countable :=
  countable_of_pairwise_perp hA hD hH maxClique_subset maxClique_pairwise

end Clique

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
