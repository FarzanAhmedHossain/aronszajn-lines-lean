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
# G1a Lemma 2: Baumgartner's incomparability lemma (ZFC)

G1a Step 2. Let `R` be an Aronszajn tree of sequences.

* `exists_pair_incomparable_pos`: the positional form. If `S` is uncountable and
  `xs 0, …, xs (n-1) : Γ → Node β` are injective on `S` with values in `R`, there are `ξ ≠ η` in `S`
  with `xs i ξ` and `xs j η` incomparable for all `i, j`. This is steps (b)–(d) of the proof, with
  the ultrafilter of (Z4) extending the filter of sets co-countable on `S` (`Filter.comk`).
* `exists_pair_incomparable`: **Lemma 2** as stated: for pairwise disjoint finite sets
  `x_λ ⊆ R` (`λ ∈ S`, `S` uncountable) there are `λ ≠ μ` such that every element of `x_λ` is
  incomparable with every element of `x_μ`. Step (a) (pigeonhole on the size and enumerations of the
  `x_λ`) reduces it to the positional form.
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set Cardinal

variable {β : Type}

/-- The ultrafilter of (Z4): an ultrafilter on `Γ` all of whose members meet `S` in an uncountable
set, and which contains every set whose complement meets `S` in a countable set. -/
theorem exists_ultrafilter_cocountable {Γ : Type v} {S : Set Γ} (hS : ¬ S.Countable) :
    ∃ 𝒰 : Ultrafilter Γ, (∀ t ∈ 𝒰, ¬ (t ∩ S).Countable) ∧
      ∀ t : Set Γ, (tᶜ ∩ S).Countable → t ∈ 𝒰 := by
  classical
  let F : Filter Γ := Filter.comk (fun s ↦ (s ∩ S).Countable) (by simp)
    (fun t ht s hst ↦ ht.mono (inter_subset_inter_left S hst))
    (fun s hs t ht ↦ by rw [union_inter_distrib_right]; exact hs.union ht)
  have hF : F.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have h0 : (∅ : Set Γ) ∈ F := h ▸ Filter.mem_bot
    rw [Filter.mem_comk, compl_empty, univ_inter] at h0
    exact hS h0
  refine ⟨Ultrafilter.of F, fun t ht hc ↦ ?_, fun t ht ↦ Ultrafilter.of_le F ?_⟩
  · have htc : tᶜ ∈ Ultrafilter.of F :=
      Ultrafilter.of_le F (by rw [Filter.mem_comk, compl_compl]; exact hc)
    exact (Ultrafilter.compl_mem_iff_notMem.mp htc) ht
  · rw [Filter.mem_comk]
    exact ht

/-- **Lemma 2, positional form** (G1a Step 2 (b)–(d)). Let `R` be an A-tree, `S` uncountable, and
`xs j : Γ → Node β` (`j < n`) injective on `S` with values in `R`. Then there are `ξ ≠ η` in `S`
such that `xs i ξ` and `xs j η` are incomparable for all `i, j`. -/
theorem exists_pair_incomparable_pos {R : Set (Node.{u} β)} (hR : IsATree R) {Γ : Type v}
    {S : Set Γ} (hS : ¬ S.Countable) {n : ℕ} (xs : Fin n → Γ → Node.{u} β)
    (hxR : ∀ j, ∀ ξ ∈ S, xs j ξ ∈ R) (hinj : ∀ j, InjOn (xs j) S) :
    ∃ ξ ∈ S, ∃ η ∈ S, ξ ≠ η ∧ ∀ i j, ¬ xs i ξ ≤ xs j η ∧ ¬ xs j η ≤ xs i ξ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨𝒰, h𝒰, h𝒰co⟩ := exists_ultrafilter_cocountable hS
  -- (b) `m_λ` and the co-countable sets `B_λ`
  set m : Γ → Omega1.{u} := fun ξ ↦ Finset.univ.sup fun i ↦ (xs i ξ).len with hm
  have hle_m : ∀ ξ i, (xs i ξ).len ≤ m ξ := fun ξ i ↦
    Finset.le_sup (f := fun i ↦ (xs i ξ).len) (Finset.mem_univ i)
  have hB : ∀ ξ ∈ S, {η | η ≠ ξ ∧ ∀ j, m ξ < (xs j η).len} ∈ 𝒰 := by
    intro ξ hξ
    refine h𝒰co _ (((countable_singleton ξ).union (countable_iUnion fun j ↦
      MapsTo.countable_of_injOn (s := {η | (xs j η).len ≤ m ξ ∧ η ∈ S}) (f := xs j)
        (t := {t ∈ R | t.len ≤ m ξ})
        (fun η hη ↦ ⟨hxR j η hη.2, hη.1⟩) ((hinj j).mono fun η hη ↦ hη.2)
        (countable_setOf_len_le hR.countable_level (m ξ)))).mono ?_)
    rintro η ⟨hη, hηS⟩
    by_cases h : η = ξ
    · exact Or.inl h
    · have h' : ¬ ∀ j, m ξ < (xs j η).len := fun h' ↦ hη ⟨h, h'⟩
      push Not at h'
      obtain ⟨j, hj⟩ := h'
      exact Or.inr (mem_iUnion.mpr ⟨j, show η ∈ {η | (xs j η).len ≤ m ξ ∧ η ∈ S} from
        ⟨hj, hηS⟩⟩)
  -- (c) a pair `(i_λ, j_λ)` with `B_λ^{ij} ∈ 𝒰`
  have hij : ∀ ξ ∈ S, ∃ p : Fin n × Fin n, {η | xs p.1 ξ ≤ xs p.2 η} ∈ 𝒰 := by
    intro ξ hξ
    have hsub : {η | η ≠ ξ ∧ ∀ j, m ξ < (xs j η).len} ∩ S ⊆
        ⋃ p ∈ (univ : Set (Fin n × Fin n)), {η | xs p.1 ξ ≤ xs p.2 η} := by
      rintro η ⟨⟨hne, hlen⟩, hηS⟩
      obtain ⟨i, j, hcomp⟩ := hcon ξ hξ η hηS (Ne.symm hne)
      refine mem_iUnion₂.mpr ⟨(i, j), mem_univ _, ?_⟩
      by_contra h
      exact absurd ((Node.len_le_of_le (hcomp h)).trans (hle_m ξ i)) (not_le.mpr (hlen j))
    have hmem := Filter.mem_of_superset (Filter.inter_mem (hB ξ hξ)
      (h𝒰co S (by rw [compl_inter_self]; exact countable_empty))) hsub
    obtain ⟨p, -, hp⟩ := (Ultrafilter.finite_biUnion_mem_iff finite_univ).mp hmem
    exact ⟨p, hp⟩
  have hne : Nonempty (Fin n × Fin n) := by
    obtain ⟨ξ, hξ⟩ := nonempty_of_not_countable hS
    obtain ⟨η, hη, hηξ⟩ := exists_ne_of_not_countable hS ξ
    obtain ⟨i, j, -⟩ := hcon ξ hξ η hη (Ne.symm hηξ)
    exact ⟨(i, j)⟩
  choose! pr hpr using hij
  -- (d) pigeonhole on `(i_λ, j_λ)`
  obtain ⟨⟨i, j⟩, -, hΓ'⟩ := exists_not_countable_fiber_of_mapsTo hS (g := pr)
    (finite_univ (α := Fin n × Fin n)).countable (fun _ _ ↦ mem_univ _)
  set Γ' := {ξ | ξ ∈ S ∧ pr ξ = (i, j)} with hΓ'def
  have hchain : IsChain (· ≤ ·) (xs i '' Γ') := by
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ξ', hξ', rfl⟩ -
    have h1 := hpr ξ hξ.1
    have h2 := hpr ξ' hξ'.1
    rw [hξ.2] at h1
    rw [hξ'.2] at h2
    obtain ⟨η, hη1, hη2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 h2)
    exact Node.le_total_of_le hη1 hη2
  have hc := hR.countable_of_isChain _ (by rintro _ ⟨ξ, hξ, rfl⟩; exact hxR i ξ hξ.1) hchain
  exact hΓ' (MapsTo.countable_of_injOn (fun ξ hξ ↦ mem_image_of_mem _ hξ)
    ((hinj i).mono fun ξ hξ ↦ hξ.1) hc)

/-- **Lemma 2** (Baumgartner's incomparability lemma; G1a Step 2). Let `R` be an A-tree, `S`
uncountable and `(x_λ)_{λ ∈ S}` pairwise disjoint finite subsets of `R`. Then there are `λ ≠ μ` in
`S` such that every element of `x_λ` is incomparable with every element of `x_μ`. -/
theorem exists_pair_incomparable {R : Set (Node.{u} β)} (hR : IsATree R) {Γ : Type v}
    {S : Set Γ} (hS : ¬ S.Countable) (x : Γ → Finset (Node.{u} β))
    (hxR : ∀ ξ ∈ S, ∀ v ∈ x ξ, v ∈ R)
    (hdisj : ∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → Disjoint (x ξ) (x η)) :
    ∃ ξ ∈ S, ∃ η ∈ S, ξ ≠ η ∧ ∀ u ∈ x ξ, ∀ v ∈ x η, ¬ u ≤ v ∧ ¬ v ≤ u := by
  classical
  -- (a) pigeonhole on the size
  obtain ⟨n, -, hS'⟩ := exists_not_countable_fiber_of_mapsTo hS (g := fun ξ ↦ (x ξ).card)
    (countable_univ (α := ℕ)) (fun _ _ ↦ mem_univ _)
  set S' := {ξ | ξ ∈ S ∧ (x ξ).card = n} with hS'def
  -- enumerations of the `x_λ`, `λ ∈ S'`
  have henum : ∀ ξ, ∃ e : Fin n → Node.{u} β, ξ ∈ S' →
      (∀ j, e j ∈ x ξ) ∧ ∀ v ∈ x ξ, ∃ j, e j = v := by
    intro ξ
    by_cases hξ : ξ ∈ S'
    · let eqv := (x ξ).equivFinOfCardEq hξ.2
      refine ⟨fun j ↦ (eqv.symm j).1, fun _ ↦ ⟨fun j ↦ (eqv.symm j).2, fun v hv ↦ ?_⟩⟩
      exact ⟨eqv ⟨v, hv⟩, by simp⟩
    · exact ⟨fun _ ↦ ⊥, fun h ↦ absurd h hξ⟩
  choose e he using henum
  have hinj : ∀ j, InjOn (fun ξ ↦ e ξ j) S' := by
    intro j ξ hξ η hη hξη
    by_contra hne
    have h1 := (he ξ hξ).1 j
    have h2 := (he η hη).1 j
    simp only at hξη
    rw [hξη] at h1
    exact Finset.disjoint_left.mp (hdisj ξ hξ.1 η hη.1 hne) h1 h2
  obtain ⟨ξ, hξ, η, hη, hne, hinc⟩ := exists_pair_incomparable_pos hR hS'
    (fun j ξ ↦ e ξ j) (fun j ξ hξ ↦ hxR ξ hξ.1 _ ((he ξ hξ).1 j)) hinj
  refine ⟨ξ, hξ.1, η, hη.1, hne, fun a ha b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (he ξ hξ).2 a ha
  obtain ⟨j, rfl⟩ := (he η hη).2 b hb
  exact hinc i j

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
