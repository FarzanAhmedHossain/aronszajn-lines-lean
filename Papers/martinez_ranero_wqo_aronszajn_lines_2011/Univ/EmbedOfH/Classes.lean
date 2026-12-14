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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Delta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Group.Indicator

/-!
# G2 E2: countably many classes (G2 §3.1 L2, §3.3)

* `nonempty_orderEmbedding_real_of_separated`: a set whose points are pairwise separated by points
  of a countable set embeds into `ℝ` (adapted from the private lemma
  `ALineBasic.emb_real_of_separated`, with `r ≤ d < r'` in place of `r < d < r'`).
* **L2** `countable_quotient_sim`: on an Aronszajn line, `~_γ` has countably many classes.
* `classIdx hL ι γ : L → ℕ` with `classIdx_eq_iff : classIdx … x = classIdx … y ↔ x ~_γ y`; this
  is the enumeration `m ↦ K^L_γ(m)` of G2 §3.3, read backwards.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set

/-- A set `R` whose points are pairwise separated by a countable set `S` (for `r < r'` in `R` some
`d ∈ S` has `r ≤ d < r'`) embeds into `ℝ`. Adapted from the private lemma
`ALineBasic.emb_real_of_separated` (G2 L2: `φ(x) = Σ {2^{-n(z)} : z ∈ S, z < x}`). -/
theorem nonempty_orderEmbedding_real_of_separated {L : Type*} [LinearOrder L] (S : Set L)
    (hS : S.Countable) (R : Set L)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r < r' → ∃ d ∈ S, r ≤ d ∧ d < r') : Nonempty (R ↪o ℝ) := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hS
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hw : Summable w := summable_geometric_two
  let T : L → Set ℕ := fun r ↦ {n | ∃ d : S, e d = n ∧ (d : L) < r}
  let φ : L → ℝ := fun r ↦ ∑' n, (T r).indicator w n
  have hsum : ∀ r, Summable ((T r).indicator w) := fun r ↦ hw.indicator _
  refine ⟨OrderEmbedding.ofStrictMono (fun r : R ↦ φ r) fun r r' hrr' ↦ ?_⟩
  obtain ⟨d, hd, h1, h2⟩ := hsep r.1 r.2 r'.1 r'.2 hrr'
  refine Summable.tsum_lt_tsum (i := e ⟨d, hd⟩) (fun n ↦ ?_) ?_ (hsum _) (hsum _)
  · by_cases hn : n ∈ T r
    · have hn' : n ∈ T r' := by
        obtain ⟨d', hd'1, hd'2⟩ := hn
        exact ⟨d', hd'1, (hd'2.trans_le h1).trans h2⟩
      rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn']
    · rw [Set.indicator_of_notMem hn]
      exact Set.indicator_nonneg (fun n _ ↦ by positivity) n
  · have hn : e ⟨d, hd⟩ ∉ T r := by
      rintro ⟨d', hd'1, hd'2⟩
      have := he hd'1
      subst this
      exact absurd h1 (not_le.mpr hd'2)
    have hn' : e ⟨d, hd⟩ ∈ T r' := ⟨⟨d, hd⟩, rfl, h2⟩
    rw [Set.indicator_of_notMem hn, Set.indicator_of_mem hn']
    positivity

variable {L : Type u} [LinearOrder L]

/-- The setoid of `~_γ` (G2 L1(f)). -/
def simSetoid (ι : L ≃ Omega1.{u}) (γ : Omega1.{u}) : Setoid L :=
  ⟨Sim ι γ, sim_equivalence γ⟩

/-- **L2**: on an Aronszajn line, `~_γ` has countably many classes. The representatives are
pairwise separated by the countable set `L_{<γ}`, so they embed into `ℝ`. -/
theorem countable_quotient_sim (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (γ : Omega1.{u}) : Countable (Quotient (simSetoid ι γ)) := by
  let rep : Quotient (simSetoid ι γ) → L := Quotient.out
  have hrep : Function.Injective rep := Quotient.out_injective
  have hR : (range rep).Countable := by
    refine IsAronszajnLine.countable_of_orderEmbedding_real hL _
      (nonempty_orderEmbedding_real_of_separated {z | ι z < γ} (countable_index_lt ι γ) _ ?_)
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hlt
    have hns : ¬ Sim ι γ (rep c) (rep c') := by
      intro hs
      have hcc : c = c' := by
        rw [← Quotient.out_eq c, ← Quotient.out_eq c']
        exact Quotient.sound hs
      subst hcc
      exact lt_irrefl _ hlt
    simp only [Sim, not_forall, not_le] at hns
    obtain ⟨z, hz1, hz2, hz3⟩ := hns
    rw [min_eq_left hlt.le] at hz1
    rw [max_eq_right hlt.le] at hz2
    exact ⟨z, hz3, hz1, hz2⟩
  have := hR.to_subtype
  exact Function.Injective.countable (f := fun c ↦ (⟨rep c, mem_range_self c⟩ : range rep))
    fun c c' h ↦ hrep (congrArg Subtype.val h)

/-- A class index for `~_γ` (G2 §3.3, the inverse of `m ↦ K^L_γ(m)`): `classIdx hL ι γ x = m`
means `x ∈ K^L_γ(m)`. -/
noncomputable def classIdx (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (γ : Omega1.{u}) (x : L) : ℕ :=
  (haveI := countable_quotient_sim hL ι γ
   Countable.exists_injective_nat (Quotient (simSetoid ι γ))).choose (Quotient.mk _ x)

theorem classIdx_eq_iff (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u}) (γ : Omega1.{u})
    (x y : L) : classIdx hL ι γ x = classIdx hL ι γ y ↔ Sim ι γ x y := by
  have := countable_quotient_sim hL ι γ
  have hinj := (Countable.exists_injective_nat (Quotient (simSetoid ι γ))).choose_spec
  refine ⟨fun h ↦ Quotient.exact (hinj h), fun h ↦ ?_⟩
  unfold classIdx
  rw [Quotient.sound (s := simSetoid ι γ) h]

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
