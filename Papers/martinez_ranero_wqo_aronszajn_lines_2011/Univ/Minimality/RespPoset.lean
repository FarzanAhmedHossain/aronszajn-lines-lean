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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Dense

/-!
# The poset `Q` of GF6 §3.6.1

`RespCond ιA ιD E` is the set of finite `q ⊆ A × D` satisfying the order condition (O) and
respecting every `ε ∈ E`, ordered by reverse inclusion. This file proves:

* `RespCond.le_iff`, the order, and `Nonempty` (`∅ ∈ Q`);
* `RespCond.compatible_of_cross`: the amalgamation step of Prop CCC (GF6 §3.6.2 C8): if every cross
  pair either lies in one of the two conditions or satisfies (O) and (R2E), the two conditions are
  compatible;
* `isDenseSet_domSet`: Prop DENS (GF6 §3.6.3), each `D_a` is dense (from `exists_extension`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

section Poset

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- The conditions of the poset `Q` (GF6 §3.6.1): finite `q ⊆ A × D` with (O), respecting every
`ε ∈ E`. -/
@[ext]
structure RespCond (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (E : Set Omega1.{u}) where
  /-- The finite graph `q`. -/
  graph : Finset (A × D)
  /-- (O): `q` is order preserving. -/
  orderCond : OrderCond graph
  /-- `q` respects every `ε ∈ E`. -/
  respects : ∀ ε ∈ E, Respects ιA ιD graph ε

variable {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {E : Set Omega1.{u}}

/-- `Q` is ordered by reverse inclusion: `q' ≤ q` iff `q ⊆ q'` (GF6 §3.6.1). -/
instance : PartialOrder (RespCond ιA ιD E) :=
  PartialOrder.lift (fun q ↦ OrderDual.toDual q.graph) fun _ _ h ↦
    RespCond.ext (OrderDual.toDual.injective h)

theorem RespCond.le_iff {q q' : RespCond ιA ιD E} : q' ≤ q ↔ q.graph ⊆ q'.graph := Iff.rfl

/-- The empty condition. -/
def RespCond.empty : RespCond ιA ιD E :=
  ⟨∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun ε _ ↦ respects_empty ιA ιD ε⟩

instance : Nonempty (RespCond ιA ιD E) := ⟨RespCond.empty⟩

/-- For distinct coordinates, the order condition for `(p, p')` gives it for `(p', p)`. -/
theorem lt_iff_lt_swap {p p' : A × D} (h1 : p.1 ≠ p'.1) (h2 : p.2 ≠ p'.2)
    (h : p.1 < p'.1 ↔ p.2 < p'.2) : p'.1 < p.1 ↔ p'.2 < p.2 := by
  rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, h, or_iff_left h1,
    or_iff_left h2]

/-- The cross-pair condition used in the amalgamation of two conditions. -/
def CrossOK (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (E : Set Omega1.{u})
    (p p' : A × D) : Prop :=
  p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 ∧ (p.1 < p'.1 ↔ p.2 < p'.2) ∧
    SameLevel E (deltaA ιA p.1 p'.1) (deltaA ιD p.2 p'.2)

/-- **Amalgamation** (GF6 §3.6.2 C8): if every cross pair `(p, p') ∈ q × q'` lies in `q'`, or in
`q`, or satisfies (O) and (R2E), then `q ∪ q'` is a condition below `q` and `q'`. -/
theorem RespCond.compatible_of_cross (q q' : RespCond ιA ιD E)
    (h : ∀ p ∈ q.graph, ∀ p' ∈ q'.graph, p ∈ q'.graph ∨ p' ∈ q.graph ∨ CrossOK ιA ιD E p p') :
    Compatible q q' := by
  classical
  have hO : OrderCond (q.graph ∪ q'.graph) := by
    intro p hp p' hp'
    rw [Finset.mem_union] at hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact q.orderCond p hp p' hp'
    · rcases h p hp p' hp' with h1 | h1 | ⟨-, -, h1, -⟩
      · exact q'.orderCond p h1 p' hp'
      · exact q.orderCond p hp p' h1
      · exact h1
    · rcases h p' hp' p hp with h1 | h1 | ⟨h2, h3, h1, -⟩
      · exact q'.orderCond p hp p' h1
      · exact q.orderCond p h1 p' hp'
      · exact lt_iff_lt_swap h2 h3 h1
    · exact q'.orderCond p hp p' hp'
  have hR : ∀ ε ∈ E, Respects ιA ιD (q.graph ∪ q'.graph) ε := by
    have hq := respects_iff_sameLevel.mp q.respects
    have hq' := respects_iff_sameLevel.mp q'.respects
    refine respects_iff_sameLevel.mpr ⟨fun p hp ↦ ?_, fun p hp p' hp' hne ↦ ?_⟩
    · rw [Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact hq.1 p hp
      · exact hq'.1 p hp
    · rw [Finset.mem_union] at hp hp'
      rcases hp with hp | hp <;> rcases hp' with hp' | hp'
      · exact hq.2 p hp p' hp' hne
      · rcases h p hp p' hp' with h1 | h1 | ⟨-, -, -, h1⟩
        · exact hq'.2 p h1 p' hp' hne
        · exact hq.2 p hp p' h1 hne
        · exact h1
      · rcases h p' hp' p hp with h1 | h1 | ⟨-, -, -, h1⟩
        · exact hq'.2 p hp p' h1 hne
        · exact hq.2 p h1 p' hp' hne
        · rw [deltaA_symm p.1, deltaA_symm p.2]
          exact h1
      · exact hq'.2 p hp p' hp' hne
  exact compatible_iff.mpr
    ⟨⟨q.graph ∪ q'.graph, hO, hR⟩, Finset.subset_union_left, Finset.subset_union_right⟩

/-- The dense set `D_a := {q : a ∈ dom q}` (GF6 §3.6.1). -/
def domSet (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (E : Set Omega1.{u}) (a : A) :
    Set (RespCond ιA ιD E) :=
  {q | ∃ d, (a, d) ∈ q.graph}

/-- **Prop DENS** (GF6 §3.6.3): each `D_a` is dense in `Q`. -/
theorem isDenseSet_domSet {Dfil : Omega1.{u} → Set D} (hE : IsClub E)
    (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε) (hne : NoEndpoints Dfil) (hDd : IsAleph1Dense D) (a : A) :
    IsDenseSet (domSet ιA ιD E a) := by
  refine isDenseSet_iff.mpr fun q ↦ ?_
  by_cases ha : ∃ p ∈ q.graph, p.1 = a
  · obtain ⟨p, hp, rfl⟩ := ha
    exact ⟨q, ⟨p.2, hp⟩, le_rfl⟩
  · push Not at ha
    obtain ⟨d, hO, hR⟩ := exists_extension hE hEW hne hDd q.orderCond q.respects ha
    exact ⟨⟨insert (a, d) q.graph, hO, hR⟩, ⟨d, Finset.mem_insert_self _ _⟩,
      Finset.subset_insert _ _⟩

end Poset

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
