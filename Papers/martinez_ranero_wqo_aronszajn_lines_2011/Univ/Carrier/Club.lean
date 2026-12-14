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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Hull

/-!
# Carrier B4-Z, part 7: ZFSet-coded clubs and G3 Z3

G3 needs clubs as *elements* of models (`E ∈ E ∩ N`, G3 §1.2 "X passes at N"), so on the ZFSet
carrier a club in `[X]^ℵ₀` is a ZFSet `E` (G3 §1.1: "Club means closed under unions of
⊆-increasing ω-sequences and cofinal, as in PaperLib `Set.CountableSubset.IsClub`").

* `IsZFClub X E`: `E` is a club in `[X]^ℵ₀`.
* `cof`, `skCof`: the witness function `w_cof` of G3 Z3 ("some element of `C` containing `a`").
* `IsZFClub.inter_mem` (**G3 Z3**): a countable basic-closed model `M` closed under `w_cof` lies in
  every club it contains: if `C ∈ M` is a club in `[X]^ℵ₀` and `M ∩ X ≠ ∅`, then `M ∩ X ∈ C`.
  `IsZFClub.exists_mem_inter`: `C ∩ M ≠ ∅`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open ZFSet

/-- `E` is a **club in `[X]^ℵ₀`**, coded as a ZFSet (G3 §1.1): its members are countable subsets of
`X`; it is closed under unions of `⊆`-increasing `ω`-sequences; and it is cofinal in the countable
subsets of `X`. -/
structure IsZFClub (X E : ZFSet.{u}) : Prop where
  /-- Members are countable subsets of `X`. -/
  subset_countable : ∀ P ∈ E, P ⊆ X ∧ (P : Set ZFSet.{u}).Countable
  /-- Closure under unions of `⊆`-increasing `ω`-sequences. -/
  iUnion_mem : ∀ f : ℕ → ZFSet.{u}, Monotone f → (∀ n, f n ∈ E) → (⋃ n, f n) ∈ E
  /-- Cofinality in the countable subsets of `X`. -/
  cofinal : ∀ a : ZFSet.{u}, a ⊆ X → (a : Set ZFSet.{u}).Countable → ∃ P ∈ E, a ⊆ P

open scoped Classical in
/-- `w_cof` (G3 Z3): `cof C a` is some member of `C` containing `a`, if there is one (`∅`
otherwise). -/
noncomputable def cof (C a : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ P ∈ C, a ⊆ P then h.choose else ∅

theorem cof_spec {C a : ZFSet.{u}} (h : ∃ P ∈ C, a ⊆ P) : cof C a ∈ C ∧ a ⊆ cof C a := by
  simp only [cof, h, ↓reduceDIte]
  exact h.choose_spec

/-- `w_cof` as a Skolem function: `[C, a] ↦ {cof C a}`. -/
noncomputable def skCof : Skolem.{u} :=
  skFn2 cof

theorem IsZFClub.cof_spec {X C a : ZFSet.{u}} (hC : IsZFClub X C) (ha : a ⊆ X)
    (hac : (a : Set ZFSet.{u}).Countable) : cof C a ∈ C ∧ a ⊆ cof C a :=
  Carrier.cof_spec (hC.cofinal a ha hac)

/-- The chain of G3 Z3: `a₀ = c(C, {x₀})`, `a_{k+1} = c(C, a_k ∪ {x_{k+1}})`. -/
noncomputable def cofChain (C : ZFSet.{u}) (e : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => cof C {e 0}
  | n + 1 => cof C (cofChain C e n ∪ {e (n + 1)})

/-- **G3 Z3.** Let `M` be a countable basic-closed model closed under `w_cof`, and let `C ∈ M` be a
club in `[X]^ℵ₀` with `M ∩ X ≠ ∅`. Then `M ∩ X ∈ C`. -/
theorem IsZFClub.inter_mem {X C M : ZFSet.{u}} (hC : IsZFClub X C)
    (hM : IsBasic (M : Set ZFSet.{u})) (hMc : (M : Set ZFSet.{u}).Countable)
    (hcof : Closed skCof (M : Set ZFSet.{u})) (hCM : C ∈ M) (hne : (M ∩ X).Nonempty) :
    M ∩ X ∈ C := by
  have hcof' := closed_skFn2.mp hcof
  have hMXc : ((M ∩ X : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    rw [ZFSet.coe_inter]
    exact hMc.mono Set.inter_subset_left
  obtain ⟨e, he⟩ := hMXc.exists_eq_range hne
  have heMX : ∀ n, e n ∈ M ∩ X := fun n ↦ by
    have : e n ∈ Set.range e := Set.mem_range_self n
    rw [← he] at this
    exact this
  have heM : ∀ n, e n ∈ M := fun n ↦ (ZFSet.mem_inter.mp (heMX n)).1
  have heX : ∀ n, e n ∈ X := fun n ↦ (ZFSet.mem_inter.mp (heMX n)).2
  -- the chain stays in `M ∩ C`
  have key : ∀ n, cofChain C e n ∈ M ∧ cofChain C e n ∈ C := by
    intro n
    induction n with
    | zero =>
      have hs : ({e 0} : ZFSet.{u}) ⊆ X := fun y hy ↦ (ZFSet.mem_singleton.mp hy) ▸ heX 0
      have hsc : (({e 0} : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
        rw [ZFSet.coe_singleton]
        exact Set.countable_singleton _
      exact ⟨hcof' C hCM _ (hM.singleton_mem (heM 0)), (hC.cof_spec hs hsc).1⟩
    | succ k ih =>
      obtain ⟨hkX, hkc⟩ := hC.subset_countable _ ih.2
      have hs : cofChain C e k ∪ {e (k + 1)} ⊆ X := fun y hy ↦ by
        rcases ZFSet.mem_union.mp hy with hy | hy
        · exact hkX hy
        · exact (ZFSet.mem_singleton.mp hy) ▸ heX (k + 1)
      have hsc : ((cofChain C e k ∪ {e (k + 1)} : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
        rw [ZFSet.coe_union, ZFSet.coe_singleton]
        exact hkc.union (Set.countable_singleton _)
      exact ⟨hcof' C hCM _ (hM.union_mem ih.1 (hM.singleton_mem (heM (k + 1)))),
        (hC.cof_spec hs hsc).1⟩
  have hstep : ∀ k, cofChain C e k ∪ {e (k + 1)} ⊆ cofChain C e (k + 1) := fun k ↦ by
    obtain ⟨hkX, hkc⟩ := hC.subset_countable _ (key k).2
    refine (hC.cof_spec (fun y hy ↦ ?_) ?_).2
    · rcases ZFSet.mem_union.mp hy with hy | hy
      · exact hkX hy
      · exact (ZFSet.mem_singleton.mp hy) ▸ heX (k + 1)
    · rw [ZFSet.coe_union, ZFSet.coe_singleton]
      exact hkc.union (Set.countable_singleton _)
  have hmono : Monotone (cofChain C e) := monotone_nat_of_le_succ fun k _ hy ↦
    hstep k (ZFSet.mem_union.mpr (Or.inl hy))
  have he_mem : ∀ n, e n ∈ cofChain C e n := by
    intro n
    cases n with
    | zero =>
      have hs : ({e 0} : ZFSet.{u}) ⊆ X := fun y hy ↦ (ZFSet.mem_singleton.mp hy) ▸ heX 0
      have hsc : (({e 0} : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
        rw [ZFSet.coe_singleton]
        exact Set.countable_singleton _
      exact (hC.cof_spec hs hsc).2 (ZFSet.mem_singleton.mpr rfl)
    | succ k =>
      exact hstep k (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)))
  have heq : (⋃ n, cofChain C e n) = M ∩ X := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hxn⟩ := ZFSet.mem_iUnion.mp hx
      obtain ⟨hnX, hnc⟩ := hC.subset_countable _ (key n).2
      exact ZFSet.mem_inter.mpr ⟨hM.subset_of_mem _ (key n).1 hnc hxn, hnX hxn⟩
    · intro hx
      have : x ∈ Set.range e := by rw [← he]; exact hx
      obtain ⟨n, rfl⟩ := this
      exact ZFSet.mem_iUnion.mpr ⟨n, he_mem n⟩
  rw [← heq]
  exact hC.iUnion_mem _ hmono fun n ↦ (key n).2

/-- **G3 Z3, second clause.** A model closed under `w_cof` meets every club it contains. -/
theorem IsZFClub.exists_mem_inter {X C M : ZFSet.{u}} (hC : IsZFClub X C)
    (hM : IsBasic (M : Set ZFSet.{u})) (hcof : Closed skCof (M : Set ZFSet.{u})) (hCM : C ∈ M) :
    ∃ P ∈ C, P ∈ M := by
  have hs : (∅ : ZFSet.{u}) ⊆ X := fun y hy ↦ absurd hy (ZFSet.notMem_empty y)
  have hsc : ((∅ : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    simp
  exact ⟨cof C ∅, (hC.cof_spec hs hsc).1, closed_skFn2.mp hcof C hCM ∅ hM.empty_mem⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
