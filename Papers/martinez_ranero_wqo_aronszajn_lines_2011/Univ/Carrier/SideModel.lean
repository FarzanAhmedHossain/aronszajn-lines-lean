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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Levels
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Club

/-!
# Carrier B4-Z, part 8: side models as traces

G3 §1.2: "SM (side models) is the set of all `N = M′ ∩ H(θ₁)` where `M′` is a countable elementary
submodel of `H(θ₂)` with `T, K, W⃗ ∈ M′`". On the ZFSet carrier with closure-property models
(G3 §5.1) this is `IsTrace h θ₂ θ₁`, with `h` the `θ₂`-level witness list (the constants
`T, K, W⃗` enter as `skConst`).

* `IsTrace h κ' κ N`: `N = M′ ∩ H_κ` for a countable `h`-closed `M′ ⊆ H_κ'`.
* Basic facts: `IsTrace.countable`, `IsTrace.subset`, `IsTrace.mem_hereditarilyLt` (side models are
  elements of `H(θ₁)`, G3 §5.2 (C1)), `IsTrace.isBasic` (**Z4(b)**).
* **Z4(c)**: `IsTrace.subset_of_mem` (`N ∈ N′ → N ⊆ N′`), `IsTrace.delta_lt_of_mem`
  (`δ_N < δ_{N′}`), `IsTrace.inter_mem_of_mem` (`N ∩ A ∈ N′` for `A ∈ N′`, e.g. `A = H(ℵ₂)`),
  `IsTrace.mem_trans` (`∈` is transitive on traces), `IsTrace.eq_of_delta_eq` (a member of an
  `∈`-chain is determined by its height).
* **Z4(d)**: `isTrace_inter` (for a model `M` closed under a witness list containing the
  `H_κ'`-bounded list `h`, `N_M = M ∩ H_κ` is a trace).
* **Z3, side-model clause**: `IsTrace.inter_mem_club`.
* **Z4(f)**: `IsBasic.mem_inter_of_mem_of_mem` (members of finite sets of side models in `M` lie in
  `N_M = M ∩ H(θ₁)`), with `IsBasic.subset_inter_of_mem_inter` for `N″ ⊆ N_M`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-- `N` is the **trace at level `κ`** of a countable `h`-closed set `M′ ⊆ H_κ'`. For `κ' = θ₂`,
`κ = θ₁` and `h` the `θ₂`-level witness list these are G3's side models (G3 §1.2, Def 5.18′). -/
def IsTrace (h : Skolem.{u}) (κ' κ : Cardinal.{u}) (N : ZFSet.{u}) : Prop :=
  ∃ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable ∧ M ⊆ H_ κ' ∧ Closed h M ∧ N = M ∩ H_ κ

variable {h : Skolem.{u}} {κ' κ : Cardinal.{u}} {N N' N'' : ZFSet.{u}}

namespace IsTrace

theorem countable (hN : IsTrace h κ' κ N) : (N : Set ZFSet.{u}).Countable := by
  obtain ⟨M, hMc, -, -, rfl⟩ := hN
  rw [ZFSet.coe_inter]
  exact hMc.mono Set.inter_subset_left

theorem subset (hN : IsTrace h κ' κ N) : N ⊆ H_ κ := by
  obtain ⟨M, -, -, -, rfl⟩ := hN
  exact fun _ hx ↦ (ZFSet.mem_inter.mp hx).2

/-- Side models are elements of `H(θ₁)` (G3 §5.2 (C1)). -/
theorem mem_hereditarilyLt (hN : IsTrace h κ' κ N) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    N ∈ H_ κ :=
  mem_hereditarilyLt_of_countable hκ h1 hN.subset hN.countable

/-- **G3 Z4(b).** Traces of basic-closed models are basic-closed. -/
theorem isBasic (hb : basic ≤ h) (hN : IsTrace h κ' κ N) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    IsBasic (N : Set ZFSet.{u}) := by
  obtain ⟨M, -, -, hM, rfl⟩ := hN
  rw [ZFSet.coe_inter]
  exact (hM.isBasic hb).inter_hereditarilyLt hκ h1

/-- **G3 Z4(c).** If `N ∈ N′` for traces `N`, `N′`, then `N ⊆ N′`. -/
theorem subset_of_mem (hb : basic ≤ h) (hN : IsTrace h κ' κ N) (hN' : IsTrace h κ' κ N')
    (hmem : N ∈ N') : N ⊆ N' := by
  obtain ⟨M, -, -, hM, rfl⟩ := hN'
  intro x hx
  have hNM := (ZFSet.mem_inter.mp hmem).1
  exact ZFSet.mem_inter.mpr
    ⟨(hM.isBasic hb).subset_of_mem N hNM hN.countable hx, hN.subset hx⟩

/-- **G3 Z4(c).** If `N ∈ N′` for traces `N`, `N′`, then `δ_N < δ_{N′}`. -/
theorem delta_lt_of_mem (hb : basic ≤ h) (hN : IsTrace h κ' κ N) (hN' : IsTrace h κ' κ N')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hmem : N ∈ N') :
    delta (N : Set ZFSet.{u}) < delta (N' : Set ZFSet.{u}) :=
  (hN'.isBasic hb hκ h1).delta_lt_delta_of_mem hN'.countable hmem hN.countable

/-- **G3 Z4(c).** If `N ∈ N′` and `A ∈ N′`, then `N ∩ A ∈ N′` (G3 uses `A = H(ℵ₂)`). -/
theorem inter_mem_of_mem (hb : basic ≤ h) (hN' : IsTrace h κ' κ N') (hκ : κ.IsRegular)
    (h1 : ℵ₀ < κ) {A : ZFSet.{u}} (hmem : N ∈ N') (hA : A ∈ N') : N ∩ A ∈ N' :=
  (hN'.isBasic hb hκ h1).inter_mem N hmem A hA

/-- **G3 Z4(c).** Membership is transitive on traces, so a finite `∈`-chain `N₀ ∈ ⋯ ∈ N_k` has
`N_i ∈ N_j` for all `i < j`. -/
theorem mem_trans (hb : basic ≤ h) (hN' : IsTrace h κ' κ N') (hN'' : IsTrace h κ' κ N'')
    (h₁ : N ∈ N') (h₂ : N' ∈ N'') : N ∈ N'' :=
  hN'.subset_of_mem hb hN'' h₂ h₁

/-- **G3 Z4(c).** Two `∈`-comparable traces of the same height are equal; so a member of an
`∈`-chain of traces is determined by its height. -/
theorem eq_of_delta_eq (hb : basic ≤ h) (hN : IsTrace h κ' κ N) (hN' : IsTrace h κ' κ N')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hcomp : N ∈ N' ∨ N = N' ∨ N' ∈ N)
    (hδ : delta (N : Set ZFSet.{u}) = delta (N' : Set ZFSet.{u})) : N = N' := by
  rcases hcomp with hlt | heq | hgt
  · exact absurd hδ (hN.delta_lt_of_mem hb hN' hκ h1 hlt).ne
  · exact heq
  · exact absurd hδ (hN'.delta_lt_of_mem hb hN hκ h1 hgt).ne'

/-- **G3 Z3, side-model clause.** Let `N = M′ ∩ H_κ` be a trace with `basic, w_cof ≤ h`, and let
`C ∈ N` be a club in `[X]^ℵ₀` with `X ⊆ H_κ` (G3: `X = H(ℵ₂)`) and `N ∩ X ≠ ∅`. Then
`N ∩ X ∈ C`. -/
theorem inter_mem_club (hb : basic ≤ h) (hcof : skCof ≤ h) (hN : IsTrace h κ' κ N)
    {X C : ZFSet.{u}} (hC : IsZFClub X C) (hCN : C ∈ N) (hX : X ⊆ H_ κ)
    (hne : (N ∩ X).Nonempty) : N ∩ X ∈ C := by
  obtain ⟨M, hMc, -, hM, rfl⟩ := hN
  have heq : M ∩ H_ κ ∩ X = M ∩ X := by
    ext x
    simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨⟨hxM, _⟩, hxX⟩ ↦ ⟨hxM, hxX⟩, fun ⟨hxM, hxX⟩ ↦ ⟨⟨hxM, hX hxX⟩, hxX⟩⟩
  rw [heq] at hne ⊢
  exact hC.inter_mem (hM.isBasic hb) hMc (hM.anti hcof) (ZFSet.mem_inter.mp hCN).1 hne

end IsTrace

/-- **G3 Z4(d).** Let `h` be `H_κ'`-bounded (it maps lists from `H_κ'` into `H_κ'`), `h ≤ hL`, and
`κ ≤ κ'`. If `M` is countable and `hL`-closed, then `N_M = M ∩ H_κ` is a trace, witnessed by
`M ∩ H_κ'`. (G3 §1.3: `N_M ∈ SM`, as witnessed by `M′ = M ∩ H(θ₂)`.) -/
theorem isTrace_inter {hL : Skolem.{u}} (hle : h ≤ hL)
    (hbd : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ H_ κ') → ∀ y ∈ h l, y ∈ H_ κ')
    (hκκ' : κ ≤ κ') {M : ZFSet.{u}} (hMc : (M : Set ZFSet.{u}).Countable)
    (hM : Closed hL (M : Set ZFSet.{u})) : IsTrace h κ' κ (M ∩ H_ κ) := by
  refine ⟨M ∩ H_ κ', ?_, fun _ hx ↦ (ZFSet.mem_inter.mp hx).2, ?_, ?_⟩
  · rw [ZFSet.coe_inter]
    exact hMc.mono Set.inter_subset_left
  · rw [ZFSet.coe_inter]
    exact (hM.anti hle).inter_of_bounded hbd
  · ext x
    simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨hxM, hxκ⟩ ↦ ⟨⟨hxM, hereditarilyLt_mono hκκ' hxκ⟩, hxκ⟩,
      fun ⟨⟨hxM, _⟩, hxκ⟩ ↦ ⟨hxM, hxκ⟩⟩

/-- **G3 Z4(f).** If `F ∈ M` is a countable (e.g. finite) set with `F ⊆ H_κ` (e.g. the side
models `N_q` of a condition `q ∈ M`), then every member of `F` lies in `N_M = M ∩ H_κ`. -/
theorem IsBasic.mem_inter_of_mem_of_mem {M : Set ZFSet.{u}} (hM : IsBasic M) {F x : ZFSet.{u}}
    (hFM : F ∈ M) (hFc : (F : Set ZFSet.{u}).Countable) (hF : F ⊆ H_ κ) (hx : x ∈ F) :
    x ∈ M ∩ (H_ κ : Set ZFSet.{u}) :=
  ⟨hM.subset_of_mem F hFM hFc hx, hF hx⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
