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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Finite
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.ClubBridge

/-!
# Carrier B4-Z, part 13: finite `∈`-chains of side models

G3 Def 5.18′ (i): "`N_p` is a finite `∈`-chain of members of SM". On the ZFSet carrier side models
are traces (`IsTrace`, `SideModel.lean`), and membership of side models in side models is literal
ZFSet membership (G3 §5.2, Consequence 5.2.2). An `∈`-chain is Mathlib's `IsChain (· ∈ ·)`
(`IsEpsChain`).

* `delta_inter_hereditarilyLt`: `δ_{M ∩ H(κ)} = δ_M` for countable `M` and uncountable `κ`.
* G3 Z4(c) and MM-7 ("two members of one `∈`-chain are ordered by height"; "a member of a chain is
  determined by its height"): `IsTrace.mem_iff_delta_lt`, `IsEpsChain.mem_iff_delta_lt`,
  `IsEpsChain.eq_of_delta_eq`, `IsEpsChain.injOn_delta`, `IsEpsChain.exists_least`,
  `IsEpsChain.exists_greatest`.
* Building chains: `IsEpsChain.insert_of_forall_mem` (a model on top; G3 Cor. C step 3 and
  Observation 5.2.1), `IsEpsChain.mono` (restrictions `N_p ∩ N`, G3 P1).
* **G3 Z4(g)** (MM-6, tilde commutes with restriction): `IsTrace.inter_mem_iff_mem`, i.e.
  `N″ ∩ H(ℵ₂) ∈ N ↔ N″ ∈ N` for `∈`-comparable traces with `H(ℵ₂) ∈ N`.
* **G3 Z4(b)**: `IsTrace.inter_mem_closedSubs` (`N ∩ H(ℵ₂) ∈ E0`),
  `IsTrace.subset_of_mem_of_countable` and `IsTrace.delta_lt_of_mem_of_countable`
  (`P ∈ E0 ∩ N ⇒ P ⊆ N ∧ δ_P < δ_N`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-! ### Heights of traces -/

section Delta

variable {κ : Cardinal.{u}}

/-- `δ_{M ∩ H(κ)} = δ_M` for countable `M` and uncountable `κ`: every countable ordinal lies in
`H(κ)`. -/
theorem delta_inter_hereditarilyLt {M : Set ZFSet.{u}} (hc : M.Countable) (h1 : ℵ₀ < κ) :
    delta (M ∩ (H_ κ : Set ZFSet.{u})) = delta M := by
  have hc' : (M ∩ (H_ κ : Set ZFSet.{u})).Countable := hc.mono Set.inter_subset_left
  refine le_antisymm (delta_le_of_toZFSet_notMem fun hmem ↦ toZFSet_delta_notMem hc hmem.1) ?_
  by_contra! hlt
  exact toZFSet_delta_notMem hc' ⟨toZFSet_mem_of_lt_delta hlt,
    toZFSet_mem_hereditarilyLt_of_lt_omega_one h1 (hlt.trans (delta_lt_omega_one hc))⟩

/-- `δ_{M ∩ H(κ)} = δ_M` for a countable ZFSet `M` and uncountable `κ`. -/
theorem delta_coe_inter_hereditarilyLt {M : ZFSet.{u}} (hc : (M : Set ZFSet.{u}).Countable)
    (h1 : ℵ₀ < κ) :
    delta ((M ∩ H_ κ : ZFSet.{u}) : Set ZFSet.{u}) = delta (M : Set ZFSet.{u}) := by
  rw [ZFSet.coe_inter]
  exact delta_inter_hereditarilyLt hc h1

end Delta

/-! ### Comparable traces -/

namespace IsTrace

variable {h : Skolem.{u}} {κ' κ : Cardinal.{u}} {N N' N'' : ZFSet.{u}}

/-- **G3 Z4(c), MM-7.** For `∈`-comparable traces, membership is decided by the heights. -/
theorem mem_iff_delta_lt (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hN : IsTrace h κ' κ N) (hN' : IsTrace h κ' κ N') (hcomp : N ∈ N' ∨ N = N' ∨ N' ∈ N) :
    N ∈ N' ↔ delta (N : Set ZFSet.{u}) < delta (N' : Set ZFSet.{u}) := by
  refine ⟨hN.delta_lt_of_mem hb hN' hκ h1, fun hlt ↦ ?_⟩
  rcases hcomp with hmem | rfl | hmem
  · exact hmem
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (hN'.delta_lt_of_mem hb hN hκ h1 hmem).not_gt

/-- **G3 Z4(b).** A countable member `P` of a trace `N` (for instance `P ∈ E0 ∩ N`) is a subset
of `N`. -/
theorem subset_of_mem_of_countable (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hN : IsTrace h κ' κ N) {P : ZFSet.{u}} (hPN : P ∈ N)
    (hPc : (P : Set ZFSet.{u}).Countable) : P ⊆ N := fun _ hx ↦
  (hN.isBasic hb hκ h1).subset_of_mem P hPN hPc hx

/-- **G3 Z4(b).** A countable member `P` of a trace `N` (for instance `P ∈ E0 ∩ N`) has
`δ_P < δ_N`. -/
theorem delta_lt_of_mem_of_countable (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hN : IsTrace h κ' κ N) {P : ZFSet.{u}} (hPN : P ∈ N)
    (hPc : (P : Set ZFSet.{u}).Countable) :
    delta (P : Set ZFSet.{u}) < delta (N : Set ZFSet.{u}) :=
  (hN.isBasic hb hκ h1).delta_lt_delta_of_mem hN.countable hPN hPc

/-- **G3 Z4(g), MM-6** (tilde commutes with restriction). Let `N`, `N″` be `∈`-comparable traces
with `H(μ) ∈ N`, `μ` uncountable (G3 uses `μ = ℵ₂`). Then `N″ ∩ H(μ) ∈ N ↔ N″ ∈ N`. -/
theorem inter_mem_iff_mem (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hN : IsTrace h κ' κ N) (hN'' : IsTrace h κ' κ N'')
    (hcomp : N'' ∈ N ∨ N'' = N ∨ N ∈ N'') (hHN : H_ μ ∈ N) :
    N'' ∩ H_ μ ∈ N ↔ N'' ∈ N := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ hN.inter_mem_of_mem hb hκ h1 hmem hHN⟩
  by_contra hnot
  have hle : delta (N : Set ZFSet.{u}) ≤ delta (N'' : Set ZFSet.{u}) := by
    rcases hcomp with h' | rfl | h'
    · exact absurd h' hnot
    · exact le_rfl
    · exact (hN.delta_lt_of_mem hb hN'' hκ h1 h').le
  have hc'' : ((N'' ∩ H_ μ : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    rw [ZFSet.coe_inter]
    exact hN''.countable.mono Set.inter_subset_left
  have hlt := hN.delta_lt_of_mem_of_countable hb hκ h1 hmem hc''
  rw [delta_coe_inter_hereditarilyLt hN''.countable hμ] at hlt
  exact absurd hle hlt.not_ge

/-- **G3 Z4(b)**: `N ∩ H(μ) ∈ E0`. Let `hE ≤ h`, let `H(μ)` be closed under `hE`, and let `μ ≤ κ`.
Then the `H(μ)`-part of a trace `N = M′ ∩ H(κ)` is a countable `hE`-closed subset of `H(μ)`. With
`μ = ℵ₂` and `hE` the `E0`-list (containing `T, K` as constants), this is `N ∩ H(ℵ₂) ∈ E0`. -/
theorem inter_mem_closedSubs {hE : Skolem.{u}} (hle : hE ≤ h) {μ : Cardinal.{u}}
    (hμ : Closed hE (H_ μ : Set ZFSet.{u})) (hμκ : μ ≤ κ) (hN : IsTrace h κ' κ N) :
    N ∩ H_ μ ∈ closedSubs hE (H_ μ) := by
  obtain ⟨M, hMc, -, hM, rfl⟩ := hN
  have heq : M ∩ H_ κ ∩ H_ μ = M ∩ H_ μ := by
    ext x
    simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨⟨hxM, _⟩, hxμ⟩ ↦ ⟨hxM, hxμ⟩,
      fun ⟨hxM, hxμ⟩ ↦ ⟨⟨hxM, hereditarilyLt_mono hμκ hxμ⟩, hxμ⟩⟩
  rw [heq, mem_closedSubs]
  refine ⟨fun _ hx ↦ (ZFSet.mem_inter.mp hx).2, ?_, ?_⟩
  · rw [ZFSet.coe_inter]
    exact hMc.mono Set.inter_subset_left
  · rw [ZFSet.coe_inter]
    exact (hM.anti hle).inter hμ

end IsTrace

/-! ### `∈`-chains -/

/-- A **finite `∈`-chain** of side models (G3 Def 5.18′ (i)): any two distinct members are
`∈`-comparable. Finiteness is a separate hypothesis. -/
abbrev IsEpsChain (Ns : Set ZFSet.{u}) : Prop :=
  IsChain (· ∈ ·) Ns

namespace IsEpsChain

variable {Ns Ns' : Set ZFSet.{u}} {N N' : ZFSet.{u}}

theorem mono (hsub : Ns' ⊆ Ns) (hc : IsEpsChain Ns) : IsEpsChain Ns' :=
  IsChain.mono hsub hc

theorem mem_or_eq_or_mem (hc : IsEpsChain Ns) (hN : N ∈ Ns) (hN' : N' ∈ Ns) :
    N ∈ N' ∨ N = N' ∨ N' ∈ N := by
  by_cases heq : N = N'
  · exact Or.inr (Or.inl heq)
  · rcases hc hN hN' heq with hmem | hmem
    · exact Or.inl hmem
    · exact Or.inr (Or.inr hmem)

/-- **Adding a model on top** (G3 Cor. C step 3; Observation 5.2.1): if every member of the chain
`Ns` is an element of `Ntop`, then `insert Ntop Ns` is an `∈`-chain. -/
theorem insert_of_forall_mem (hc : IsEpsChain Ns) {Ntop : ZFSet.{u}}
    (hmem : ∀ N ∈ Ns, N ∈ Ntop) : IsEpsChain (insert Ntop Ns) :=
  IsChain.insert hc fun b hb _ ↦ Or.inr (hmem b hb)

variable {h : Skolem.{u}} {κ' κ : Cardinal.{u}}

/-- **G3 Z4(c), MM-7.** In an `∈`-chain of traces, `N ∈ N′ ↔ δ_N < δ_{N′}`. -/
theorem mem_iff_delta_lt (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : IsEpsChain Ns)
    (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) (hN : N ∈ Ns) (hN' : N' ∈ Ns) :
    N ∈ N' ↔ delta (N : Set ZFSet.{u}) < delta (N' : Set ZFSet.{u}) :=
  (hNs N hN).mem_iff_delta_lt hb hκ h1 (hNs N' hN') (hc.mem_or_eq_or_mem hN hN')

/-- **G3 Z4(c), MM-7.** A member of an `∈`-chain of traces is determined by its height. -/
theorem eq_of_delta_eq (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : IsEpsChain Ns)
    (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) (hN : N ∈ Ns) (hN' : N' ∈ Ns)
    (hδ : delta (N : Set ZFSet.{u}) = delta (N' : Set ZFSet.{u})) : N = N' :=
  (hNs N hN).eq_of_delta_eq hb (hNs N' hN') hκ h1 (hc.mem_or_eq_or_mem hN hN') hδ

theorem injOn_delta (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : IsEpsChain Ns)
    (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) :
    Set.InjOn (fun N : ZFSet.{u} ↦ delta (N : Set ZFSet.{u})) Ns :=
  fun _ hN _ hN' hδ ↦ hc.eq_of_delta_eq hb hκ h1 hNs hN hN' hδ

/-- The `∈`-least member of a nonempty finite part `S` of an `∈`-chain of traces (G3 22.3: "the
`∈`-least member of `N_q \ N_{r0}`"). -/
theorem exists_least (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : IsEpsChain Ns)
    (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) {S : Set ZFSet.{u}} (hSNs : S ⊆ Ns) (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ N ∈ S, ∀ N' ∈ S, N' ≠ N → N ∈ N' := by
  obtain ⟨N, hNS, hmin⟩ :=
    Set.exists_min_image S (fun N : ZFSet.{u} ↦ delta (N : Set ZFSet.{u})) hfin hne
  refine ⟨N, hNS, fun N' hN'S hne' ↦ ?_⟩
  refine (hc.mem_iff_delta_lt hb hκ h1 hNs (hSNs hNS) (hSNs hN'S)).mpr
    ((hmin N' hN'S).lt_of_ne fun hδ ↦ hne' ?_)
  exact (hc.eq_of_delta_eq hb hκ h1 hNs (hSNs hNS) (hSNs hN'S) hδ).symm

/-- The `∈`-greatest member of a nonempty finite part `S` of an `∈`-chain of traces (the top model
of a condition). -/
theorem exists_greatest (hb : basic ≤ h) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : IsEpsChain Ns)
    (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) {S : Set ZFSet.{u}} (hSNs : S ⊆ Ns) (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ N ∈ S, ∀ N' ∈ S, N' ≠ N → N' ∈ N := by
  obtain ⟨N, hNS, hmax⟩ :=
    Set.exists_max_image S (fun N : ZFSet.{u} ↦ delta (N : Set ZFSet.{u})) hfin hne
  refine ⟨N, hNS, fun N' hN'S hne' ↦ ?_⟩
  refine (hc.mem_iff_delta_lt hb hκ h1 hNs (hSNs hN'S) (hSNs hNS)).mpr
    ((hmax N' hN'S).lt_of_ne fun hδ ↦ hne' ?_)
  exact hc.eq_of_delta_eq hb hκ h1 hNs (hSNs hN'S) (hSNs hNS) hδ

/-- `∈` is transitive along an `∈`-chain of traces (G3 Z4(c)). -/
theorem mem_trans (hb : basic ≤ h) (hNs : ∀ N ∈ Ns, IsTrace h κ' κ N) {N'' : ZFSet.{u}}
    (hN' : N' ∈ Ns) (hN'' : N'' ∈ Ns) (h₁ : N ∈ N') (h₂ : N' ∈ N'') : N ∈ N'' :=
  (hNs N' hN').mem_trans hb (hNs N'' hN'') h₁ h₂

end IsEpsChain

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
