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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.SideCond
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.ClubOps

/-!
# Carrier B4-Z, part 18: a model on top

G3 §5.2, Observation 5.2.1: "*A model on top.* Let `s ∈ ∂(K)`. Take a countable `M̂′ ≺ H(θ₂)` with
`s, T, K, W⃗ ∈ M̂′`, and put `N̂ := M̂′ ∩ H(θ₁) ∈ SM`. `N_s ∈ M̂′` is finite, so `N_s ⊆ M̂′` [...]
So `N_s ⊆ N̂`, and `N_s ∪ {N̂}` is an `∈`-chain with `N̂ ∉ N_s` [...] Hence
`s⁺ := (X_s, N_s ∪ {N̂})` [...] has one more model. *Density.* So `D_k := {s ∈ ∂(K) : |N_s| ≥ k}`
is dense."

The parameters `T, K, W⃗` are constants of the witness list `h` (`skConst`), so only `s` has to be
put into `M̂′`. Whether `X_s` passes at `N̂` depends on the consumer's `passes`; it is a hypothesis
here (in G3 it holds because `E_{X_s} ∈ E ∩ N̂`, see `IsZFClub.clubAbove`).

* `exists_closed_trace`: countable parameters `a ⊆ H(κ')` lie in a countable `h`-closed
  `M′ ⊆ H(κ')` whose trace `M′ ∩ H(κ)` is a side model.
* `exists_sideModel_above`: a finite set of side models consists of elements of one side model.
* `exists_isEpsChain_ncard` (**Observation 5.2.1 on the carrier**): there are `∈`-chains of side
  models of every finite length. G3 Consequence 5.2.2 shows that a carrier of finite rank has no
  such chains; this is the check that the ZFSet carrier is adequate.
* `SCond.exists_trace_above`, `SCond.exists_addTop` (first step of Observation 5.2.1, Cor. C
  step 3) and `SCond.exists_le_ncard` (density of `D_k`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

variable {h : Skolem.{u}} {κ' κ : Cardinal.{u}}

/-- **G3 Observation 5.2.1** ("take a countable `M̂′ ≺ H(θ₂)` with `s, T, K, W⃗ ∈ M̂′`, and put
`N̂ := M̂′ ∩ H(θ₁) ∈ SM`"). If `h` is `H(κ')`-bounded and `κ ≤ κ'` is regular uncountable, every
countable `a ⊆ H(κ')` lies in a countable `h`-closed `M′ ⊆ H(κ')` whose trace `M′ ∩ H(κ)` is a
side model. -/
theorem exists_closed_trace (hbd : Closed h (H_ κ' : Set ZFSet.{u})) (hκκ' : κ ≤ κ')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) {a : Set ZFSet.{u}} (ha : a.Countable) (haS : a ⊆ H_ κ') :
    ∃ M : ZFSet.{u}, a ⊆ M ∧ M ⊆ H_ κ' ∧ (M : Set ZFSet.{u}).Countable ∧
      Closed h (M : Set ZFSet.{u}) ∧ M ∩ H_ κ ∈ sideModels h κ' κ := by
  obtain ⟨M, haM, hMS, hMc, hM⟩ := exists_closed_superset hbd ha haS
  exact ⟨M, haM, fun _ hy ↦ hMS hy, hMc, hM, inter_mem_sideModels le_rfl hbd hκκ' hκ h1 hMc hM⟩

/-- A finite set of side models consists of elements of one side model (G3 Observation 5.2.1:
"`N_s ⊆ N̂`"). -/
theorem exists_sideModel_above (hbd : Closed h (H_ κ' : Set ZFSet.{u})) (hκκ' : κ ≤ κ')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) {Ns : Set ZFSet.{u}} (hfin : Ns.Finite)
    (hNs : ∀ N ∈ Ns, N ∈ sideModels h κ' κ) :
    ∃ Ntop ∈ sideModels h κ' κ, ∀ N ∈ Ns, N ∈ Ntop := by
  have hsub : ∀ N ∈ Ns, N ∈ H_ κ := fun N hN ↦ sideModels_subset (hNs N hN)
  obtain ⟨M, hNsM, -, -, -, hNtop⟩ := exists_closed_trace hbd hκκ' hκ h1 hfin.countable
    fun N hN ↦ hereditarilyLt_mono hκκ' (hsub N hN)
  exact ⟨M ∩ H_ κ, hNtop, fun N hN ↦ ZFSet.mem_inter.mpr ⟨hNsM hN, hsub N hN⟩⟩

/-- **G3 Observation 5.2.1 on the carrier**: there are `∈`-chains of side models of every finite
length `k`. (G3 Consequence 5.2.2: a carrier in which every element has finite rank has no such
chains; the ZFSet carrier has them.) -/
theorem exists_isEpsChain_ncard (hbd : Closed h (H_ κ' : Set ZFSet.{u})) (hκκ' : κ ≤ κ')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (k : ℕ) :
    ∃ Ns : Set ZFSet.{u}, Ns.Finite ∧ (∀ N ∈ Ns, N ∈ sideModels h κ' κ) ∧ IsEpsChain Ns ∧
      Ns.ncard = k := by
  induction k with
  | zero =>
    exact ⟨∅, Set.finite_empty, fun _ hN ↦ absurd hN (Set.notMem_empty _), IsChain.empty,
      Set.ncard_empty _⟩
  | succ k ih =>
    obtain ⟨Ns, hfin, hNs, hc, hcard⟩ := ih
    obtain ⟨Ntop, hNtop, hmem⟩ := exists_sideModel_above hbd hκκ' hκ h1 hfin hNs
    have hnot : Ntop ∉ Ns := fun hN ↦ ZFSet.mem_irrefl Ntop (hmem Ntop hN)
    refine ⟨insert Ntop Ns, hfin.insert Ntop, fun N hN ↦ ?_, hc.insert_of_forall_mem hmem, ?_⟩
    · rcases hN with rfl | hN
      · exact hNtop
      · exact hNs N hN
    · rw [Set.ncard_insert_of_notMem hnot hfin, hcard]

namespace SCond

variable {β : Type} [Encodable β] {adm : Set (Node.{u} β) → Prop}
  {passes : Set (Node.{u} β) → ZFSet.{u} → Prop}

/-- **G3 Observation 5.2.1, first step.** For a condition `p` and countable parameters
`a ⊆ H(κ')` there is a countable `h`-closed `M′ ⊆ H(κ')` with `a ⊆ M′` and `⌜p⌝ ∈ M′`. Its trace
`N̂ = M′ ∩ H(κ)` is a side model; the members of `N_p` are elements of `N̂` (Z4(f)), and the nodes
of `X_p` are coded in `N̂`. -/
theorem exists_trace_above (hb : basic ≤ h) (hbd : Closed h (H_ κ' : Set ZFSet.{u}))
    (hκκ' : κ ≤ κ') (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (p : SCond β (sideModels h κ' κ) adm passes) {a : Set ZFSet.{u}} (ha : a.Countable)
    (haS : a ⊆ H_ κ') :
    ∃ M : ZFSet.{u}, a ⊆ M ∧ p.code ∈ M ∧ M ⊆ H_ κ' ∧ (M : Set ZFSet.{u}).Countable ∧
      Closed h (M : Set ZFSet.{u}) ∧ M ∩ H_ κ ∈ sideModels h κ' κ ∧
      (∀ N ∈ p.Ns, N ∈ M ∩ H_ κ) ∧ ∀ t ∈ p.X, nodeCode t ∈ M ∩ H_ κ := by
  have hpκ : p.code ∈ H_ κ := SCond.code_mem_hereditarilyLt hκ h1 sideModels_subset p
  obtain ⟨M, haM, hMS, hMc, hM, hN⟩ := exists_closed_trace hbd hκκ' hκ h1 (ha.insert p.code)
    (Set.insert_subset_iff.mpr ⟨hereditarilyLt_mono hκκ' hpκ, haS⟩)
  have hpM : p.code ∈ M := haM (Set.mem_insert _ _)
  obtain ⟨hX, hNs⟩ := (code_mem_iff (hM.isBasic hb) p).mp hpM
  refine ⟨M, fun x hx ↦ haM (Set.mem_insert_of_mem _ hx), hpM, hMS, hMc, hM, hN,
    fun N hN' ↦ ZFSet.mem_inter.mpr ⟨hNs hN', sideModels_subset (p.mem_SM N hN')⟩,
    fun t ht ↦ ZFSet.mem_inter.mpr ⟨hX t ht, ?_⟩⟩
  exact hereditarilyLt_mono (aleph_one_le_iff.mpr h1) (nodeCode_mem_aleph_one t)

/-- **G3 Observation 5.2.1, first step; Cor. C step 3.** Suppose `X_p` passes at the trace
`M′ ∩ H(κ)` of every countable `h`-closed `M′ ⊆ H(κ')` with `⌜p⌝ ∈ M′`. Then some `q ≤ p` has
`X_q = X_p` and one more side model: `N_q = N_p ∪ {N̂}` with `N̂ ∉ N_p`. -/
theorem exists_addTop (hb : basic ≤ h) (hbd : Closed h (H_ κ' : Set ZFSet.{u})) (hκκ' : κ ≤ κ')
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (p : SCond β (sideModels h κ' κ) adm passes)
    (hpass : ∀ M : ZFSet.{u}, M ⊆ H_ κ' → (M : Set ZFSet.{u}).Countable →
      Closed h (M : Set ZFSet.{u}) → p.code ∈ M → passes p.X (M ∩ H_ κ)) :
    ∃ q ≤ p, q.X = p.X ∧ ∃ Ntop ∉ p.Ns, q.Ns = insert Ntop p.Ns := by
  obtain ⟨M, -, hpM, hMS, hMc, hM, hN, hNs, -⟩ :=
    p.exists_trace_above hb hbd hκκ' hκ h1 Set.countable_empty (Set.empty_subset _)
  have hnot : M ∩ H_ κ ∉ p.Ns := fun hmem ↦ ZFSet.mem_irrefl _ (hNs _ hmem)
  exact ⟨p.addTop (M ∩ H_ κ) hN hNs (hpass M hMS hMc hM hpM), p.addTop_le _ _ _, rfl,
    M ∩ H_ κ, hnot, rfl⟩

/-- **G3 Observation 5.2.1, density of `D_k = {s : |N_s| ≥ k}` below `p`.** Suppose `X_p` passes
at the trace `M′ ∩ H(κ)` of every countable `h`-closed `M′ ⊆ H(κ')` with `⌜X_p⌝ ∈ M′` (in G3:
`E_{X_p} ∈ E ∩ N̂`, and no `P ∈ E_{X_p}` rejects `X_p`). Then for every `k` some `q ≤ p` with
`X_q = X_p` has at least `k` side models. -/
theorem exists_le_ncard (hb : basic ≤ h) (hbd : Closed h (H_ κ' : Set ZFSet.{u}))
    (hκκ' : κ ≤ κ') (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (p : SCond β (sideModels h κ' κ) adm passes)
    (hpass : ∀ M : ZFSet.{u}, M ⊆ H_ κ' → (M : Set ZFSet.{u}).Countable →
      Closed h (M : Set ZFSet.{u}) → setCode p.X ∈ M → passes p.X (M ∩ H_ κ)) (k : ℕ) :
    ∃ q ≤ p, q.X = p.X ∧ k ≤ q.Ns.ncard := by
  induction k with
  | zero => exact ⟨p, le_rfl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨q, hqp, hqX, hk⟩ := ih
    have hpass' : ∀ M : ZFSet.{u}, M ⊆ H_ κ' → (M : Set ZFSet.{u}).Countable →
        Closed h (M : Set ZFSet.{u}) → q.code ∈ M → passes q.X (M ∩ H_ κ) := by
      intro M hMS hMc hM hqM
      have hXM : setCode q.X ∈ (M : Set ZFSet.{u}) :=
        ((hM.isBasic hb).setCode_mem_iff_of_finite q.finite_X).mpr
          ((code_mem_iff (hM.isBasic hb) q).mp hqM).1
      rw [hqX] at hXM ⊢
      exact hpass M hMS hMc hM hXM
    obtain ⟨r, hrq, hrX, Ntop, hnot, hrNs⟩ := q.exists_addTop hb hbd hκκ' hκ h1 hpass'
    refine ⟨r, hrq.trans hqp, hrX.trans hqX, ?_⟩
    rw [hrNs, Set.ncard_insert_of_notMem hnot q.finite_Ns]
    omega

end SCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
