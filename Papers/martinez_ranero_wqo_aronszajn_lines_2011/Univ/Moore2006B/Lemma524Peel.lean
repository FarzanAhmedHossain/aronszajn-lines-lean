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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma524Defs

/-!
# Claim 5.25′ and the walk (G3 24.1, 24.5–24.7)

* `exists_mem_TTs_r0`: **Claim 5.25′** (G3 24.5). Peeling the models of `r` outside `M` from the
  top (`N_{k-1}(r), …, N_0(r) = N_M`), every restriction `r ↾_j` lies in the next derived tree
  (`mem_TTs_succ`, elementarity of the `θ₂`-model of `N_j(r)`); the last one is `r0`.
* `exists_good`: **the walk** (G3 24.7), as a maximality argument: there is a level `m + 1` with a
  node `q ∈ M` compatible with `r` such that no element of the next tree that lies in `M` is
  compatible with `r` (at level `0`, elements of `M` are incompatible with `r` by (★★)).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {M : ZFSet.{u}}

/-- `δ_{N_M} = δ_M` for `N_M = M ∩ H(θ₁)`. -/
theorem delta_inter_theta1 (hM : tw.Llam.IsModel M) :
    delta ((M ∩ H_ theta1 : ZFSet.{u}) : Set ZFSet.{u}) = delta (M : Set ZFSet.{u}) := by
  rw [ZFSet.coe_inter]
  exact delta_inter_hereditarilyLt hM.countable aleph0_lt_theta1

/-- **G3 24.1**: `N_M = M ∩ H(θ₁) ∉ M`. -/
theorem inter_theta1_notMem (hM : tw.Llam.IsModel M) : M ∩ H_ theta1 ∉ M := by
  intro h
  have hNc : ((M ∩ H_ theta1 : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    rw [ZFSet.coe_inter]
    exact hM.countable.mono inter_subset_left
  have := hM.isBasic.delta_lt_delta_of_mem hM.countable h hNc
  rw [delta_inter_theta1 hM] at this
  exact lt_irrefl _ this

/-- **G3 24.1**: the members of `N_r` outside `M` contain `N_M`. -/
theorem subset_of_mem_Ns_of_notMem {r : PK tw T c K}
    (hrN : M ∩ H_ theta1 ∈ r.Ns) {N : ZFSet.{u}} (hN : N ∈ r.Ns) (hNM : N ∉ M) :
    ∀ x, x ∈ M ∩ H_ theta1 → x ∈ N := by
  rcases r.isEpsChain.mem_or_eq_or_mem hN hrN with h | h | h
  · exact absurd (ZFSet.mem_inter.mp h).1 hNM
  · intro x hx
    rw [h]
    exact hx
  · exact fun x hx ↦ tw.subset_of_mem_of_mem_SM (r.mem_SM _ hrN) (r.mem_SM _ hN) h hx

/-- `r ↾ N_M = r ↾ M = r0` (G3 24.1, 24.2). -/
theorem res_inter_theta1 (r : PK tw T c K) :
    res tw T c K r (M ∩ H_ theta1) = res tw T c K r M := by
  refine SCond.ext ?_ ?_
  · ext t
    simp only [res_X, mem_sep_iff, ZFSet.mem_inter]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2,
      hereditarilyLt_aleph_two_subset_theta1 (nodeCode_mem_aleph_two t)⟩⟩
  · ext N
    simp only [res_Ns, mem_sep_iff, ZFSet.mem_inter]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, tw.SM_subset (r.mem_SM N h.1)⟩⟩

/-- **Claim 5.25′** (G3 24.5): `r0 = r ↾ M` lies in some derived tree `TTs D0 r0 m` (namely
`m = k`, the number of models of `r` outside `M`). Downward induction along the models of `r`
outside `M`, from the top: if `s ∈ 𝒯` is `r` or `r ↾ N` with `N ∈ N_r \ M`, and the top model `N′`
of `s` is not in `M`, then `s ↾ N′` lies in the next tree (`mem_TTs_succ`: the code of `Σ` lies in
`N_M ⊆ N′`, EL-8); when all models of `s` lie in `M`, `s = r0`. -/
theorem exists_mem_TTs_r0 (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T) (hNs : skNs ≤ tw.L₂.h)
    (hL : lamWit524 tw T c K ≤ tw.Llam.h) (hM : tw.Llam.IsModel M) {D0 : Set (PK tw T c K)}
    (hD0M : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M) {r : PK tw T c K}
    (hr : IsCl r) (hrN : M ∩ H_ theta1 ∈ r.Ns) (hrD : ∃ d ∈ D0, r ≤ d) :
    ∃ m, res tw T c K r M ∈ TTs D0 (res tw T c K r M) m := by
  set r0 := res tw T c K r M with hr0def
  have hMb := hM.isBasic
  have hr0M : r0.code ∈ M := SCond.code_restrict_mem _ _ _ hMb
  have hy : ∀ m, yCode (TTs D0 r0 m) ∈ M ∩ H_ theta1 := fun m ↦
    ZFSet.mem_inter.mpr ⟨yCode_mem hL hM.closed hMb hD0M hr0M m, yCode_mem_theta1 _⟩
  have hr0X : ∀ t ∈ r0.X, nodeCode t ∈ M ∩ H_ theta1 := fun t ht ↦
    ZFSet.mem_inter.mpr ⟨ht.2, hereditarilyLt_aleph_two_subset_theta1 (nodeCode_mem_aleph_two t)⟩
  have hr0Ns : ∀ N ∈ r0.Ns, N ∈ M ∩ H_ theta1 := fun N hN ↦
    ZFSet.mem_inter.mpr ⟨hN.2, tw.SM_subset (r.mem_SM N hN.1)⟩
  have hNMnot := inter_theta1_notMem hM
  suffices H : ∀ n, ∀ s : PK tw T c K, s.Ns.ncard = n →
      (s = r ∨ ∃ N ∈ r.Ns, N ∉ M ∧ s = res tw T c K r N) →
      ∀ m, s ∈ TTs D0 r0 m → ∃ m', r0 ∈ TTs D0 r0 m' from
    H _ r rfl (Or.inl rfl) 0 ⟨⟨hr, fun t ht ↦ ht.1, fun N hN ↦ hN.1⟩, hrD⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hsn hs m hsm
  have hsNs : s.Ns ⊆ r.Ns := by
    rcases hs with rfl | ⟨N, -, -, rfl⟩
    · exact subset_rfl
    · exact fun N' hN' ↦ hN'.1
  by_cases hout : ∃ N ∈ s.Ns, N ∉ M
  · obtain ⟨N₀, hN₀s, hN₀M⟩ := hout
    obtain ⟨Nt, hNts, hNtop⟩ := s.isEpsChain.exists_greatest tw.L₂.basic_le isRegular_theta1
      aleph0_lt_theta1 (fun N hN ↦ tw.mem_SM.mp (s.mem_SM N hN)) subset_rfl s.finite_Ns
      ⟨N₀, hN₀s⟩
    have hNtSM : Nt ∈ tw.SM := s.mem_SM Nt hNts
    have hNtM : Nt ∉ M := by
      intro hNtM
      by_cases h : N₀ = Nt
      · exact hN₀M (h ▸ hNtM)
      · exact hN₀M (hMb.subset_of_mem Nt hNtM (tw.countable_of_mem_SM hNtSM)
          (hNtop N₀ hN₀s h))
    have hNtr : Nt ∈ r.Ns := hsNs hNts
    have hsub := subset_of_mem_Ns_of_notMem hrN hNtr hNtM
    have hnd := nodeD_of_mem_TTs hsm
    have hs' : res tw T c K s Nt ∈ TTs D0 r0 (m + 1) :=
      mem_TTs_succ hNs hsm ⟨hNts, hNtop⟩ (hsub _ (hy m))
        ⟨isCl_res hW hT hnd.1 hNtSM, fun t ht ↦ ⟨hnd.2.1 ht, hsub _ (hr0X t ht)⟩,
          fun N hN ↦ ⟨hnd.2.2 hN, hsub _ (hr0Ns N hN)⟩⟩
    have hinv : res tw T c K s Nt = r ∨
        ∃ N ∈ r.Ns, N ∉ M ∧ res tw T c K s Nt = res tw T c K r N := by
      refine Or.inr ⟨Nt, hNtr, hNtM, ?_⟩
      rcases hs with rfl | ⟨N, hNr, -, rfl⟩
      · rfl
      · exact res_res r fun x hx ↦
          tw.subset_of_mem_of_mem_SM hNtSM (r.mem_SM N hNr) hNts.2 hx
    have hlt : (res tw T c K s Nt).Ns.ncard < n := by
      rw [← hsn]
      exact Set.ncard_lt_ncard ⟨fun N hN ↦ hN.1, fun h ↦ ZFSet.mem_irrefl Nt (h hNts).2⟩
        s.finite_Ns
    exact ih _ hlt _ rfl hinv _ hs'
  · simp only [not_exists, not_and, not_not] at hout
    have hseq : s = r0 := by
      rcases hs with rfl | ⟨N, hNr, hNM, rfl⟩
      · exact absurd (hout _ hrN) hNMnot
      · rcases r.isEpsChain.mem_or_eq_or_mem hNr hrN with h | h | h
        · exact absurd (ZFSet.mem_inter.mp h).1 hNM
        · rw [h, hr0def, res_inter_theta1]
        · exact absurd (hout _ ⟨hrN, h⟩) hNMnot
    exact ⟨m, hseq ▸ hsm⟩

/-- A discrete intermediate value step: if `P 0` fails and `P m₀` holds, then `P m` fails and
`P (m + 1)` holds for some `m`. -/
theorem exists_not_and_succ {P : ℕ → Prop} (h0 : ¬ P 0) : ∀ {m₀ : ℕ}, P m₀ →
    ∃ m, ¬ P m ∧ P (m + 1)
  | 0, h => absurd h h0
  | m + 1, h => by
    by_cases hm : P m
    · exact exists_not_and_succ h0 hm
    · exact ⟨m, hm, h⟩

/-- **The walk** (G3 24.7). Let `r ≤ r₁`, where `r₁` is incompatible with every element of
`D0 ∩ M`, and let `r0 ≥ r` lie in `M` and in `TTs D0 r0 m₀` (Claim 5.25′). Then there are `m` and
`q ∈ TTs D0 r0 (m + 1) ∩ M` compatible with `r` such that every element of `TTs D0 r0 m ∩ M` is
incompatible with `r`. (At `m = 0` the elements of `M` are incompatible with `r`: (★★).) -/
theorem exists_good (hL : lamWit524 tw T c K ≤ tw.Llam.h) (hM : tw.Llam.IsModel M)
    {D0 : Set (PK tw T c K)} (hD0M : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M)
    {r₁ r r0 : PK tw T c K} (hr₁ : ∀ d ∈ D0, d.code ∈ M → ¬ Compat r₁ d) (hrr₁ : r ≤ r₁)
    (hr0M : r0.code ∈ M) (hrr0 : r ≤ r0) {m₀ : ℕ} (hm₀ : r0 ∈ TTs D0 r0 m₀) :
    ∃ m, ∃ q ∈ TTs D0 r0 (m + 1), q.code ∈ M ∧ Compat q r ∧
      ∀ q' ∈ TTs D0 r0 m, q'.code ∈ M → ¬ Compat q' r := by
  have h0 : ¬ ∃ q ∈ TTs D0 r0 0, q.code ∈ M ∧ Compat q r := by
    rintro ⟨q, ⟨-, d, hd, hqd⟩, hqM, s, hsq, hsr⟩
    obtain ⟨d', hd', hd'M, hqd'⟩ := exists_mem_D0_of_closed hL hM.closed hD0M hqM hd hqd
    exact hr₁ d' hd' hd'M ⟨s, hsr.trans hrr₁, hsq.trans hqd'⟩
  obtain ⟨m, hm, q, hq, hqM, hqr⟩ :=
    exists_not_and_succ (P := fun m ↦ ∃ q ∈ TTs D0 r0 m, q.code ∈ M ∧ Compat q r) h0
      ⟨r0, hm₀, hr0M, r, hrr0, le_rfl⟩
  exact ⟨m, q, hq, hqM, hqr, fun q' hq' hq'M hq'r ↦ hm ⟨q', hq', hq'M, hq'r⟩⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
