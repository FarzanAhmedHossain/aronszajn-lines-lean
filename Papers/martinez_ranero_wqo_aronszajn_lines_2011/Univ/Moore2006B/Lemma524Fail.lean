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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma524Peel

/-!
# Claim 5.26′ and the conversion to level sets (G3 24.8–24.11)

Throughout, `r` is a condition with `N_M ∈ N_r`, `r0 = r ↾ M`, `q ∈ M` is a node compatible with
`r`, and `q′ ∈ M` is a node incompatible with `r` with top model `N` and `(q′ ↾ N)~ = q̃` (a
tilde-successor of `q`).

* `claim_5_26'`: **Claim 5.26′** (G3 24.9): `X_r ∪ X_{q′}` fails at `N`. The models of `r` outside
  `M` are handled by R2 (24.9(i)); the models of `q′` below `N` by closedness of `q′`, R2 and
  **Lemma U(b)** (24.9(ii)).
* `not_passes_yOf_union`: **G3 24.10**: `Y(N) ∪ Y_r` fails at `N`, for `Y_r = (X_r \ M) ↾ δ_M`.
* `passes_yOf_r`: **G3 24.11**: `Y_r` passes at `N_M`.
* `passes_yOf_top`: **G3 24.8 (3)**: `Y(N) = (X_{q′} \ N) ↾ δ_N` passes at `N`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {M : ZFSet.{u}}

/-- Side models with the same trace on `H(ℵ₂)` have the same height (G3 24.9(ii)). -/
theorem delta1_eq_of_inter_eq {N N' : ZFSet.{u}} (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM)
    (h : N ∩ H_ (aleph 2) = N' ∩ H_ (aleph 2)) :
    delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN) =
      delta1 (N' : Set ZFSet.{u}) (tw.countable_of_mem_SM hN') := by
  refine eq_of_forall_lt_iff fun ξ ↦ ?_
  rw [← (tw.isBasic_of_mem_SM hN).ordCode_mem_iff_lt_delta1,
    ← (tw.isBasic_of_mem_SM hN').ordCode_mem_iff_lt_delta1]
  have h2 := ordCode_mem_aleph_two ξ
  constructor
  · intro hξ
    have : ordCode ξ ∈ N ∩ H_ (aleph 2) := ZFSet.mem_inter.mpr ⟨hξ, h2⟩
    rw [h] at this
    exact (ZFSet.mem_inter.mp this).1
  · intro hξ
    have : ordCode ξ ∈ N' ∩ H_ (aleph 2) := ZFSet.mem_inter.mpr ⟨hξ, h2⟩
    rw [← h] at this
    exact (ZFSet.mem_inter.mp this).1

/-- `δ_P < δ_N` for `P ∈ E0 ∩ N` (G3 Z4(b)), with `δ_N = dlt N`. -/
theorem delta1_lt_dlt {N P : ZFSet.{u}} (hN : N ∈ tw.SM) (hP : P ∈ tw.E0) (hPN : P ∈ N) :
    delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) < dlt N := by
  rw [dlt_eq (tw.countable_of_mem_SM hN)]
  exact delta1_lt_of_mem_E0_of_mem_SM hN hP hPN

/-- Nodes coded in `P ∈ E0` have height `< δ_P`. -/
theorem len_lt_of_mem_E0 {P : ZFSet.{u}} (hP : P ∈ tw.E0) {t : Node.{u} Bool}
    (ht : nodeCode t ∈ P) : t.len < delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) :=
  len_lt_delta1_of_nodeCode_mem (isBasic_of_mem_E0 hP) (countable_of_mem_E0 hP) ht

/-- **G3 Z4(b)**: a node of `T` of height `< δ_N` is coded in the side model `N`. -/
theorem nodeCode_mem_of_len_lt (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T) {N : ZFSet.{u}}
    (hN : N ∈ tw.SM) {t : Node.{u} Bool} (htT : t ∈ T) (ht : t.len < dlt N) : nodeCode t ∈ N := by
  rw [dlt_eq (tw.countable_of_mem_SM hN)] at ht
  exact ((tClosed_of_mem_SM hW hT.countable_level hN).nodeCode_mem_iff hT.countable_level
    (tw.countable_of_mem_SM hN) htT).mpr ht

/-- **G3 Z4(a)**: a node of `T` of height `< δ_M` is coded in `M ∈ 𝔐`. -/
theorem nodeCode_mem_of_len_lt_dlt (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T)
    (hM : tw.Llam.IsModel M) {t : Node.{u} Bool} (htT : t ∈ T) (ht : t.len < dlt M) :
    nodeCode t ∈ M := by
  rw [dlt_eq hM.countable] at ht
  exact ((hM.closed.tClosed (hW.trans tw.le₀lam)).nodeCode_mem_iff hT.countable_level
    hM.countable htT).mpr ht

/-- `δ_{N_M} = δ_M`. -/
theorem dlt_inter_theta1 (hM : tw.Llam.IsModel M) : dlt (M ∩ H_ theta1) = dlt M := by
  have hNc : ((M ∩ H_ theta1 : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    rw [ZFSet.coe_inter]
    exact hM.countable.mono inter_subset_left
  rw [dlt_eq hNc, dlt_eq hM.countable]
  exact ord1_injective (by rw [ord1_delta1, ord1_delta1, delta_inter_theta1 hM])

/-- `δ_N < δ_M` for `N ∈ N_M`. -/
theorem dlt_lt_dlt_of_mem (hM : tw.Llam.IsModel M) {N : ZFSet.{u}} (hN : N ∈ tw.SM)
    (hNM : N ∈ M ∩ H_ theta1) : dlt N < dlt M := by
  rw [← dlt_inter_theta1 hM, dlt_lt_dlt_iff (tw.countable_of_mem_SM hN)
    (tw.countable_of_mem_SM (tw.inter_theta1_mem_SM hM))]
  exact tw.delta_lt_of_mem_of_mem_SM hN (tw.inter_theta1_mem_SM hM) hNM

/-- **Claim 5.26′** (G3 24.9). Let `q, q′ ∈ M` be nodes (`q′` closed with `N_{r0} ⊆ N_{q′}`), `q`
compatible with `r`, `q′` incompatible with `r`, `N` the top model of `q′` and
`(q′ ↾ N)~ = q̃`. Then `X_r ∪ X_{q′}` fails at `N`: otherwise `(X_r ∪ X_{q′}, N_r ∪ N_{q′})` would
be a common extension of `r` and `q′`. At `N′ ∈ N_r \ M`, R2 with `a = X_{q′}` reduces to `X_r`
(24.9(i)); at `N′ ∈ N_{q′}` below `N`, `X_r ∪ X_{q′}` and `X_r ∪ X_q` have the same restrictions
below `δ_{N′}` (closedness of `q′`), and `X_r ∪ X_q` passes at the member `N″` of `N_q` with the
same trace, hence at `N′` by **Lemma U(b)** (24.9(ii)). -/
theorem claim_5_26' {W : ∀ m : ℕ, KWit T K m} (hAd : Adequate tw T c K W)
    (hT : IsStandingTree T) (hc : IsSpecializing T c) (hM : tw.Llam.IsModel M)
    {r q q' : PK tw T c K} (hrN : M ∩ H_ theta1 ∈ r.Ns) (hqr : Compat q r)
    (hq' : NodeD (res tw T c K r M) q') (hq'M : q'.code ∈ M) {N : ZFSet.{u}}
    (htop : IsTop q' N) (htc : tc (res tw T c K q' N) = tc q) (hq'r : ¬ Compat q' r) :
    ¬ Passes tw T c K (r.X ∪ q'.X) N := by
  intro hpass
  have hW := hAd.tWit_le
  have hMb := hM.isBasic
  obtain ⟨hq'X, hq'Ns⟩ := (SCond.code_mem_iff hMb q').mp hq'M
  have hq'NM : ∀ N' ∈ q'.Ns, N' ∈ M ∩ H_ theta1 := fun N' hN' ↦
    ZFSet.mem_inter.mpr ⟨hq'Ns hN', tw.SM_subset (q'.mem_SM N' hN')⟩
  obtain ⟨hXeq, htrs⟩ := tc_eq_tc htc
  have hNSM : N ∈ tw.SM := q'.mem_SM N htop.1
  apply hq'r
  refine ⟨⟨r.X ∪ q'.X, r.Ns ∪ q'.Ns, r.finite_X.union q'.finite_X,
    r.finite_Ns.union q'.finite_Ns, union_subset r.adm_X q'.adm_X,
    fun N' hN' ↦ hN'.elim (r.mem_SM N') (q'.mem_SM N'), ?_, ?_⟩,
    ⟨subset_union_right, subset_union_right⟩, ⟨subset_union_left, subset_union_left⟩⟩
  · -- `N_r ∪ N_{q′}` is an `∈`-chain
    have key : ∀ N1 ∈ r.Ns, ∀ N2 ∈ q'.Ns, N1 ≠ N2 → N1 ∈ N2 ∨ N2 ∈ N1 := by
      intro N1 hN1 N2 hN2 hne
      by_cases hN1M : N1 ∈ M
      · exact q'.isEpsChain (hq'.2.2 ⟨hN1, hN1M⟩) hN2 hne
      · exact Or.inr (subset_of_mem_Ns_of_notMem hrN hN1 hN1M _ (hq'NM N2 hN2))
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact r.isEpsChain hx hy hxy
    · exact key x hx y hy hxy
    · exact (key y hy x hx (Ne.symm hxy)).symm
    · exact q'.isEpsChain hx hy hxy
  · intro N' hN'
    by_cases hN'M : N' ∈ M
    · have hN'q : N' ∈ q'.Ns := hN'.elim (fun h ↦ hq'.2.2 ⟨h, hN'M⟩) id
      by_cases hN'N : N' = N
      · exact hN'N ▸ hpass
      -- 24.9 (ii): `N′` below the top model of `q′`
      have hN'N' : N' ∈ N := htop.2 N' hN'q hN'N
      have hN'SM := q'.mem_SM N' hN'q
      have htr : N' ∩ H_ (aleph 2) ∈ trs q.Ns := by
        rw [← htrs]
        exact ⟨N', ⟨hN'q, hN'N'⟩, rfl⟩
      obtain ⟨N'', hN''q, hN''tr⟩ := htr
      have hN''SM := q.mem_SM N'' hN''q
      have hδ := delta1_eq_of_inter_eq hN''SM hN'SM hN''tr
      obtain ⟨s', hs'q, hs'r⟩ := hqr
      have hpq : Passes tw T c K (r.X ∪ q.X) N'' :=
        (s'.passes_X N'' (hs'q.2 hN''q)).mono (union_subset hs'r.1 hs'q.1)
      have hpq' : Passes tw T c K (r.X ∪ q.X) N' :=
        (lemmaU_b hAd hT hc (r.finite_X.union q.finite_X) (union_subset r.adm_X q.adm_X)
          hN''SM hN'SM hδ).mp hpq
      have hlt : dlt N' < dlt N := by
        rw [dlt_lt_dlt_iff (tw.countable_of_mem_SM hN'SM) (tw.countable_of_mem_SM hNSM)]
        exact tw.delta_lt_of_mem_of_mem_SM hN'SM hNSM hN'N'
      refine (passes_iff_of_transfer hT hc hW (r.finite_X.union q'.finite_X)
        (r.finite_X.union q.finite_X) hN'SM (ZFSet.empty_mem_hereditarilyLt (aleph0_le_aleph 2))
        (tw.isBasic_of_mem_SM hN'SM).empty_mem fun P hP hPN' _ ↦ Or.inr ?_).mpr hpq'
      have hPN' := (delta1_lt_dlt hN'SM hP hPN').le
      ext s
      constructor
      · rintro ⟨t, ht | ht, rfl⟩
        · exact ⟨t, Or.inl ht, rfl⟩
        · refine ⟨t.trunc (dlt N'), Or.inr ?_, ?_⟩
          · rw [← hXeq]
            refine ⟨hq'.1 t ht N' hN'q, nodeCode_mem_of_len_lt hW hT.aTree hNSM
              (hT.aTree.trunc_mem (q'.adm_X ht) _) ?_⟩
            exact (Univ.Node.len_trunc_le _ _).trans_lt hlt
          · change (t.trunc (dlt N')).trunc _ = t.trunc _
            rw [Univ.Node.trunc_trunc, min_eq_right hPN']
      · rintro ⟨t, ht | ht, rfl⟩
        · exact ⟨t, Or.inl ht, rfl⟩
        · rw [← hXeq] at ht
          exact ⟨t, Or.inr ht.1, rfl⟩
    · -- 24.9 (i): `N′ ∈ N_r \ M`
      have hN'r : N' ∈ r.Ns := hN'.elim id fun h ↦ absurd (hq'Ns h) hN'M
      have hN'SM := r.mem_SM N' hN'r
      have ha2 : setCode q'.X ∈ H_ (aleph 2) := setCode_mem_aleph_two_of_finite q'.finite_X
      have haN' : setCode q'.X ∈ N' := subset_of_mem_Ns_of_notMem hrN hN'r hN'M _
        (ZFSet.mem_inter.mpr ⟨(hMb.setCode_mem_iff_of_finite q'.finite_X).mpr hq'X,
          hereditarilyLt_aleph_two_subset_theta1 ha2⟩)
      refine (passes_iff_of_transfer hT hc hW (r.finite_X.union q'.finite_X) r.finite_X hN'SM
        ha2 haN' fun P hP _ haP ↦ Or.inl ?_).mpr (r.passes_X N' hN'r)
      congr 1
      ext t
      simp only [mem_sep_iff, mem_union]
      constructor
      · rintro ⟨ht | ht, hle⟩
        · exact ⟨ht, hle⟩
        · exact absurd hle (not_le.mpr (len_lt_of_mem_E0 hP
            (((isBasic_of_mem_E0 hP).setCode_mem_iff_of_finite q'.finite_X).mp haP t ht)))
      · rintro ⟨ht, hle⟩
        exact ⟨Or.inl ht, hle⟩

/-- **G3 24.10**: with `Y_r = (X_r \ M) ↾ δ_M` and `Y(N) = (X_{q′} \ N) ↾ δ_N`, `Y(N) ∪ Y_r` fails
at `N` for the `N ∈ A ∩ M` of Claim 5.26′. R2 at `N` with `a = X_q`: for `P ∈ E0 ∩ N` with
`X_q ∈ P`, `X_r \ P = X_r \ M` and `X_{q′} \ P = X_{q′} \ N`. -/
theorem not_passes_yOf_union {W : ∀ m : ℕ, KWit T K m} (hAd : Adequate tw T c K W)
    (hT : IsStandingTree T) (hc : IsSpecializing T c) (hM : tw.Llam.IsModel M)
    {r q q' : PK tw T c K} (hrN : M ∩ H_ theta1 ∈ r.Ns) (hqr : Compat q r)
    (hq : NodeD (res tw T c K r M) q) (hq' : NodeD (res tw T c K r M) q') (hq'M : q'.code ∈ M)
    {N : ZFSet.{u}} (htop : IsTop q' N) (htc : tc (res tw T c K q' N) = tc q)
    (hq'r : ¬ Compat q' r) (hNM : N ∈ M) :
    ¬ Passes tw T c K (yOf q'.X (dlt N) ∪ yOf r.X (dlt M)) N := by
  have hW := hAd.tWit_le
  have hNSM : N ∈ tw.SM := q'.mem_SM N htop.1
  obtain ⟨hXeq, -⟩ := tc_eq_tc htc
  have hNlt : dlt N < dlt M := dlt_lt_dlt_of_mem hM hNSM
    (ZFSet.mem_inter.mpr ⟨hNM, tw.SM_subset hNSM⟩)
  have hqN : ∀ t ∈ q.X, nodeCode t ∈ N := by
    rw [← hXeq]
    exact fun t ht ↦ ht.2
  have ha2 : setCode q.X ∈ H_ (aleph 2) := setCode_mem_aleph_two_of_finite q.finite_X
  have haN : setCode q.X ∈ N :=
    ((tw.isBasic_of_mem_SM hNSM).setCode_mem_iff_of_finite q.finite_X).mpr hqN
  rw [← passes_iff_of_transfer (X := r.X ∪ q'.X) hT hc hW (r.finite_X.union q'.finite_X)
    ((yOf_finite q'.finite_X _).union (yOf_finite r.finite_X _)) hNSM ha2 haN
    fun P hP hPN haP ↦ Or.inl ?_]
  · exact claim_5_26' hAd hT hc hM hrN hqr hq' hq'M htop htc hq'r
  have hδP := delta1_lt_dlt hNSM hP hPN
  have hqP : ∀ t ∈ q.X, nodeCode t ∈ P :=
    ((isBasic_of_mem_E0 hP).setCode_mem_iff_of_finite q.finite_X).mp haP
  -- the right-hand side: every node of `Y(N) ∪ Y_r` is above `δ_P`
  have hR : {t ∈ yOf q'.X (dlt N) ∪ yOf r.X (dlt M) |
      delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) ≤ t.len} =
      yOf q'.X (dlt N) ∪ yOf r.X (dlt M) := by
    refine sep_eq_self_iff_mem_true.mpr fun t ht ↦ ?_
    rcases ht with ht | ht
    · rw [len_of_mem_yOf ht]
      exact hδP.le
    · rw [len_of_mem_yOf ht]
      exact (hδP.trans hNlt).le
  have hU : ∀ (A B : Set (Node.{u} Bool)) (γ : Omega1.{u}),
      restrictSet (A ∪ B) γ = restrictSet A γ ∪ restrictSet B γ := fun A B γ ↦ image_union _ _ _
  rw [hR, hU, yOf, yOf, restrictSet_restrictSet _ hδP.le,
    restrictSet_restrictSet _ (hδP.trans hNlt).le, ← hU]
  congr 1
  ext t
  simp only [mem_sep_iff, mem_union]
  constructor
  · rintro ⟨ht | ht, hle⟩
    · refine Or.inr ⟨ht, not_lt.mp fun hlt ↦ ?_⟩
      have htM := nodeCode_mem_of_len_lt_dlt hW hT.aTree hM (r.adm_X ht) hlt
      exact absurd hle (not_le.mpr (len_lt_of_mem_E0 hP (hqP t (hq.2.1 ⟨ht, htM⟩))))
    · refine Or.inl ⟨ht, not_lt.mp fun hlt ↦ ?_⟩
      have htN := nodeCode_mem_of_len_lt hW hT.aTree hNSM (q'.adm_X ht) hlt
      have htq : t ∈ q.X := by
        rw [← hXeq]
        exact ⟨ht, htN⟩
      exact absurd hle (not_le.mpr (len_lt_of_mem_E0 hP (hqP t htq)))
  · rintro (⟨ht, hle⟩ | ⟨ht, hle⟩)
    · exact ⟨Or.inr ht, hδP.le.trans hle⟩
    · exact ⟨Or.inl ht, (hδP.trans hNlt).le.trans hle⟩

/-- **G3 24.11**: `Y_r = (X_r \ M) ↾ δ_M` passes at `N_M`. R2 at `N_M` with `a = X_{r0}`. -/
theorem passes_yOf_r (hW : tWit T c ≤ tw.L₀.h) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hM : tw.Llam.IsModel M) {r : PK tw T c K}
    (hrN : M ∩ H_ theta1 ∈ r.Ns) : Passes tw T c K (yOf r.X (dlt M)) (M ∩ H_ theta1) := by
  have hMb := hM.isBasic
  have hNSM := tw.inter_theta1_mem_SM hM
  set r0 := res tw T c K r M
  have ha2 : setCode r0.X ∈ H_ (aleph 2) := setCode_mem_aleph_two_of_finite r0.finite_X
  have haN : setCode r0.X ∈ M ∩ H_ theta1 :=
    ZFSet.mem_inter.mpr ⟨(hMb.setCode_mem_iff_of_finite r0.finite_X).mpr fun t ht ↦ ht.2,
      hereditarilyLt_aleph_two_subset_theta1 ha2⟩
  refine (passes_iff_of_transfer hT hc hW r.finite_X (yOf_finite r.finite_X _) hNSM ha2 haN
    fun P hP hPN haP ↦ Or.inl ?_).mp (r.passes_X _ hrN)
  have hδP := delta1_lt_dlt hNSM hP hPN
  rw [dlt_inter_theta1 hM] at hδP
  have hr0P : ∀ t ∈ r0.X, nodeCode t ∈ P :=
    ((isBasic_of_mem_E0 hP).setCode_mem_iff_of_finite r0.finite_X).mp haP
  have hR : {t ∈ yOf r.X (dlt M) | delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) ≤ t.len} =
      yOf r.X (dlt M) := by
    refine sep_eq_self_iff_mem_true.mpr fun t ht ↦ ?_
    rw [len_of_mem_yOf ht]
    exact hδP.le
  rw [hR, yOf, restrictSet_restrictSet _ hδP.le]
  congr 1
  ext t
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨ht, hle⟩
    refine ⟨ht, not_lt.mp fun hlt ↦ ?_⟩
    have htM := nodeCode_mem_of_len_lt_dlt hW hT.aTree hM (r.adm_X ht) hlt
    exact absurd hle (not_le.mpr (len_lt_of_mem_E0 hP (hr0P t ⟨ht, htM⟩)))
  · rintro ⟨ht, hle⟩
    exact ⟨ht, hδP.le.trans hle⟩

/-- **G3 24.8 (3)**: `Y(N) = (X_{q′} \ N) ↾ δ_N` passes at the top model `N` of `q′` (R1, then
R2 with `a = ∅`). -/
theorem passes_yOf_top (hW : tWit T c ≤ tw.L₀.h) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {q' : PK tw T c K} {N : ZFSet.{u}} (hN : N ∈ q'.Ns) :
    Passes tw T c K (yOf q'.X (dlt N)) N := by
  have hNSM := q'.mem_SM N hN
  have hfin : {t ∈ q'.X | dlt N ≤ t.len}.Finite := q'.finite_X.subset (sep_subset _ _)
  refine (passes_iff_of_transfer hT hc hW hfin (yOf_finite q'.finite_X _) hNSM
    (ZFSet.empty_mem_hereditarilyLt (aleph0_le_aleph 2)) (tw.isBasic_of_mem_SM hNSM).empty_mem
    fun P hP hPN _ ↦ Or.inr ?_).mp ((q'.passes_X N hN).mono (sep_subset _ _))
  rw [yOf, restrictSet_restrictSet _ (delta1_lt_dlt hNSM hP hPN).le]

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
