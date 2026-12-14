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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma524Fail

/-!
# Lemma 5.24⁺ (G3 §3.5)

`lemma_5_24_plus`: if `∂(K)` is not canonically proper (for the `λ`-list of the tower), there are
`A, B, Y` as in Lemma 5.24⁺, in the form `BadData` used by Lemma 5.31′.

Proof (G3 §3.5): 24.0 `M`, `p`, `D0`, `r₁`; `r := (r₃)^cl` for some `r₃ ∈ D0` below `r₁` (R3);
24.1 `r0 = r ↾ M`; 24.5 Claim 5.25′ (`exists_mem_TTs_r0`); 24.7 the walk (`exists_good`); 24.8
`A`, the choice function `c` (`qs`), `Y(N)`; 24.9–24.10 Claim 5.26′ (`not_passes_yOf_union`);
24.11 `passes_yOf_r`; 24.12 `B := S` is stationary (`w_ns2`, Z3 for `M`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {M : ZFSet.{u}}

/-- `(M ∩ H(θ₂)) ∩ H(θ₁) = M ∩ H(θ₁)`. -/
theorem inter_theta2_inter_theta1 (M : ZFSet.{u}) :
    M ∩ H_ theta2 ∩ H_ theta1 = M ∩ H_ theta1 := by
  ext x
  simp only [ZFSet.mem_inter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hereditarilyLt_theta1_subset_theta2 h.2⟩, h.2⟩⟩

/-- `δ_{M ∩ H(θ₂)} = δ_M` (G3 24.12, Z4(d)). -/
theorem dlt_inter_theta2 (hM : tw.Llam.IsModel M) : dlt (M ∩ H_ theta2) = dlt M := by
  have hNc : ((M ∩ H_ theta2 : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
    rw [ZFSet.coe_inter]
    exact hM.countable.mono inter_subset_left
  rw [dlt_eq hNc, dlt_eq hM.countable]
  refine ord1_injective ?_
  rw [ord1_delta1, ord1_delta1, ZFSet.coe_inter]
  exact delta_inter_hereditarilyLt hM.countable aleph0_lt_theta2

/-! ### Clauses (5)–(7) of Lemma 5.24⁺ -/

/-- The ZFSet code of a family `A` of members of `H(θ₁)` (G3 Lemma 5.24⁺ (6): `A ∈ M`). -/
noncomputable def famCode (A : Set ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (· ∈ A) (H_ theta1)

/-- The code of `Y ↾ A` (G3 Lemma 5.24⁺ (6): `Y ↾ A ∈ M`): the pairs `⟨N, ⌜Y(N)⌝⟩`, `N ∈ A`. -/
noncomputable def resCode (A : Set ZFSet.{u}) (Y : ZFSet.{u} → Set (Node.{u} Bool)) :
    ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∃ N ∈ A, z = ZFSet.pair N (setCode (Y N))) (H_ theta1)

/-- `famCode A` codes `A` when `A ⊆ H(θ₁)`. -/
theorem mem_famCode {A : Set ZFSet.{u}} (hA : ∀ N ∈ A, N ∈ H_ theta1) {x : ZFSet.{u}} :
    x ∈ famCode A ↔ x ∈ A := by
  unfold famCode
  rw [ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA x h, h⟩⟩

/-- `resCode A Y` codes `Y ↾ A` when `A ⊆ H(θ₁)` and the values of `Y` on `A` are finite. -/
theorem mem_resCode {A : Set ZFSet.{u}} {Y : ZFSet.{u} → Set (Node.{u} Bool)}
    (hA : ∀ N ∈ A, N ∈ H_ theta1) (hY : ∀ N ∈ A, (Y N).Finite) {z : ZFSet.{u}} :
    z ∈ resCode A Y ↔ ∃ N ∈ A, z = ZFSet.pair N (setCode (Y N)) := by
  unfold resCode
  rw [ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨N, hN, rfl⟩ := h
  exact (isBasic_hereditarilyLt isRegular_theta1 aleph0_lt_theta1).pair_mem_iff.mpr
    ⟨hA N hN, ZFSet.hereditarilyLt_mono (aleph_one_le_iff.mpr aleph0_lt_theta1)
      (setCode_mem_aleph_one_of_countable (hY N hN).countable)⟩

theorem famCode_mem_theta2 (A : Set ZFSet.{u}) : famCode A ∈ H_ theta2 :=
  mem_theta2_of_subset_theta1 fun _ hx ↦ (ZFSet.mem_sep.mp hx).1

theorem resCode_mem_theta2 (A : Set ZFSet.{u}) (Y : ZFSet.{u} → Set (Node.{u} Bool)) :
    resCode A Y ∈ H_ theta2 :=
  mem_theta2_of_subset_theta1 fun _ hx ↦ (ZFSet.mem_sep.mp hx).1

/-- **Lemma 5.24⁺, clauses (1)–(7)** (G3 §1.4). `BadData` holds (1)–(4) and (5) for `B`, the
clauses used by Lemma 5.31′. The remaining ones:
* (5) for `A`: `Y(N) ⊆ T_{δ_N}`;
* (6): `A ∈ M` and `Y ↾ A ∈ M` for `M ∈ B` (coded by `famCode`, `resCode`). The rest of (6) is
  `BadData.B_model` (`M` is a model of the level `θ₂`; then `M ∩ H(θ₁) ∈ SM` by
  `Tower.inter_theta1_mem_SM_of_isModel₂`); `T, K, W⃗ ∈ M` is the witness-list convention of §5.1;
* (7): `A ∩ B = ∅`. -/
structure Lemma524Data (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) (A B : Set ZFSet.{u}) (YA YB : ZFSet.{u} → Set (Node.{u} Bool)) :
    Prop extends BadData tw T c K A B YA YB where
  YA_len : ∀ N ∈ A, ∀ t ∈ YA N, t.len = dlt N
  A_mem : ∀ M ∈ B, famCode A ∈ M
  YA_mem : ∀ M ∈ B, resCode A YA ∈ M
  disjoint : Disjoint A B

/-- **Lemma 5.24⁺** (G3 §1.4, proof §3.5; Lemma U through `Adequate`). If `∂(K)` is not
canonically proper (Def 5.19′ for the `λ`-list of the tower, which contains `lamWit524`; the
`θ₂`-list contains `w_ns`), then there are `A, B, Y` as in Lemma 5.24⁺, clauses (1)–(7)
(`Lemma524Data`).

Proof (G3 §3.5): 24.0 the model `M ∈ 𝔐`, the condition `p` with `N_M ∈ N_p`, the dense `D0 ∈ M`
and `r₁ ≤ p` incompatible with `D0 ∩ M`; `r := (r₃)^cl` for some `r₃ ∈ D0` below `r₁` (R3), so
(★★) holds for the derived tree `TTs D0 r0 0`; 24.1 `r0 = r ↾ M ∈ M`; 24.5 Claim 5.25′:
`r0 ∈ TTs D0 r0 m₀`; 24.7 the walk: `q ∈ TTs D0 r0 (m+1) ∩ M` compatible with `r` such that the
tilde-successors of `q` in `M` are incompatible with `r`; 24.8 `A`, `c(N) = q*_N` (EL-10),
`Y(N) = (X_{q*_N} \ N) ↾ δ_N`, `{N ∩ H(ℵ₂) : N ∈ A} = Σ(q̃)` stationary since `q ∈ 𝒯`; 24.9–24.10
Claim 5.26′ and the conversion to `Y_r = (X_r \ M) ↾ δ_M`; 24.11 `Y_r` passes at `N_M`; 24.12
`B := S` is stationary: otherwise `w_ns2` (EL-11) gives a club `C ∈ M` missing `S`, but
`M ∩ H(θ₂) ∈ C` (Z3) and `M ∩ H(θ₂) ∈ S` (witness `Y_r`); for (6) and (7), `B` is `S` intersected
with the club of the models containing `A`, `Y ↾ A` and `H(θ₁)`. -/
theorem lemma_5_24_plus {W : ∀ m : ℕ, KWit T K m} (hAd : Adequate tw T c K W)
    (hT : IsStandingTree T) (hc : IsSpecializing T c) (hNs : skNs ≤ tw.L₂.h)
    (hL : lamWit524 tw T c K ≤ tw.Llam.h)
    (hncan : ¬ IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1) :
    ∃ (A B : Set ZFSet.{u}) (YA YB : ZFSet.{u} → Set (Node.{u} Bool)),
      Lemma524Data tw T c K A B YA YB := by
  have hW := hAd.tWit_le
  -- 24.0
  simp only [IsCanonicallyProper, not_forall] at hncan
  obtain ⟨M, hMc, hMS, hMh, p, hpN, hgen⟩ := hncan
  simp only [IsMGeneric, not_forall] at hgen
  obtain ⟨D0, hD0, hD0M, hpre⟩ := hgen
  simp only [IsPredenseBelow, not_forall, not_exists, not_and] at hpre
  obtain ⟨r₁, hr₁p, hr₁⟩ := hpre
  have hM : tw.Llam.IsModel M := tw.isModel_iff.mpr ⟨hMc, hMS, hMh⟩
  have hMb := hM.isBasic
  obtain ⟨r₃, hr₃r₁, hr₃D⟩ := hD0 r₁
  set r := pcl hT.aTree r₃ with hrdef
  have hrr₃ : r ≤ r₃ := pcl_le hT.aTree r₃
  have hrcl : IsCl r := isCl_pcl hT.aTree r₃
  have hrr₁ : r ≤ r₁ := hrr₃.trans hr₃r₁
  have hrN : M ∩ H_ theta1 ∈ r.Ns := (hrr₁.trans hr₁p).2 hpN
  -- 24.1
  set r0 := res tw T c K r M with hr0def
  have hr0M : r0.code ∈ M := SCond.code_restrict_mem _ _ _ hMb
  -- 24.5: Claim 5.25′
  obtain ⟨m₀, hm₀⟩ := exists_mem_TTs_r0 hW hT.aTree hNs hL hM hD0M hrcl hrN ⟨r₃, hr₃D, hrr₃⟩
  -- 24.7: the walk
  obtain ⟨m, q, hq, hqM, hqr, hmax⟩ :=
    exists_good hL hM hD0M (fun d hd hdM ↦ hr₁ d ⟨hd, hdM⟩) hrr₁ hr0M (le_res r M) hm₀
  have hqnd : NodeD r0 q := nodeD_of_mem_TTs hq
  -- 24.8: `A`, `Y(N)`
  set A := Aset D0 r0 m q with hAdef
  set YA := YAf D0 r0 m q with hYAdef
  set B := Bset D0 r0 m q with hBdef
  -- 24.9–24.10
  have hfail : ∀ N ∈ A, N ∈ M → ¬ Passes tw T c K (YA N ∪ yOf r.X (dlt M)) N := by
    intro N hN hNM
    obtain ⟨hqs, htop, htc, -⟩ := qs_spec hN
    have hqsM := qs_code_mem hL hM.closed hMb hD0M hr0M m hqM hNM hN
    exact not_passes_yOf_union hAd hT hc hM hrN hqr hqnd (nodeD_of_mem_TTs hqs) hqsM htop htc
      (hmax _ hqs hqsM) hNM
  -- 24.12: `B := S` is stationary
  have hBstat : IsZFStationary (H_ theta2) B := by
    by_contra hns
    obtain ⟨C, hCM, hC, hCB⟩ :=
      exists_club_mem_of_not_stationary hL hM.closed hMb hD0M hr0M m hqM hns
    have hmem : M ∩ H_ theta2 ∈ C := hM.inter_mem_club hC hCM
      ⟨∅, ZFSet.mem_inter.mpr ⟨hMb.empty_mem,
        ZFSet.empty_mem_hereditarilyLt aleph0_lt_theta2.le⟩⟩
    refine hCB _ hmem ⟨tw.isModel_inter_theta2 hM, yOf r.X (dlt M), yOf_finite r.finite_X _,
      yOf_subset hT.aTree r.adm_X _, fun t ht ↦ ?_, ?_, fun N hN hNM ↦ ?_⟩
    · rw [len_of_mem_yOf ht, dlt_inter_theta2 hM]
    · rw [inter_theta2_inter_theta1]
      exact passes_yOf_r hW hT hc hM hrN
    · exact hfail N hN (ZFSet.mem_inter.mp hNM).1
  -- `Y(M′)` for `M′ ∈ B`
  let PY : ZFSet.{u} → Set (Node.{u} Bool) → Prop := fun M' Y ↦
    Y.Finite ∧ Y ⊆ T ∧ (∀ t ∈ Y, t.len = dlt M') ∧ Passes tw T c K Y (M' ∩ H_ theta1) ∧
      ∀ N ∈ A, N ∈ M' → ¬ Passes tw T c K (YA N ∪ Y) N
  let YB : ZFSet.{u} → Set (Node.{u} Bool) := fun M' ↦ Classical.epsilon (PY M')
  have hYB : ∀ M' ∈ B, PY M' (YB M') := fun M' hM' ↦ Classical.epsilon_spec hM'.2
  -- (6), (7): the models containing `A`, `Y ↾ A` and `H(θ₁)` form a club
  set C := clubAbove (clubAbove (clubAbove tw.L₂.models (famCode A)) (resCode A YA))
    (H_ theta1) with hCdef
  have hmods : IsZFClub (H_ theta2) tw.L₂.models := by
    have h := tw.L₂.isZFClub_models
    rwa [tw.κ₂] at h
  have hC : IsZFClub (H_ theta2) C :=
    ((hmods.clubAbove (famCode_mem_theta2 A)).clubAbove (resCode_mem_theta2 A YA)).clubAbove
      hereditarilyLt_theta1_mem_theta2
  have hmemC : ∀ M' ∈ C, famCode A ∈ M' ∧ resCode A YA ∈ M' ∧ H_ theta1 ∈ M' := fun M' hM' ↦ by
    simp only [hCdef, mem_clubAbove] at hM'
    exact ⟨hM'.1.1.2, hM'.1.2, hM'.2⟩
  have hASM : ∀ N ∈ A, N ∈ tw.SM := by
    rintro N ⟨q', -, htop, -⟩
    exact q'.mem_SM N htop.1
  -- 24.13
  refine ⟨A, B ∩ {M' | M' ∈ C}, YA, YB, ⟨⟨hASM, ?_, hBstat.inter_club hC,
    fun M' hM' ↦ hM'.1.1, ?_, ?_, ?_,
    fun M' hM' ↦ (hYB M' hM'.1).1, fun M' hM' ↦ (hYB M' hM'.1).2.1,
    fun M' hM' ↦ (hYB M' hM'.1).2.2.1, fun M' hM' ↦ (hYB M' hM'.1).2.2.2.1,
    fun M' hM' ↦ (hYB M' hM'.1).2.2.2.2⟩, fun N _ t ht ↦ len_of_mem_yOf ht,
    fun M' hM' ↦ (hmemC M' hM'.2).1, fun M' hM' ↦ (hmemC M' hM'.2).2.1, ?_⟩⟩
  · refine hq.2.mono fun P hP ↦ ?_
    obtain ⟨q', hq', N, htop, hα, hPeq⟩ := mem_Sig_yCode hP
    exact ⟨N, ⟨q', hq', htop, hα.symm⟩, hPeq⟩
  · exact fun N _ ↦ yOf_finite (qs D0 r0 m q N).finite_X _
  · exact fun N _ ↦ yOf_subset hT.aTree (qs D0 r0 m q N).adm_X _
  · exact fun N hN ↦ passes_yOf_top hW hT hc (qs_spec hN).2.1.1
  · refine Set.disjoint_left.mpr fun N hNA hNB ↦ ?_
    have hH : H_ theta1 ∈ H_ theta1 := (ZFSet.isTransitive_hereditarilyLt theta1).mem_trans
      (hmemC N hNB.2).2.2 (tw.SM_subset (hASM N hNA))
    exact ZFSet.mem_irrefl _ hH

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
