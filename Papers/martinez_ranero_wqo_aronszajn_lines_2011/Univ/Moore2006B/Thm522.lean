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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.ReadOff522

/-!
# Theorem 5.22′ (G3 §3.4)

* `lamWit522 tw T c K`: the `λ`-level witnesses used by the proof (`w_refl2`, EL-2; `𝔅′`, EL-4;
  `w_α`, EL-6). Elementarity of `M ∈ 𝔐` (G3 ledger) is closure of `M` under this list
  (`closed_lamWit522_lam`: it is bounded at `H(λ)`, as `Tower.ofLists` requires).
* `Prm.claimD`: **Claim D** (G3 22.8).
* `thm_5_22'`: **Theorem 5.22′** (PFA): if `∂(K)` is canonically proper, so is `∂H(K)`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

variable (tw T c K) in
/-- The `λ`-level witness list of Theorem 5.22′ (G3 ledger EL-2, EL-4, EL-6). -/
noncomputable def lamWit522 : Skolem.{u} :=
  skRefl2 T c K ⊔ skB tw T c K ⊔ skAlpha tw T c K

/-- `lamWit522` is bounded at `H(λ)`. -/
theorem closed_lamWit522_lam : Closed (lamWit522 tw T c K) (H_ lam : Set ZFSet.{u}) :=
  closed_sup.mpr ⟨closed_sup.mpr ⟨closed_skRefl2_hereditarilyLt Tower.aleph_two_le_lam,
    closed_skB_lam⟩, closed_skAlpha_lam⟩

/-- `∧(Y) ⊆ K` for `Y = (X \ X_0) ↾ δ` when `∧(X) ⊆ K` (G3 22.1, last item). -/
theorem meets_yOf_subset {X : Set (Node.{u} Bool)} (hX : meets X ⊆ K) (δ : Omega1.{u}) :
    meets (yOf X δ) ⊆ K := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, huv, rfl⟩
  change IsTreeIncompatible (x.trunc δ) (y.trunc δ) at huv
  change Node.meet (x.trunc δ) (y.trunc δ) ∈ K
  obtain ⟨h1, h1δ⟩ := isTreeIncompatible_of_trunc_right huv
  obtain ⟨h2, h2δ⟩ := isTreeIncompatible_of_trunc_right h1.symm
  have hxy := h2.symm
  have hlt : Node.delta x y < δ := by
    rw [Univ.Node.delta_comm, h2δ, Univ.Node.delta_comm, h1δ]
    exact (Moore2006.Node.delta_lt_len_left huv).trans_le (Univ.Node.len_trunc_le _ _)
  rw [(isTreeIncompatible_trunc_trunc hxy hlt hlt).2.2]
  exact hX ⟨x, hx.1, y, hy.1, hxy, rfl⟩

/-- Two distinct nodes of the same height are incomparable. -/
theorem isTreeIncompatible_of_len_eq {s t : Node.{u} Bool} (hst : s ≠ t) (hlen : s.len = t.len) :
    IsTreeIncompatible s t := by
  refine ⟨fun hle ↦ hst ?_, fun hle ↦ hst ?_⟩
  · have h := Univ.Node.eq_trunc_of_le hle
    rw [hlen, Univ.Node.trunc_of_len_le le_rfl] at h
    exact h.symm
  · have h := Univ.Node.eq_trunc_of_le hle
    rw [← hlen, Univ.Node.trunc_of_len_le le_rfl] at h
    exact h

/-! ### Claim D (G3 22.8) -/

/-- **Claim D** (G3 22.8). Let `M ∈ 𝔐` be closed under `lamWit522`, `⌜π⌝ ∈ M`, `r ∈ D^bad(π)` with
`N_M ∈ N_r` and `δ_{N(r)} = δ_M`. If `∂(K)` is canonically proper, then every `E^bad_α` is dense
below `r` in `∂(K)`. -/
theorem Prm.claimD (hcan : IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns
      tw.Llam.h (H_ lam) theta1)
    (hL : lamWit522 tw T c K ≤ tw.Llam.h) {M : ZFSet.{u}} (hM : tw.Llam.IsModel M)
    (π : Prm tw T c K) (hπ : π.code ∈ M) {r : PHK tw T c K} (hrN : M ∩ H_ theta1 ∈ r.Ns)
    (hr : r ∈ π.Dbad) (hrδ : dlt (π.N r.Ns) = delta1 M hM.countable) (α : Omega1.{u}) :
    IsDenseBelow (embedPHK tw T c K r) (π.Ebad α) := by
  obtain ⟨hMc, hMS, hMh⟩ := tw.isModel_iff.mp hM
  have hgen := hcan M hMc hMS hMh (embedPHK tw T c K r) hrN
  have hB'M := π.encCode_B'_mem (hMh.anti (le_sup_right.trans (le_sup_left.trans hL))) hπ
  intro s hs
  obtain ⟨s1, ⟨hs1, hs1M⟩, s2, hs2s, hs2s1⟩ := hgen π.B' π.isDense_B' hB'M s hs
  rcases hs1 with hB | hnB
  · exfalso
    obtain ⟨α', hα'M, hα'⟩ := π.exists_alpha_mem (hMh.anti (le_sup_right.trans hL)) hπ hs1M hB
    have hlt : α' < delta1 M hMc := (hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mp hα'M
    exact hα' s2 hs2s1 ⟨r, hr, hs2s.trans hs, hrδ ▸ hlt⟩
  · by_contra hno
    exact hnB s2 hs2s1 ⟨α, fun s' hs' hE ↦ hno ⟨s', hs'.trans hs2s, hE⟩⟩

/-! ### Theorem 5.22′ -/

/-- **Theorem 5.22′** (PFA; G3 §1.4, proof §3.4). If `∂(K)` is canonically proper (Def 5.19′, for
the `λ`-list of the tower), then so is `∂H(K)`, provided the `ℵ₂`-list contains G1b's `tWit T c`
and the `λ`-list contains `lamWit522`.

Proof (G3 §3.4): 22.0 (★) with `D0` itself (no `D` needed); 22.1 `E` from passing at `N_M`,
`E′ = clubPrime E`, `∧(Y_r) ⊆ K` (`meets_yOf_subset`); 22.2 `claim_5_23`; 22.3 `ζ`, `F`, `r0`,
`N(r) = N_M`; 22.4–22.5 `r ∈ D^bad`; 22.8 `Prm.claimD`; 22.9–22.10 PFA at the tower
(`Tower.exists_generic_mem_of_isCanonicallyProper`, with `𝒟 = {E^bad_α : α < ω₁}`);
22.11–22.12 `Prm.readOff`. -/
theorem thm_5_22' (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h) (hL : lamWit522 tw T c K ≤ tw.Llam.h)
    (hcan : IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1) :
    IsCanonicallyProper (SCond.code : PHK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1 := by
  intro M hMc hMS hMh p hpN D0 hD0 hD0M r₁ hr₁p
  by_contra hcon
  -- 22.0: `r ∈ D0` below `r₁`, and (★)
  obtain ⟨r, hrr₁, hrD0⟩ := hD0 r₁
  have hstar : ∀ d ∈ D0, d.code ∈ M → ¬ Compat r d := fun d hd hdM ⟨s, hsr, hsd⟩ ↦
    hcon ⟨d, ⟨hd, hdM⟩, s, hsr.trans hrr₁, hsd⟩
  have hM : tw.Llam.IsModel M := tw.isModel_iff.mpr ⟨hMc, hMS, hMh⟩
  have hMb : IsBasic (M : Set ZFSet.{u}) := hM.isBasic
  have hMT : TClosed T c (M : Set ZFSet.{u}) := hMh.tClosed (hW.trans tw.le₀lam)
  set NM : ZFSet.{u} := M ∩ H_ theta1 with hNMdef
  have hNM : NM ∈ r.Ns := (hrr₁.trans hr₁p).2 hpN
  have hNMSM : NM ∈ tw.SM := tw.inter_theta1_mem_SM hM
  have hNMc : (NM : Set ZFSet.{u}).Countable := tw.countable_of_mem_SM hNMSM
  set δ : Omega1.{u} := delta1 M hMc with hδdef
  have hdeltaNM : delta (NM : Set ZFSet.{u}) = delta (M : Set ZFSet.{u}) := by
    rw [hNMdef, ZFSet.coe_inter]
    exact delta_inter_hereditarilyLt hMc aleph0_lt_theta1
  have hδNM : dlt NM = δ := by
    rw [dlt_eq hNMc]
    exact ord1_injective (by rw [ord1_delta1, ord1_delta1, hdeltaNM])
  -- 22.1: `E`, `E′`, `Y_r`
  obtain ⟨E, hE, hENM, hEnot⟩ := r.passes_X NM hNM
  have hEM : E ∈ M := (ZFSet.mem_inter.mp hENM).1
  have hE' : tw.IsClubE (clubPrime E) := hE.clubPrime
  have hE'M : clubPrime E ∈ M := tw.clubPrime_mem_of_closed₂ (tw.closed₂_of_isModel hM) hEM
  set Yr : Set (Node.{u} Bool) := yOf r.X δ with hYrdef
  have hYrK : meets Yr ⊆ K := meets_yOf_subset r.adm_X.2 δ
  have hYrT : Yr ⊆ T := yOf_subset hT.aTree r.adm_X.1 δ
  have hYrfin : Yr.Finite := yOf_finite r.finite_X δ
  -- 22.2: Claim 5.23
  have hclaim : ∀ P ∈ clubPrime E, ¬ Rej T c K Yr P := fun P hP ↦
    claim_5_23 hT hc hW hMb hMc hMT (hMh.anti (le_sup_left.trans (le_sup_left.trans hL))) hE hEM
      r.finite_X r.adm_X.1 (fun P hPE hPM ↦ hEnot P hPE (ZFSet.mem_inter.mpr ⟨hPM,
        hereditarilyLt_aleph_two_subset_theta1 (mem_aleph_two_of_mem_E0 (hE.subset_E0 hPE))⟩))
      hP
  -- 22.3: `ζ`
  have hYrinc : ∀ u ∈ Yr, ∀ v ∈ Yr, u ≠ v → IsTreeIncompatible u v := fun u hu v hv huv ↦
    isTreeIncompatible_of_len_eq huv ((len_of_mem_yOf hu).trans (len_of_mem_yOf hv).symm)
  obtain ⟨ζ, hζδ, hζ⟩ : ∃ ζ < δ, {a | ∃ u ∈ Yr, ∃ v ∈ Yr, u ≠ v ∧ Node.delta u v = a} ⊆ Iio ζ := by
    refine exists_lt_of_finite_subset_Iio ?_ (hMb.isSuccLimit_delta1 hMc) ?_
    · refine ((hYrfin.prod hYrfin).image fun uv ↦ Node.delta uv.1 uv.2).subset ?_
      rintro _ ⟨u, hu, v, hv, -, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro _ ⟨u, hu, v, hv, huv, rfl⟩
      exact (Moore2006.Node.delta_lt_len_left (hYrinc u hu v hv huv)).trans_eq (len_of_mem_yOf hu)
  have hΔζ : ∀ u ∈ Yr, ∀ v ∈ Yr, u ≠ v → Node.delta u v < ζ := fun u hu v hv huv ↦
    hζ ⟨u, hu, v, hv, huv, rfl⟩
  have htrunc_ne : ∀ u ∈ Yr, ∀ v ∈ Yr, u ≠ v → u.trunc ζ ≠ v.trunc ζ := fun u hu v hv huv ↦
    ((isTreeIncompatible_trunc_trunc (hYrinc u hu v hv huv) (hΔζ u hu v hv huv)
      (hΔζ u hu v hv huv)).1).ne
  -- 22.3: `F`, `r0`, the parameters `π`
  set F : Set (Node.{u} Bool × ℕ) := (fun t ↦ (t.trunc ζ, c t)) '' Yr with hFdef
  have hFfin : F.Finite := hYrfin.image _
  have hFζ : ∀ p ∈ F, p.1.len = ζ := by
    rintro _ ⟨t, ht, rfl⟩
    exact Univ.Node.len_trunc_of_le ((len_of_mem_yOf ht).symm ▸ hζδ.le)
  have hF1 : InjOn Prod.fst F := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    by_cases huv : u = v
    · rw [huv]
    · exact absurd h (htrunc_ne u hu v hv huv)
  have hFK : ∀ p ∈ F, ∀ p' ∈ F, p.1 ≠ p'.1 → Node.meet p.1 p'.1 ∈ K := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    have huv : u ≠ v := fun huv ↦ h (by rw [huv])
    have hinc := hYrinc u hu v hv huv
    rw [(isTreeIncompatible_trunc_trunc hinc (hΔζ u hu v hv huv) (hΔζ u hu v hv huv)).2.2]
    exact hYrK ⟨u, hu, v, hv, hinc, rfl⟩
  obtain ⟨n, f, hfF⟩ := hFfin.fin_embedding
  set r0 : PHK tw T c K := r.restrict (hered_PHK tw T c K) (M : Set ZFSet.{u}) with hr0def
  set π : Prm tw T c K := ⟨D0, r0, ζ, F, clubPrime E⟩ with hπdef
  have hπM : π.code ∈ M := by
    refine (π.code_mem_iff hMb).mpr ⟨hD0M, SCond.code_restrict_mem (hered_PHK tw T c K) r _ hMb,
      (hMb.ordCode_mem_iff_lt_delta1 hMc).mpr hζδ, fCode_mem hMb hFfin ?_, hE'M⟩
    rintro _ ⟨t, ht, rfl⟩
    refine (hMT.nodeCode_mem_iff hT.aTree.countable_level hMc
      (hT.aTree.trunc_mem (hYrT ht) ζ)).mpr ?_
    rw [Univ.Node.len_trunc]
    exact (min_le_left _ _).trans_lt hζδ
  -- `N(r) = N_M`
  have hNMnot : NM ∉ M := fun h ↦ by
    have := hMb.delta_lt_delta_of_mem hMc h hNMc
    rw [hdeltaNM] at this
    exact lt_irrefl _ this
  have hr0Ns : r0.Ns = {N ∈ r.Ns | N ∈ (M : Set ZFSet.{u})} :=
    SCond.restrict_Ns (hered_PHK tw T c K) r _
  have hNr : π.N r.Ns = NM := by
    refine lowM_eq ⟨hNM, fun h ↦ hNMnot (by rw [hr0Ns] at h; exact h.2)⟩ ?_
    rintro N' ⟨hN'r, hN'0⟩ hne
    rcases r.isEpsChain.mem_or_eq_or_mem hN'r hNM with h | h | h
    · exact absurd (by rw [hr0Ns]; exact ⟨hN'r, (ZFSet.mem_inter.mp h).1⟩) hN'0
    · exact absurd h hne
    · exact h
  have hYr : π.Y r.X r.Ns = Yr := by
    change yOf r.X (dlt (π.N r.Ns)) = Yr
    rw [hNr, hδNM]
  -- 22.4–22.5: `r ∈ D^bad`
  have hrstar : r ∈ π.Dstar := by
    refine ⟨hrD0, fun h ↦ ?_, ?_, ?_, ?_⟩
    · have := h hNM
      rw [hr0Ns] at this
      exact hNMnot this.2
    · rw [hNr, SCond.restrict_X]
      ext t
      simp only [mem_sep_iff, hNMdef, ZFSet.mem_inter, and_congr_right_iff]
      intro _
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hereditarilyLt_aleph_two_subset_theta1
        (nodeCode_mem_aleph_two t)⟩⟩
    · rw [hYr]
      refine InjOn.bijOn_image fun u hu v hv h ↦ ?_
      by_contra huv
      exact htrunc_ne u hu v hv huv (congrArg Prod.fst h)
    · rw [hYr]
      exact hclaim
  have hrbad : r ∈ π.Dbad := ⟨hrstar, fun q' hq' hq'N ↦ hstar q' hq'
    (by rw [hNr] at hq'N; exact (ZFSet.mem_inter.mp hq'N).1)⟩
  have hrδ : dlt (π.N r.Ns) = delta1 M hM.countable := by rw [hNr, hδNM]
  -- 22.8–22.10: Claim D and PFA
  have hdense : ∀ D ∈ range π.Ebad, IsDenseBelow (embedPHK tw T c K r) D := by
    rintro _ ⟨α, rfl⟩
    exact π.claimD hcan hL hM hπM (by rw [← hNMdef]; exact hNM) hrbad hrδ α
  have hcard : #(range π.Ebad) ≤ aleph 1 := by
    have h := mk_range_le_lift (f := π.Ebad)
    simpa [mk_omega1] using h
  obtain ⟨G, -, hG⟩ := tw.exists_generic_mem_of_isCanonicallyProper hpfa
    (fun _ hM' p hp ↦ passes_of_code_mem (fun _ h ↦ h) hT hc hW hM' p hp) hcan
    (embedPHK tw T c K r) (range π.Ebad) hdense hcard
  -- 22.11–22.12
  exact π.readOff hT hc hW hFζ hF1 hFK f.injective hfF hE' G fun α ↦ hG _ ⟨α, rfl⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
