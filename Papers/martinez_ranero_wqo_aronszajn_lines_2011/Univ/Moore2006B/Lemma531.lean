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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma531Ccc
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Club521

/-!
# Lemma 5.31′ (G3 §3.6)

`BadData` holds the clauses of Lemma 5.24⁺ (G3 §1.4) that Lemma 5.31′ uses: (1)–(4), (5) for `B`,
and the model part of (6). The full conclusion (1)–(7) is `Lemma524Data` (file `Lemma524`), which
extends `BadData`. `lemma_5_31'` shows that there is no such data (under PFA, through MA_ℵ₁ for the
ccc poset `Q`, and Lemma U through `Adequate`).

* `BadData.exists_card` — 31.1 and 31.2 (`|Y(M)| = n + 1` on a stationary set);
* `BadData.exists_pd1` — 31.3 (PD-1: `ζ0`, `w0` and the tuples `y M`);
* `BadData.exists_pd2` — 31.4 (PD-2 and Claim 5.23: `E* ∈ 𝓔` rejecting no `Y(M)`);
* `exists_mem_FSet` — 31.5 (`F` has elements at every level `> ζ0`);
* `lemma_5_31'` — 31.6–31.8 (Claim 5.32′, the MA step, Lemma 5.21).

Deviations (strength-preserving): the interface `BadData` omits the clauses
of 5.24⁺ that 5.31′ does not use (`A, Y↾A ∈ M` in (6), `Y(N) ⊆ T_{δ_N}` in (5) for `N ∈ A`, and
(7); `lemma_5_24_plus` proves them, `Lemma524Data`); 31.1 is the case `n = 0` of 31.2; `Y(M)` is
turned into the tuple `y M` (entry `j` is the node of `Y(M)` above `w0(j)`) instead of using the
lex enumeration.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

/-- **The conclusion of Lemma 5.24⁺** (G3 §1.4), as used by Lemma 5.31′:
* (1) `A ⊆ SM` and `{N ∩ H(ℵ₂) : N ∈ A}` is stationary in `[H(ℵ₂)]^ℵ₀`;
* (2) `B` is stationary in `[H(θ₂)]^ℵ₀`, and (6) every `M ∈ B` is a model of the level `θ₂`;
* (3) `Y(N)` (`N ∈ A`) and `Y(M)` (`M ∈ B`) are finite subsets of `T` passing at `N`, resp.
  `M ∩ H(θ₁)`;
* (5) `Y(M) ⊆ T_{δ_M}` for `M ∈ B`;
* (4) `Y(N) ∪ Y(M)` fails at `N` for `M ∈ B`, `N ∈ A ∩ M`. -/
structure BadData (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) (A B : Set ZFSet.{u}) (YA YB : ZFSet.{u} → Set (Node.{u} Bool)) :
    Prop where
  A_SM : ∀ N ∈ A, N ∈ tw.SM
  A_stat : IsZFStationary (H_ (aleph 2)) {P | ∃ N ∈ A, P = N ∩ H_ (aleph 2)}
  B_stat : IsZFStationary (H_ theta2) B
  B_model : ∀ M ∈ B, tw.L₂.IsModel M
  YA_finite : ∀ N ∈ A, (YA N).Finite
  YA_T : ∀ N ∈ A, YA N ⊆ T
  YA_passes : ∀ N ∈ A, Passes tw T c K (YA N) N
  YB_finite : ∀ M ∈ B, (YB M).Finite
  YB_T : ∀ M ∈ B, YB M ⊆ T
  YB_len : ∀ M ∈ B, ∀ t ∈ YB M, t.len = dlt M
  YB_passes : ∀ M ∈ B, Passes tw T c K (YB M) (M ∩ H_ theta1)
  fails : ∀ M ∈ B, ∀ N ∈ A, N ∈ M → ¬ Passes tw T c K (YA N ∪ YB M) N

/-- `Y = (X \ M) ↾ δ_M` is `X` itself when `X ⊆ T_{δ_M}`. -/
theorem yOf_eq_of_len_eq {X : Set (Node.{u} Bool)} {δ : Omega1.{u}} (h : ∀ t ∈ X, t.len = δ) :
    yOf X δ = X := by
  ext t
  constructor
  · rintro ⟨s, ⟨hs, -⟩, rfl⟩
    change s.trunc δ ∈ X
    rwa [Univ.Node.trunc_of_len_le (h s hs).le]
  · intro ht
    exact ⟨t, ⟨ht, (h t ht).ge⟩, Univ.Node.trunc_of_len_le (h t ht).le⟩

namespace BadData

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {A B : Set ZFSet.{u}} {YA YB : ZFSet.{u} → Set (Node.{u} Bool)}

/-- **G3 31.1–31.2**: `|Y(M)| = n + 1` for the `M` of a stationary subset of `B`. The size `0` is
impossible (31.1): for `N ∈ A ∩ M`, (4) and (3) contradict each other. -/
theorem exists_card (hD : BadData tw T c K A B YA YB) :
    ∃ n : ℕ, IsZFStationary (H_ theta2) {M | M ∈ B ∧ (YB M).ncard = n + 1} := by
  obtain ⟨k, hk⟩ := exists_isZFStationary_of_iUnion
    (S := fun k : ℕ ↦ {M | M ∈ B ∧ (YB M).ncard = k}) (hD.B_stat.mono fun M hM ↦ by
      rw [Set.mem_iUnion]
      exact ⟨(YB M).ncard, hM, rfl⟩)
  rcases k with _ | n
  · exfalso
    obtain ⟨P, -, N, hNA, -⟩ := hD.A_stat _ (isZFClub_countableSubs (X := H_ (aleph 2)))
    have hNθ : N ∈ H_ theta2 :=
      mem_theta2_of_subset_theta1 (tw.mem_SM.mp (hD.A_SM N hNA)).subset
    obtain ⟨M, hMC, hMB, hM0⟩ := hk _ (isZFClub_countableSubs.clubAbove hNθ)
    have hY : YB M = ∅ := (Set.ncard_eq_zero (hD.YB_finite M hMB)).mp hM0
    apply hD.fails M hMB N hNA (mem_clubAbove.mp hMC).2
    rw [hY, union_empty]
    exact hD.YA_passes N hNA
  · exact ⟨n, hk⟩

/-- **G3 31.3** (PD-1): on a stationary `B1 ⊆ B`, `Y(M) = ran (y M)` with `y M (j) ↾ ζ0 = w0(j)`
and `diff(Y(M)) ⊆ ζ0`. -/
theorem exists_pd1 (hD : BadData tw T c K A B YA YB) (hW : tWit T c ≤ tw.L₀.h)
    (hT : IsStandingTree T) {n : ℕ}
    (hB0 : IsZFStationary (H_ theta2) {M | M ∈ B ∧ (YB M).ncard = n + 1}) :
    ∃ (B1 : Set ZFSet.{u}) (ζ0 : Omega1.{u}) (w0 : Fin (n + 1) → Node.{u} Bool)
      (y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool),
      B1 ⊆ B ∧ IsZFStationary (H_ theta2) B1 ∧ (∀ M ∈ B1, range (y M) = YB M) ∧
      (∀ M ∈ B1, ∀ j, (y M j).trunc ζ0 = w0 j) ∧
      (∀ M ∈ B1, ∀ s ∈ YB M, ∀ t ∈ YB M, Node.diff s t ⊆ Iio ζ0) := by
  set B0 := {M | M ∈ B ∧ (YB M).ncard = n + 1} with hB0def
  -- `ζ_M`
  have h1 : ∀ M ∈ B0, ∃ ζ, ζ < dlt M ∧ ∀ s ∈ YB M, ∀ t ∈ YB M, Node.diff s t ⊆ Iio ζ := by
    rintro M ⟨hMB, -⟩
    have hM := hD.B_model M hMB
    have hMc := hM.countable
    have hfin : (⋃ s ∈ YB M, ⋃ t ∈ YB M, Node.diff s t).Finite :=
      (hD.YB_finite M hMB).biUnion fun s hs ↦ (hD.YB_finite M hMB).biUnion fun t ht ↦
        hT.coherent (hD.YB_T M hMB hs) (hD.YB_T M hMB ht)
    have hsub : (⋃ s ∈ YB M, ⋃ t ∈ YB M, Node.diff s t) ⊆ Iio (dlt M) := by
      refine iUnion₂_subset fun s hs ↦ iUnion₂_subset fun t _ ↦ ?_
      refine (Node.diff_subset_Iio_left s t).trans ?_
      rw [hD.YB_len M hMB s hs]
    obtain ⟨ζ, hζ, hζsub⟩ := exists_lt_of_finite_subset_Iio hfin
      (by rw [dlt_eq hMc]; exact hM.isBasic.isSuccLimit_delta1 hMc) hsub
    exact ⟨ζ, hζ, fun s hs t ht x hx ↦
      hζsub (mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨t, ht, hx⟩⟩)⟩
  choose! ζf hζflt hζfd using h1
  -- pressing down on `F(M) = (ζ_M, Y(M) ↾ ζ_M)`
  set Fpd : ZFSet.{u} → ZFSet.{u} := fun M ↦
    ZFSet.pair (ordCode (ζf M)) (setCode (restrictSet (YB M) (ζf M))) with hFpd
  have hFpdM : ∀ M ∈ B0, Fpd M ∈ M := by
    intro M hM0
    have hMB := hM0.1
    have hM := hD.B_model M hMB
    have hMb := hM.isBasic
    have hMc := hM.countable
    have hMT : TClosed T c (M : Set ZFSet.{u}) := hM.closed.tClosed (hW.trans tw.le₀₂)
    have hlt : ζf M < delta1 (M : Set ZFSet.{u}) hMc := by
      rw [← dlt_eq hMc]
      exact hζflt M hM0
    refine hMb.pair_mem ((hMb.ordCode_mem_iff_lt_delta1 hMc).mpr hlt) ?_
    rw [hMb.setCode_mem_iff_of_finite (Z := restrictSet (YB M) (ζf M))
      ((hD.YB_finite M hMB).image _)]
    rintro _ ⟨t, ht, rfl⟩
    have htT := hD.YB_T M hMB ht
    refine (hMT.nodeCode_mem_iff hT.aTree.countable_level hMc
      (hT.aTree.isLowerSet (Univ.Node.trunc_le _ _) htT)).mpr ?_
    rw [Univ.Node.len_trunc_of_le (by rw [hD.YB_len M hMB t ht]; exact (hζflt M hM0).le)]
    exact hlt
  obtain ⟨x₀, -, hB1⟩ := exists_isZFStationary_fiber hB0 hFpdM
  set B1 := {M | M ∈ B0 ∧ Fpd M = x₀} with hB1def
  obtain ⟨M₁, -, hM₁⟩ := hB1 _ (isZFClub_countableSubs (X := H_ theta2))
  set ζ0 := ζf M₁ with hζ0
  set W0 := restrictSet (YB M₁) ζ0 with hW0
  have hB1eq : ∀ M ∈ B1, ζf M = ζ0 ∧ restrictSet (YB M) ζ0 = W0 := by
    rintro M ⟨-, hM⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp (hM.trans hM₁.2.symm)
    have h1' : ζf M = ζ0 := ordCode_injective h1
    refine ⟨h1', ?_⟩
    have h2' := setCode_injective h2
    rwa [h1'] at h2'
  have hB1B : ∀ M ∈ B1, M ∈ B := fun M hM ↦ hM.1.1
  have hdiff : ∀ M ∈ B1, ∀ s ∈ YB M, ∀ t ∈ YB M, Node.diff s t ⊆ Iio ζ0 := by
    intro M hM s hs t ht
    have := hζfd M hM.1 s hs t ht
    rwa [(hB1eq M hM).1] at this
  -- restriction to `ζ0` is injective on `Y(M)`
  have hinj : ∀ M ∈ B1, InjOn (fun t ↦ t.trunc ζ0) (YB M) := by
    intro M hM s hs t ht hst
    have hMB := hB1B M hM
    have hsl := hD.YB_len M hMB s hs
    have htl := hD.YB_len M hMB t ht
    have hζM : ζ0 ≤ dlt M := by
      rw [← (hB1eq M hM).1]
      exact (hζflt M hM.1).le
    have h := trunc_eq_of_diff_subset hζM hsl.ge htl.ge
      ((diff_trunc_subset _ _ _).trans (hdiff M hM s hs t ht)) hst
    rwa [Univ.Node.trunc_of_len_le hsl.le, Univ.Node.trunc_of_len_le htl.le] at h
  -- `|W0| = n + 1`, and its enumeration `w0`
  have hW0fin : W0.Finite := (hD.YB_finite M₁ hM₁.1.1).image _
  have hW0card : W0.ncard = n + 1 := by
    rw [hW0, restrictSet, (hinj M₁ hM₁).ncard_image]
    exact hM₁.1.2
  obtain ⟨w0, hw0range⟩ : ∃ w0 : Fin (n + 1) → Node.{u} Bool, range w0 = W0 := by
    have hcard : hW0fin.toFinset.card = n + 1 := by
      rw [← Set.ncard_eq_toFinset_card W0 hW0fin, hW0card]
    let en := (hW0fin.toFinset.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (en i).1, ?_⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hW0fin.mem_toFinset.mp (en i).2
    · intro hx
      exact ⟨en.symm ⟨x, hW0fin.mem_toFinset.mpr hx⟩, by simp⟩
  -- the tuples `y M`
  have hy : ∀ M ∈ B1, ∀ j, ∃ t, t ∈ YB M ∧ t.trunc ζ0 = w0 j := by
    intro M hM j
    have : w0 j ∈ restrictSet (YB M) ζ0 := by
      rw [(hB1eq M hM).2, ← hw0range]
      exact mem_range_self j
    obtain ⟨t, ht, h⟩ := this
    exact ⟨t, ht, h⟩
  have : Nonempty (Node.{u} Bool) := ⟨w0 0⟩
  choose! y hyYB hyw using hy
  refine ⟨B1, ζ0, w0, y, hB1B, hB1, fun M hM ↦ ?_, hyw, hdiff⟩
  ext t
  constructor
  · rintro ⟨j, rfl⟩
    exact hyYB M hM j
  · intro ht
    have h : t.trunc ζ0 ∈ W0 := by
      rw [← (hB1eq M hM).2]
      exact ⟨t, ht, rfl⟩
    rw [← hw0range] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hinj M hM (hyYB M hM j) ht ((hyw M hM j).trans hj)⟩

/-- **G3 31.4** (PD-2 and Claim 5.23): on a stationary `B2 ⊆ B1`, no element of a club `E* ∈ 𝓔`
rejects any `Y(M)`. -/
theorem exists_pd2 (hD : BadData tw T c K A B YA YB) (hW : tWit T c ≤ tw.L₀.h)
    (hR : skRefl2 T c K ≤ tw.L₂.h) (hT : IsStandingTree T) (hc : IsSpecializing T c)
    {B1 : Set ZFSet.{u}} (hB1B : B1 ⊆ B) (hB1 : IsZFStationary (H_ theta2) B1) :
    ∃ B2 ⊆ B1, ∃ Est : ZFSet.{u}, IsZFStationary (H_ theta2) B2 ∧ tw.IsClubE Est ∧
      ∀ M ∈ B2, ∀ P ∈ Est, ¬ Rej T c K (YB M) P := by
  have h1 : ∀ M ∈ B1, ∃ E, tw.IsClubE E ∧ E ∈ M ∧ ∀ P ∈ E, P ∈ M → ¬ Rej T c K (YB M) P := by
    intro M hM
    obtain ⟨E, hE, hEM, hnot⟩ := hD.YB_passes M (hB1B hM)
    refine ⟨E, hE, (ZFSet.mem_inter.mp hEM).1, fun P hP hPM ↦ hnot P hP
      (ZFSet.mem_inter.mpr ⟨hPM, ?_⟩)⟩
    exact hereditarilyLt_aleph_two_subset_theta1 (mem_aleph_two_of_mem_E0 (hE.subset_E0 hP))
  choose! Ef hEf hEfM hEfnot using h1
  obtain ⟨E1, -, hB2⟩ := exists_isZFStationary_fiber hB1 hEfM
  obtain ⟨M₂, -, hM₂, hM₂E⟩ := hB2 _ (isZFClub_countableSubs (X := H_ theta2))
  have hE1 : tw.IsClubE E1 := hM₂E ▸ hEf M₂ hM₂
  refine ⟨{M | M ∈ B1 ∧ Ef M = E1}, fun M hM ↦ hM.1, clubPrime E1, hB2, hE1.clubPrime, ?_⟩
  rintro M ⟨hMB1, hME⟩ P hP
  have hMB := hB1B hMB1
  have hM := hD.B_model M hMB
  have hMc := hM.countable
  have hEM : E1 ∈ M := hME ▸ hEfM M hMB1
  have hnot : ∀ P ∈ E1, P ∈ M → ¬ Rej T c K (YB M) P := hME ▸ hEfnot M hMB1
  have h := claim_5_23 hT hc hW hM.isBasic hMc (hM.closed.tClosed (hW.trans tw.le₀₂))
    (hM.closed.anti hR) hE1 hEM (hD.YB_finite M hMB) (hD.YB_T M hMB) hnot hP
  rwa [yOf_eq_of_len_eq fun t ht ↦ (hD.YB_len M hMB t ht).trans (dlt_eq hMc)] at h

end BadData

/-! ### G3 31.5: `F` has elements at every level above `ζ0` -/

section Levels

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {n : ℕ}

/-- **G3 31.5**: for `γ > ζ0`, `F` has an element of height `γ` (Z1(b) on the countably many
tuples of `T_γ`). -/
theorem exists_mem_FSet (hT : IsATree T) {B : Set ZFSet.{u}}
    {y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool} {ζ0 : Omega1.{u}}
    (hB : IsZFStationary (H_ theta2) B) (hBM : ∀ M ∈ B, tw.L₂.IsModel M)
    (hylen : ∀ M ∈ B, ∀ j, (y M j).len = dlt M) (hyT : ∀ M ∈ B, ∀ j, y M j ∈ T)
    {γ : Omega1.{u}} (hγ : ζ0 < γ) : ∃ x ∈ FSet B y ζ0, tht x = γ := by
  have hγH : ordCode γ ∈ H_ theta2 := hereditarilyLt_theta1_subset_theta2
    (hereditarilyLt_aleph_two_subset_theta1
      (hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one γ)))
  set C := clubAbove (countableSubs (H_ theta2)) (ordCode γ) with hC
  have hS := hB.inter_club (isZFClub_countableSubs.clubAbove hγH)
  set L := {x : Fin (n + 1) → Node.{u} Bool | ∀ j, x j ∈ level T γ} with hL
  have hLc : L.Countable := Set.countable_pi fun _ ↦ hT.countable_level γ
  have hmem : ∀ M ∈ B ∩ {P | P ∈ C}, γ < dlt M ∧ (fun j ↦ (y M j).trunc γ) ∈ L := by
    rintro M ⟨hMB, hMC⟩
    have hM := hBM M hMB
    have hlt : γ < dlt M := by
      rw [dlt_eq hM.countable]
      exact (hM.isBasic.ordCode_mem_iff_lt_delta1 hM.countable).mp (mem_clubAbove.mp hMC).2
    refine ⟨hlt, fun j ↦ ⟨hT.isLowerSet (Univ.Node.trunc_le _ _) (hyT M hMB j), ?_⟩⟩
    exact Univ.Node.len_trunc_of_le (by rw [hylen M hMB j]; exact hlt.le)
  obtain ⟨M₀, -, hM₀⟩ := hS _ (isZFClub_countableSubs (X := H_ theta2))
  obtain ⟨f, hf⟩ := hLc.exists_eq_range ⟨_, (hmem M₀ hM₀).2⟩
  obtain ⟨k, hk⟩ := exists_isZFStationary_of_iUnion
    (S := fun k ↦ {M | M ∈ B ∩ {P | P ∈ C} ∧ (fun j ↦ (y M j).trunc γ) = f k})
    (hS.mono fun M hM ↦ by
      have h := (hmem M hM).2
      rw [hf] at h
      obtain ⟨k, hk⟩ := h
      rw [Set.mem_iUnion]
      exact ⟨k, hM, hk.symm⟩)
  obtain ⟨M₁, -, hM₁, hM₁k⟩ := hk _ (isZFClub_countableSubs (X := H_ theta2))
  have hlen : tht (f k) = γ := by
    rw [tht, ← hM₁k]
    exact Univ.Node.len_trunc_of_le (by rw [hylen M₁ hM₁.1 0]; exact (hmem M₁ hM₁).1.le)
  refine ⟨f k, ⟨by rw [hlen]; exact hγ, hk.mono fun M hM ↦ ⟨hM.1.1, ?_, fun j ↦ ?_⟩⟩, hlen⟩
  · rw [hlen]
    exact (hmem M hM.1).1
  · rw [hlen, ← hM.2]

end Levels

/-! ### Lemma 5.31′ -/

section Main

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {W : ∀ m : ℕ, KWit T K m}

/-- **Lemma 5.31′** (G3 §1.4, §3.6; PFA, Lemma U). There are no `A, B, Y` as in Lemma 5.24⁺.

31.1–31.4: `BadData.exists_card`, `exists_pd1`, `exists_pd2` (shrink `B`; `E*`). 31.5:
`exists_mem_FSet`. 31.6 and Claim 5.32′: `claim_5_32'`. 31.7: `exists_seq_of_hasCCC` (MA_ℵ₁ from
PFA) gives an `ω₁`-sequence in `F` with increasing heights and pairwise `bad`. 31.8: Lemma 5.21
(`lemma_5_21_club`) for `E*` gives a pair that is not `bad`. -/
theorem lemma_5_31' (hpfa : Forcing.ProperForcingAxiom.{u}) (hAd : Adequate tw T c K W)
    (hZ : skZ0 ≤ tw.L₀.h) (hR : skRefl2 T c K ≤ tw.L₂.h) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {A B : Set ZFSet.{u}} {YA YB : ZFSet.{u} → Set (Node.{u} Bool)}
    (hD : BadData tw T c K A B YA YB) : False := by
  obtain ⟨n, hB0⟩ := hD.exists_card
  obtain ⟨B1, ζ0, w0, y, hB1B, hB1, hrange, hyw, hyd⟩ := hD.exists_pd1 hAd.tWit_le hT hB0
  obtain ⟨B2, hB21, Est, hB2, hEst, hnrej⟩ := hD.exists_pd2 hAd.tWit_le hR hT hc hB1B hB1
  have hyY : ∀ M ∈ B2, ∀ j, y M j ∈ YB M := fun M hM j ↦ by
    rw [← hrange M (hB21 hM)]
    exact mem_range_self j
  have hS : Setup531 tw T c K A YA B2 n y ζ0 w0 :=
    { A_SM := hD.A_SM
      A_stat := hD.A_stat
      YA_finite := hD.YA_finite
      YA_T := hD.YA_T
      YA_passes := hD.YA_passes
      y_len := fun M hM j ↦ hD.YB_len M (hB1B (hB21 hM)) _ (hyY M hM j)
      y_T := fun M hM j ↦ hD.YB_T M (hB1B (hB21 hM)) (hyY M hM j)
      y_w0 := fun M hM j ↦ hyw M (hB21 hM) j
      y_diff := fun M hM j j' ↦ hyd M (hB21 hM) _ (hyY M hM j) _ (hyY M hM j')
      fails := fun M hM N hNA hNM ↦ by
        rw [hrange M (hB21 hM)]
        exact hD.fails M (hB1B (hB21 hM)) N hNA hNM }
  -- 31.5
  have hF : ∀ γ, ∃ x ∈ FSet B2 y ζ0, γ < tht x := fun γ ↦ by
    obtain ⟨x, hx, hxγ⟩ := exists_mem_FSet hT.aTree hB2
      (fun M hM ↦ hD.B_model M (hB1B (hB21 hM))) hS.y_len hS.y_T
      (lt_succ_of_le (le_sup_right : ζ0 ≤ γ ⊔ ζ0))
    exact ⟨x, hx, by rw [hxγ]; exact lt_succ_of_le le_sup_left⟩
  -- 31.6–31.7: Claim 5.32′ and MA_ℵ₁
  obtain ⟨f, hfF, hfmono, hfR⟩ := exists_seq_of_hasCCC hpfa tht hF
    (claim_5_32' hAd hZ hT hc hS)
  -- 31.8: Lemma 5.21
  have hdisj : Pairwise fun ξ η ↦ Disjoint (range (f ξ)) (range (f η)) := by
    intro ξ η hne
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨j', hj'⟩
    have h1 := hS.len_eq (hfF ξ) j
    have h2 := hS.len_eq (hfF η) j'
    rw [hj'] at h2
    exact hfmono.injective.ne hne (h1.symm.trans h2)
  have hrej : ∀ ξ, ∀ P ∈ Est, ¬ Rej T c K (range (f ξ)) P := by
    intro ξ P hP hrej
    obtain ⟨M, hMB2, -, hM⟩ := FSet.exists_mem_BX (hfF ξ)
    have hrange' : range (f ξ) = restrictSet (range (y M)) (tht (f ξ)) := by
      ext t
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨y M j, mem_range_self j, hM j⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, (hM j).symm⟩
    rw [hrange'] at hrej
    obtain ⟨hT', hPT, hPc, hr⟩ := hrej
    have h1 : ¬ Rejects (hPT.toTModel hT' hPc) K (range (y M)) := by
      rw [hrange M (hB21 hMB2)]
      exact fun h ↦ hnrej M hMB2 P hP ⟨hT', hPT, hPc, h⟩
    exact prop_5_15_restrict _ _ h1 hr
  obtain ⟨ξ, η, hne, hξη⟩ := lemma_5_21_club hT hAd.tWit_le hEst f
    (fun ξ j ↦ hS.mem_T hT.aTree (hfF ξ) j) hdisj hrej
  obtain ⟨j, -, hK⟩ := (hfR ξ η hne).2
  exact hK (hξη j).2

end Main

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
