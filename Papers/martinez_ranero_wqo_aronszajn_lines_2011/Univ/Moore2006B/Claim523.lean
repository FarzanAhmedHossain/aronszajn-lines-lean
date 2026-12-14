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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Tools522

/-!
# `w_refl2` and Claim 5.23 (G3 22.2)

* `skRefl2 T c K`: the witness function `w_refl2 : (E, ν, u) ↦ P0′` of G3 ledger EL-2: some
  `P0′ ∈ E` with `δ_{P0′} = ν` that rejects `u`, if there is one. It is bounded at every `H(κ)`,
  `κ ≥ ℵ₂` (`closed_skRefl2_hereditarilyLt`), and closure under it is elementarity for this one
  formula (`exists_refl_of_closed`).
* `claim_5_23`: **Claim 5.23** (G3 22.2): if `E ∈ 𝓔 ∩ M` and no element of `E ∩ M` rejects `X`,
  then no element of `E′ = {P ∈ E : P = ⋃(E ∩ P)}` rejects `Y = (X \ M) ↾ δ_M`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

/-- If `s ⊥ t ↾ ν`, then `s ⊥ t` and `Δ(s,t) = Δ(s, t ↾ ν)` (G3 22.2, U.4). -/
theorem isTreeIncompatible_of_trunc_right {β : Type} {s t : Node.{u} β} {ν : Omega1.{u}}
    (h : IsTreeIncompatible s (t.trunc ν)) :
    IsTreeIncompatible s t ∧ Node.delta s t = Node.delta s (t.trunc ν) := by
  have hΔs := Node.delta_lt_len_left h
  have hΔt := Node.delta_lt_len_right h
  have hiff : ∀ α, α ≤ Node.delta s (t.trunc ν) →
      (α ∈ Node.diff s (t.trunc ν) ↔ α ∈ Node.diff s t) := fun α hα ↦
    mem_diff_iff_of_le le_rfl (Univ.Node.trunc_le t ν) (hα.trans_lt hΔs) (hα.trans_lt hΔt)
  have hmem : Node.delta s (t.trunc ν) ∈ Node.diff s t :=
    (hiff _ le_rfl).mp (Univ.Node.delta_mem_diff h)
  have hmin : Node.diff s t ∩ Iio (Node.delta s (t.trunc ν)) = ∅ := by
    refine eq_empty_of_forall_notMem fun α ⟨hα, hαΔ⟩ ↦ ?_
    exact absurd (Univ.Node.delta_le ((hiff α hαΔ.le).mpr hα)) (not_le.mpr hαΔ)
  exact ⟨Node.isTreeIncompatible_of_mem_diff hmem, Node.delta_eq_of_mem_diff hmem hmin⟩

/-- Elements of `E0` lie in `H(ℵ₂)`. -/
theorem mem_aleph_two_of_mem_E0 {tw : Tower.{u}} {P : ZFSet.{u}} (hP : P ∈ tw.E0) :
    P ∈ H_ (aleph 2) := by
  have h := (tw.mem_E0.mp hP).mem_hereditarilyLt
  rwa [tw.κ₀] at h

/-! ### The witness function `w_refl2` (G3 EL-2) -/

section Refl

variable (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ) (K : Set (Node.{u} Bool))

/-- The relation of `w_refl2` (G3 EL-2): `[E, ⌜ν⌝, ⌜u⌝]` is related to `P0` iff `P0 ∈ E`,
`δ_{P0} = ν` and `P0` rejects `u`. -/
def reflRel (l : List ZFSet.{u}) (P0 : ZFSet.{u}) : Prop :=
  ∃ (E : ZFSet.{u}) (ν : Omega1.{u}) (u : Set (Node.{u} Bool)),
    l = [E, ordCode ν, setCode u] ∧ P0 ∈ E ∧ delta (P0 : Set ZFSet.{u}) = ord1 ν ∧
      Rej T c K u P0

/-- **`w_refl2`** (G3 ledger EL-2, 22.2, 31.4): `(E, ν, u) ↦` some `P0′ ∈ E ∩ H(ℵ₂)` with
`δ_{P0′} = ν` rejecting `u`. -/
noncomputable def skRefl2 : Skolem.{u} :=
  skWit (H_ (aleph 2) : Set ZFSet.{u}) (reflRel T c K)

variable {T c K}

/-- `w_refl2` is bounded at every `H(κ)` with `κ ≥ ℵ₂`, so it may be put into the lists of the
levels `ℵ₂`, `θ₂` and `λ`. -/
theorem closed_skRefl2_hereditarilyLt {κ : Cardinal.{u}} (hκ : aleph 2 ≤ κ) :
    Closed (skRefl2 T c K) (H_ κ : Set ZFSet.{u}) :=
  closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2) hκ

/-- **Reflection (G3 EL-2)**: if `M` is closed under `w_refl2` and `E, ν, u ∈ M`, then a `P0 ∈ E`
with `δ_{P0} = ν` rejecting `u` gives such a `P0′ ∈ M`. -/
theorem exists_refl_of_closed {M : Set ZFSet.{u}} (hM : Closed (skRefl2 T c K) M)
    {E : ZFSet.{u}} (hEM : E ∈ M) {ν : Omega1.{u}} (hνM : ordCode ν ∈ M)
    {u : Set (Node.{u} Bool)} (huM : setCode u ∈ M) {P0 : ZFSet.{u}} (hP0E : P0 ∈ E)
    (hP0H : P0 ∈ H_ (aleph 2)) (hδ : delta (P0 : Set ZFSet.{u}) = ord1 ν)
    (hrej : Rej T c K u P0) :
    ∃ P1 ∈ M, P1 ∈ E ∧ delta (P1 : Set ZFSet.{u}) = ord1 ν ∧ Rej T c K u P1 := by
  have hl : ∀ x ∈ [E, ordCode ν, setCode u], x ∈ M := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨y, hyM, -, E', ν', u', hl', hyE, hyδ, hyrej⟩ :=
    hM.exists_mem_of_exists hl ⟨P0, hP0H, E, ν, u, rfl, hP0E, hδ, hrej⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨rfl, hν, hu⟩ := hl'
  obtain rfl := ordCode_injective hν
  obtain rfl := setCode_injective hu
  exact ⟨y, hyM, hyE, hyδ, hyrej⟩

end Refl

/-! ### Claim 5.23 (G3 22.2) -/

section Claim

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-- **Claim 5.23** (G3 22.2). Let `M` be countable, basic-closed, with G1b's closure properties and
closed under `w_refl2`, let `E ∈ 𝓔 ∩ M`, and let `X ⊆ T` be finite such that no element of
`E ∩ M` rejects `X`. Then no element of `E′ = {P ∈ E : P = ⋃(E ∩ P)}` rejects
`Y = (X \ M) ↾ δ_M`.

If `δ_P > δ_M`, then `Y ⊆ T_{δ_M}` is not rejected by 5.17. If `δ_P ≤ δ_M` and `P` rejects `Y`
via `Z ∈ P` and `t`, then `Z ∈ P0` for some `P0 ∈ E ∩ P`; with `ν = δ_{P0} < δ_P`, `P0` rejects
`Y ↾ ν` via `Z` and `t ↾ ν`; by reflection some `P0′ ∈ E ∩ M` with `δ_{P0′} = ν` rejects
`Y ↾ ν ⊆ X ↾ ν`, hence (5.16) rejects `X`, a contradiction. -/
theorem claim_5_23 (hT : IsStandingTree T) (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h)
    {M : Set ZFSet.{u}} (hMb : IsBasic M) (hMc : M.Countable) (hMT : TClosed T c M)
    (hMr : Closed (skRefl2 T c K) M) {E : ZFSet.{u}} (hE : tw.IsClubE E) (hEM : E ∈ M)
    {X : Set (Node.{u} Bool)} (hX : X.Finite) (hXT : X ⊆ T)
    (hnot : ∀ P ∈ E, P ∈ M → ¬ Rej T c K X P) {P : ZFSet.{u}} (hP : P ∈ clubPrime E) :
    ¬ Rej T c K (yOf X (delta1 M hMc)) P := by
  intro hrej
  obtain ⟨hPE, hPU⟩ := mem_clubPrime.mp hP
  have hPE0 := hE.subset_E0 hPE
  have hPT := tClosed_of_mem_E0 hW hPE0
  have hPc := countable_of_mem_E0 hPE0
  have hPb := isBasic_of_mem_E0 hPE0
  rw [rej_iff hT.aTree hPT hPc] at hrej
  by_cases hδP : delta1 M hMc < delta1 (P : Set ZFSet.{u}) hPc
  · -- `δ_P > δ_M`: 5.17
    refine prop_5_17 hT hc _ (yOf_finite hX _) (fun t ht ↦ ?_) hrej
    rw [TClosed.toTModel_δ, len_of_mem_yOf ht]
    exact hδP
  · rw [not_lt] at hδP
    obtain ⟨Z, hZP, hZT, hZunc, t, htT, htlen, htZ, hdisj⟩ := (mem_IdealP_iff _).mp hrej
    rw [TClosed.toTModel_δ] at htlen
    -- `Z ∈ P0` for some `P0 ∈ E ∩ P`
    have hZP' : setCode Z ∈ P := hZP
    rw [hPU] at hZP'
    obtain ⟨P0, hP0, hZP0⟩ := ZFSet.mem_sUnion.mp hZP'
    obtain ⟨hP0E, hP0P⟩ := ZFSet.mem_inter.mp hP0
    have hP0E0 := hE.subset_E0 hP0E
    have hP0T := tClosed_of_mem_E0 hW hP0E0
    have hP0c := countable_of_mem_E0 hP0E0
    have hνP : delta1 (P0 : Set ZFSet.{u}) hP0c < delta1 (P : Set ZFSet.{u}) hPc := by
      rw [← ord1_lt_ord1, ord1_delta1, ord1_delta1]
      exact hPb.delta_lt_delta_of_mem hPc hP0P hP0c
    have hνt : delta1 (P0 : Set ZFSet.{u}) hP0c ≤ t.len := htlen ▸ hνP.le
    -- `P0` rejects `Y ↾ ν`, via `Z` and `t ↾ ν`
    have hrej0 : Rej T c K (restrictSet (yOf X (delta1 M hMc)) (delta1 (P0 : Set ZFSet.{u}) hP0c))
        P0 := by
      rw [rej_iff hT.aTree hP0T hP0c]
      refine (mem_IdealP_iff _).mpr ⟨Z, hZP0, hZT, hZunc,
        t.trunc (delta1 (P0 : Set ZFSet.{u}) hP0c), hT.aTree.trunc_mem htT _, ?_,
        (lowerClosure Z).lower (Univ.Node.trunc_le t _) htZ, ?_⟩
      · rw [TClosed.toTModel_δ, Univ.Node.len_trunc_of_le hνt]
      · rw [Set.disjoint_left]
        rintro γ ⟨s, hsZ, hst, rfl⟩ hγK
        obtain ⟨hst', hΔ⟩ := isTreeIncompatible_of_trunc_right hst
        have hγν : Node.delta s (t.trunc (delta1 (P0 : Set ZFSet.{u}) hP0c)) <
            delta1 (P0 : Set ZFSet.{u}) hP0c := by
          have := Node.delta_lt_len_right hst
          rwa [Univ.Node.len_trunc_of_le hνt] at this
        have hK : Node.delta s (t.trunc (delta1 (P0 : Set ZFSet.{u}) hP0c)) ∈
            kSet K (yOf X (delta1 M hMc)) := by
          have h' : Node.delta s (t.trunc (delta1 (P0 : Set ZFSet.{u}) hP0c)) ∈
              kSet K (restrictSet (yOf X (delta1 M hMc)) (delta1 (P0 : Set ZFSet.{u}) hP0c)) ∩
                Iio (delta1 (P0 : Set ZFSet.{u}) hP0c) := ⟨hγK, hγν⟩
          rw [kSet_restrictSet_inter_Iio] at h'
          exact h'.1
        exact Set.disjoint_left.mp hdisj ⟨s, hsZ, hst', hΔ⟩ hK
    -- reflect into `M` (EL-2)
    have hνδ : delta1 (P0 : Set ZFSet.{u}) hP0c < delta1 M hMc := hνP.trans_le hδP
    have hνM : ordCode (delta1 (P0 : Set ZFSet.{u}) hP0c) ∈ M :=
      (hMb.ordCode_mem_iff_lt_delta1 hMc).mpr hνδ
    have huM : setCode (restrictSet (yOf X (delta1 M hMc)) (delta1 (P0 : Set ZFSet.{u}) hP0c)) ∈
        M := by
      refine (hMb.setCode_mem_iff_of_finite ((yOf_finite hX _).image _)).mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      have hsT := yOf_subset hT.aTree hXT _ hs
      refine (hMT.nodeCode_mem_iff hT.aTree.countable_level hMc
        (hT.aTree.trunc_mem hsT _)).mpr ?_
      rw [Univ.Node.len_trunc]
      exact (min_le_left _ _).trans_lt hνδ
    obtain ⟨P1, hP1M, hP1E, hP1δ, hrej1⟩ := exists_refl_of_closed hMr hEM hνM huM hP0E
      (mem_aleph_two_of_mem_E0 hP0E0) (ord1_delta1 _ _).symm hrej0
    -- `P0′ = P1` rejects `X`
    have hP1E0 := hE.subset_E0 hP1E
    have hP1T := tClosed_of_mem_E0 hW hP1E0
    have hP1c := countable_of_mem_E0 hP1E0
    have hP1ν : delta1 (P1 : Set ZFSet.{u}) hP1c = delta1 (P0 : Set ZFSet.{u}) hP0c :=
      ord1_injective (by rw [ord1_delta1, hP1δ])
    refine hnot P1 hP1E hP1M ?_
    rw [rej_iff hT.aTree hP1T hP1c] at hrej1 ⊢
    rw [prop_5_16_restrict, TClosed.toTModel_δ, hP1ν]
    refine prop_5_10_subset _ hrej1 (kSet_anti ?_)
    rw [yOf, restrictSet_restrictSet _ hνδ.le]
    exact image_mono (sep_subset _ _)

end Claim

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
