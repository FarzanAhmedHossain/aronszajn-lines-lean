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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.PartA1
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.B7
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Countryman
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Special

/-!
# G1c Part A: Theorem R, `RelCAT(T)` from B7 (§3 A.0–A.4)

G1c Part A, on the ZFSet carrier (`Univ/Carrier/`) and the export B7-G3 of
`Univ/Moore2006B/B7.lean`.

* The witness lists of Part A (G1c §5.3, IO-1): `skA0 T K` at the level `ℵ₂` (Moore's `Y`, A.4
  Step 3, and `Z ∩ cone(v)`, A.4 Step 5(b)); `lamWitA tw T c K` at the level `λ` (`⌜D⌝ ∈ M`,
  A.3 Step 1, and the witness `β ∈ M` of A.3 Step 2). `lamWitA` depends on the tower only through
  `∂H(K)`, so it may be computed from the tower (`exists_tower_b7Lists`).
* `bSet`, `dSet`: the sets `B_β` and `D` of A.3 Step 1; `isDense_dSet`.
* `exists_antichain_of_b7`: **Theorem R at a tower** (A.2–A.4): Case (i) by canonical properness
  of `∂H(K)` (B7-i), the ground-model density argument (Steps 1–3), PFA for `∂H(K)` (B7-ii,
  Step 4) and the read-off (Step 5); Case (ii) by the club `E_{Z0} ∈ 𝓔 ∩ N_M` (B7-iii) and
  `exists_antichain_caseII` (`PartA1`).
* `relCat_of_phiPFA`, `relCat_cohTree`: **Theorem R** (PFA, K5).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set Cardinal Moore2006 Moore2006B Carrier Forcing
open scoped ZFSet

/-! ### Countable parts of trees -/

/-- `T_{<δ}` is countable for an A-tree `T`. -/
theorem countable_sep_len_lt {β : Type} {T : Set (Node.{u} β)} (hT : IsATree T)
    (δ : Omega1.{u}) : {s ∈ T | s.len < δ}.Countable := by
  have hsub : {s ∈ T | s.len < δ} ⊆ ⋃ α ∈ Iio δ, level T α := fun s hs ↦
    mem_biUnion (x := s.len) hs.2 ⟨hs.1, rfl⟩
  exact ((Omega1.countable_Iio δ).biUnion fun α _ ↦ hT.countable_level α).mono hsub

/-! ### The `ℵ₂`-level witnesses (A.4 Steps 3 and 5(b)) -/

section List0

variable (T K : Set (Node.{u} Bool))

/-- **The `ℵ₂`-list of G1c Part A** (G1c §5.3, IO-1): `Z ↦ Y(Z ∩ T)` (Moore's `Y`, A.4 Step 3)
and `(Z, v) ↦ {z ∈ Z ∩ T : v ≤ z}` (`Z_β = Z ∩ cone(t ↾ β)`, A.4 Step 5(b)). `T` and `K` are
fixed parameters. -/
noncomputable def skA0 : Skolem.{u} :=
  skMap setCode setCode (fun Z ↦ yMoore K (Z ∩ T)) ⊔
    skMap2 setCode nodeCode setCode (fun Z (v : Node.{u} Bool) ↦ {z ∈ Z ∩ T | v ≤ z})

variable {T K}

/-- `skA0` is bounded at every `H(κ)` with `κ ≥ ℵ₂`, for a tree `T` with countable levels. -/
theorem closed_skA0 (hT : IsATree T) {κ : Cardinal.{u}} (h2 : aleph 2 ≤ κ) :
    Closed (skA0 T K) (H_ κ : Set ZFSet.{u}) := by
  have hTc : #T ≤ ℵ₁ := card_le_aleph_one_of_countable_level hT.countable_level
  have hset : ∀ Z ⊆ T, setCode Z ∈ H_ κ := fun Z hZ ↦
    setCode_mem_hereditarilyLt h2 ((mk_le_mk_of_subset hZ).trans hTc)
  have h0 : (∅ : ZFSet.{u}) ∈ (H_ κ : Set ZFSet.{u}) :=
    ZFSet.empty_mem_hereditarilyLt ((aleph0_le_aleph 2).trans h2)
  refine closed_sup.mpr ⟨closed_skMap_of h0 fun Z ↦ hset _ ?_, closed_skMap2_of h0 fun Z v ↦
    hset _ fun z hz ↦ hz.1.2⟩
  exact (yMoore_subset_meets K _).trans
    (meets_subset_of_isLowerSet hT.isLowerSet inter_subset_right)

end List0

/-! ### The sets `B_β` and `D` (A.3 Step 1) and the `λ`-level witnesses -/

section ListLam

variable (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
  (K : Set (Node.{u} Bool))

/-- **`B_β`** (G1c §3 A.3 Step 1): the conditions `r ∈ ∂H(K)` such that `X_{r′} ∩ ↓Z0 ⊆ T_{<β}`
for every `r′ ≤ r`. -/
def bSet (Z0 : Set (Node.{u} Bool)) (η : Omega1.{u}) : Set (PHK tw T c K) :=
  {r | ∀ r' ≤ r, ∀ s ∈ r'.X, s ∈ lowerClosure Z0 → s.len < η}

/-- **`D`** (G1c §3 A.3 Step 1): `D = ⋃_β B_β ∪ {r : no r′ ≤ r lies in any B_β}`. -/
def dSet (Z0 : Set (Node.{u} Bool)) : Set (PHK tw T c K) :=
  {r | ∃ η, r ∈ bSet tw T c K Z0 η} ∪ {r | ∀ r' ≤ r, ∀ η, r' ∉ bSet tw T c K Z0 η}

/-- `D` is dense (A.3 Step 1). -/
theorem isDense_dSet (Z0 : Set (Node.{u} Bool)) : IsDense (dSet tw T c K Z0) := fun r ↦ by
  by_cases h : ∃ r' ≤ r, ∃ η, r' ∈ bSet tw T c K Z0 η
  · obtain ⟨r', hr', η, hη⟩ := h
    exact ⟨r', hr', Or.inl ⟨η, hη⟩⟩
  · exact ⟨r, le_rfl, Or.inr fun r' hr' η hη ↦ h ⟨r', hr', η, hη⟩⟩

/-- The formula for `⌜D⌝` (A.3 Step 1: "`D ∈ M`"): `y = ⌜D(Z0)⌝` for the `Z0` coded by the list. -/
def dRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ Z0 : Set (Node.{u} Bool), l = [setCode Z0] ∧ y = encCode SCond.code (dSet tw T c K Z0)

/-- The formula for the witness `β` of A.3 Step 2: `y = ⌜β⌝` for some `β` with `r ∈ B_β`. -/
def etaRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (Z0 : Set (Node.{u} Bool)) (r : PHK tw T c K) (η : Omega1.{u}),
    l = [setCode Z0, r.code] ∧ y = ordCode η ∧ r ∈ bSet tw T c K Z0 η

/-- **The `λ`-list of G1c Part A** (G1c §5.3, IO-1): the witness functions of `dRel` and
`etaRel` in `H(λ)`. It depends on the tower only through `∂H(K)`. -/
noncomputable def lamWitA : Skolem.{u} :=
  skWit (H_ lam) (dRel tw T c K) ⊔ skWit (H_ lam) (etaRel tw T c K)

variable {tw T c K}

/-- `lamWitA` is bounded at `H(λ)`. -/
theorem closed_lamWitA_lam : Closed (lamWitA tw T c K) (H_ lam : Set ZFSet.{u}) :=
  closed_sup.mpr
    ⟨closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2 |>.trans Tower.aleph_two_le_lam) le_rfl,
      closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2 |>.trans Tower.aleph_two_le_lam) le_rfl⟩

/-- **A.3 Step 1, `D ∈ M`**: if `M` is closed under `lamWitA` and `⌜Z0⌝ ∈ M`, then `⌜D⌝ ∈ M`. -/
theorem encCode_dSet_mem {M : Set ZFSet.{u}} (hM : Closed (lamWitA tw T c K) M)
    {Z0 : Set (Node.{u} Bool)} (hZ0 : setCode Z0 ∈ M) :
    encCode SCond.code (dSet tw T c K Z0) ∈ M := by
  obtain ⟨y, hyM, -, Z0', hl, rfl⟩ := (closed_sup.mp hM).1.exists_mem_of_exists
    (l := [setCode Z0]) (by simpa using hZ0) ⟨_, encCode_mem_lam _, Z0, rfl, rfl⟩
  rwa [← setCode_injective (List.singleton_injective hl)] at hyM

/-- **A.3 Step 2, the witness `β ∈ M`**: if `M` is closed under `lamWitA`, `⌜Z0⌝, ⌜r⌝ ∈ M` and
`r ∈ B_β` for some `β`, then `r ∈ B_β` for some `β` with `⌜β⌝ ∈ M`. -/
theorem exists_bSet_mem {M : Set ZFSet.{u}} (hM : Closed (lamWitA tw T c K) M)
    {Z0 : Set (Node.{u} Bool)} (hZ0 : setCode Z0 ∈ M) {r : PHK tw T c K} (hr : r.code ∈ M)
    {η : Omega1.{u}} (hη : r ∈ bSet tw T c K Z0 η) :
    ∃ η', ordCode η' ∈ M ∧ r ∈ bSet tw T c K Z0 η' := by
  have hl : ∀ x ∈ [setCode Z0, r.code], x ∈ M := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hZ0
    · exact hr
  have hlam : ordCode η ∈ H_ (lam : Cardinal.{u}) := ZFSet.hereditarilyLt_mono
    ((aleph_lt_aleph.mpr one_lt_two).le.trans Tower.aleph_two_le_lam) (ordCode_mem_aleph_one η)
  obtain ⟨y, hyM, -, Z0', r', η', hl', rfl, hη'⟩ :=
    (closed_sup.mp hM).2.exists_mem_of_exists hl ⟨_, hlam, Z0, r, η, rfl, rfl, hη⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨h1, h2⟩ := hl'
  rw [← setCode_injective h1, ← SCond.code_injective h2] at hη'
  exact ⟨η', hyM, hη'⟩

end ListLam

/-! ### Case (i): the read-off (A.3 Step 5) -/

section ReadOff

variable {T K : Set (Node.{u} Bool)}

/-- **A.3 Step 5 (read-off)**. Let `G` be a filter of side-condition conditions whose node sets
`X_q` satisfy `X_q ⊆ T` and `∧(X_q) ⊆ K`, and which meets `D_α` for every `α < ω₁`. Then
`W = (⋃_{q ∈ G} X_q) ∩ ↓Z0` is an uncountable subset of `T ∩ ↓Z0` with `∧(W) ⊆ K`. -/
theorem exists_readOff {SM : ZFSet.{u}} {adm : Set (Node.{u} Bool) → Prop}
    {passes : Set (Node.{u} Bool) → ZFSet.{u} → Prop} (hadm : ∀ X, adm X → X ⊆ T ∧ meets X ⊆ K)
    (G : Order.PFilter (SCond Bool SM adm passes)) {Z0 : Set (Node.{u} Bool)}
    (hG : ∀ α : Omega1.{u}, ∃ q ∈ G, ∃ s ∈ q.X, s ∈ lowerClosure Z0 ∧ α ≤ s.len) :
    ∃ W ⊆ T, W ⊆ lowerClosure Z0 ∧ ¬ W.Countable ∧ meets W ⊆ K := by
  refine ⟨{s | (∃ q ∈ G, s ∈ q.X) ∧ s ∈ lowerClosure Z0}, ?_, fun s hs ↦ hs.2, fun hc ↦ ?_, ?_⟩
  · rintro s ⟨⟨q, -, hs⟩, -⟩
    exact (hadm _ q.adm_X).1 hs
  · obtain ⟨α, hα⟩ := Omega1.exists_gt_of_countable (hc.image fun s ↦ s.len)
    obtain ⟨q, hq, s, hs, hsZ, hαs⟩ := hG α
    exact absurd (hα _ ⟨s, ⟨⟨q, hq, hs⟩, hsZ⟩, rfl⟩) (not_lt.mpr hαs)
  · rintro _ ⟨s, ⟨⟨q, hq, hs⟩, -⟩, s', ⟨⟨q', hq', hs'⟩, -⟩, hss', rfl⟩
    obtain ⟨r, -, hrq, hrq'⟩ := G.directed _ hq _ hq'
    exact (hadm _ r.adm_X).2 ⟨s, hrq.1 hs, s', hrq'.1 hs', hss', rfl⟩

end ReadOff

/-! ### Theorem R at a tower (A.2–A.4) -/

section TheoremR

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {K : Set (Node.{u} Bool)}

/-- `∧({t}) = ∅`. -/
theorem meets_singleton (t : Node.{u} Bool) : meets ({t} : Set (Node.{u} Bool)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨s, hs, s', hs', hss', -⟩
  rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp hs'] at hss'
  exact hss'.1 le_rfl

/-- **G1c Theorem R at a tower** (§3 A.2–A.4). Let `T` be a standing tree specialized by `c`, `K`
any set of nodes, and `tw` a tower at which Theorem B7-G3 holds and whose lists contain the lists
of Part A (`skA0 T K` at `ℵ₂`, `lamWitA tw T c K` at `λ`). Under PFA, every uncountable `Z0 ⊆ T`
contains an uncountable antichain `X` with `∧(X) ⊆ K` or `∧(X) ∩ K = ∅`. -/
theorem exists_antichain_of_b7 (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {tw : Tower.{u}} (hB : B7G3 tw T c K)
    (h0 : skA0 T K ≤ tw.L₀.h) (hlam : lamWitA tw T c K ≤ tw.Llam.h)
    {Z0 : Set (Node.{u} Bool)} (hZ0T : Z0 ⊆ T) (hZ0 : ¬ Z0.Countable) :
    ∃ X ⊆ Z0, ¬ X.Countable ∧ IsAntichain (· ≤ ·) X ∧ (meets X ⊆ K ∨ Disjoint (meets X) K) := by
  have hTc : #T ≤ ℵ₁ := card_le_aleph_one_of_countable_level hT.aTree.countable_level
  have hZ0c : #Z0 ≤ ℵ₁ := (mk_le_mk_of_subset hZ0T).trans hTc
  have hspec : IsSpecialTree T := isSpecialTree_iff_exists_isSpecializing.mpr ⟨c, hc⟩
  -- A.2: the model `M`, `t = z0 ↾ δ_M` and `N = N_M`
  obtain ⟨M, hZ0M, hM⟩ := hB.exists_isModel_mem _
    (setCode_mem_hereditarilyLt Tower.aleph_two_le_lam hZ0c)
  obtain ⟨hMc, hMS, hMcl⟩ := tw.isModel_iff.mp hM
  obtain ⟨z0, hz0, hδz0⟩ : ∃ z0 ∈ Z0, delta1 (M : Set ZFSet.{u}) hMc ≤ z0.len := by
    by_contra! h
    refine hZ0 ((countable_sep_len_lt hT.aTree (delta1 (M : Set ZFSet.{u}) hMc)).mono ?_)
    intro z hz
    exact ⟨hZ0T hz, h z hz⟩
  have htT : z0.trunc (delta1 (M : Set ZFSet.{u}) hMc) ∈ T := hT.aTree.trunc_mem (hZ0T hz0) _
  have htlen : (z0.trunc (delta1 (M : Set ZFSet.{u}) hMc)).len = delta1 (M : Set ZFSet.{u}) hMc :=
    Node.len_trunc_of_le hδz0
  have htZ0 : z0.trunc (delta1 (M : Set ZFSet.{u}) hMc) ∈ lowerClosure Z0 :=
    ⟨z0, hz0, Node.trunc_le z0 _⟩
  have hN : M ∩ H_ theta1 ∈ tw.SM := hB.inter_theta1_mem_SM M hM
  by_cases hpass : Passes tw T c K {z0.trunc (delta1 (M : Set ZFSet.{u}) hMc)} (M ∩ H_ theta1)
  · -- A.3 Case (i): `p = ({t}, {N_M}) ∈ ∂H(K)`
    let p : PHK tw T c K :=
      { X := {z0.trunc (delta1 (M : Set ZFSet.{u}) hMc)}
        Ns := {M ∩ H_ theta1}
        finite_X := finite_singleton _
        finite_Ns := finite_singleton _
        adm_X := ⟨singleton_subset_iff.mpr htT, by rw [meets_singleton]; exact empty_subset _⟩
        mem_SM := fun N' hN' ↦ (mem_singleton_iff.mp hN') ▸ hN
        isEpsChain := IsChain.singleton
        passes_X := fun N' hN' ↦ (mem_singleton_iff.mp hN') ▸ hpass }
    have hgen : IsMGeneric (SCond.code : PHK tw T c K → ZFSet.{u}) M p :=
      hB.can_PHK M hMc hMS hMcl p (mem_singleton _)
    have hMA : Closed (lamWitA tw T c K) (M : Set ZFSet.{u}) := hMcl.anti hlam
    have hDM := encCode_dSet_mem hMA hZ0M
    -- Step 2: no `q ≤ p` lies in any `B_β`
    have hstep2 : ∀ q ≤ p, ∀ η, q ∉ bSet tw T c K Z0 η := by
      intro q hqp η hq
      obtain ⟨r, ⟨hrD, hrM⟩, r'', hr''q, hr''r⟩ :=
        hgen _ (isDense_dSet tw T c K Z0) hDM q hqp
      have htr'' : z0.trunc (delta1 (M : Set ZFSet.{u}) hMc) ∈ r''.X :=
        (hr''q.trans hqp).1 (mem_singleton _)
      rcases hrD with ⟨η', hη'⟩ | hno
      · obtain ⟨η'', hη''M, hη''⟩ := exists_bSet_mem hMA hZ0M hrM hη'
        have hlt : η'' < delta1 (M : Set ZFSet.{u}) hMc :=
          (hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mp hη''M
        have h := hη'' r'' hr''r _ htr'' htZ0
        rw [htlen] at h
        exact absurd h (not_lt.mpr hlt.le)
      · exact hno r'' hr''r η fun r' hr' ↦ hq r' (hr'.trans hr''q)
    -- Step 3: the sets `D_α` are dense below `p`
    let Dα : Omega1.{u} → Set (PHK tw T c K) :=
      fun α ↦ {q | ∃ s ∈ q.X, s ∈ lowerClosure Z0 ∧ α ≤ s.len}
    have hdense : ∀ D ∈ range Dα, IsDenseBelow p D := by
      rintro _ ⟨α, rfl⟩ q hqp
      have h := hstep2 q hqp α
      simp only [bSet, mem_ofPred_eq, not_forall, not_lt] at h
      obtain ⟨r', hr'q, s, hs, hsZ, hαs⟩ := h
      exact ⟨r', hr'q, s, hs, hsZ, hαs⟩
    -- Step 4: PFA for `∂H(K)` (B7-ii)
    have hcard : #(range Dα) ≤ aleph 1 := by
      have h := mk_range_le_lift (f := Dα)
      simpa [mk_omega1] using h
    have := hB.isProper_PHK
    obtain ⟨G, -, hG⟩ := exists_generic_mem_of_small hpfa p (range Dα) hdense hcard
    -- Step 5: read-off, and Step 6: Corollary A3
    obtain ⟨W, hWT, hWZ, hW, hWK⟩ := exists_readOff (T := T) (K := K) (fun _ h ↦ h) G
      fun α ↦ by
        obtain ⟨q, hqD, hqG⟩ := hG _ ⟨α, rfl⟩
        obtain ⟨s, hs, hsZ, hαs⟩ := hqD
        exact ⟨q, hqG, s, hs, hsZ, hαs⟩
    obtain ⟨X, hXZ, hX, hXa, hXW⟩ := exists_antichain_meets_subset hspec hWT hWZ hW
    exact ⟨X, hXZ, hX, hXa, Or.inl (hXW.trans hWK)⟩
  · -- A.4 Case (ii): `{t}` fails at `N_M`
    have hx : setCode Z0 ∈ H_ (aleph 2) := setCode_mem_hereditarilyLt le_rfl hZ0c
    obtain ⟨hEclub, hEN⟩ := hB.clubAbove_mem _ hx M hM hZ0M
    obtain ⟨P, hPE, hPN, hrej⟩ : ∃ P ∈ clubAbove tw.E0 (setCode Z0), P ∈ M ∩ H_ theta1 ∧
        Rej T c K {z0.trunc (delta1 (M : Set ZFSet.{u}) hMc)} P := by
      by_contra! h
      exact hpass ⟨_, hEclub, hEN, h⟩
    obtain ⟨hPE0, hZ0P⟩ := mem_clubAbove.mp hPE
    obtain ⟨hT', hP, hPc, hrej'⟩ := hrej
    have hPcl : Closed (skA0 T K) (P : Set ZFSet.{u}) := ((tw.mem_E0.mp hPE0).closed).anti h0
    have hY : ∀ Z ∈ (hP.toTModel hT' hPc).sets, Z ⊆ T →
        yMoore K Z ∈ (hP.toTModel hT' hPc).sets := fun Z hZ hZT ↦ by
      have h := (closed_sup.mp hPcl).1.skMap_mem setCode_injective hZ
      rwa [inter_eq_left.mpr hZT] at h
    have hcone : ∀ Z ∈ (hP.toTModel hT' hPc).sets, Z ⊆ T → ∀ v ∈ T,
        v.len < (hP.toTModel hT' hPc).δ → {z ∈ Z | v ≤ z} ∈ (hP.toTModel hT' hPc).sets := by
      intro Z hZ hZT v hv hvδ
      rw [hP.toTModel_δ] at hvδ
      have hvP : nodeCode v ∈ P :=
        (hP.nodeCode_mem_iff hT'.countable_level hPc hv).mpr hvδ
      have h := (closed_sup.mp hPcl).2.skMap2_mem setCode_injective nodeCode_injective hZ hvP
      rwa [inter_eq_left.mpr hZT] at h
    have hδt : (hP.toTModel hT' hPc).δ < (z0.trunc (delta1 (M : Set ZFSet.{u}) hMc)).len := by
      rw [hP.toTModel_δ, htlen, ← ord1_lt_ord1, ord1_delta1, ord1_delta1,
        ← delta_inter_theta1 hM]
      exact hB.delta_lt_of_mem_E0 _ hN P hPE0 hPN
    obtain ⟨X, hXZ, hX, hXa, hXK⟩ :=
      exists_antichain_caseII hT hc _ hY hcone hZ0P hZ0T htT htZ0 hδt hrej'
    exact ⟨X, hXZ, hX, hXa, Or.inr hXK⟩

end TheoremR

/-! ### Theorem R -/

/-- **G1c Theorem R** (Part A; blueprint B10): under PFA (and K5, `PhiPFA`), `RelCAT(T)` holds for
every standing tree `T` specialized by some `c`. The tower comes from `exists_tower_b7Lists` (G3)
with the lists of Part A added (G1c IO-1, IO-4), with `W⃗ = W⃗(T, K)` from K5 (`wVec`); Theorem
B7-G3 holds at it (`b7G3`), and `exists_antichain_of_b7` applies. -/
theorem relCat_of_phiPFA (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u})
    {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} (hT : IsStandingTree T)
    (hc : IsSpecializing T c) : RelCAT T := by
  intro K Z0 _ hZ0T hZ0
  obtain ⟨tw, hBL, h0, -, hlam⟩ := exists_tower_b7Lists hT.aTree c K (wVec hK hpfa hT.aTree K)
    (skA0 T K) ⊥ (closed_skA0 hT.aTree le_rfl) (closed_skA0 hT.aTree Tower.aleph_two_le_theta2)
    (closed_skA0 hT.aTree Tower.aleph_two_le_lam) (fun _ _ _ hy ↦ absurd hy (by simp))
    (fun _ _ _ hy ↦ absurd hy (by simp)) (fun tw ↦ lamWitA tw T c K)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) (fun _ ↦ closed_lamWitA_lam)
  exact exists_antichain_of_b7 hpfa hT hc (b7G3 hpfa hT hc hBL) h0 hlam hZ0T hZ0

/-- **G1c Theorem R for `T = cohTree`** (Part A): under PFA (and K5), `RelCAT(cohTree)`. The
standing hypotheses (H1)–(H4) are GB1b Theorem 1 (`isStandingTree_cohTree`), and (H5) holds under
PFA (G1a Theorem B, `ClubIso.isSpecialTree_of_pfa`; GB1b Corollary 4). -/
theorem relCat_cohTree (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u}) :
    RelCAT cohTree.{u} := by
  obtain ⟨c, hc⟩ := exists_isSpecializing_cohTree
    (fun hPFA _ hS ↦ ClubIso.isSpecialTree_of_pfa hPFA hS) hpfa
  exact relCat_of_phiPFA hK hpfa isStandingTree_cohTree hc

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
