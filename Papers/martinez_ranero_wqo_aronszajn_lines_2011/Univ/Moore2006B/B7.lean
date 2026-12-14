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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma524
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Tower522
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.PhiPFA

/-!
# Theorem B7-G3 (G3 §1.5)

* `B7Lists tw T c K W`: the witness lists of G3 (ledger §3.7, §5.1–§5.2) are in the tower `tw`.
* `isCanonicallyProper_PK` (B7-i for `∂(K)`, Lemmas 5.24⁺ and 5.31′) and
  `isCanonicallyProper_PHK` (B7-i for `∂H(K)`, Theorem 5.22′).
* `exists_master` (B7-ii, the master conditions `(X_p, N_p ∪ {N_M})`, Cor. C steps 3–4).
* `B7G3 tw T c K`: Theorem B7-G3 at the tower `tw`, i.e. (B7-i), (B7-ii) and the facts (B7-iii)
  of §3.0 (Z4(a), (b), (d), (e), Löwenheim–Skolem, `E_x ∈ 𝓔 ∩ N_M`).
* `b7G3`: every tower containing the lists of G3 for some K5 witness sequence `W⃗` satisfies
  `B7G3` (PFA).
* `exists_tower_b7Lists`: such towers exist, also with further lists of a consumer
  (G1c IO-1, IO-4).
* `theorem_B7_G3`: **Theorem B7-G3 (PFA)** with `W⃗ = W⃗(T, K)` from K5 (`phiPFA`, `Univ/KGate/`).

As in the rest of `Univ/Moore2006B/`, `𝔐` is the family of countable `M ⊆ H(λ)` closed under the
`λ`-list of the tower (`tw.Llam.IsModel M`, G3 §5.1–§5.2), and `N_M = M ∩ H(θ₁)`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-! ### The witness lists of G3 -/

/-- **The witness lists of G3 in a tower** (G3 ledger §3.7, §5.1–§5.2), for a K5 witness sequence
`W` (G3 §1.2, U.0(d)):
* the `ℵ₂`-list contains G1b's `tWit T c`, the K5 list `kWit T K W` (Lemma U) and `w_{Z0}` (32.9);
* the `θ₂`-list contains `w_refl2` (EL-2) and `w_ns` (24.5);
* the `λ`-list contains the witnesses of Theorem 5.22′ (EL-2, EL-4, EL-6) and of Lemma 5.24⁺
  (EL-7–EL-12). -/
structure B7Lists (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) (W : ∀ m : ℕ, KWit T K m) : Prop where
  /-- `tWit T c` and `kWit T K W` are in the `ℵ₂`-list. -/
  adequate : Adequate tw T c K W
  /-- `w_{Z0}` (G3 32.9) is in the `ℵ₂`-list. -/
  skZ0_le : skZ0 ≤ tw.L₀.h
  /-- `w_refl2` (G3 EL-2) is in the `θ₂`-list. -/
  skRefl2_le : skRefl2 T c K ≤ tw.L₂.h
  /-- `w_ns` (G3 24.5) is in the `θ₂`-list. -/
  skNs_le : skNs ≤ tw.L₂.h
  /-- The `λ`-witnesses of Theorem 5.22′ are in the `λ`-list. -/
  lamWit522_le : lamWit522 tw T c K ≤ tw.Llam.h
  /-- The `λ`-witnesses of Lemma 5.24⁺ are in the `λ`-list. -/
  lamWit524_le : lamWit524 tw T c K ≤ tw.Llam.h

/-! ### (B7-i) and (B7-ii) -/

/-- **(B7-i) for `∂(K)`** (G3 §1.5; proof: Lemma 5.24⁺ (§3.5) and Lemma 5.31′ (§3.6), with
Lemma U (§3.1) and MA_ℵ₁): under PFA, `∂(K)` is canonically proper (Def 5.19′). If it were not,
Lemma 5.24⁺ would give `A, B, Y` as in `Lemma524Data`, which Lemma 5.31′ refutes. -/
theorem isCanonicallyProper_PK (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {W : ∀ m : ℕ, KWit T K m} (hB : B7Lists tw T c K W) :
    IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h (H_ lam)
      theta1 := by
  by_contra hncan
  obtain ⟨A, B, YA, YB, hD⟩ :=
    lemma_5_24_plus hB.adequate hT hc hB.skNs_le hB.lamWit524_le hncan
  exact lemma_5_31' hpfa hB.adequate hB.skZ0_le hB.skRefl2_le hT hc hD.toBadData

/-- **(B7-i) for `∂H(K)`** (G3 §1.5; proof: Theorem 5.22′, §3.4, from (B7-i) for `∂(K)` and one
PFA filter). -/
theorem isCanonicallyProper_PHK (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {W : ∀ m : ℕ, KWit T K m} (hB : B7Lists tw T c K W) :
    IsCanonicallyProper (SCond.code : PHK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h (H_ lam)
      theta1 :=
  thm_5_22' hpfa hT hc hB.adequate.tWit_le hB.lamWit522_le (isCanonicallyProper_PK hpfa hT hc hB)

/-- **(B7-ii), the master conditions** (G3 §1.5, Cor. C steps 3–4, §3.3): for `M ∈ 𝔐` and a
condition `p ∈ M` of `∂(K)` or `∂H(K)`, the pair `q = (X_p, N_p ∪ {N_M})` is a condition below `p`
(Z4(d), Z4(f), and `X_p` passes at `N_M` by Cor. C step 3), and it is `(M, ·)`-generic by
canonical properness. -/
theorem exists_master {adm : Set (Node.{u} Bool) → Prop} (hadm : ∀ X, adm X → X ⊆ T)
    (hT : IsStandingTree T) (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h)
    (hcan : IsCanonicallyProper
      (SCond.code : SCond Bool tw.SM adm (Passes tw T c K) → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1)
    {M : ZFSet.{u}} (hM : tw.Llam.IsModel M) (p : SCond Bool tw.SM adm (Passes tw T c K))
    (hp : p.code ∈ M) :
    ∃ q ≤ p, q.X = p.X ∧ q.Ns = insert (M ∩ H_ theta1) p.Ns ∧
      IsMGeneric (SCond.code : SCond Bool tw.SM adm (Passes tw T c K) → ZFSet.{u}) M q := by
  have hmem : ∀ N ∈ p.Ns, N ∈ M ∩ H_ theta1 := fun N hN ↦
    tw.mem_inter_theta1_of_code_mem (tw.closed₂_of_isModel hM) hp hN
  obtain ⟨hMc, hMS, hMh⟩ := tw.isModel_iff.mp hM
  exact ⟨p.addTop (M ∩ H_ theta1) (tw.inter_theta1_mem_SM hM) hmem
    (passes_of_code_mem hadm hT hc hW hM p hp), SCond.addTop_le .., rfl, rfl,
    hcan M hMc hMS hMh _ (SCond.mem_addTop_Ns ..)⟩

/-! ### Theorem B7-G3 -/

/-- **Theorem B7-G3** (G3 §1.5) at the tower `tw`: (B7-i), (B7-ii) and (B7-iii). Here `𝔐` is
`{M | tw.Llam.IsModel M}`, `N_M = M ∩ H(θ₁)`, `SM = tw.SM`, `E0 = tw.E0`, `𝓔 = {E | tw.IsClubE E}`.
The parameters `∂(K)`, `∂H(K)`, `T`, `K`, `W⃗` of G3 §1.3 enter through the witness lists
(`B7Lists`; G1c IO-1). -/
structure B7G3 (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) : Prop where
  /-- **(B7-i)** `∂(K)` is canonically proper (Def 5.19′): for `M ∈ 𝔐` and `p ∈ ∂(K)` with
  `N_M ∈ N_p`, `p` is `(M, ∂(K))`-generic. -/
  can_PK : IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
    (H_ lam) theta1
  /-- **(B7-i)** `∂H(K)` is canonically proper (Def 5.19′). -/
  can_PHK : IsCanonicallyProper (SCond.code : PHK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
    (H_ lam) theta1
  /-- **(B7-ii)** `∂(K)` is proper. -/
  isProper_PK : Forcing.IsProper (PK tw T c K)
  /-- **(B7-ii)** `∂H(K)` is proper. -/
  isProper_PHK : Forcing.IsProper (PHK tw T c K)
  /-- **(B7-ii)**, master conditions for `∂(K)`: for `M ∈ 𝔐` and `p ∈ ∂(K) ∩ M`,
  `q = (X_p, N_p ∪ {N_M})` is an `(M, ∂(K))`-generic condition below `p`. -/
  master_PK : ∀ M : ZFSet.{u}, tw.Llam.IsModel M → ∀ p : PK tw T c K, p.code ∈ M →
    ∃ q ≤ p, q.X = p.X ∧ q.Ns = insert (M ∩ H_ theta1) p.Ns ∧
      IsMGeneric (SCond.code : PK tw T c K → ZFSet.{u}) M q
  /-- **(B7-ii)**, master conditions for `∂H(K)`. -/
  master_PHK : ∀ M : ZFSet.{u}, tw.Llam.IsModel M → ∀ p : PHK tw T c K, p.code ∈ M →
    ∃ q ≤ p, q.X = p.X ∧ q.Ns = insert (M ∩ H_ theta1) p.Ns ∧
      IsMGeneric (SCond.code : PHK tw T c K → ZFSet.{u}) M q
  /-- **(B7-iii)**, Z4(a): members of `𝔐` are basic-closed (countable elements are subsets,
  finite subsets are elements). -/
  isBasic_of_isModel : ∀ M : ZFSet.{u}, tw.Llam.IsModel M → IsBasic (M : Set ZFSet.{u})
  /-- **(B7-iii)**, Z4(a) for `T`: `T_{<δ_M} ⊆ M`, and nodes of `T` in `M` have height `< δ_M`. -/
  nodeCode_mem_iff_of_isModel : ∀ M : ZFSet.{u}, ∀ hM : tw.Llam.IsModel M, ∀ t ∈ T,
    nodeCode t ∈ M ↔ t.len < delta1 (M : Set ZFSet.{u}) hM.countable
  /-- **(B7-iii)**, Z4(b): side models are basic-closed. -/
  isBasic_of_mem_SM : ∀ N ∈ tw.SM, IsBasic (N : Set ZFSet.{u})
  /-- **(B7-iii)**, Z4(b) for `T`: `T_{<δ_N} ⊆ N` and `T ∩ N ⊆ T_{<δ_N}`. -/
  nodeCode_mem_iff_of_mem_SM : ∀ N : ZFSet.{u}, ∀ hN : N ∈ tw.SM, ∀ t ∈ T,
    nodeCode t ∈ N ↔ t.len < delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)
  /-- **(B7-iii)**, Z4(b): `N ∩ H(ℵ₂) ∈ E0`. -/
  inter_aleph_two_mem_E0 : ∀ N ∈ tw.SM, N ∩ H_ (aleph 2) ∈ tw.E0
  /-- **(B7-iii)**, Z4(b): `P ∈ E0 ∩ N ⇒ P ⊆ N`. -/
  subset_of_mem_E0 : ∀ N ∈ tw.SM, ∀ P ∈ tw.E0, P ∈ N → P ⊆ N
  /-- **(B7-iii)**, Z4(b) (G1c IO-3): `P ∈ E0 ∩ N ⇒ δ_P < δ_N`. -/
  delta_lt_of_mem_E0 : ∀ N ∈ tw.SM, ∀ P ∈ tw.E0, P ∈ N →
    delta (P : Set ZFSet.{u}) < delta (N : Set ZFSet.{u})
  /-- **(B7-iii)**, Z4(d): `M ∩ H(θ₂)` is a model of the level `θ₂` ("`M ∩ H(θ₂) ≺ H(θ₂)`"). -/
  isModel_inter_theta2 : ∀ M : ZFSet.{u}, tw.Llam.IsModel M → tw.L₂.IsModel (M ∩ H_ theta2)
  /-- **(B7-iii)**, Z4(d) (G1c IO-2): `N_M ∈ SM`. -/
  inter_theta1_mem_SM : ∀ M : ZFSet.{u}, tw.Llam.IsModel M → M ∩ H_ theta1 ∈ tw.SM
  /-- **(B7-iii)**, Z4(e): `∂(K) ⊆ H(θ₁)` (on codes). -/
  code_mem_theta1_PK : ∀ p : PK tw T c K, p.code ∈ H_ theta1
  /-- **(B7-iii)**, Z4(e): `∂H(K) ⊆ H(θ₁)` (on codes). -/
  code_mem_theta1_PHK : ∀ p : PHK tw T c K, p.code ∈ H_ theta1
  /-- **(B7-iii)**, Z4(e): clubs in `[H(ℵ₂)]^ℵ₀` lie in `H(θ₁)`. -/
  mem_theta1_of_isZFClub : ∀ C : ZFSet.{u}, IsZFClub (H_ (aleph 2)) C → C ∈ H_ theta1
  /-- **(B7-iii)**, Z4(e): a set of members of `SM` lies in `H(θ₂)`. -/
  mem_theta2_of_subset_SM : ∀ A : ZFSet.{u}, A ⊆ tw.SM → A ∈ H_ theta2
  /-- **(B7-iii)**, Z4(e): clubs in `[H(θ₂)]^ℵ₀` lie in `H(λ)`. -/
  mem_lam_of_isZFClub : ∀ C : ZFSet.{u}, IsZFClub (H_ theta2) C → C ∈ H_ lam
  /-- **(B7-iii)**, Löwenheim–Skolem: every `x ∈ H(λ)` lies in some `M ∈ 𝔐`. -/
  exists_isModel_mem : ∀ x ∈ H_ lam, ∃ M : ZFSet.{u}, x ∈ M ∧ tw.Llam.IsModel M
  /-- **(B7-iii)**: for `x ∈ H(ℵ₂)` and `M ∈ 𝔐` with `x ∈ M`, the club
  `E_x = {P ∈ E0 : x ∈ P}` lies in `𝓔 ∩ N_M`. -/
  clubAbove_mem : ∀ x ∈ H_ (aleph 2), ∀ M : ZFSet.{u}, tw.Llam.IsModel M → x ∈ M →
    tw.IsClubE (clubAbove tw.E0 x) ∧ clubAbove tw.E0 x ∈ M ∩ H_ theta1

/-- **Theorem B7-G3 (PFA)** (G3 §1.5) at every tower that contains the witness lists of G3 for a
K5 witness sequence `W` (`B7Lists`). Proof: (B7-i) `isCanonicallyProper_PK`,
`isCanonicallyProper_PHK`; (B7-ii) Corollary C (§3.3) and `exists_master`; (B7-iii) §3.0 (the
carrier, `Univ/Carrier/`). -/
theorem b7G3 (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) {W : ∀ m : ℕ, KWit T K m} (hB : B7Lists tw T c K W) :
    B7G3 tw T c K := by
  have hW := hB.adequate.tWit_le
  have hcl := hT.aTree.countable_level
  have hcanK := isCanonicallyProper_PK hpfa hT hc hB
  have hcanH := isCanonicallyProper_PHK hpfa hT hc hB
  exact
    { can_PK := hcanK
      can_PHK := hcanH
      isProper_PK := isProper_PK_of_isCanonicallyProper hT hc hW hcanK
      isProper_PHK := isProper_PHK_of_isCanonicallyProper hT hc hW hcanH
      master_PK := fun _ hM p hp ↦ exists_master (fun _ h ↦ h) hT hc hW hcanK hM p hp
      master_PHK := fun _ hM p hp ↦ exists_master (fun _ h ↦ h.1) hT hc hW hcanH hM p hp
      isBasic_of_isModel := fun _ hM ↦ hM.isBasic
      nodeCode_mem_iff_of_isModel := fun _ hM _ ht ↦
        (hM.closed.tClosed (hW.trans tw.le₀lam)).nodeCode_mem_iff hcl hM.countable ht
      isBasic_of_mem_SM := fun _ hN ↦ tw.isBasic_of_mem_SM hN
      nodeCode_mem_iff_of_mem_SM := fun _ hN _ ht ↦
        (tClosed_of_mem_SM hW hcl hN).nodeCode_mem_iff hcl (tw.countable_of_mem_SM hN) ht
      inter_aleph_two_mem_E0 := fun _ hN ↦ tw.inter_aleph_two_mem_E0 hN
      subset_of_mem_E0 := fun _ hN _ hP hPN ↦ tw.subset_of_mem_E0_of_mem_SM hN hP hPN
      delta_lt_of_mem_E0 := fun _ hN _ hP hPN ↦ tw.delta_lt_of_mem_E0_of_mem_SM hN hP hPN
      isModel_inter_theta2 := fun _ hM ↦ tw.isModel_inter_theta2 hM
      inter_theta1_mem_SM := fun _ hM ↦ tw.inter_theta1_mem_SM hM
      code_mem_theta1_PK := fun p ↦ tw.code_mem_theta1 p
      code_mem_theta1_PHK := fun p ↦ tw.code_mem_theta1 p
      mem_theta1_of_isZFClub := fun _ hC ↦ hC.mem_theta1
      mem_theta2_of_subset_SM := fun _ hA ↦ tw.mem_theta2_of_subset_SM hA
      mem_lam_of_isZFClub := fun _ hC ↦ hC.mem_lam
      exists_isModel_mem := fun _ hx ↦ tw.exists_isModel_mem hx
      clubAbove_mem := fun _ hx _ hM hxM ↦
        ⟨tw.isClubE_clubAbove hx, tw.clubAbove_mem_inter_theta1 hM hx hxM⟩ }

/-! ### Towers -/

/-- **Staged towers for Lemma 5.24⁺** (G3 §5.1–§5.2): the `λ`-list `lamWit524` depends only on the
levels `ℵ₂` and `θ₂` of `Tower.ofLists`. Checked by `rfl` after `delta`-expanding the definitions
down to the derived trees `TTs`: these are defined by recursion on `m`, a variable here, so they
are compared through their compiled recursor rather than their equation lemmas. -/
theorem lamWit524_ofLists (h₀ h₂ hlam hlam' : Skolem.{u})
    (hb₀ : Closed h₀ (H_ (aleph 2) : Set ZFSet.{u})) (hb₀₂ : Closed h₀ (H_ theta2 : Set ZFSet.{u}))
    (hb₀lam : Closed h₀ (H_ lam : Set ZFSet.{u})) (hb₂ : Closed h₂ (H_ theta2 : Set ZFSet.{u}))
    (hb₂lam : Closed h₂ (H_ lam : Set ZFSet.{u})) (hblam : Closed hlam (H_ lam : Set ZFSet.{u}))
    (hblam' : Closed hlam' (H_ lam : Set ZFSet.{u})) :
    lamWit524 (Tower.ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam) T c K =
      lamWit524 (Tower.ofLists h₀ h₂ hlam' hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam') T c K := by
  delta lamWit524 yRel sRel stRel Bset Aset YAf qs succCode TTs
  rfl

/-- The `ℵ₂`-list of G3 (`tWit T c`, `kWit T K W`, `w_{Z0}`, `w_refl2`) is bounded at every
`H(κ)`, `κ ≥ ℵ₂` regular (G3 §5.2). -/
theorem closed_g3List₀ (hT : IsATree T) (W : ∀ m : ℕ, KWit T K m) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h2 : aleph 2 ≤ κ) :
    Closed (tWit T c ⊔ kWit T K W ⊔ skZ0 ⊔ skRefl2 T c K) (H_ κ : Set ZFSet.{u}) :=
  closed_sup.mpr ⟨closed_sup.mpr ⟨closed_sup.mpr ⟨closed_tWit_hereditarilyLt hT.countable_level hκ
    h2, closed_kWit_hereditarilyLt hT hκ h2⟩, closed_skZ0_hereditarilyLt h2⟩,
    closed_skRefl2_hereditarilyLt h2⟩

/-- **Towers for Theorem B7-G3** (G3 §5.1–§5.2): for every K5 witness sequence `W` there is a tower
containing the witness lists of G3 (`B7Lists`) together with further lists of a consumer
(G1c IO-1, IO-4): `h₀'` at `ℵ₂`, `h₂'` at `θ₂`, and `F'` at `λ`, computed from the lower levels of
the tower (invariant under changing the `λ`-list of `Tower.ofLists`). -/
theorem exists_tower_b7Lists (hT : IsATree T) (c : Node.{u} Bool → ℕ) (K : Set (Node.{u} Bool))
    (W : ∀ m : ℕ, KWit T K m) (h₀' h₂' : Skolem.{u})
    (hb₀ : Closed h₀' (H_ (aleph 2) : Set ZFSet.{u}))
    (hb₀₂ : Closed h₀' (H_ theta2 : Set ZFSet.{u})) (hb₀lam : Closed h₀' (H_ lam : Set ZFSet.{u}))
    (hb₂ : Closed h₂' (H_ theta2 : Set ZFSet.{u})) (hb₂lam : Closed h₂' (H_ lam : Set ZFSet.{u}))
    (F' : Tower.{u} → Skolem.{u})
    (hF' : ∀ (h₀ h₂ hlam hlam' : Skolem.{u}) (hb₀ : Closed h₀ (H_ (aleph 2) : Set ZFSet.{u}))
      (hb₀₂ : Closed h₀ (H_ theta2 : Set ZFSet.{u})) (hb₀lam : Closed h₀ (H_ lam : Set ZFSet.{u}))
      (hb₂ : Closed h₂ (H_ theta2 : Set ZFSet.{u})) (hb₂lam : Closed h₂ (H_ lam : Set ZFSet.{u}))
      (hblam : Closed hlam (H_ lam : Set ZFSet.{u}))
      (hblam' : Closed hlam' (H_ lam : Set ZFSet.{u})),
      F' (Tower.ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam) =
        F' (Tower.ofLists h₀ h₂ hlam' hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam'))
    (hF'b : ∀ tw, Closed (F' tw) (H_ lam : Set ZFSet.{u})) :
    ∃ tw : Tower.{u}, B7Lists tw T c K W ∧ h₀' ≤ tw.L₀.h ∧ h₂' ≤ tw.L₂.h ∧ F' tw ≤ tw.Llam.h := by
  obtain ⟨tw, h0, h2, hlam⟩ := exists_tower_of_lists
    (tWit T c ⊔ kWit T K W ⊔ skZ0 ⊔ skRefl2 T c K ⊔ h₀') (skNs ⊔ h₂')
    (closed_sup.mpr ⟨closed_g3List₀ hT W isRegular_aleph_two le_rfl, hb₀⟩)
    (closed_sup.mpr ⟨closed_g3List₀ hT W isRegular_theta2 Tower.aleph_two_le_theta2, hb₀₂⟩)
    (closed_sup.mpr ⟨closed_g3List₀ hT W isRegular_lam Tower.aleph_two_le_lam, hb₀lam⟩)
    (closed_sup.mpr ⟨closed_skNs_theta2, hb₂⟩) (closed_sup.mpr ⟨closed_skNs_lam, hb₂lam⟩)
    (fun tw ↦ lamWit522 tw T c K ⊔ lamWit524 tw T c K ⊔ F' tw)
    (fun hlam hlam' hblam hblam' ↦ congrArg₂ (· ⊔ ·)
      (congrArg₂ (· ⊔ ·) rfl (lamWit524_ofLists _ _ hlam hlam' _ _ _ _ _ hblam hblam'))
      (hF' _ _ hlam hlam' _ _ _ _ _ hblam hblam'))
    (fun tw ↦ closed_sup.mpr ⟨closed_sup.mpr ⟨closed_lamWit522_lam,
      closed_lamWit524_lam tw T c K⟩, hF'b tw⟩)
  obtain ⟨h0a, h0'⟩ := sup_le_iff.mp h0
  obtain ⟨h0b, -⟩ := sup_le_iff.mp h0a
  obtain ⟨h0c, hZ⟩ := sup_le_iff.mp h0b
  obtain ⟨hW, hk⟩ := sup_le_iff.mp h0c
  obtain ⟨h2a, h2b⟩ := sup_le_iff.mp h2
  obtain ⟨h2c, -⟩ := sup_le_iff.mp h2a
  obtain ⟨-, hR⟩ := sup_le_iff.mp h2c
  obtain ⟨hNs, h2'⟩ := sup_le_iff.mp h2b
  obtain ⟨hl, hF⟩ := sup_le_iff.mp hlam
  obtain ⟨hl522, hl524⟩ := sup_le_iff.mp hl
  exact ⟨tw, ⟨⟨hW, hk⟩, hZ, hR, hNs, hl522, hl524⟩, h0', h2', hF⟩

/-- **Theorem B7-G3 (PFA)** (G3 §1.5; exported to G1c Part A). Let `T` satisfy the standing
hypotheses, `c` specialize `T`, `K ⊆ T` (any `K`), and `W⃗ = W⃗(T, K)` the K5 witness sequence
given by Theorem K5 (`phiPFA`, `Univ/KGate/`) at `(T^[n], R′_n)`. Then there is a tower
containing the witness lists of G3 for `W⃗` at which (B7-i), (B7-ii) and (B7-iii) hold
(`B7G3`). -/
theorem theorem_B7_G3 (hpfa : Forcing.ProperForcingAxiom.{u}) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (K : Set (Node.{u} Bool)) :
    ∃ tw : Tower.{u}, B7Lists tw T c K (wVec phiPFA hpfa hT.aTree K) ∧ B7G3 tw T c K := by
  obtain ⟨tw, hB, -⟩ := exists_tower_b7Lists hT.aTree c K (wVec phiPFA hpfa hT.aTree K) ⊥ ⊥
    (fun _ _ _ hy ↦ absurd hy (by simp)) (fun _ _ _ hy ↦ absurd hy (by simp))
    (fun _ _ _ hy ↦ absurd hy (by simp)) (fun _ _ _ hy ↦ absurd hy (by simp))
    (fun _ _ _ hy ↦ absurd hy (by simp)) (fun _ ↦ ⊥) (fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hy ↦ absurd hy (by simp))
  exact ⟨tw, hB, b7G3 hpfa hT hc hB⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
