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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.TreeN
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Tower

/-!
# Rejection, passing and the posets `∂(K)`, `∂H(K)` (G3 §1.1–§1.3)

The carrier is a tower `tw : Carrier.Tower` (G3 §5.2): `E0 = tw.E0` (models of the level
`ℵ₂`), `𝓔` = clubs `E ⊆ E0` (`tw.IsClubE`), `SM = tw.SM` (traces at `θ₁` of the models of the level
`θ₂`), `𝔐` = models of the level `λ`. Models are countable sets closed under witness lists, and
every use of elementarity in G3 is closure under a listed function (G3 §5.2). Elements `P ∈ E0` are
read as T-models (`TClosed.toTModel`, G1b Lemma 0) once G1b's witness list `tWit T c`
is in the `ℵ₂`-list.

* `Rej T c K X P`: `P` rejects `X` ([M06] Def 5.14), through the T-model of `P`.
* `Passes tw T c K X N`: `X` passes at `N` (G3 §1.2): some `E ∈ 𝓔 ∩ N` has no element in `N`
  that rejects `X`. `Passes.mono` is G3 R1.
* `PK tw T c K` (`∂(K)`) and `PHK tw T c K` (`∂H(K)`): G3 Def 5.18′ as instances of the carrier's
  generic side-condition poset `SCond`.
* Facts about `E0` and `SM` used throughout G3 (Z3, Z4(a), (b)), and G3 §3.3 step 3
  (`passes_of_setCode_mem`: `X_p` passes at `N_M` if `p ∈ M`), which gives Corollary C at the
  tower (`isProper_PK_of_isCanonicallyProper`, `isProper_PHK_of_isCanonicallyProper`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

/-! ### Rejection at countable closed sets -/

section Rej

variable (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ) (K : Set (Node.{u} Bool))

/-- **`P` rejects `X`** ([M06] Def 5.14; G3 §1.1): `K(X) ∈ I_P(T)`, where `P` is read as a T-model
(G1b Lemma 0, `TClosed.toTModel`). This requires `T` to be an A-tree and `P` to be countable with
G1b's closure properties; otherwise `Rej` is false. -/
def Rej (X : Set (Node.{u} Bool)) (P : ZFSet.{u}) : Prop :=
  ∃ (hT : IsATree T) (hP : TClosed T c (P : Set ZFSet.{u}))
    (hPc : (P : Set ZFSet.{u}).Countable), Rejects (hP.toTModel hT hPc) K X

variable {T c K}

theorem rej_iff (hT : IsATree T) {P : ZFSet.{u}} (hP : TClosed T c (P : Set ZFSet.{u}))
    (hPc : (P : Set ZFSet.{u}).Countable) {X : Set (Node.{u} Bool)} :
    Rej T c K X P ↔ Rejects (hP.toTModel hT hPc) K X :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hT, hP, hPc, h⟩⟩

/-- **[M06] Prop 5.15** for `Rej`: rejecting a subset means rejecting the set. -/
theorem Rej.mono {X X' : Set (Node.{u} Bool)} {P : ZFSet.{u}} (hX' : X' ⊆ X)
    (h : Rej T c K X' P) : Rej T c K X P := by
  obtain ⟨hT, hP, hPc, hr⟩ := h
  refine ⟨hT, hP, hPc, ?_⟩
  by_contra hn
  exact prop_5_15_subset _ hX' hn hr

/-- **[M06] Prop 5.10 (d)**: nobody rejects `∅` (G3 U.2). -/
theorem not_rej_empty (P : ZFSet.{u}) : ¬ Rej T c K ∅ P := by
  rintro ⟨hT, hP, hPc, hr⟩
  rw [Rejects, kSet_empty] at hr
  exact prop_5_10_proper _ hr

end Rej

/-! ### Passing at side models -/

section Passes

variable (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
  (K : Set (Node.{u} Bool))

/-- **`X` passes at `N`** (G3 §1.2): there is `E ∈ 𝓔 ∩ N` such that no `P ∈ E ∩ N` rejects `X`.
Otherwise `X` *fails* at `N`. -/
def Passes (X : Set (Node.{u} Bool)) (N : ZFSet.{u}) : Prop :=
  ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧ ∀ P ∈ E, P ∈ N → ¬ Rej T c K X P

variable {tw T c K}

/-- **G3 R1** (heredity, from [M06] 5.15): if `X′ ⊆ X` and `X` passes at `N`, so does `X′`. -/
theorem Passes.mono {X X' : Set (Node.{u} Bool)} (hX' : X' ⊆ X) {N : ZFSet.{u}}
    (h : Passes tw T c K X N) : Passes tw T c K X' N := by
  obtain ⟨E, hE, hEN, hrej⟩ := h
  exact ⟨E, hE, hEN, fun P hP hPN hr ↦ hrej P hP hPN (hr.mono hX')⟩

/-- `∅` passes at every side model (G3 U.2). -/
theorem passes_empty {N : ZFSet.{u}} (hN : N ∈ tw.SM) : Passes tw T c K ∅ N :=
  ⟨tw.E0, tw.isClubE_E0, tw.E0_mem_of_mem_SM hN, fun P _ _ ↦ not_rej_empty P⟩

end Passes

/-! ### Models of the tower: G3 Z3, Z4(a), Z4(b) -/

section Models

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {N P E x : ZFSet.{u}}

theorem countable_of_mem_E0 (hP : P ∈ tw.E0) : (P : Set ZFSet.{u}).Countable :=
  (tw.mem_E0.mp hP).countable

theorem isBasic_of_mem_E0 (hP : P ∈ tw.E0) : IsBasic (P : Set ZFSet.{u}) :=
  (tw.mem_E0.mp hP).isBasic

/-- Elements of `E0` have G1b's closure properties once `tWit T c` is in the `ℵ₂`-list. -/
theorem tClosed_of_mem_E0 (hW : tWit T c ≤ tw.L₀.h) (hP : P ∈ tw.E0) :
    TClosed T c (P : Set ZFSet.{u}) :=
  (tw.mem_E0.mp hP).closed.tClosed hW

/-- **G3 Z4(b)** (side models are T-models; G1c IO-2): side models have G1b's closure properties
once `tWit T c` is in the `ℵ₂`-list. -/
theorem tClosed_of_mem_SM (hW : tWit T c ≤ tw.L₀.h) (hT : ∀ α, (level T α).Countable)
    (hN : N ∈ tw.SM) : TClosed T c (N : Set ZFSet.{u}) :=
  (tw.mem_SM.mp hN).tClosed (hW.trans tw.le₀₂) hT isRegular_theta1 aleph_two_lt_theta1.le

/-- A side model is closed under every `H(θ₁)`-bounded Skolem family of the `θ₂`-list. -/
theorem closed_of_mem_SM {h : Skolem.{u}} (hh : h ≤ tw.L₂.h)
    (hb : Closed h (H_ theta1 : Set ZFSet.{u})) (hN : N ∈ tw.SM) :
    Closed h (N : Set ZFSet.{u}) := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  rw [ZFSet.coe_inter]
  exact (hM'.anti hh).inter hb

/-- **G3 Z4(b)** (`P ∈ E0 ∩ N ⇒ δ_P < δ_N`), in `ω₁`. -/
theorem delta1_lt_of_mem_E0_of_mem_SM (hN : N ∈ tw.SM) (hP : P ∈ tw.E0) (hPN : P ∈ N) :
    delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) <
      delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN) := by
  rw [← ord1_lt_ord1, ord1_delta1, ord1_delta1]
  exact tw.delta_lt_of_mem_E0_of_mem_SM hN hP hPN

/-- **G3 Z3** (second clause): a side model meets every club of `𝓔` it contains. -/
theorem exists_mem_of_isClubE_of_mem_SM (hE : tw.IsClubE E) (hN : N ∈ tw.SM) (hEN : E ∈ N) :
    ∃ P ∈ E, P ∈ N := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  obtain ⟨P, hPE, hPM'⟩ := hE.isZFClub.exists_mem_inter (hM'.isBasic tw.L₂.basic_le)
    (hM'.anti tw.L₂.skCof_le) (ZFSet.mem_inter.mp hEN).1
  have hPθ : P ∈ H_ theta1 := hereditarilyLt_aleph_two_subset_theta1
    (by have h := (hE.isModel hPE).mem_hereditarilyLt; rwa [tw.κ₀] at h)
  exact ⟨P, hPE, ZFSet.mem_inter.mpr ⟨hPM', hPθ⟩⟩

/-- `E_x = {P ∈ E : x ∈ P}` lies in a side model `N` containing `E ∈ 𝓔` and `x ∈ H(ℵ₂)` (G3
B7-iii, R2, U.4, U.5). -/
theorem clubAbove_mem_of_mem_SM' (hE : tw.IsClubE E) (hN : N ∈ tw.SM) (hEN : E ∈ N)
    (hx : x ∈ H_ (aleph 2)) (hxN : x ∈ N) : clubAbove E x ∈ N := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  exact ZFSet.mem_inter.mpr ⟨tw.clubAbove_mem_of_closed₂ hM' (ZFSet.mem_inter.mp hEN).1
    (ZFSet.mem_inter.mp hxN).1, (hE.isZFClub.clubAbove hx).mem_theta1⟩

/-- **G3 Z4(a)** for nodes of any countable alphabet: a node coded in a countable basic-closed
`M` has height `< δ_M`. -/
theorem len_lt_delta1_of_nodeCode_mem {β : Type} [Encodable β] {M : Set ZFSet.{u}}
    (hM : IsBasic M) (hMc : M.Countable) {σ : Node.{u} β} (hσ : nodeCode σ ∈ M) :
    σ.len < delta1 M hMc :=
  (hM.ordCode_mem_iff_lt_delta1 hMc).mp ((hM.pair_mem_iff.mp hσ).1)

/-- **G3 Z4(a)**: a countable set of nodes coded in a countable basic-closed `M` has all its
heights below `δ_M`. -/
theorem len_lt_delta1_of_setCode_mem {β : Type} [Encodable β] {M : Set ZFSet.{u}}
    (hM : IsBasic M) (hMc : M.Countable) {R : Set (Node.{u} β)} (hR : setCode R ∈ M)
    (hRc : R.Countable) {σ : Node.{u} β} (hσ : σ ∈ R) : σ.len < delta1 M hMc := by
  refine len_lt_delta1_of_nodeCode_mem hM hMc (hM.subset_of_mem _ hR ?_ ?_)
  · rw [coe_setCode]
    exact hRc.image _
  · exact nodeCode_mem_setCode.mpr hσ

/-- `setCode` commutes with intersections. -/
theorem setCode_inter {β : Type} [Encodable β] (A B : Set (Node.{u} β)) :
    setCode (A ∩ B) = setCode A ∩ setCode B := by
  ext x
  simp only [ZFSet.mem_inter, mem_setCode]
  constructor
  · rintro ⟨t, ⟨htA, htB⟩, rfl⟩
    exact ⟨⟨t, htA, rfl⟩, ⟨t, htB, rfl⟩⟩
  · rintro ⟨⟨t, htA, rfl⟩, ⟨t', htB, ht'⟩⟩
    exact ⟨t, ⟨htA, nodeCode_injective ht' ▸ htB⟩, rfl⟩

/-- `setCode X ∈ H(ℵ₂)` for finite `X`. -/
theorem setCode_mem_aleph_two_of_finite {X : Set (Node.{u} Bool)} (hX : X.Finite) :
    setCode X ∈ H_ (aleph 2) :=
  ZFSet.hereditarilyLt_mono (aleph_one_le_iff.mpr aleph0_lt_aleph_two)
    (setCode_mem_aleph_one_of_countable hX.countable)

end Models

/-! ### G3 §3.3 step 3: `X_p` passes at `N_M` when `p ∈ M` -/

section Step3

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-- **G3 §3.3 step 3** ([M06] 5.17 with `E_X`): if `X ⊆ T` is finite and `⌜X⌝ ∈ N ∈ SM`, then `X`
passes at `N`, witnessed by `E_X = {P ∈ E0 : X ∈ P} ∈ 𝓔 ∩ N`. -/
theorem passes_of_setCode_mem (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hW : tWit T c ≤ tw.L₀.h) {X : Set (Node.{u} Bool)} (hX : X.Finite) (hXT : X ⊆ T)
    {N : ZFSet.{u}} (hN : N ∈ tw.SM) (hXN : setCode X ∈ N) : Passes tw T c K X N := by
  refine ⟨clubAbove tw.E0 (setCode X), tw.isClubE_clubAbove (setCode_mem_aleph_two_of_finite hX),
    tw.clubAbove_mem_of_mem_SM hN (setCode_mem_aleph_two_of_finite hX) hXN,
    fun P hP _ hr ↦ ?_⟩
  obtain ⟨hPE0, hXP⟩ := mem_clubAbove.mp hP
  have hPT := tClosed_of_mem_E0 hW hPE0
  have hPc := countable_of_mem_E0 hPE0
  refine prop_5_17 hT hc (hPT.toTModel hT.aTree hPc) hX (fun t ht ↦ ?_)
    ((rej_iff hT.aTree hPT hPc).mp hr)
  rw [TClosed.toTModel_δ]
  exact (hPT.nodeCode_mem_iff hT.aTree.countable_level hPc (hXT ht)).mp
    (((isBasic_of_mem_E0 hPE0).setCode_mem_iff_of_finite hX).mp hXP t ht)

end Step3

/-! ### The posets `∂(K)` and `∂H(K)` (G3 Def 5.18′) -/

section Posets

variable (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
  (K : Set (Node.{u} Bool))

/-- **`∂(K)`** (G3 Def 5.18′): conditions `p = (X_p, N_p)` with `X_p ⊆ T` finite, `N_p` a finite
`∈`-chain of side models, and `X_p` passing at every `N ∈ N_p`; `q ≤ p` iff `X_p ⊆ X_q` and
`N_p ⊆ N_q`. -/
abbrev PK : Type (u + 1) :=
  SCond Bool tw.SM (fun X ↦ X ⊆ T) (Passes tw T c K)

/-- **`∂H(K)`** (G3 Def 5.18′): the conditions of `∂(K)` with `X_p ∈ H(K)`, i.e. `∧(X_p) ⊆ K`
([M06] Def 5.12), with the induced order. -/
abbrev PHK : Type (u + 1) :=
  SCond Bool tw.SM (fun X ↦ X ⊆ T ∧ meets X ⊆ K) (Passes tw T c K)

/-- `∧(·)` is monotone. -/
theorem meets_mono {X Y : Set (Node.{u} Bool)} (h : Y ⊆ X) : meets Y ⊆ meets X := by
  rintro _ ⟨s, hs, t, ht, hst, rfl⟩
  exact ⟨s, h hs, t, h ht, hst, rfl⟩

/-- **G3 R1**: the admissibility and passing conditions of `∂(K)` are hereditary. -/
theorem hered_PK : SCond.Hered (β := Bool) (fun X ↦ X ⊆ T) (Passes tw T c K) :=
  ⟨fun _ _ hYX hX ↦ hYX.trans hX, fun _ _ hYX _ h ↦ h.mono hYX⟩

/-- **G3 R1**: the admissibility and passing conditions of `∂H(K)` are hereditary. -/
theorem hered_PHK :
    SCond.Hered (β := Bool) (fun X ↦ X ⊆ T ∧ meets X ⊆ K) (Passes tw T c K) :=
  ⟨fun _ _ hYX hX ↦ ⟨hYX.trans hX.1, (meets_mono hYX).trans hX.2⟩,
    fun _ _ hYX _ h ↦ h.mono hYX⟩

/-- `∂H(K)` is a suborder of `∂(K)` (G3 Def 5.18′). -/
noncomputable def embedPHK : PHK tw T c K ↪o PK tw T c K :=
  SCond.embedOrderEmbedding fun _ h ↦ h.1

variable {tw T c K}

/-- **G3 §3.3 step 3** at `𝔐`: for `M ∈ 𝔐` and a condition `p` (of any of the two posets) with
`p ∈ M`, `X_p` passes at `N_M = M ∩ H(θ₁)`. -/
theorem passes_of_code_mem {adm : Set (Node.{u} Bool) → Prop} (hadm : ∀ X, adm X → X ⊆ T)
    (hT : IsStandingTree T) (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h)
    {M : ZFSet.{u}} (hM : tw.Llam.IsModel M) (p : SCond Bool tw.SM adm (Passes tw T c K))
    (hp : p.code ∈ M) : Passes tw T c K p.X (M ∩ H_ theta1) := by
  have hX := ZFSet.mem_inter.mp (tw.setCode_mem_of_code_mem (tw.closed₂_of_isModel hM) hp)
  exact passes_of_setCode_mem hT hc hW p.finite_X (hadm _ p.adm_X) (tw.inter_theta1_mem_SM hM)
    (ZFSet.mem_inter.mpr ⟨hX.1, hereditarilyLt_aleph_two_subset_theta1 hX.2⟩)

/-- **G3 Corollary C** (§3.3) for `∂(K)`: canonical properness (Def 5.19′) gives
`Forcing.IsProper`. -/
theorem isProper_PK_of_isCanonicallyProper (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hW : tWit T c ≤ tw.L₀.h)
    (hcan : IsCanonicallyProper (SCond.code : PK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1) :
    Forcing.IsProper (PK tw T c K) :=
  tw.isProper_of_isCanonicallyProper
    (fun _ hM p hp ↦ passes_of_code_mem (fun _ h ↦ h) hT hc hW hM p hp) hcan

/-- **G3 Corollary C** (§3.3, step 5) for `∂H(K)`. -/
theorem isProper_PHK_of_isCanonicallyProper (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hW : tWit T c ≤ tw.L₀.h)
    (hcan : IsCanonicallyProper (SCond.code : PHK tw T c K → ZFSet.{u}) SCond.Ns tw.Llam.h
      (H_ lam) theta1) :
    Forcing.IsProper (PHK tw T c K) :=
  tw.isProper_of_isCanonicallyProper
    (fun _ hM p hp ↦ passes_of_code_mem (fun _ h ↦ h.1) hT hc hW hM p hp) hcan

end Posets

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
