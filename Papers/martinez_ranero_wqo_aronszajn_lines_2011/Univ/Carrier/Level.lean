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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.TopModel
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Witness
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.FnCode
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.ClubOps

/-!
# Carrier B4-Z, part 20: levels and their models

G3 §5.2 (C2) asks, for each level, for "a club of countable models closed under the witness list
(§5.1, §3.7), with traces `M ∩ H_θ1` and `M ∩ H_θ2`, and with Z4(a)–(g) proved for them". A
`Level` packages a level `κ` with its witness list, so that consumers state their models with one
hypothesis `L.IsModel M`.

* `Level`: a regular uncountable `κ` with an `H(κ)`-bounded Skolem family `h ≥ basic ⊔ skCof`.
  `Level.base κ` has the list `basic ⊔ skCof ⊔ skApp`. `Level.extend` adds an `H(κ)`-bounded
  family: `Level.addConst` a constant `x ∈ H(κ)` (G3: `T`, `K`, `W⃗`, `E0`, `∂(K)`, ...),
  `Level.addWit` the witness function of a relation (G3's choice functions, `Witness.lean`).
* `Level.IsModel L M`: `M ⊆ H(κ)` is countable and `h`-closed. At `ℵ₂` these are the members of
  G3's `E0`, at `θ₂` the models `M′` of SM, at `λ` the members of `𝔐`.
* `Level.models L`, a ZFSet club in `[H(κ)]^ℵ₀` (`Level.isZFClub_models`); at `ℵ₂` it lies in
  `H(θ₁)` (`Level.models_mem_theta1`, G3 Z4(e)). **G3 Z5** for clubs of models:
  `Level.isZFClub_clubPrime`.
* **G3 Corollary C at the levels `λ`, `θ₂`, `θ₁`**: `Level.isProper_of_isCanonicallyProper` and the
  PFA form `Level.exists_generic_mem_of_isCanonicallyProper`.
* Model existence (G3 B7-iii): `Level.exists_isModel_superset`, `Level.exists_isModel_mem`.
* Facts on models: `IsModel.isBasic` (Z4(a)), `IsModel.mem_hereditarilyLt` (C1),
  `IsModel.inter_mem_club` (Z3), `IsModel.exists_mem_of_exists` (elementarity for one formula),
  `IsModel.of_le` (G1c IO-1: a larger list gives fewer models).
* Traces: `IsModel.trace` (Z4(d): `M ∩ H(κ')` is a model of a lower level whose list is below
  `h`), `IsModel.trace_mem_sideModels` (G3 §1.3: `N_M ∈ SM`; G1c IO-2),
  `inter_mem_models_of_mem_sideModels` (Z4(b): `N ∩ H(ℵ₂) ∈ E0`), `subset_of_mem_sideModels` and
  `delta_lt_of_mem_sideModels` (Z4(b): `P ∈ E0 ∩ N ⇒ P ⊆ N ∧ δ_P < δ_N`; G1c IO-3).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-- A **level** (G3 §5.2 (C2)): a regular uncountable cardinal `κ` with a witness list `h` that
contains `basic` (Z4(a)) and `w_cof` (Z3) and maps `H(κ)` into `H(κ)`. -/
structure Level : Type (u + 1) where
  /-- The cardinal of the level (G3: `ℵ₂`, `θ₂`, `λ`). -/
  κ : Cardinal.{u}
  /-- The witness list of the level. -/
  h : Skolem.{u}
  isRegular : κ.IsRegular
  aleph0_lt : ℵ₀ < κ
  basic_le : basic ≤ h
  skCof_le : skCof ≤ h
  /-- The list maps `H(κ)` into `H(κ)`: `H(κ)` is closed under it. -/
  bounded : Closed h (H_ κ : Set ZFSet.{u})

namespace Level

/-! ### Building levels -/

/-- The base list `basic ⊔ skCof ⊔ skApp` at a regular uncountable `κ`. -/
noncomputable def base (κ : Cardinal.{u}) (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) : Level.{u} where
  κ := κ
  h := basic ⊔ skCof ⊔ skApp
  isRegular := hκ
  aleph0_lt := h1
  basic_le := le_sup_left.trans le_sup_left
  skCof_le := le_sup_right.trans le_sup_left
  bounded := closed_sup.mpr ⟨closed_sup.mpr ⟨closed_basic_iff.mpr (isBasic_hereditarilyLt hκ h1),
    closed_skCof_hereditarilyLt h1.le⟩, closed_skApp_hereditarilyLt hκ h1⟩

variable (L : Level.{u})

/-- Add an `H(κ)`-bounded Skolem family to the list of a level. -/
def extend (h' : Skolem.{u}) (hb : Closed h' (H_ L.κ : Set ZFSet.{u})) : Level.{u} where
  κ := L.κ
  h := L.h ⊔ h'
  isRegular := L.isRegular
  aleph0_lt := L.aleph0_lt
  basic_le := L.basic_le.trans le_sup_left
  skCof_le := L.skCof_le.trans le_sup_left
  bounded := closed_sup.mpr ⟨L.bounded, hb⟩

section Extend

variable {h' : Skolem.{u}} {hb : Closed h' (H_ L.κ : Set ZFSet.{u})}

@[simp]
theorem extend_κ : (L.extend h' hb).κ = L.κ :=
  rfl

@[simp]
theorem extend_h : (L.extend h' hb).h = L.h ⊔ h' :=
  rfl

theorem h_le_extend_h : L.h ≤ (L.extend h' hb).h :=
  le_sup_left

theorem le_extend_h : h' ≤ (L.extend h' hb).h :=
  le_sup_right

end Extend

/-- Add a constant `x ∈ H(κ)` to the list (G3 §5.1: `T`, `K`, `W⃗`, `E0`, `∂(K)`, ...). -/
def addConst (x : ZFSet.{u}) (hx : x ∈ H_ L.κ) : Level.{u} :=
  L.extend (skConst x) (closed_skConst.mpr hx)

/-- Add the witness function in `H(κ)` of a relation to the list (G3 §5.1, choice functions). -/
noncomputable def addWit (R : List ZFSet.{u} → ZFSet.{u} → Prop) : Level.{u} :=
  L.extend (skWit (H_ L.κ : Set ZFSet.{u}) R) (closed_skWit_hereditarilyLt L.aleph0_lt.le)

/-! ### Models of a level -/

/-- `M` is a **model of the level** `L`: a countable `h`-closed `M ⊆ H(κ)`. -/
def IsModel (M : ZFSet.{u}) : Prop :=
  (M : Set ZFSet.{u}).Countable ∧ M ⊆ H_ L.κ ∧ Closed L.h (M : Set ZFSet.{u})

variable {L} {M : ZFSet.{u}}

theorem IsModel.countable (hM : L.IsModel M) : (M : Set ZFSet.{u}).Countable :=
  hM.1

theorem IsModel.subset (hM : L.IsModel M) : M ⊆ H_ L.κ :=
  hM.2.1

theorem IsModel.closed (hM : L.IsModel M) : Closed L.h (M : Set ZFSet.{u}) :=
  hM.2.2

/-- **G3 Z4(a)**: models are basic-closed. -/
theorem IsModel.isBasic (hM : L.IsModel M) : IsBasic (M : Set ZFSet.{u}) :=
  hM.closed.isBasic L.basic_le

/-- Models are elements of their level (G3 §5.2 (C1)). -/
theorem IsModel.mem_hereditarilyLt (hM : L.IsModel M) : M ∈ H_ L.κ :=
  mem_hereditarilyLt_of_countable L.isRegular L.aleph0_lt hM.subset hM.countable

/-- **G3 Z3**: a model lies in every club it contains. -/
theorem IsModel.inter_mem_club (hM : L.IsModel M) {X C : ZFSet.{u}} (hC : IsZFClub X C)
    (hCM : C ∈ M) (hne : (M ∩ X).Nonempty) : M ∩ X ∈ C :=
  hC.inter_mem hM.isBasic hM.countable (hM.closed.anti L.skCof_le) hCM hne

/-- **G1c IO-1**: a model for a larger list (at the same level) is a model. -/
theorem IsModel.of_le {L' : Level.{u}} (hκ : L.κ = L'.κ) (hle : L.h ≤ L'.h)
    (hM : L'.IsModel M) : L.IsModel M :=
  ⟨hM.countable, hκ ▸ hM.subset, hM.closed.anti hle⟩

theorem IsModel.extend {h' : Skolem.{u}} {hb : Closed h' (H_ L.κ : Set ZFSet.{u})}
    (hM : (L.extend h' hb).IsModel M) : L.IsModel M :=
  IsModel.of_le (L' := L.extend h' hb) rfl L.h_le_extend_h hM

/-- **Elementarity for one formula** in a model whose list contains the witness function of `R`
in `H(κ)` (G3 §5.1). -/
theorem IsModel.exists_mem_of_exists (hM : L.IsModel M) {R : List ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : skWit (H_ L.κ : Set ZFSet.{u}) R ≤ L.h) {l : List ZFSet.{u}} (hl : ∀ x ∈ l, x ∈ M)
    (h : ∃ y ∈ (H_ L.κ : Set ZFSet.{u}), R l y) : ∃ y ∈ M, R l y :=
  let ⟨y, hyM, _, hy⟩ := (hM.closed.anti hR).exists_mem_of_exists hl h
  ⟨y, hyM, hy⟩

/-! ### The club of models -/

/-- The ZFSet of the models of `L` (G3: `E0` at the level `ℵ₂`). -/
noncomputable def models (L : Level.{u}) : ZFSet.{u} :=
  closedSubs L.h (H_ L.κ)

theorem mem_models : M ∈ L.models ↔ L.IsModel M := by
  rw [models, mem_closedSubs]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

/-- The models of a level form a club in `[H(κ)]^ℵ₀` (G3 §5.2 (C2); G1c IO-4 for `E0`). -/
theorem isZFClub_models (L : Level.{u}) : IsZFClub (H_ L.κ) L.models :=
  isZFClub_closedSubs L.bounded

/-- **G3 Z4(e)**: at the level `ℵ₂`, the club of models lies in `H(θ₁)` (`E0 ∈ H(θ₁)`). -/
theorem models_mem_theta1 (hκ : L.κ = aleph 2) : L.models ∈ H_ theta1 := by
  have hC := L.isZFClub_models
  rw [hκ] at hC
  exact hC.mem_theta1

/-- **G3 Z5 (E′-lemma)** for clubs of models: if a club `E` in `[H(κ)]^ℵ₀` consists of models of
`L` (G3: `E ∈ E`, i.e. `E ⊆ E0`), then `E′ = {P ∈ E | P = ⋃(E ∩ P)}` is a club. -/
theorem isZFClub_clubPrime {E : ZFSet.{u}} (hE : IsZFClub (H_ L.κ) E) (hEL : E ⊆ L.models) :
    IsZFClub (H_ L.κ) (clubPrime E) :=
  hE.clubPrime (fun _ hP ↦ (mem_models.mp (hEL hP)).mem_hereditarilyLt)
    fun _ hP Q hQ hQP _ hy ↦
      (mem_models.mp (hEL hP)).isBasic.subset_of_mem Q hQP (mem_models.mp (hEL hQ)).countable hy

/-- **Löwenheim–Skolem (G3 B7-iii)**: every countable `a ⊆ H(κ)` lies in a model. -/
theorem exists_isModel_superset (L : Level.{u}) {a : Set ZFSet.{u}} (ha : a.Countable)
    (haS : a ⊆ H_ L.κ) : ∃ M : ZFSet.{u}, a ⊆ M ∧ L.IsModel M := by
  obtain ⟨M, haM, hMS, hMc, hM⟩ := exists_closed_superset L.bounded ha haS
  exact ⟨M, haM, hMc, fun _ hy ↦ hMS hy, hM⟩

/-- **G3 B7-iii** ("for every `x ∈ H(λ)` there is `M ∈ 𝔐` with `x ∈ M`"). -/
theorem exists_isModel_mem (L : Level.{u}) {x : ZFSet.{u}} (hx : x ∈ H_ L.κ) :
    ∃ M : ZFSet.{u}, x ∈ M ∧ L.IsModel M := by
  obtain ⟨M, hxM, hM⟩ :=
    L.exists_isModel_superset (Set.countable_singleton x) (Set.singleton_subset_iff.mpr hx)
  exact ⟨M, hxM rfl, hM⟩

/-! ### Traces and side models -/

/-- **G3 Z4(d)** ("if `H(θ₂) ∈ M ≺ H(λ)`, then `M ∩ H(θ₂) ≺ H(θ₂)`"): the trace of a model of `L`
at a level `L'` whose list is below `L`'s is a model of `L'`. -/
theorem IsModel.trace {L' : Level.{u}} (hM : L.IsModel M) (hle : L'.h ≤ L.h) :
    L'.IsModel (M ∩ H_ L'.κ) := by
  refine ⟨?_, fun _ hx ↦ (ZFSet.mem_inter.mp hx).2, ?_⟩
  · rw [ZFSet.coe_inter]
    exact hM.countable.mono Set.inter_subset_left
  · rw [ZFSet.coe_inter]
    exact (hM.closed.anti hle).inter L'.bounded

/-- **G3 §1.3** (`N_M := M ∩ H(θ₁) ∈ SM`; G1c IO-2): for a model `M` of `L` and a level `L₂` whose
list is below `L`'s, the trace `M ∩ H(κ₁)` (`κ₁ ≤ L₂.κ` regular uncountable) is a side model. -/
theorem IsModel.trace_mem_sideModels {L₂ : Level.{u}} (hM : L.IsModel M) (hle : L₂.h ≤ L.h)
    {κ₁ : Cardinal.{u}} (hκ₁ : κ₁.IsRegular) (h1 : ℵ₀ < κ₁) (hκ₁₂ : κ₁ ≤ L₂.κ) :
    M ∩ H_ κ₁ ∈ sideModels L₂.h L₂.κ κ₁ :=
  inter_mem_sideModels hle L₂.bounded hκ₁₂ hκ₁ h1 hM.countable hM.closed

variable {L₀ L₂ : Level.{u}} {κ₁ : Cardinal.{u}} {N P : ZFSet.{u}}

/-- **G3 Z4(b)** (`N ∩ H(ℵ₂) ∈ E0`): for a side model `N` of `L₂` at `κ₁` and a level `L₀` with
list below `L₂`'s and `L₀.κ ≤ κ₁`, the trace `N ∩ H(L₀.κ)` is a model of `L₀`. -/
theorem inter_mem_models_of_mem_sideModels (hle : L₀.h ≤ L₂.h) (hκ₁ : κ₁.IsRegular)
    (h1 : ℵ₀ < κ₁) (hκ : L₀.κ ≤ κ₁) (hN : N ∈ sideModels L₂.h L₂.κ κ₁) :
    N ∩ H_ L₀.κ ∈ L₀.models :=
  ((mem_sideModels hκ₁ h1).mp hN).inter_mem_closedSubs hle L₀.bounded hκ

/-- **G3 Z4(b)** (`P ∈ E0 ∩ N ⇒ P ⊆ N`; G1c IO-3): countable members of a side model are subsets
of it. -/
theorem subset_of_mem_sideModels (hκ₁ : κ₁.IsRegular) (h1 : ℵ₀ < κ₁)
    (hN : N ∈ sideModels L₂.h L₂.κ κ₁) (hPN : P ∈ N) (hPc : (P : Set ZFSet.{u}).Countable) :
    P ⊆ N :=
  ((mem_sideModels hκ₁ h1).mp hN).subset_of_mem_of_countable L₂.basic_le hκ₁ h1 hPN hPc

/-- **G3 Z4(b)** (`P ∈ E0 ∩ N ⇒ δ_P < δ_N`; G1c IO-3). -/
theorem delta_lt_of_mem_sideModels (hκ₁ : κ₁.IsRegular) (h1 : ℵ₀ < κ₁)
    (hN : N ∈ sideModels L₂.h L₂.κ κ₁) (hPN : P ∈ N) (hPc : (P : Set ZFSet.{u}).Countable) :
    delta (P : Set ZFSet.{u}) < delta (N : Set ZFSet.{u}) :=
  ((mem_sideModels hκ₁ h1).mp hN).delta_lt_of_mem_of_countable L₂.basic_le hκ₁ h1 hPN hPc

/-- **G3 Z3, side-model clause** ("if `N ∈ SM` and `C ∈ N` is a club in `[H(ℵ₂)]^ℵ₀`, then
`N ∩ H(ℵ₂) ∈ C`"; G3 EL-16). -/
theorem inter_mem_club_of_mem_sideModels (hκ₁ : κ₁.IsRegular) (h1 : ℵ₀ < κ₁)
    (hN : N ∈ sideModels L₂.h L₂.κ κ₁) {X C : ZFSet.{u}} (hC : IsZFClub X C) (hCN : C ∈ N)
    (hX : X ⊆ H_ κ₁) (hne : (N ∩ X).Nonempty) : N ∩ X ∈ C :=
  ((mem_sideModels hκ₁ h1).mp hN).inter_mem_club L₂.basic_le L₂.skCof_le hC hCN hX hne

/-! ### Corollary C at the levels of G3 -/

section CorC

variable {β : Type} [Encodable β] {adm : Set (Node.{u} β) → Prop}
  {passes : Set (Node.{u} β) → ZFSet.{u} → Prop}

/-- **G3 Corollary C (§3.3) at the levels of G3.** Let `Llam` be a level at `λ` (its models are
`𝔐`) and `L₂` a level at `θ₂` whose list is below `Llam`'s (side models: `SM = sideModels L₂.h θ₂
θ₁`; `N_M = M ∩ H(θ₁)`). If `X_p` passes at `N_M` whenever `⌜p⌝ ∈ M ∈ 𝔐` (Cor. C step 3), then
canonical properness (Def 5.19′) gives `IsProper`. -/
theorem isProper_of_isCanonicallyProper (Llam L₂ : Level.{u}) (hlam : Llam.κ = lam)
    (h₂ : L₂.κ = theta2) (hle : L₂.h ≤ Llam.h)
    (hpass : ∀ M : ZFSet.{u}, Llam.IsModel M →
      ∀ p : SCond β (sideModels L₂.h theta2 theta1) adm passes, p.code ∈ M →
        passes p.X (M ∩ H_ theta1))
    (hcan : IsCanonicallyProper
      (SCond.code : SCond β (sideModels L₂.h theta2 theta1) adm passes → ZFSet.{u}) SCond.Ns
      Llam.h (H_ lam) theta1) :
    Forcing.IsProper (SCond β (sideModels L₂.h theta2 theta1) adm passes) := by
  have hbdlam : Closed Llam.h (H_ lam : Set ZFSet.{u}) := by
    rw [← hlam]
    exact Llam.bounded
  have hbd₂ : Closed L₂.h (H_ theta2 : Set ZFSet.{u}) := by
    rw [← h₂]
    exact L₂.bounded
  refine SCond.isProper_of_isCanonicallyProper Llam.h Llam.basic_le hbdlam isRegular_theta1
    aleph0_lt_theta1 sideModels_subset
    (fun x hx ↦ hereditarilyLt_theta2_subset_lam (mem_theta2_of_subset_theta1 hx))
    (fun M hMc _ hM ↦ inter_mem_sideModels hle hbd₂ theta1_le_theta2 isRegular_theta1
      aleph0_lt_theta1 hMc hM)
    (fun M hMc hMS hM p hp ↦ hpass M ⟨hMc, ?_, hM⟩ p hp) hcan
  rw [hlam]
  exact hMS

/-- **PFA for canonically proper side-condition posets at the levels of G3** (G3 22.10; G1c A.3):
under the hypotheses of `Level.isProper_of_isCanonicallyProper`, every `p₀` and every family of at
most `ℵ₁` sets dense below `p₀` admit a generic filter containing `p₀`. -/
theorem exists_generic_mem_of_isCanonicallyProper (hpfa : Forcing.ProperForcingAxiom.{u})
    (Llam L₂ : Level.{u}) (hlam : Llam.κ = lam) (h₂ : L₂.κ = theta2) (hle : L₂.h ≤ Llam.h)
    (hpass : ∀ M : ZFSet.{u}, Llam.IsModel M →
      ∀ p : SCond β (sideModels L₂.h theta2 theta1) adm passes, p.code ∈ M →
        passes p.X (M ∩ H_ theta1))
    (hcan : IsCanonicallyProper
      (SCond.code : SCond β (sideModels L₂.h theta2 theta1) adm passes → ZFSet.{u}) SCond.Ns
      Llam.h (H_ lam) theta1)
    (p₀ : SCond β (sideModels L₂.h theta2 theta1) adm passes)
    (𝒟 : Set (Set (SCond β (sideModels L₂.h theta2 theta1) adm passes)))
    (hdense : ∀ D ∈ 𝒟, Forcing.IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (SCond β (sideModels L₂.h theta2 theta1) adm passes),
      p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := isProper_of_isCanonicallyProper Llam L₂ hlam h₂ hle hpass hcan
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

end CorC

end Level

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
