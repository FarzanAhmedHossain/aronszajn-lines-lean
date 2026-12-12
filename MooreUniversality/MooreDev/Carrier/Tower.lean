/-
Carrier unit B4Z (G3 §1.1–§1.3: `E0`, `𝓔`, SM, `𝔐`, `N_M`; G3 §3.0: Z3, Z4(b)–(g), Z5; G3 §1.5
B7-iii; G3 §5.2 (C2), Observation 5.2.1; G1c IO-1..IO-4), file 21: the tower of G3's levels.
Development harness only (MooreDev); see `MooreDev/Carrier/PROGRESS.md`.
-/
module

public import MooreDev.Carrier.Level

/-!
# Carrier B4-Z, part 21: the tower of levels

G3 works with three witness lists (G3 §5.1, §5.2 (C2)): the `E0`-list at `ℵ₂` (G3 §1.1), the list
of the models `M′ ≺ H(θ₂)` whose traces are the side models (G3 §1.2), and the `𝔐`-list at `λ`
(G3 §1.3). A `Tower` packages three `Level`s `L₀`, `L₂`, `Llam` at `ℵ₂`, `θ₂`, `λ` with
`L₀.h ≤ L₂.h ≤ Llam.h`, and with the `towerList` in `L₂.h`: the constants `H(ℵ₂)` and `E0` and the
club operations `E, x ↦ E_x` and `E ↦ E′`. All of G3's §1 objects and §3.0 facts are then stated
for one hypothesis `tw : Tower`.

* Objects: `Tower.E0`, `Tower.IsClubE` (`𝓔`, the clubs `⊆ E0`; G1c IO-4), `Tower.SM`. `M ∈ 𝔐` is
  `tw.Llam.IsModel M`, and `N_M = M ∩ H(θ₁)`.
* `Tower.ofLists`: a tower from three lists, each bounded at its level and at the levels above.
* G3 §1.3, Z4(d): `Tower.inter_theta1_mem_SM` (`N_M ∈ SM`, IO-2), `Tower.isModel_inter_theta2`.
* Z4(b): `Tower.inter_aleph_two_mem_E0`, `Tower.subset_of_mem_E0_of_mem_SM`,
  `Tower.delta_lt_of_mem_E0_of_mem_SM` (IO-3).
* Z4(c), (g): `Tower.subset_of_mem_of_mem_SM`, `Tower.delta_lt_of_mem_of_mem_SM`,
  `Tower.inter_aleph_two_mem_of_mem_SM`, `Tower.mem_trans_of_mem_SM`,
  `Tower.eq_of_delta_eq_of_mem_SM`, `Tower.inter_aleph_two_mem_iff_of_mem_SM`.
* Z3: `Tower.IsClubE.inter_mem_of_mem_SM`, `Tower.IsClubE.inter_mem_of_isModel`. Z1(a), Z5 and
  `E_x` for `𝓔`: `Tower.IsClubE.inter`, `Tower.IsClubE.clubPrime`, `Tower.IsClubE.clubAbove`.
* Z4(e), (f): `Tower.code_mem_theta1`, `Tower.mem_inter_theta1_of_code_mem`,
  `Tower.subset_inter_theta1_of_code_mem`, `Tower.len_lt_of_code_mem` (`X_q ⊆ T_{<δ_M}`).
* B7-iii: `Tower.exists_isModel_mem`, `Tower.clubAbove_mem_inter_theta1` (`E_x ∈ 𝓔 ∩ N_M`);
  Cor. C step 3: `Tower.clubAbove_setCode_mem_of_code_mem` (`E_{X_p} ∈ 𝓔 ∩ N`).
* Observation 5.2.1: `Tower.exists_addTop`, `Tower.exists_le_ncard`.
* Corollary C: `Tower.isProper_of_isCanonicallyProper`,
  `Tower.exists_generic_mem_of_isCanonicallyProper`.
* Smoke test: `Tower.ofTWit`, the tower whose `E0`-list is G1b's `tWit T c` with one constant. Its
  `E0` members and side models are `TClosed`, hence T-models of unit M06
  (`Tower.tClosed_of_mem_E0_ofTWit`, `Tower.tClosed_of_mem_SM_ofTWit`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-! ### Witness functions at higher levels -/

section Wit

variable {S S' : Set ZFSet.{u}} {R : List ZFSet.{u} → ZFSet.{u} → Prop}

/-- A witness function in `S` maps into every `S′ ⊇ S` with `∅ ∈ S′`. So a choice function of the
`E0`-list (G3 §5.1) may also be put into the lists of the levels `θ₂` and `λ`. -/
theorem closed_skWit_of_subset (hSS' : S ⊆ S') (hempty : (∅ : ZFSet.{u}) ∈ S') :
    Closed (skWit S R) S' := by
  refine closed_skList.mpr fun l _ ↦ ?_
  by_cases h : ∃ y ∈ S, R l y
  · exact hSS' (witIn_spec h).1
  · simp only [witIn, h, ↓reduceDIte]
    exact hempty

/-- Witness functions in `H(κ)` are `H(κ′)`-bounded for `ℵ₀ ≤ κ ≤ κ′` (G3 §5.1). -/
theorem closed_skWit_hereditarilyLt_of_le {κ κ' : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hle : κ ≤ κ') :
    Closed (skWit (H_ κ : Set ZFSet.{u}) R) (H_ κ' : Set ZFSet.{u}) :=
  closed_skWit_of_subset (fun _ hx ↦ hereditarilyLt_mono hle hx)
    (empty_mem_hereditarilyLt (hκ.trans hle))

end Wit

/-! ### The tower list -/

/-- The **tower list** (G3 §5.1): the constants `H(ℵ₂)` (G3 Z4(c): "`H(ℵ₂) ∈ M″`") and `E0`
(G3 B7-iii), and the club operations `E, x ↦ E_x` (G3 B7-iii, Observation 5.2.1) and `E ↦ E′`
(G3 Z5). It belongs to the list of the level `θ₂`. -/
noncomputable def towerList (E0 : ZFSet.{u}) : Skolem.{u} :=
  skConst (H_ (aleph 2)) ⊔ skConst E0 ⊔ skFn2 clubAbove ⊔ skFn1 clubPrime

theorem closed_towerList {E0 : ZFSet.{u}} {S : Set ZFSet.{u}} :
    Closed (towerList E0) S ↔ H_ (aleph 2) ∈ S ∧ E0 ∈ S ∧
      (∀ E ∈ S, ∀ x ∈ S, clubAbove E x ∈ S) ∧ ∀ E ∈ S, clubPrime E ∈ S := by
  simp only [towerList, closed_sup, closed_skConst, closed_skFn2, closed_skFn1, and_assoc]

/-- The tower list is `H(κ)`-bounded if `H(ℵ₂), E0 ∈ H(κ)` (G3 Z4(e)). -/
theorem closed_towerList_hereditarilyLt {E0 : ZFSet.{u}} {κ : Cardinal.{u}}
    (hH : H_ (aleph 2) ∈ H_ κ) (hE : E0 ∈ H_ κ) :
    Closed (towerList E0) (H_ κ : Set ZFSet.{u}) :=
  closed_towerList.mpr ⟨hH, hE, closed_skFn2.mp closed_skClubAbove_hereditarilyLt,
    closed_skFn1.mp closed_skClubPrime_hereditarilyLt⟩

/-! ### Towers -/

/-- **G3's tower of levels** (G3 §1.1–§1.3, §5.2 (C2)): the level `L₀` at `ℵ₂` (its models form
`E0`), the level `L₂` at `θ₂` (the side models are the traces at `θ₁` of its models), and the
level `Llam` at `λ` (its models form `𝔐`). The lists are nested, and the tower list is in the list
of `L₂`. -/
structure Tower : Type (u + 1) where
  /-- The level `ℵ₂` (G3 §1.1). -/
  L₀ : Level.{u}
  /-- The level `θ₂` (G3 §1.2). -/
  L₂ : Level.{u}
  /-- The level `λ` (G3 §1.3). -/
  Llam : Level.{u}
  κ₀ : L₀.κ = aleph 2
  κ₂ : L₂.κ = theta2
  κlam : Llam.κ = lam
  /-- The `E0`-list is part of the `θ₂`-list (G3 Z4(b): `N ∩ H(ℵ₂) ∈ E0`; G1c IO-4). -/
  le₀₂ : L₀.h ≤ L₂.h
  /-- The `θ₂`-list is part of the `λ`-list (G3 Z4(d): `M ∩ H(θ₁) ∈ SM`; G1c IO-1). -/
  le₂lam : L₂.h ≤ Llam.h
  towerList_le : towerList L₀.models ≤ L₂.h

namespace Tower

/-- The level `ℵ₂` of `Tower.ofLists`: the base list and `h₀`. -/
noncomputable def level₀ (h₀ : Skolem.{u}) (hb₀ : Closed h₀ (H_ (aleph 2) : Set ZFSet.{u})) :
    Level.{u} :=
  (Level.base (aleph 2) isRegular_aleph_two aleph0_lt_aleph_two).extend h₀ hb₀

section OfLists

variable (h₀ h₂ hlam : Skolem.{u}) (hb₀ : Closed h₀ (H_ (aleph 2) : Set ZFSet.{u}))
  (hb₀₂ : Closed h₀ (H_ theta2 : Set ZFSet.{u})) (hb₀lam : Closed h₀ (H_ lam : Set ZFSet.{u}))
  (hb₂ : Closed h₂ (H_ theta2 : Set ZFSet.{u})) (hb₂lam : Closed h₂ (H_ lam : Set ZFSet.{u}))
  (hblam : Closed hlam (H_ lam : Set ZFSet.{u}))

/-- **A tower from three lists** (G3 §5.1): `h₀` is the `E0`-list (G1b's `w0`–`w7` as `tWit T c`,
the `ℵ₂`-level choice functions, the constants `T`, `K`), `h₂` the rest of the `θ₂`-list (`W⃗`,
...), `hlam` the rest of the `λ`-list (`∂(K)`, `∂H(K)`, ...). Each list must be bounded at its
level and at the levels above. The base lists (`Level.base`) and the tower list are added. -/
noncomputable def ofLists : Tower.{u} where
  L₀ := level₀ h₀ hb₀
  L₂ := (Level.base theta2 isRegular_theta2 aleph0_lt_theta2).extend
    (h₀ ⊔ towerList (level₀ h₀ hb₀).models ⊔ h₂)
    (closed_sup.mpr ⟨closed_sup.mpr ⟨hb₀₂, closed_towerList_hereditarilyLt
      (hereditarilyLt_theta1_subset_theta2 hereditarilyLt_aleph_two_mem_theta1)
      (hereditarilyLt_theta1_subset_theta2
        (Level.models_mem_theta1 (L := level₀ h₀ hb₀) rfl))⟩, hb₂⟩)
  Llam := (Level.base lam isRegular_lam aleph0_lt_lam).extend
    (h₀ ⊔ towerList (level₀ h₀ hb₀).models ⊔ h₂ ⊔ hlam)
    (closed_sup.mpr ⟨closed_sup.mpr ⟨closed_sup.mpr ⟨hb₀lam, closed_towerList_hereditarilyLt
      (hereditarilyLt_theta2_subset_lam
        (hereditarilyLt_theta1_subset_theta2 hereditarilyLt_aleph_two_mem_theta1))
      (hereditarilyLt_theta2_subset_lam (hereditarilyLt_theta1_subset_theta2
        (Level.models_mem_theta1 (L := level₀ h₀ hb₀) rfl)))⟩, hb₂lam⟩, hblam⟩)
  κ₀ := rfl
  κ₂ := rfl
  κlam := rfl
  le₀₂ := sup_le_sup_left (le_sup_left.trans le_sup_left) _
  le₂lam := sup_le_sup_left le_sup_left _
  towerList_le := (le_sup_right.trans le_sup_left).trans le_sup_right

theorem le_ofLists_L₀ : h₀ ≤ (ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam).L₀.h :=
  le_sup_right

theorem le_ofLists_L₂ : h₀ ⊔ h₂ ≤ (ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam).L₂.h :=
  sup_le ((le_sup_left.trans le_sup_left).trans le_sup_right) (le_sup_right.trans le_sup_right)

theorem le_ofLists_Llam : hlam ≤ (ofLists h₀ h₂ hlam hb₀ hb₀₂ hb₀lam hb₂ hb₂lam hblam).Llam.h :=
  le_sup_right.trans le_sup_right

end OfLists

variable (tw : Tower.{u}) {M M' N N' N'' P E E' x : ZFSet.{u}}

/-! ### The levels -/

theorem bounded₀ : Closed tw.L₀.h (H_ (aleph 2) : Set ZFSet.{u}) := by
  rw [← tw.κ₀]
  exact tw.L₀.bounded

theorem bounded₂ : Closed tw.L₂.h (H_ theta2 : Set ZFSet.{u}) := by
  rw [← tw.κ₂]
  exact tw.L₂.bounded

theorem boundedlam : Closed tw.Llam.h (H_ lam : Set ZFSet.{u}) := by
  rw [← tw.κlam]
  exact tw.Llam.bounded

theorem le₀lam : tw.L₀.h ≤ tw.Llam.h :=
  tw.le₀₂.trans tw.le₂lam

theorem isModel₀_iff : tw.L₀.IsModel M ↔
    (M : Set ZFSet.{u}).Countable ∧ M ⊆ H_ (aleph 2) ∧ Closed tw.L₀.h (M : Set ZFSet.{u}) := by
  rw [Level.IsModel, tw.κ₀]

theorem isModel₂_iff : tw.L₂.IsModel M ↔
    (M : Set ZFSet.{u}).Countable ∧ M ⊆ H_ theta2 ∧ Closed tw.L₂.h (M : Set ZFSet.{u}) := by
  rw [Level.IsModel, tw.κ₂]

theorem isModel_iff : tw.Llam.IsModel M ↔
    (M : Set ZFSet.{u}).Countable ∧ M ⊆ H_ lam ∧ Closed tw.Llam.h (M : Set ZFSet.{u}) := by
  rw [Level.IsModel, tw.κlam]

/-- Members of `𝔐` are closed under the `θ₂`-list (G1c IO-1). -/
theorem closed₂_of_isModel (hM : tw.Llam.IsModel M) : Closed tw.L₂.h (M : Set ZFSet.{u}) :=
  hM.closed.anti tw.le₂lam

/-- **G3 B7-iii** (Löwenheim–Skolem): every `x ∈ H(λ)` lies in some `M ∈ 𝔐`. -/
theorem exists_isModel_mem (hx : x ∈ H_ lam) : ∃ M : ZFSet.{u}, x ∈ M ∧ tw.Llam.IsModel M :=
  tw.Llam.exists_isModel_mem (by rw [tw.κlam]; exact hx)

/-! ### The tower list in closed sets -/

section Consts

variable {S : Set ZFSet.{u}}

theorem closed_towerList_of_closed₂ (hS : Closed tw.L₂.h S) : Closed (towerList tw.L₀.models) S :=
  hS.anti tw.towerList_le

/-- `H(ℵ₂)` lies in every set closed under the `θ₂`-list (G3 Z4(c): "`H(ℵ₂) ∈ M″`"). -/
theorem hereditarilyLt_aleph_two_mem_of_closed₂ (hS : Closed tw.L₂.h S) : H_ (aleph 2) ∈ S :=
  (closed_towerList.mp (tw.closed_towerList_of_closed₂ hS)).1

theorem models₀_mem_of_closed₂ (hS : Closed tw.L₂.h S) : tw.L₀.models ∈ S :=
  (closed_towerList.mp (tw.closed_towerList_of_closed₂ hS)).2.1

theorem clubAbove_mem_of_closed₂ (hS : Closed tw.L₂.h S) (hE : E ∈ S) (hx : x ∈ S) :
    clubAbove E x ∈ S :=
  (closed_towerList.mp (tw.closed_towerList_of_closed₂ hS)).2.2.1 E hE x hx

/-- **G3 Z5** ("`E′ ∈ M` whenever `E ∈ M`"). -/
theorem clubPrime_mem_of_closed₂ (hS : Closed tw.L₂.h S) (hE : E ∈ S) : clubPrime E ∈ S :=
  (closed_towerList.mp (tw.closed_towerList_of_closed₂ hS)).2.2.2 E hE

end Consts

/-! ### `E0` and `𝓔` -/

/-- `E0` (G3 §1.1): the club of the models of the level `ℵ₂`. -/
noncomputable def E0 : ZFSet.{u} :=
  tw.L₀.models

/-- `E ∈ 𝓔` (G3 §1.1; G1c IO-4: "`𝓔` is the set of *all* clubs `⊆ E0`"): `E` is a club in
`[H(ℵ₂)]^ℵ₀` with `E ⊆ E0`. -/
def IsClubE (E : ZFSet.{u}) : Prop :=
  IsZFClub (H_ (aleph 2)) E ∧ E ⊆ tw.E0

theorem mem_E0 : P ∈ tw.E0 ↔ tw.L₀.IsModel P :=
  Level.mem_models

theorem E0_eq : tw.E0 = closedSubs tw.L₀.h (H_ (aleph 2)) := by
  rw [E0, Level.models, tw.κ₀]

/-- `E0` is a club in `[H(ℵ₂)]^ℵ₀` (G3 §1.1; G1c IO-4). -/
theorem isZFClub_E0 : IsZFClub (H_ (aleph 2)) tw.E0 := by
  have h := tw.L₀.isZFClub_models
  rw [tw.κ₀] at h
  exact h

/-- **G3 Z4(e)**: `E0 ∈ H(θ₁)`. -/
theorem E0_mem_theta1 : tw.E0 ∈ H_ theta1 :=
  Level.models_mem_theta1 (L := tw.L₀) tw.κ₀

theorem isClubE_E0 : tw.IsClubE tw.E0 :=
  ⟨tw.isZFClub_E0, fun _ h ↦ h⟩

/-- `E_x ∈ 𝓔` for `x ∈ H(ℵ₂)` (G3 B7-iii). -/
theorem isClubE_clubAbove (hx : x ∈ H_ (aleph 2)) : tw.IsClubE (clubAbove tw.E0 x) :=
  ⟨tw.isZFClub_E0.clubAbove hx, fun _ hP ↦ clubAbove_subset hP⟩

/-- `E0` lies in every set closed under the `θ₂`-list (G3 B7-iii). -/
theorem E0_mem_of_closed₂ {S : Set ZFSet.{u}} (hS : Closed tw.L₂.h S) : tw.E0 ∈ S :=
  tw.models₀_mem_of_closed₂ hS

/-- **G3 Z4(b)** for `𝔐`: `M ∩ H(ℵ₂) ∈ E0` for `M ∈ 𝔐`. -/
theorem inter_aleph_two_mem_E0_of_isModel (hM : tw.Llam.IsModel M) :
    M ∩ H_ (aleph 2) ∈ tw.E0 := by
  have h := hM.trace tw.le₀lam
  rw [tw.κ₀] at h
  exact tw.mem_E0.mpr h

/-! ### Side models -/

/-- SM (G3 §1.2): the traces `M′ ∩ H(θ₁)` of the models `M′` of the level `θ₂`. -/
noncomputable def SM : ZFSet.{u} :=
  sideModels tw.L₂.h theta2 theta1

theorem mem_SM : N ∈ tw.SM ↔ IsTrace tw.L₂.h theta2 theta1 N :=
  mem_sideModels isRegular_theta1 aleph0_lt_theta1

theorem SM_subset : tw.SM ⊆ H_ theta1 :=
  sideModels_subset

/-- **G3 Z4(e)**: a set of side models lies in `H(θ₂)`. -/
theorem mem_theta2_of_subset_SM {A : ZFSet.{u}} (hA : A ⊆ tw.SM) : A ∈ H_ theta2 :=
  mem_theta2_of_subset_theta1 fun _ hx ↦ tw.SM_subset (hA hx)

/-- **G3 §1.3, Z4(d)** (`N_M ∈ SM`, "as witnessed by `M′ = M ∩ H(θ₂)`"; G1c IO-2). -/
theorem inter_theta1_mem_SM (hM : tw.Llam.IsModel M) : M ∩ H_ theta1 ∈ tw.SM :=
  inter_mem_sideModels tw.le₂lam tw.bounded₂ theta1_le_theta2 isRegular_theta1 aleph0_lt_theta1
    hM.countable hM.closed

/-- The trace at `θ₁` of a model of the level `θ₂` is a side model (G3 §1.2). -/
theorem inter_theta1_mem_SM_of_isModel₂ (hM : tw.L₂.IsModel M) : M ∩ H_ theta1 ∈ tw.SM :=
  inter_mem_sideModels le_rfl tw.bounded₂ theta1_le_theta2 isRegular_theta1 aleph0_lt_theta1
    hM.countable hM.closed

/-- **G3 Z4(d)** ("`M ∩ H(θ₂) ≺ H(θ₂)`"): for `M ∈ 𝔐`, `M ∩ H(θ₂)` is a model of the level `θ₂`.
-/
theorem isModel_inter_theta2 (hM : tw.Llam.IsModel M) : tw.L₂.IsModel (M ∩ H_ theta2) := by
  have h := hM.trace tw.le₂lam
  rw [tw.κ₂] at h
  exact h

theorem countable_of_mem_SM (hN : N ∈ tw.SM) : (N : Set ZFSet.{u}).Countable :=
  (tw.mem_SM.mp hN).countable

/-- **G3 Z4(b)**: side models are basic-closed (countable elements are subsets, finite subsets
are elements). -/
theorem isBasic_of_mem_SM (hN : N ∈ tw.SM) : IsBasic (N : Set ZFSet.{u}) :=
  (tw.mem_SM.mp hN).isBasic tw.L₂.basic_le isRegular_theta1 aleph0_lt_theta1

/-- `H(ℵ₂)` is an element of every side model (G3 Z4(c) proof: "Also `H(ℵ₂) ∈ M″`"). -/
theorem hereditarilyLt_aleph_two_mem_of_mem_SM (hN : N ∈ tw.SM) : H_ (aleph 2) ∈ N := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  exact ZFSet.mem_inter.mpr
    ⟨tw.hereditarilyLt_aleph_two_mem_of_closed₂ hM', hereditarilyLt_aleph_two_mem_theta1⟩

/-- `E0` is an element of every side model (G3 B7-iii). -/
theorem E0_mem_of_mem_SM (hN : N ∈ tw.SM) : tw.E0 ∈ N := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  exact ZFSet.mem_inter.mpr ⟨tw.E0_mem_of_closed₂ hM', tw.E0_mem_theta1⟩

/-- **G3 B7-iii, Observation 5.2.1** (`E_x ∈ 𝓔 ∩ N`): for a side model `N` and `x ∈ N ∩ H(ℵ₂)`,
the club `E_x = {P ∈ E0 : x ∈ P}` is an element of `N`. -/
theorem clubAbove_mem_of_mem_SM (hN : N ∈ tw.SM) (hx : x ∈ H_ (aleph 2)) (hxN : x ∈ N) :
    clubAbove tw.E0 x ∈ N := by
  obtain ⟨M', -, -, hM', rfl⟩ := tw.mem_SM.mp hN
  exact ZFSet.mem_inter.mpr ⟨tw.clubAbove_mem_of_closed₂ hM' (tw.E0_mem_of_closed₂ hM')
    (ZFSet.mem_inter.mp hxN).1, (tw.isZFClub_E0.clubAbove hx).mem_theta1⟩

/-- **G3 B7-iii** (`E_x ∈ 𝓔 ∩ N_M`): for `M ∈ 𝔐` and `x ∈ M ∩ H(ℵ₂)`, the club `E_x` is an element
of `N_M = M ∩ H(θ₁)` (and `E_x ∈ 𝓔`, `Tower.isClubE_clubAbove`). -/
theorem clubAbove_mem_inter_theta1 (hM : tw.Llam.IsModel M) (hx : x ∈ H_ (aleph 2))
    (hxM : x ∈ M) : clubAbove tw.E0 x ∈ M ∩ H_ theta1 :=
  tw.clubAbove_mem_of_mem_SM (tw.inter_theta1_mem_SM hM) hx
    (ZFSet.mem_inter.mpr ⟨hxM, hereditarilyLt_aleph_two_subset_theta1 hx⟩)

/-! ### G3 Z4(b) and Z4(c) for side models -/

/-- **G3 Z4(b)** (`N ∩ H(ℵ₂) ∈ E0`). -/
theorem inter_aleph_two_mem_E0 (hN : N ∈ tw.SM) : N ∩ H_ (aleph 2) ∈ tw.E0 := by
  rw [tw.E0_eq]
  exact (tw.mem_SM.mp hN).inter_mem_closedSubs tw.le₀₂ tw.bounded₀ aleph_two_lt_theta1.le

/-- **G3 Z4(b)** (`P ∈ E0 ∩ N ⇒ P ⊆ N`; G1c IO-3). -/
theorem subset_of_mem_E0_of_mem_SM (hN : N ∈ tw.SM) (hP : P ∈ tw.E0) (hPN : P ∈ N) : P ⊆ N :=
  (tw.mem_SM.mp hN).subset_of_mem_of_countable tw.L₂.basic_le isRegular_theta1 aleph0_lt_theta1
    hPN (tw.mem_E0.mp hP).countable

/-- **G3 Z4(b)** (`P ∈ E0 ∩ N ⇒ δ_P < δ_N`; G1c IO-3). -/
theorem delta_lt_of_mem_E0_of_mem_SM (hN : N ∈ tw.SM) (hP : P ∈ tw.E0) (hPN : P ∈ N) :
    delta (P : Set ZFSet.{u}) < delta (N : Set ZFSet.{u}) :=
  (tw.mem_SM.mp hN).delta_lt_of_mem_of_countable tw.L₂.basic_le isRegular_theta1
    aleph0_lt_theta1 hPN (tw.mem_E0.mp hP).countable

/-- **G3 Z4(c)**: `N ∈ N′` implies `N ⊆ N′` for side models. -/
theorem subset_of_mem_of_mem_SM (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM) (hmem : N ∈ N') : N ⊆ N' :=
  (tw.mem_SM.mp hN).subset_of_mem tw.L₂.basic_le (tw.mem_SM.mp hN') hmem

/-- **G3 Z4(c)**: `N ∈ N′` implies `δ_N < δ_{N′}` for side models. -/
theorem delta_lt_of_mem_of_mem_SM (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM) (hmem : N ∈ N') :
    delta (N : Set ZFSet.{u}) < delta (N' : Set ZFSet.{u}) :=
  (tw.mem_SM.mp hN).delta_lt_of_mem tw.L₂.basic_le (tw.mem_SM.mp hN') isRegular_theta1
    aleph0_lt_theta1 hmem

/-- **G3 Z4(c)**: `N ∈ N′` implies `N ∩ H(ℵ₂) ∈ N′` for a side model `N′`. -/
theorem inter_aleph_two_mem_of_mem_SM (hN' : N' ∈ tw.SM) (hmem : N ∈ N') :
    N ∩ H_ (aleph 2) ∈ N' :=
  (tw.mem_SM.mp hN').inter_mem_of_mem tw.L₂.basic_le isRegular_theta1 aleph0_lt_theta1 hmem
    (tw.hereditarilyLt_aleph_two_mem_of_mem_SM hN')

/-- **G3 Z4(c)**: membership is transitive on side models. -/
theorem mem_trans_of_mem_SM (hN' : N' ∈ tw.SM) (hN'' : N'' ∈ tw.SM) (h₁ : N ∈ N')
    (h₂ : N' ∈ N'') : N ∈ N'' :=
  (tw.mem_SM.mp hN').mem_trans tw.L₂.basic_le (tw.mem_SM.mp hN'') h₁ h₂

/-- **G3 Z4(c)**: `∈`-comparable side models of the same height are equal. -/
theorem eq_of_delta_eq_of_mem_SM (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM)
    (hcomp : N ∈ N' ∨ N = N' ∨ N' ∈ N)
    (hδ : delta (N : Set ZFSet.{u}) = delta (N' : Set ZFSet.{u})) : N = N' :=
  (tw.mem_SM.mp hN).eq_of_delta_eq tw.L₂.basic_le (tw.mem_SM.mp hN') isRegular_theta1
    aleph0_lt_theta1 hcomp hδ

/-- **G3 Z4(g)** (tilde commutes with restriction): for `∈`-comparable side models `N`, `N″`,
`N″ ∩ H(ℵ₂) ∈ N ↔ N″ ∈ N`. -/
theorem inter_aleph_two_mem_iff_of_mem_SM (hN : N ∈ tw.SM) (hN'' : N'' ∈ tw.SM)
    (hcomp : N'' ∈ N ∨ N'' = N ∨ N ∈ N'') : N'' ∩ H_ (aleph 2) ∈ N ↔ N'' ∈ N :=
  (tw.mem_SM.mp hN).inter_mem_iff_mem tw.L₂.basic_le isRegular_theta1 aleph0_lt_theta1
    aleph0_lt_aleph_two (tw.mem_SM.mp hN'') hcomp (tw.hereditarilyLt_aleph_two_mem_of_mem_SM hN)

/-! ### `𝓔` -/

/-- A basic-closed set meets `H(ℵ₂)` (it contains `∅`). -/
theorem inter_aleph_two_nonempty_of_isBasic (hS : IsBasic (M : Set ZFSet.{u})) :
    (M ∩ H_ (aleph 2)).Nonempty :=
  ZFSet.nonempty_of_mem
    (ZFSet.mem_inter.mpr ⟨hS.empty_mem, empty_mem_hereditarilyLt aleph0_lt_aleph_two.le⟩)

namespace IsClubE

variable {tw}

theorem isZFClub (hE : tw.IsClubE E) : IsZFClub (H_ (aleph 2)) E :=
  hE.1

theorem subset_E0 (hE : tw.IsClubE E) : E ⊆ tw.E0 :=
  hE.2

/-- Members of clubs in `𝓔` are models of the level `ℵ₂`. -/
theorem isModel (hE : tw.IsClubE E) (hP : P ∈ E) : tw.L₀.IsModel P :=
  tw.mem_E0.mp (hE.2 hP)

/-- **G3 Z4(e)**: clubs in `𝓔` lie in `H(θ₁)`. -/
theorem mem_theta1 (hE : tw.IsClubE E) : E ∈ H_ theta1 :=
  hE.1.mem_theta1

/-- **G3 Z1(a)**: `𝓔` is closed under `∩`. -/
theorem inter (hE : tw.IsClubE E) (hE' : tw.IsClubE E') : tw.IsClubE (E ∩ E') :=
  ⟨hE.1.inter hE'.1, fun _ hP ↦ hE.2 (ZFSet.mem_inter.mp hP).1⟩

/-- `E_x ∈ 𝓔` for `E ∈ 𝓔` and `x ∈ H(ℵ₂)` (G3 B7-iii, R2). -/
theorem clubAbove (hE : tw.IsClubE E) (hx : x ∈ H_ (aleph 2)) :
    tw.IsClubE (Carrier.clubAbove E x) :=
  ⟨hE.1.clubAbove hx, fun _ hP ↦ hE.2 (clubAbove_subset hP)⟩

/-- **G3 Z5 (E′-lemma)**: `E′ = {P ∈ E : P = ⋃(E ∩ P)} ∈ 𝓔` for `E ∈ 𝓔`. -/
theorem clubPrime (hE : tw.IsClubE E) : tw.IsClubE (Carrier.clubPrime E) := by
  refine ⟨?_, fun _ hP ↦ hE.2 (clubPrime_subset hP)⟩
  have h := Level.isZFClub_clubPrime (L := tw.L₀) (E := E) (by rw [tw.κ₀]; exact hE.1) hE.2
  rw [tw.κ₀] at h
  exact h

/-- **G3 Z3** (side-model clause): `N ∩ H(ℵ₂) ∈ E` for `N ∈ SM` and `E ∈ 𝓔 ∩ N`. -/
theorem inter_mem_of_mem_SM (hE : tw.IsClubE E) (hN : N ∈ tw.SM) (hEN : E ∈ N) :
    N ∩ H_ (aleph 2) ∈ E :=
  (tw.mem_SM.mp hN).inter_mem_club tw.L₂.basic_le tw.L₂.skCof_le hE.1 hEN
    hereditarilyLt_aleph_two_subset_theta1
    (inter_aleph_two_nonempty_of_isBasic (tw.isBasic_of_mem_SM hN))

/-- **G3 Z3**: `M ∩ H(ℵ₂) ∈ E` for `M ∈ 𝔐` and `E ∈ 𝓔 ∩ M`. -/
theorem inter_mem_of_isModel (hE : tw.IsClubE E) (hM : tw.Llam.IsModel M) (hEM : E ∈ M) :
    M ∩ H_ (aleph 2) ∈ E :=
  hM.inter_mem_club hE.1 hEM (inter_aleph_two_nonempty_of_isBasic hM.isBasic)

end IsClubE

/-! ### Conditions: G3 Z4(e), Z4(f), Cor. C step 3 -/

section Cond

variable {β : Type} [Encodable β] {adm : Set (Node.{u} β) → Prop}
  {passes : Set (Node.{u} β) → ZFSet.{u} → Prop}

/-- **G3 Z4(e)** (`∂(K) ⊆ H(θ₁)`). -/
theorem code_mem_theta1 (p : SCond β tw.SM adm passes) : p.code ∈ H_ theta1 :=
  SCond.code_mem_hereditarilyLt isRegular_theta1 aleph0_lt_theta1 tw.SM_subset p

/-- **G3 Z4(f)**: if `⌜q⌝ ∈ M′` for an `M′` closed under the `θ₂`-list (e.g. `M′ ∈ 𝔐`, by
`Tower.closed₂_of_isModel`), every `N″ ∈ N_q` is an element of `M′ ∩ H(θ₁)`. -/
theorem mem_inter_theta1_of_code_mem (hM' : Closed tw.L₂.h (M' : Set ZFSet.{u}))
    {q : SCond β tw.SM adm passes} (hq : q.code ∈ M') (hN'' : N'' ∈ q.Ns) :
    N'' ∈ M' ∩ H_ theta1 :=
  ZFSet.mem_inter.mpr ⟨((SCond.code_mem_iff (hM'.isBasic tw.L₂.basic_le) q).mp hq).2 hN'',
    tw.SM_subset (q.mem_SM N'' hN'')⟩

/-- **G3 Z4(f)**: if `⌜q⌝ ∈ M′` for an `M′` closed under the `θ₂`-list, every `N″ ∈ N_q` is a
subset of `M′ ∩ H(θ₁)`. -/
theorem subset_inter_theta1_of_code_mem (hM' : Closed tw.L₂.h (M' : Set ZFSet.{u}))
    {q : SCond β tw.SM adm passes} (hq : q.code ∈ M') (hN'' : N'' ∈ q.Ns) :
    N'' ⊆ M' ∩ H_ theta1 := fun _ hy ↦ by
  have hSM := q.mem_SM N'' hN''
  have hmem := ZFSet.mem_inter.mp (tw.mem_inter_theta1_of_code_mem hM' hq hN'')
  exact ZFSet.mem_inter.mpr ⟨(hM'.isBasic tw.L₂.basic_le).subset_of_mem N'' hmem.1
    (tw.countable_of_mem_SM hSM) hy, (tw.mem_SM.mp hSM).subset hy⟩

/-- **G3 Z4(f)**, heights (`X_q ⊆ T_{<δ_M}`): if `⌜q⌝ ∈ M ∈ 𝔐` and the `λ`-list contains G1b's
`tWit T c`, every node of `X_q` in `T` has height `< δ_M`. -/
theorem len_lt_of_code_mem {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
    (hW : tWit T c ≤ tw.Llam.h) (hT : ∀ α, (level T α).Countable) (hM : tw.Llam.IsModel M)
    {adm : Set (Node.{u} Bool) → Prop} {passes : Set (Node.{u} Bool) → ZFSet.{u} → Prop}
    {q : SCond Bool tw.SM adm passes} (hq : q.code ∈ M) {t : Node.{u} Bool} (ht : t ∈ q.X)
    (htT : t ∈ T) : t.len < delta1 (M : Set ZFSet.{u}) hM.countable :=
  ((hM.closed.tClosed hW).nodeCode_mem_iff hT hM.countable htT).mp
    (((SCond.code_mem_iff hM.isBasic q).mp hq).1 t ht)

/-- If `⌜p⌝ ∈ M′` for an `M′` closed under the `θ₂`-list, then `⌜X_p⌝ ∈ M′ ∩ H(ℵ₂)`. -/
theorem setCode_mem_of_code_mem (hM' : Closed tw.L₂.h (M' : Set ZFSet.{u}))
    {p : SCond β tw.SM adm passes} (hp : p.code ∈ M') : setCode p.X ∈ M' ∩ H_ (aleph 2) := by
  have hb := hM'.isBasic tw.L₂.basic_le
  exact ZFSet.mem_inter.mpr ⟨(hb.setCode_mem_iff_of_finite p.finite_X).mpr
    ((SCond.code_mem_iff hb p).mp hp).1, hereditarilyLt_mono
      (aleph_one_le_iff.mpr aleph0_lt_aleph_two)
      (setCode_mem_aleph_one_of_countable p.finite_X.countable)⟩

/-- **G3 Cor. C step 3, Observation 5.2.1** (`E_{X_p} ∈ 𝓔 ∩ N`): if `⌜p⌝ ∈ M′` for an `M′` closed
under the `θ₂`-list (a model `M̂′` of the level `θ₂`, or `M ∈ 𝔐`), then `E_{X_p}` is an element of
`M′ ∩ H(θ₁)`. It lies in `𝓔` by `Tower.isClubE_clubAbove`. -/
theorem clubAbove_setCode_mem_of_code_mem (hM' : Closed tw.L₂.h (M' : Set ZFSet.{u}))
    {p : SCond β tw.SM adm passes} (hp : p.code ∈ M') :
    clubAbove tw.E0 (setCode p.X) ∈ M' ∩ H_ theta1 := by
  have hX := ZFSet.mem_inter.mp (tw.setCode_mem_of_code_mem hM' hp)
  exact ZFSet.mem_inter.mpr ⟨tw.clubAbove_mem_of_closed₂ hM' (tw.E0_mem_of_closed₂ hM') hX.1,
    (tw.isZFClub_E0.clubAbove hX.2).mem_theta1⟩

/-! ### Observation 5.2.1 and Corollary C at the tower -/

/-- **G3 Observation 5.2.1, first step, at the tower.** If `X_p` passes at `M̂′ ∩ H(θ₁)` for every
model `M̂′` of the level `θ₂` with `⌜p⌝ ∈ M̂′` (in G3: `E_{X_p} ∈ 𝓔 ∩ N̂` by
`Tower.clubAbove_setCode_mem_of_code_mem`, and no `P ∈ E_{X_p}` rejects `X_p` by [10] 5.17), some
`q ≤ p` has `X_q = X_p` and one more side model. -/
theorem exists_addTop (p : SCond β tw.SM adm passes)
    (hpass : ∀ M : ZFSet.{u}, tw.L₂.IsModel M → p.code ∈ M → passes p.X (M ∩ H_ theta1)) :
    ∃ q ≤ p, q.X = p.X ∧ ∃ Ntop ∉ p.Ns, q.Ns = insert Ntop p.Ns :=
  SCond.exists_addTop tw.L₂.basic_le tw.bounded₂ theta1_le_theta2 isRegular_theta1
    aleph0_lt_theta1 p fun M hMS hMc hM hpM ↦ hpass M (tw.isModel₂_iff.mpr ⟨hMc, hMS, hM⟩) hpM

/-- **G3 Observation 5.2.1, density of `D_k = {s : |N_s| ≥ k}` at the tower.** -/
theorem exists_le_ncard (p : SCond β tw.SM adm passes)
    (hpass : ∀ M : ZFSet.{u}, tw.L₂.IsModel M → setCode p.X ∈ M → passes p.X (M ∩ H_ theta1))
    (k : ℕ) : ∃ q ≤ p, q.X = p.X ∧ k ≤ q.Ns.ncard :=
  SCond.exists_le_ncard tw.L₂.basic_le tw.bounded₂ theta1_le_theta2 isRegular_theta1
    aleph0_lt_theta1 p
    (fun M hMS hMc hM hXM ↦ hpass M (tw.isModel₂_iff.mpr ⟨hMc, hMS, hM⟩) hXM) k

/-- **G3 Corollary C (§3.3) at the tower.** If `X_p` passes at `N_M` whenever `⌜p⌝ ∈ M ∈ 𝔐`
(Cor. C step 3), canonical properness (Def 5.19′) gives `Forcing.IsProper`. -/
theorem isProper_of_isCanonicallyProper
    (hpass : ∀ M : ZFSet.{u}, tw.Llam.IsModel M →
      ∀ p : SCond β tw.SM adm passes, p.code ∈ M → passes p.X (M ∩ H_ theta1))
    (hcan : IsCanonicallyProper (SCond.code : SCond β tw.SM adm passes → ZFSet.{u}) SCond.Ns
      tw.Llam.h (H_ lam) theta1) :
    Forcing.IsProper (SCond β tw.SM adm passes) :=
  Level.isProper_of_isCanonicallyProper tw.Llam tw.L₂ tw.κlam tw.κ₂ tw.le₂lam hpass hcan

/-- **PFA at the tower** (G3 22.10; G1c A.3): under the hypotheses of
`Tower.isProper_of_isCanonicallyProper`, every `p₀` and every family of at most `ℵ₁` sets dense
below `p₀` admit a generic filter containing `p₀`. -/
theorem exists_generic_mem_of_isCanonicallyProper (hpfa : Forcing.ProperForcingAxiom.{u})
    (hpass : ∀ M : ZFSet.{u}, tw.Llam.IsModel M →
      ∀ p : SCond β tw.SM adm passes, p.code ∈ M → passes p.X (M ∩ H_ theta1))
    (hcan : IsCanonicallyProper (SCond.code : SCond β tw.SM adm passes → ZFSet.{u}) SCond.Ns
      tw.Llam.h (H_ lam) theta1)
    (p₀ : SCond β tw.SM adm passes) (𝒟 : Set (Set (SCond β tw.SM adm passes)))
    (hdense : ∀ D ∈ 𝒟, Forcing.IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (SCond β tw.SM adm passes), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := tw.isProper_of_isCanonicallyProper hpass hcan
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

end Cond

/-! ### Smoke test: a tower with G1b's T-witness list -/

section TWit

variable {T : Set (Node.{u} Bool)} (c : Node.{u} Bool → ℕ) (hT : ∀ α, (level T α).Countable)
  {x : ZFSet.{u}} (hx : x ∈ H_ (aleph 2))

theorem aleph_two_le_theta2 : aleph 2 ≤ (theta2 : Cardinal.{u}) :=
  aleph_two_lt_theta1.le.trans theta1_le_theta2

theorem aleph_two_le_lam : aleph 2 ≤ (lam : Cardinal.{u}) :=
  aleph_two_le_theta2.trans theta2_le_lam

/-- **Smoke test for `Tower.ofLists`** (G3 §5.1; G1c IO-4: "G1b's `w0`–`w7` are in the
`E0`-list"): the tower whose `E0`-list is G1b's T-witness list `tWit T c` with one constant
`x ∈ H(ℵ₂)` (G3: a code of `T`, `K`, `W⃗`), for a tree `T` with countable levels. -/
noncomputable def ofTWit : Tower.{u} :=
  ofLists (tWit T c ⊔ skConst x) (skConst x) (skConst x)
    (closed_sup.mpr ⟨closed_tWit_hereditarilyLt hT isRegular_aleph_two le_rfl,
      closed_skConst.mpr hx⟩)
    (closed_sup.mpr ⟨closed_tWit_hereditarilyLt hT isRegular_theta2 aleph_two_le_theta2,
      closed_skConst.mpr (hereditarilyLt_mono aleph_two_le_theta2 hx)⟩)
    (closed_sup.mpr ⟨closed_tWit_hereditarilyLt hT isRegular_lam aleph_two_le_lam,
      closed_skConst.mpr (hereditarilyLt_mono aleph_two_le_lam hx)⟩)
    (closed_skConst.mpr (hereditarilyLt_mono aleph_two_le_theta2 hx))
    (closed_skConst.mpr (hereditarilyLt_mono aleph_two_le_lam hx))
    (closed_skConst.mpr (hereditarilyLt_mono aleph_two_le_lam hx))

theorem tWit_le_ofTWit_L₀ : tWit T c ≤ (ofTWit c hT hx).L₀.h :=
  le_sup_left.trans le_sup_right

/-- In `Tower.ofTWit`, the members of `E0` have G1b's closure properties, so they are T-models
(G1b Lemma 0, `TClosed.toTModel`). -/
theorem tClosed_of_mem_E0_ofTWit {P : ZFSet.{u}} (hP : P ∈ (ofTWit c hT hx).E0) :
    TClosed T c (P : Set ZFSet.{u}) :=
  ((ofTWit c hT hx).mem_E0.mp hP).closed.tClosed (tWit_le_ofTWit_L₀ c hT hx)

/-- In `Tower.ofTWit`, side models are T-models (G3 Z4(b); G1c IO-2). -/
theorem tClosed_of_mem_SM_ofTWit {N : ZFSet.{u}} (hN : N ∈ (ofTWit c hT hx).SM) :
    TClosed T c (N : Set ZFSet.{u}) :=
  ((ofTWit c hT hx).mem_SM.mp hN).tClosed
    ((tWit_le_ofTWit_L₀ c hT hx).trans (ofTWit c hT hx).le₀₂) hT isRegular_theta1
    aleph_two_lt_theta1.le

/-- In `Tower.ofTWit`, the constant `x` lies in every member of `𝔐`. -/
theorem mem_of_isModel_ofTWit {M : ZFSet.{u}} (hM : (ofTWit c hT hx).Llam.IsModel M) : x ∈ M :=
  closed_skConst.mp (hM.closed.anti (le_sup_right.trans le_sup_right))

end TWit

end Tower

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
