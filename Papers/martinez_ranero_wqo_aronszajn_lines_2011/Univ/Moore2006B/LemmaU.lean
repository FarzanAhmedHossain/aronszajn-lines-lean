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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Basic
public import Mathlib.Logic.Encodable.Pi

/-!
# Lemma U (G3 §1.4, §3.1)

Fix a K5 witness sequence `W⃗ = ⟨W^{m+1} : m < ω⟩` for `T` and `K` (`W : ∀ m, KWit T K m`; G3 §1.2,
U.0(d)) and a tower `tw` that is **adequate** for `(T, c, K, W⃗)`: its `ℵ₂`-list contains G1b's
T-witness list `tWit T c` and the K5 witness list `kWit T K W` (`Adequate`). Closure under the K5
witness list replaces every use of elementarity in G3 U.3–U.5 (ledger EL-13–EL-15, G3 §5.2):

* `β ↦ min(E^{m+1} \ (β+1))` (`nextE`): `δ_M ∈ E^{m+1}` for all models `M` (`delta1_mem_E`;
  U.3, U.4, EL-13);
* `ξ ↦ U^{m+1} ξ` and `ξ ↦ V^{m+1} ξ` (U.4, U.5, EL-14);
* `Z ↦ R_Z` and `w_Z : R ↦ Z` (`zOf`; U.4, U.5, EL-14, EL-15).

For `N ∈ SM` with `δ = δ_N` and finite `X ⊆ T`, `X_0 = X ∩ T_{<δ}` is `lowPart X δ` and
`Y = (X \ X_0) ↾ δ` is `yOf X δ`.

* `rej_iff_rej_yOf`: **U.1**, the reduction to `Y`.
* `exists_club_not_rej_of_yOf_eq_empty`: **U.2** (`n = 0`).
* `exists_club_rej_of_case1`: **U.4** (Case 1 ⇒ every `P` in a club rejects), with KLMV 2.6 (⇐).
* `exists_club_not_rej_of_not_case1`: **U.3 + U.5** (not Case 1 ⇒ Case 2 ⇒ no `P` in a club
  rejects), with KLMV 2.6 (⇒).
* `passes_iff_passCrit`: **U.6**: `X` passes at `N` iff `PassCrit W X δ_N`.
* `lemmaU_a`, `lemmaU_b`: **Lemma U (a), (b)**; `lemmaU_a_of_phiPFA`, `lemmaU_b_of_phiPFA`: the same
  with `W⃗` obtained from K5 (`PhiPFA`) under PFA (G3 U.0(d)).

Deviation (documented): `Y` is regarded as a node of `T^[n]` through *any* enumeration, not only the
lexicographic one. U.4 and U.5 never use the order of the enumeration, so Case 1 for one enumeration
gives "fails" and its failure gives "passes"; `PassCrit` quantifies over all enumerations, and
`passes_iff_passCrit` shows that all of them give the same answer.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

/-! ### The K5 witness list (G3 §1.2, ledger EL-13–EL-15) -/

section KWitList

variable (T K : Set (Node.{u} Bool))

open scoped Classical in
/-- **`w_Z`** (G3 U.4, ledger EL-14): an uncountable `Z ⊆ T` with `R = R_Z`, if there is one, and
`∅` otherwise. -/
noncomputable def zOf (n : ℕ) (R : Set (Node.{u} (Fin n → Bool))) : Set (Node.{u} Bool) :=
  if h : ∃ Z ⊆ T, ¬ Z.Countable ∧ R = RZ T K n Z then h.choose else ∅

variable {T K}

theorem zOf_subset (n : ℕ) (R : Set (Node.{u} (Fin n → Bool))) : zOf T K n R ⊆ T := by
  unfold zOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact empty_subset T

theorem zOf_spec {n : ℕ} {R : Set (Node.{u} (Fin n → Bool))}
    (h : ∃ Z ⊆ T, ¬ Z.Countable ∧ R = RZ T K n Z) :
    ¬ (zOf T K n R).Countable ∧ R = RZ T K n (zOf T K n R) := by
  unfold zOf
  split_ifs
  exact h.choose_spec.2

variable (T K) (W : ∀ m : ℕ, KWit T K m)

/-- **The K5 witness list** (G3 §1.2, §5.2; ledger EL-13–EL-15): for every `m`, the functions
`ξ ↦ U^{m+1} ξ`, `ξ ↦ V^{m+1} ξ`, `β ↦ min(E^{m+1} \ (β+1))` (`nextE`), `Z ↦ R_Z` (in `T^[m+1]`)
and `w_Z : R ↦ Z` (`zOf`), on codes. -/
noncomputable def kWit : Skolem.{u} :=
  skISup fun m : ℕ ↦
    skMap ordCode setCode (W m).U ⊔ skMap ordCode setCode (W m).V ⊔
      skMap ordCode ordCode (nextE (W m).E) ⊔ skMap setCode setCode (RZ T K (m + 1)) ⊔
      skMap setCode setCode (zOf T K (m + 1))

/-- The closure properties given by the K5 witness list `kWit T K W`, on codes. -/
structure KClosed (M : Set ZFSet.{u}) : Prop where
  /-- EL-14: `U^{m+1} ξ ∈ M` for `ξ ∈ M`. -/
  U_mem : ∀ m ξ, ordCode ξ ∈ M → setCode ((W m).U ξ) ∈ M
  /-- `V^{m+1} ξ ∈ M` for `ξ ∈ M` (U.5). -/
  V_mem : ∀ m ξ, ordCode ξ ∈ M → setCode ((W m).V ξ) ∈ M
  /-- EL-13: `min(E^{m+1} \ (β+1)) ∈ M` for `β ∈ M`. -/
  nextE_mem : ∀ m ξ, ordCode ξ ∈ M → ordCode (nextE (W m).E ξ) ∈ M
  /-- EL-15: `R_Z ∈ M` for `Z ∈ M`. -/
  RZ_mem : ∀ m (Z : Set (Node.{u} Bool)), setCode Z ∈ M → setCode (RZ T K (m + 1) Z) ∈ M
  /-- EL-14 (`w_Z`): the chosen `Z` with `R = R_Z` is in `M` for `R ∈ M`. -/
  zOf_mem : ∀ m (R : Set (Node.{u} (Fin (m + 1) → Bool))), setCode R ∈ M →
    setCode (zOf T K (m + 1) R) ∈ M

variable {T K W}

/-- A set closed under a Skolem family `h ≥ kWit T K W` has the closure properties
`KClosed T K W`. -/
theorem kClosed_of_closed {h : Skolem.{u}} (hh : kWit T K W ≤ h) {M : Set ZFSet.{u}}
    (hM : Closed h M) : KClosed T K W M := by
  have hW : Closed (kWit T K W) M := hM.anti hh
  simp only [kWit, closed_skISup, closed_sup] at hW
  exact
    { U_mem := fun m _ hξ ↦ (hW m).1.1.1.1.skMap_mem ordCode_injective hξ
      V_mem := fun m _ hξ ↦ (hW m).1.1.1.2.skMap_mem ordCode_injective hξ
      nextE_mem := fun m _ hξ ↦ (hW m).1.1.2.skMap_mem ordCode_injective hξ
      RZ_mem := fun m _ hZ ↦ (hW m).1.2.skMap_mem setCode_injective hZ
      zOf_mem := fun m _ hR ↦ (hW m).2.skMap_mem setCode_injective hR }

/-- **The K5 witness list is bounded at every `H(κ)`, `κ ≥ ℵ₂` regular** (G3 §1.2: `W⃗ ∈ H(ℵ₂)`;
§5.2): its values are codes of countable ordinals and of sets of at most `ℵ₁` nodes of `T` or of
`T^[m+1]`. -/
theorem closed_kWit_hereditarilyLt (hT : IsATree T) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (h2 : aleph 2 ≤ κ) : Closed (kWit T K W) (H_ κ : Set ZFSet.{u}) := by
  have h1 : ℵ₀ < κ := aleph0_lt_aleph_two.trans_le h2
  have hA1 : (ℵ₁ : Cardinal.{u}) ≤ κ := (aleph_le_aleph.mpr one_le_two).trans h2
  have h0 : (∅ : ZFSet.{u}) ∈ (H_ κ : Set ZFSet.{u}) := (isBasic_hereditarilyLt hκ h1).empty_mem
  have hord : ∀ ξ, ordCode ξ ∈ H_ κ := fun ξ ↦
    ZFSet.hereditarilyLt_mono hA1 (ordCode_mem_aleph_one ξ)
  have hset : ∀ Z ⊆ T, setCode Z ∈ H_ κ := fun Z hZ ↦ setCode_mem_hereditarilyLt h2
    ((mk_le_mk_of_subset hZ).trans (card_le_aleph_one_of_countable_level hT.countable_level))
  have hsetN : ∀ (m : ℕ) (R : Set (Node.{u} (Fin (m + 1) → Bool))), R ⊆ TN T (m + 1) →
      setCode R ∈ H_ κ := fun m R hR ↦ setCode_mem_hereditarilyLt h2
    ((mk_le_mk_of_subset hR).trans
      (card_le_aleph_one_of_countable_level (isATree_TN hT m).countable_level))
  have hU : ∀ m ξ, (W m).U ξ ⊆ TN T (m + 1) := fun m ξ ↦ by
    rcases (W m).U_mem ξ with h | h
    · exact (isSubtree_of_mem_RN' hT.isLowerSet h).1
    · rw [h]
      exact empty_subset _
  have hV : ∀ m ξ, (W m).V ξ ⊆ TN T (m + 1) := fun m ξ ↦ by
    rcases (W m).V_mem ξ with h | h
    · exact h.1.1
    · rw [h]
      exact empty_subset _
  simp only [kWit, closed_skISup, closed_sup]
  exact fun m ↦ ⟨⟨⟨⟨closed_skMap_of h0 fun ξ ↦ hsetN m _ (hU m ξ),
    closed_skMap_of h0 fun ξ ↦ hsetN m _ (hV m ξ)⟩, closed_skMap_of h0 fun _ ↦ hord _⟩,
    closed_skMap_of h0 fun Z ↦ hsetN m _ (RZ_subset_TN Z)⟩,
    closed_skMap_of h0 fun R ↦ hset _ (zOf_subset _ R)⟩

/-- **G3 U.3, U.4** (ledger EL-13): a countable basic-closed `M` with the K5 closure properties has
`δ_M ∈ E^{m+1}`. Closure under `β ↦ min(E^{m+1} \ (β+1))` makes `E^{m+1} ∩ δ_M` unbounded in
`δ_M`, so `δ_M` is a strict accumulation point of the closed set `E^{m+1}` (Lemma ACC). -/
theorem delta1_mem_E {M : Set ZFSet.{u}} (hM : IsBasic M) (hMc : M.Countable)
    (hK : KClosed T K W M) (m : ℕ) : delta1 M hMc ∈ (W m).E := by
  refine acc_subset (W m).isClub_E.dirSupClosed
    ⟨(hM.isSuccLimit_delta1 hMc).not_isMin, fun η hη ↦ ?_⟩
  have hηM := (hM.ordCode_mem_iff_lt_delta1 hMc).mpr hη
  exact ⟨nextE (W m).E η, nextE_mem (W m).isClub_E.isCofinal η,
    lt_nextE (W m).isClub_E.isCofinal η,
    (hM.ordCode_mem_iff_lt_delta1 hMc).mp (hK.nextE_mem m η hηM)⟩

end KWitList

/-! ### Adequate towers -/

/-- **Adequacy of a tower** for `(T, c, K, W⃗)` (G3 §1.2, §5.1–§5.2): the `ℵ₂`-list contains G1b's
T-witness list `tWit T c` and the K5 witness list `kWit T K W`. (The side models then have both
closure properties as well, `closed_of_mem_SM`.) -/
structure Adequate (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) (W : ∀ m : ℕ, KWit T K m) : Prop where
  tWit_le : tWit T c ≤ tw.L₀.h
  kWit_le : kWit T K W ≤ tw.L₀.h

/-! ### `X_0`, `Y` and the reduction U.1 -/

section Reduction

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {K : Set (Node.{u} Bool)}
  {X : Set (Node.{u} Bool)} {δ : Omega1.{u}}

/-- `X_0 = X ∩ T_{<δ}` (G3 §3.1). -/
def lowPart (X : Set (Node.{u} Bool)) (δ : Omega1.{u}) : Set (Node.{u} Bool) :=
  {t ∈ X | t.len < δ}

/-- `Y = (X \ X_0) ↾ δ` (G3 §3.1), where `X \ X_0 = {t ∈ X : δ ≤ ht t}`. -/
noncomputable def yOf (X : Set (Node.{u} Bool)) (δ : Omega1.{u}) : Set (Node.{u} Bool) :=
  restrictSet {t ∈ X | δ ≤ t.len} δ

theorem lowPart_finite (hX : X.Finite) (δ : Omega1.{u}) : (lowPart X δ).Finite :=
  hX.subset (sep_subset _ _)

theorem yOf_finite (hX : X.Finite) (δ : Omega1.{u}) : (yOf X δ).Finite :=
  (hX.subset (sep_subset _ _)).image _

theorem yOf_subset (hT : IsATree T) (hXT : X ⊆ T) (δ : Omega1.{u}) : yOf X δ ⊆ T := by
  rintro _ ⟨t, ht, rfl⟩
  exact hT.trunc_mem (hXT ht.1) δ

/-- `Y ⊆ T_δ`. -/
theorem len_of_mem_yOf {s : Node.{u} Bool} (hs : s ∈ yOf X δ) : s.len = δ := by
  obtain ⟨t, ht, rfl⟩ := hs
  exact Node.len_trunc_of_le ht.2

/-- `X ↾ γ ↾ γ′ = X ↾ γ′` for `γ′ ≤ γ`. -/
theorem restrictSet_restrictSet (X : Set (Node.{u} Bool)) {γ γ' : Omega1.{u}} (h : γ' ≤ γ) :
    restrictSet (restrictSet X γ) γ' = restrictSet X γ' := by
  simp only [restrictSet, image_image, Node.trunc_trunc, min_eq_right h]

/-- **G3 U.1** for T-models: if `δ_P ≤ δ` and every node of `X` of height `< δ` has height
`< δ_P` (i.e. `X_0 ⊆ P`, by (C1)), then `P` rejects `X` iff it rejects `Y = (X \ X_0) ↾ δ`:
`X \ P = X \ X_0` and `(X \ P) ↾ δ_P = Y ↾ δ_P`, and [M06] 5.16 applies. -/
theorem rejects_iff_rejects_yOf (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (M : TModel T c) (hX : X.Finite) (hMδ : M.δ ≤ δ) (hlow : ∀ t ∈ X, t.len < δ → t.len < M.δ) :
    Rejects M K X ↔ Rejects M K (yOf X δ) := by
  have hhigh : {t ∈ X | M.δ ≤ t.len} = {t ∈ X | δ ≤ t.len} := by
    ext t
    simp only [mem_sep_iff]
    refine and_congr_right fun ht ↦ ⟨fun hle ↦ ?_, fun hle ↦ hMδ.trans hle⟩
    by_contra hlt
    exact absurd hle (not_le.mpr (hlow t ht (not_le.mp hlt)))
  calc Rejects M K X ↔ Rejects M K {t ∈ X | M.δ ≤ t.len} := prop_5_16_outside hT hc M hX
    _ ↔ Rejects M K {t ∈ X | δ ≤ t.len} := by rw [hhigh]
    _ ↔ Rejects M K (restrictSet {t ∈ X | δ ≤ t.len} M.δ) := prop_5_16_restrict M
    _ ↔ Rejects M K (restrictSet (yOf X δ) M.δ) := by rw [yOf, restrictSet_restrictSet _ hMδ]
    _ ↔ Rejects M K (yOf X δ) := (prop_5_16_restrict M).symm

variable {tw : Tower.{u}}

/-- **G3 U.1** (reduction): for `P ∈ E0` with `X_0 ∈ P` and `δ_P ≤ δ`, `P` rejects `X` iff `P`
rejects `Y = (X \ X_0) ↾ δ`. -/
theorem rej_iff_rej_yOf (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hW : tWit T c ≤ tw.L₀.h) (hX : X.Finite) (hXT : X ⊆ T) {P : ZFSet.{u}} (hP : P ∈ tw.E0)
    (hX0 : setCode (lowPart X δ) ∈ P)
    (hPδ : delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) ≤ δ) :
    Rej T c K X P ↔ Rej T c K (yOf X δ) P := by
  have hPT := tClosed_of_mem_E0 hW hP
  have hPc := countable_of_mem_E0 hP
  rw [rej_iff hT.aTree hPT hPc, rej_iff hT.aTree hPT hPc]
  refine rejects_iff_rejects_yOf hT hc _ hX (by rw [TClosed.toTModel_δ]; exact hPδ)
    fun t ht htδ ↦ ?_
  rw [TClosed.toTModel_δ]
  exact (hPT.nodeCode_mem_iff hT.aTree.countable_level hPc (hXT ht)).mp
    (((isBasic_of_mem_E0 hP).setCode_mem_iff_of_finite (lowPart_finite hX δ)).mp hX0 t
      ⟨ht, htδ⟩)

/-- `X_0 ∈ N` for `N ∈ SM` and `δ = δ_N` (G3 §3.1, Z4(b)). -/
theorem setCode_lowPart_mem (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T) (hX : X.Finite)
    (hXT : X ⊆ T) {N : ZFSet.{u}} (hN : N ∈ tw.SM) :
    setCode (lowPart X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN))) ∈ N := by
  have hNT := tClosed_of_mem_SM hW hT.countable_level hN
  refine ((tw.isBasic_of_mem_SM hN).setCode_mem_iff_of_finite
    (lowPart_finite hX _)).mpr fun t ht ↦ ?_
  exact (hNT.nodeCode_mem_iff hT.countable_level (tw.countable_of_mem_SM hN) (hXT ht.1)).mpr ht.2

end Reduction

/-! ### Case 1 and the pass criterion -/

section Cases

variable {T K : Set (Node.{u} Bool)}

/-- **Case 1 of G3 U.3** for `σ ∈ T^[m+1]` (K5 (2)(b)): there is `δ_Y < ht σ` such that for every
`ν ∈ E^{m+1}` with `δ_Y < ν < ht σ` there is `ξ < ν` with `σ ↾ ν ∈ U^{m+1} ξ`. -/
def Case1 {m : ℕ} (w : KWit T K m) (σ : Node.{u} (Fin (m + 1) → Bool)) : Prop :=
  ∃ δY < σ.len, ∀ ν ∈ w.E, δY < ν → ν < σ.len → ∃ ξ < ν, σ.trunc ν ∈ w.U ξ

/-- **The pass criterion** (G3 U.6): no enumeration `e` of `Y = (X \ X_0) ↾ δ` satisfies Case 1 for
the node `ofCols δ e` of `T^[m+1]`. It depends only on `W⃗`, `X` and `δ`. (G3 uses the lexicographic
enumeration; `passes_iff_passCrit` shows that every enumeration gives the same answer.) -/
def PassCrit (W : ∀ m : ℕ, KWit T K m) (X : Set (Node.{u} Bool)) (δ : Omega1.{u}) : Prop :=
  ∀ (m : ℕ) (e : Fin (m + 1) → Node.{u} Bool), range e = yOf X δ → ¬ Case1 (W m) (ofCols δ e)

variable {X : Set (Node.{u} Bool)} {δ : Omega1.{u}} {m : ℕ} {e : Fin (m + 1) → Node.{u} Bool}

theorem len_of_range_eq_yOf (he : range e = yOf X δ) (j : Fin (m + 1)) : (e j).len = δ :=
  len_of_mem_yOf (he ▸ mem_range_self j)

theorem ofCols_mem_TN_of_range_eq_yOf (hT : IsATree T) (hXT : X ⊆ T) (he : range e = yOf X δ) :
    ofCols δ e ∈ TN T (m + 1) :=
  ofCols_mem_TN (len_of_range_eq_yOf he) fun j ↦ yOf_subset hT hXT δ (he ▸ mem_range_self j)

/-- The columns of `ofCols δ e` enumerate `Y`. -/
theorem range_col_ofCols_of_range_eq_yOf (he : range e = yOf X δ) :
    range (col (ofCols δ e)) = yOf X δ := by
  rw [show col (ofCols δ e) = e from funext (col_ofCols (len_of_range_eq_yOf he)), he]

end Cases

/-! ### U.2, U.4, U.5 -/

section Main

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {W : ∀ m : ℕ, KWit T K m} {X : Set (Node.{u} Bool)} {N : ZFSet.{u}}

theorem ordCode_mem_aleph_two (ξ : Omega1.{u}) : ordCode ξ ∈ H_ (aleph 2 : Cardinal.{u}) :=
  hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one ξ)

/-- The club `{P ∈ E0 : X_0 ∈ P, x ∈ P}` lies in `𝓔 ∩ N`, for `x ∈ H(ℵ₂) ∩ N` (G3 U.4, U.5). -/
theorem clubAbove_clubAbove_lowPart (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T) (hX : X.Finite)
    (hXT : X ⊆ T) (hN : N ∈ tw.SM) {x : ZFSet.{u}} (hx : x ∈ H_ (aleph 2)) (hxN : x ∈ N) :
    tw.IsClubE (clubAbove (clubAbove tw.E0
        (setCode (lowPart X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN))))) x) ∧
      clubAbove (clubAbove tw.E0
        (setCode (lowPart X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN))))) x ∈ N := by
  have hX0H := setCode_mem_aleph_two_of_finite (lowPart_finite hX
    (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)))
  have hX0N := setCode_lowPart_mem hW hT hX hXT hN
  exact ⟨(tw.isClubE_clubAbove hX0H).clubAbove hx,
    clubAbove_mem_of_mem_SM' (tw.isClubE_clubAbove hX0H) hN
      (tw.clubAbove_mem_of_mem_SM hN hX0H hX0N) hx hxN⟩

/-- **G3 U.2** (`n = 0`): if `Y = ∅`, then no `P ∈ E_{X_0} ∩ N` rejects `X`, where
`E_{X_0} = {P ∈ E0 : X_0 ∈ P} ∈ 𝓔 ∩ N`. -/
theorem exists_club_not_rej_of_yOf_eq_empty (hW : tWit T c ≤ tw.L₀.h) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hX : X.Finite) (hXT : X ⊆ T) (hN : N ∈ tw.SM)
    (hY : yOf X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)) = ∅) :
    ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧ ∀ P ∈ E, P ∈ N → ¬ Rej T c K X P := by
  have hX0H := setCode_mem_aleph_two_of_finite (lowPart_finite hX
    (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)))
  have hX0N := setCode_lowPart_mem hW hT.aTree hX hXT hN
  refine ⟨_, tw.isClubE_clubAbove hX0H, tw.clubAbove_mem_of_mem_SM hN hX0H hX0N,
    fun P hP hPN hrej ↦ ?_⟩
  obtain ⟨hPE0, hX0P⟩ := mem_clubAbove.mp hP
  rw [rej_iff_rej_yOf hT hc hW hX hXT hPE0 hX0P
    (delta1_lt_of_mem_E0_of_mem_SM hN hPE0 hPN).le, hY] at hrej
  exact not_rej_empty P hrej

/-- **G3 U.4** (Case 1 ⇒ every `P` in a club rejects): if an enumeration `e` of `Y` satisfies
Case 1, with `δ_Y`, then every `P ∈ E1 ∩ N` rejects `X`, where
`E1 = {P ∈ E0 : X_0 ∈ P, δ_Y < δ_P} ∈ 𝓔 ∩ N`. For such `P`: `δ_Y < δ_P < δ` and `δ_P ∈ E^{m+1}`,
so `Y ↾ δ_P ∈ U ξ` for some `ξ < δ_P`; `U ξ ∈ P` is nonempty, hence in `R′_{m+1}`, and
`U ξ = R_Z` with `Z = w_Z(U ξ) ∈ P`; KLMV 2.6 (⇐) (`rejects_of_trunc_mem_RZ`) and U.1 finish. -/
theorem exists_club_rej_of_case1 (hA : Adequate tw T c K W) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hX : X.Finite) (hXT : X ⊆ T) (hN : N ∈ tw.SM) {m : ℕ}
    {e : Fin (m + 1) → Node.{u} Bool}
    (he : range e = yOf X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)))
    (h1 : Case1 (W m) (ofCols (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)) e)) :
    ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧ ∀ P ∈ E, P ∈ N → Rej T c K X P := by
  obtain ⟨δY, hδY, hU⟩ := h1
  have hδYN : ordCode δY ∈ N :=
    ((tw.isBasic_of_mem_SM hN).ordCode_mem_iff_lt_delta1 (tw.countable_of_mem_SM hN)).mpr hδY
  obtain ⟨hE1, hE1N⟩ := clubAbove_clubAbove_lowPart hA.tWit_le hT.aTree hX hXT hN
    (ordCode_mem_aleph_two δY) hδYN
  refine ⟨_, hE1, hE1N, fun P hP hPN ↦ ?_⟩
  obtain ⟨hP1, hδYP⟩ := mem_clubAbove.mp hP
  obtain ⟨hPE0, hX0P⟩ := mem_clubAbove.mp hP1
  have hPc := countable_of_mem_E0 hPE0
  have hPb := isBasic_of_mem_E0 hPE0
  have hPT := tClosed_of_mem_E0 hA.tWit_le hPE0
  have hPK : KClosed T K W (P : Set ZFSet.{u}) :=
    kClosed_of_closed hA.kWit_le (tw.mem_E0.mp hPE0).closed
  have hδYδP := (hPb.ordCode_mem_iff_lt_delta1 hPc).mp hδYP
  have hδPδ := delta1_lt_of_mem_E0_of_mem_SM hN hPE0 hPN
  obtain ⟨ξ, hξ, hσξ⟩ := hU _ (delta1_mem_E hPb hPc hPK m) hδYδP hδPδ
  have hUP := hPK.U_mem m ξ ((hPb.ordCode_mem_iff_lt_delta1 hPc).mpr hξ)
  rcases (W m).U_mem ξ with hR | hR
  swap
  · rw [hR] at hσξ
    exact hσξ.elim
  obtain ⟨Z, hZT, hZunc, hRZ, -⟩ := hR
  obtain ⟨hZ'unc, hUeq⟩ := zOf_spec ⟨Z, hZT, hZunc, hRZ⟩
  have hZ'P := hPK.zOf_mem m _ hUP
  rw [rej_iff_rej_yOf hT hc hA.tWit_le hX hXT hPE0 hX0P hδPδ.le, rej_iff hT.aTree hPT hPc,
    ← range_col_ofCols_of_range_eq_yOf he]
  refine rejects_of_trunc_mem_RZ hT.aTree _ hZ'P (zOf_subset _ _) hZ'unc
    (by rw [TClosed.toTModel_δ]; exact hδPδ.le) ?_
  rw [TClosed.toTModel_δ, ← hUeq]
  exact hσξ

/-- **G3 U.3 + U.5** (not Case 1 ⇒ Case 2 ⇒ no `P` in a club rejects): `δ = δ_N ∈ E^{m+1}`
(`delta1_mem_E` for `N`), so K5 applied to the node `ofCols δ e` of `T^[m+1]` gives Case 2:
`Y ∈ B = V^{m+1} ξ` for some `ξ < δ`, with `B ∈ (R′_{m+1})^⊥`. Then no `P ∈ E2 ∩ N` rejects `X`,
where `E2 = {P ∈ E0 : X_0 ∈ P, ξ ∈ P} ∈ 𝓔 ∩ N`: otherwise (U.1 and KLMV 2.6 (⇒),
`exists_trunc_mem_RZ_of_rejects`) `Y ↾ δ_P ∈ R_Z` with `Z ∈ P`; `R_Z ∈ P` has an element of
height `δ_P`, so it is uncountable (Z4(a)) and lies in `R′_{m+1}`; and `Y ↾ δ_P ∈ B ∩ R_Z ∈ P`,
so `B ∩ R_Z` is uncountable, contradicting `B ∈ (R′_{m+1})^⊥`. -/
theorem exists_club_not_rej_of_not_case1 (hA : Adequate tw T c K W) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hX : X.Finite) (hXT : X ⊆ T) (hN : N ∈ tw.SM) {m : ℕ}
    {e : Fin (m + 1) → Node.{u} Bool}
    (he : range e = yOf X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)))
    (h1 : ¬ Case1 (W m) (ofCols (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)) e)) :
    ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧ ∀ P ∈ E, P ∈ N → ¬ Rej T c K X P := by
  have hNc := tw.countable_of_mem_SM hN
  have hNb := tw.isBasic_of_mem_SM hN
  have hNK : KClosed T K W (N : Set ZFSet.{u}) := kClosed_of_closed le_rfl
    (closed_of_mem_SM (hA.kWit_le.trans tw.le₀₂)
      (closed_kWit_hereditarilyLt hT.aTree isRegular_theta1 aleph_two_lt_theta1.le) hN)
  have hσT := ofCols_mem_TN_of_range_eq_yOf hT.aTree hXT he
  -- U.3: `δ_N ∈ E^{m+1}`, and K5 gives Case 2
  rcases (W m).dich _ hσT (delta1_mem_E hNb hNc hNK m) with ⟨ξ, hξ, hσV⟩ | h
  swap
  · exact absurd h h1
  rcases (W m).V_mem ξ with hB | hB
  swap
  · rw [hB] at hσV
    exact hσV.elim
  -- U.5
  obtain ⟨hE2, hE2N⟩ := clubAbove_clubAbove_lowPart hA.tWit_le hT.aTree hX hXT hN
    (ordCode_mem_aleph_two ξ) ((hNb.ordCode_mem_iff_lt_delta1 hNc).mpr hξ)
  refine ⟨_, hE2, hE2N, fun P hP hPN hrej ↦ ?_⟩
  obtain ⟨hP1, hξP⟩ := mem_clubAbove.mp hP
  obtain ⟨hPE0, hX0P⟩ := mem_clubAbove.mp hP1
  have hPc := countable_of_mem_E0 hPE0
  have hPb := isBasic_of_mem_E0 hPE0
  have hPT := tClosed_of_mem_E0 hA.tWit_le hPE0
  have hPK : KClosed T K W (P : Set ZFSet.{u}) :=
    kClosed_of_closed hA.kWit_le (tw.mem_E0.mp hPE0).closed
  have hδPδ := delta1_lt_of_mem_E0_of_mem_SM hN hPE0 hPN
  rw [rej_iff_rej_yOf hT hc hA.tWit_le hX hXT hPE0 hX0P hδPδ.le, rej_iff hT.aTree hPT hPc,
    ← range_col_ofCols_of_range_eq_yOf he] at hrej
  obtain ⟨Z, hZP, hZT, hZunc, hσZ⟩ := exists_trunc_mem_RZ_of_rejects hT.aTree _ hσT
    (by rw [TClosed.toTModel_δ]; exact hδPδ.le) hrej
  rw [TClosed.toTModel_δ] at hσZ
  have hlen : ((ofCols (delta1 (N : Set ZFSet.{u}) hNc) e).trunc
      (delta1 (P : Set ZFSet.{u}) hPc)).len = delta1 (P : Set ZFSet.{u}) hPc :=
    Node.len_trunc_of_le hδPδ.le
  have hRZP := hPK.RZ_mem m Z hZP
  have hRunc : ¬ (RZ T K (m + 1) Z).Countable := fun hcnt ↦
    (len_lt_delta1_of_setCode_mem hPb hPc hRZP hcnt hσZ).ne hlen
  have hσB := hB.1.2.1 (Node.trunc_le _ (delta1 (P : Set ZFSet.{u}) hPc)) hσV
  have hinter : setCode ((W m).V ξ ∩ RZ T K (m + 1) Z) ∈ (P : Set ZFSet.{u}) := by
    rw [setCode_inter]
    exact hPb.inter_mem _ (hPK.V_mem m ξ hξP) _ hRZP
  exact (len_lt_delta1_of_setCode_mem hPb hPc hinter (hB.2 _ ⟨Z, hZT, hZunc, rfl, hRunc⟩)
    ⟨hσB, hσZ⟩).ne hlen

/-- **G3 U.4** ("fails"): in the situation of `exists_club_rej_of_case1`, `X` fails at `N`: for
every `E ∈ 𝓔 ∩ N`, Z3 gives an element of `E ∩ E1 ∩ N`, and it rejects `X`. -/
theorem not_passes_of_forall_rej (hN : N ∈ tw.SM) {E1 : ZFSet.{u}} (hE1 : tw.IsClubE E1)
    (hE1N : E1 ∈ N) (hrej : ∀ P ∈ E1, P ∈ N → Rej T c K X P) : ¬ Passes tw T c K X N := by
  rintro ⟨E, hE, hEN, hnot⟩
  obtain ⟨P, hP, hPN⟩ := exists_mem_of_isClubE_of_mem_SM (hE.inter hE1) hN
    ((tw.isBasic_of_mem_SM hN).inter_mem _ hEN _ hE1N)
  obtain ⟨hPE, hPE1⟩ := ZFSet.mem_inter.mp hP
  exact hnot P hPE hPN (hrej P hPE1 hPN)

/-- An enumeration `Fin (m+1) → T` of a nonempty `Y`. -/
theorem exists_enum_of_nonempty {Y : Set (Node.{u} Bool)} (hY : Y.Finite) (hne : Y.Nonempty) :
    ∃ (m : ℕ) (e : Fin (m + 1) → Node.{u} Bool), range e = Y := by
  obtain ⟨n, f, hf⟩ := hY.fin_embedding
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := hne
    rw [← hf] at hy
    obtain ⟨j, -⟩ := hy
    exact j.elim0
  | succ m => exact ⟨m, f, hf⟩

/-- **G3 U.6**: `X` passes at `N` iff the pass criterion holds at `δ_N`. -/
theorem passes_iff_passCrit (hA : Adequate tw T c K W) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hX : X.Finite) (hXT : X ⊆ T) (hN : N ∈ tw.SM) :
    Passes tw T c K X N ↔
      PassCrit W X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)) := by
  constructor
  · intro hpass m e he h1
    obtain ⟨E1, hE1, hE1N, hrej⟩ := exists_club_rej_of_case1 hA hT hc hX hXT hN he h1
    exact not_passes_of_forall_rej hN hE1 hE1N hrej hpass
  · intro hcrit
    rcases (yOf X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN))).eq_empty_or_nonempty
      with hY | hY
    · obtain ⟨E, hE, hEN, h⟩ :=
        exists_club_not_rej_of_yOf_eq_empty (K := K) hA.tWit_le hT hc hX hXT hN hY
      exact ⟨E, hE, hEN, h⟩
    · obtain ⟨m, e, he⟩ := exists_enum_of_nonempty (yOf_finite hX _) hY
      obtain ⟨E, hE, hEN, h⟩ :=
        exists_club_not_rej_of_not_case1 hA hT hc hX hXT hN he (hcrit m e he)
      exact ⟨E, hE, hEN, h⟩

/-- **Lemma U (a)** (G3 §1.4; [M06] Key Lemma 5.29 at `N`): for `N ∈ SM` and finite `X ⊆ T` there is
`E_X ∈ 𝓔 ∩ N` such that either every `P ∈ E_X ∩ N` rejects `X`, or no `P ∈ E_X ∩ N` rejects
`X` (U.2, U.4, U.5). -/
theorem lemmaU_a (hA : Adequate tw T c K W) (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hX : X.Finite) (hXT : X ⊆ T) (hN : N ∈ tw.SM) :
    ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧
      ((∀ P ∈ E, P ∈ N → Rej T c K X P) ∨ ∀ P ∈ E, P ∈ N → ¬ Rej T c K X P) := by
  rcases (yOf X (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN))).eq_empty_or_nonempty
    with hY | hY
  · obtain ⟨E, hE, hEN, h⟩ := exists_club_not_rej_of_yOf_eq_empty hA.tWit_le hT hc hX hXT hN hY
    exact ⟨E, hE, hEN, Or.inr h⟩
  · obtain ⟨m, e, he⟩ := exists_enum_of_nonempty (yOf_finite hX _) hY
    by_cases h1 : Case1 (W m) (ofCols (delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN)) e)
    · obtain ⟨E, hE, hEN, h⟩ := exists_club_rej_of_case1 hA hT hc hX hXT hN he h1
      exact ⟨E, hE, hEN, Or.inl h⟩
    · obtain ⟨E, hE, hEN, h⟩ := exists_club_not_rej_of_not_case1 hA hT hc hX hXT hN he h1
      exact ⟨E, hE, hEN, Or.inr h⟩

/-- **Lemma U (b)** (G3 §1.4, U.6): whether `X` passes at `N ∈ SM` depends only on `δ_N`. -/
theorem lemmaU_b (hA : Adequate tw T c K W) (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hX : X.Finite) (hXT : X ⊆ T) {N' : ZFSet.{u}} (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM)
    (hδ : delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN) =
      delta1 (N' : Set ZFSet.{u}) (tw.countable_of_mem_SM hN')) :
    Passes tw T c K X N ↔ Passes tw T c K X N' := by
  rw [passes_iff_passCrit hA hT hc hX hXT hN, passes_iff_passCrit hA hT hc hX hXT hN', hδ]

end Main

/-! ### Lemma U from K5 (G3 U.0(d)) -/

section PFA

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {X : Set (Node.{u} Bool)} {N : ZFSet.{u}}

/-- **`W⃗(T, K)`** (G3 §1.2, U.0(d)): the K5 witness sequence obtained from K5 (`PhiPFA`) under
PFA, one witness `W^{m+1}` for each tree `T^[m+1]` and family `R′_{m+1}`. -/
noncomputable def wVec (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u})
    (hT : IsATree T) (K : Set (Node.{u} Bool)) : ∀ m : ℕ, KWit T K m :=
  fun m ↦ KWit.ofPhiPFA hK hpfa hT m

/-- **Lemma U (a)** under PFA, with `W⃗ = W⃗(T, K)` from K5 (`hK : PhiPFA`; G3 §1.4,
"K5 ⇒ Lemma U"), for every tower adequate for `(T, c, K, W⃗)`. -/
theorem lemmaU_a_of_phiPFA (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u})
    (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hA : Adequate tw T c K (wVec hK hpfa hT.aTree K)) (hX : X.Finite) (hXT : X ⊆ T)
    (hN : N ∈ tw.SM) :
    ∃ E : ZFSet.{u}, tw.IsClubE E ∧ E ∈ N ∧
      ((∀ P ∈ E, P ∈ N → Rej T c K X P) ∨ ∀ P ∈ E, P ∈ N → ¬ Rej T c K X P) :=
  lemmaU_a hA hT hc hX hXT hN

/-- **Lemma U (b)** under PFA, with `W⃗ = W⃗(T, K)` from K5 (`hK : PhiPFA`). -/
theorem lemmaU_b_of_phiPFA (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u})
    (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hA : Adequate tw T c K (wVec hK hpfa hT.aTree K)) (hX : X.Finite) (hXT : X ⊆ T)
    {N' : ZFSet.{u}} (hN : N ∈ tw.SM) (hN' : N' ∈ tw.SM)
    (hδ : delta1 (N : Set ZFSet.{u}) (tw.countable_of_mem_SM hN) =
      delta1 (N' : Set ZFSet.{u}) (tw.countable_of_mem_SM hN')) :
    Passes tw T c K X N ↔ Passes tw T c K X N' :=
  lemmaU_b hA hT hc hX hXT hN hN' hδ

end PFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
