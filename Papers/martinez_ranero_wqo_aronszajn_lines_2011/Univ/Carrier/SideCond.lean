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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Chain
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Native

/-!
# Carrier B4-Z, part 14: side-condition posets

G3 Def 5.18′: a condition of `∂(K)` is a pair `p = (X_p, N_p)` with `X_p ⊆ T` finite, `N_p` a finite
`∈`-chain of members of SM, and `X_p` passing at every `N ∈ N_p`; `q ≤ p` iff `X_p ⊆ X_q` and
`N_p ⊆ N_q`. `∂H(K)` adds the requirement `∧(X_p) ⊆ K`. G3 §5.1 proposes a Lean structure
`Cond K` for this. The structure `SCond β SM adm passes` below is that structure with the
G3-specific parts as parameters:

* `SM : ZFSet`, the side models (G3: `sideModels h₂ θ₂ θ₁`, the traces at `θ₁` of the countable
  models closed under the `θ₂`-level witness list `h₂`);
* `adm : Set (Node β) → Prop`, the condition on `X_p` (G3: `X ⊆ T`; for `∂H(K)` also
  `∧(X) ⊆ K`);
* `passes : Set (Node β) → ZFSet → Prop` (G3: "`X` passes at `N`").

The file proves the carrier side of every step of G3 that concerns codes of conditions:

* `SCond.code p = ⟨⌜X_p⌝, ⌜N_p⌝⟩` and `SCond.code_injective`. The poset is `u`-small (instance).
  `SCond.code_mem_iff` (G3 Z4(a), (b), 22.11): `p ∈ M` iff the nodes and the models of `p` are in
  `M`. `SCond.code_mem_hereditarilyLt` (G3 Z4(e): `∂(K) ⊆ H(θ₁)`).
* `SCond.restrict p A` (G3 P1 and 22.3: `p↾N = (X_p ∩ N, N_p ∩ N)` and `r0 = (X_r ∩ M, N_r ∩ M)`),
  `SCond.le_restrict` (`p ≤ p↾A`), `SCond.code_restrict_mem` (`p↾N ∈ N`),
  `SCond.restrict_eq_self` (`p↾M = p` for `p ∈ M`).
* `SCond.addTop p N` (G3 Cor. C step 3 and Observation 5.2.1: `(X_p, N_p ∪ {N})`).
* `SCond.embed`: `∂H(K) → ∂(K)` as an order embedding that preserves codes.
* `IsMGeneric` and `IsCanonicallyProper` (G3 Def 5.19′ on the carrier). `IsCanonicallyProper.mono`
  is G1c IO-1: canonical properness for a witness list gives it for every larger list.
* **G3 Cor. C** (§3.3): `SCond.isProper_of_isCanonicallyProper`, and the PFA form
  `SCond.exists_generic_mem_of_isCanonicallyProper` (G3 22.10, G1c A.3).
* `sideModels h κ' κ` (the ZFSet of G3's SM) and `inter_mem_sideModels` (G3 §1.3: `N_M ∈ SM`).
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Forcing ZFSet

/-! ### The ZFSet of side models -/

section SideModels

variable {h : Skolem.{u}} {κ' κ : Cardinal.{u}} {N : ZFSet.{u}}

/-- The ZFSet of the **side models** at level `κ`: the traces `M′ ∩ H(κ)` of the countable
`h`-closed `M′ ⊆ H(κ')` (G3 §1.2: SM, for `h` the `θ₂`-level witness list, `κ' = θ₂`, `κ = θ₁`).
-/
noncomputable def sideModels (h : Skolem.{u}) (κ' κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (IsTrace h κ' κ) (H_ κ)

theorem mem_sideModels (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    N ∈ sideModels h κ' κ ↔ IsTrace h κ' κ N :=
  ⟨fun hN ↦ (ZFSet.mem_sep.mp hN).2, fun hN ↦ ZFSet.mem_sep.mpr ⟨hN.mem_hereditarilyLt hκ h1, hN⟩⟩

theorem sideModels_subset : sideModels h κ' κ ⊆ H_ κ := fun _ hN ↦ (ZFSet.mem_sep.mp hN).1

/-- **G3 §1.3** (`N_M ∈ SM`, G3 Z4(d)). Let `h` be `H(κ')`-bounded, `h ≤ hL` and `κ ≤ κ'`. Then
`M ∩ H(κ)` is a side model for every countable `hL`-closed `M`. -/
theorem inter_mem_sideModels {hL : Skolem.{u}} (hle : h ≤ hL)
    (hbd : Closed h (H_ κ' : Set ZFSet.{u})) (hκκ' : κ ≤ κ') (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    {M : ZFSet.{u}} (hMc : (M : Set ZFSet.{u}).Countable) (hM : Closed hL (M : Set ZFSet.{u})) :
    M ∩ H_ κ ∈ sideModels h κ' κ :=
  (mem_sideModels hκ h1).mpr (isTrace_inter hle hbd hκκ' hMc hM)

end SideModels

/-! ### Conditions -/

/-- **Side conditions** (G3 Def 5.18′, generic form; G3 §5.1 `Cond K`). A condition is a pair
`(X, Ns)` of a finite set of nodes `X` with `adm X` and a finite `∈`-chain `Ns` of members of `SM`,
such that `X` passes at every `N ∈ Ns`. -/
structure SCond (β : Type) (SM : ZFSet.{u}) (adm : Set (Node.{u} β) → Prop)
    (passes : Set (Node.{u} β) → ZFSet.{u} → Prop) : Type (u + 1) where
  /-- The finite set of nodes `X_p`. -/
  X : Set (Node.{u} β)
  /-- The finite `∈`-chain of side models `N_p`. -/
  Ns : Set ZFSet.{u}
  finite_X : X.Finite
  finite_Ns : Ns.Finite
  adm_X : adm X
  mem_SM : ∀ N ∈ Ns, N ∈ SM
  isEpsChain : IsEpsChain Ns
  passes_X : ∀ N ∈ Ns, passes X N

namespace SCond

variable {β : Type} {SM : ZFSet.{u}} {adm adm' : Set (Node.{u} β) → Prop}
  {passes : Set (Node.{u} β) → ZFSet.{u} → Prop}

theorem ext {p q : SCond β SM adm passes} (hX : p.X = q.X) (hNs : p.Ns = q.Ns) : p = q := by
  cases p
  cases q
  cases hX
  cases hNs
  rfl

/-- `q ≤ p` iff `X_p ⊆ X_q` and `N_p ⊆ N_q` (G3 Def 5.18′). -/
instance : PartialOrder (SCond β SM adm passes) where
  le q p := p.X ⊆ q.X ∧ p.Ns ⊆ q.Ns
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩
  le_antisymm _ _ hab hba := ext (hba.1.antisymm hab.1) (hba.2.antisymm hab.2)

theorem le_def {p q : SCond β SM adm passes} : q ≤ p ↔ p.X ⊆ q.X ∧ p.Ns ⊆ q.Ns :=
  Iff.rfl

/-- The side-condition poset is `u`-small: a condition is determined by `X_p ⊆ Node β` and by
`N_p ⊆ SM`, and the members of the ZFSet `SM` form a `u`-small type (`ZFSet.small_coe`). -/
instance : Small.{u} (SCond β SM adm passes) :=
  small_of_injective (f := fun p : SCond β SM adm passes ↦ (p.X, {x : SM | x.1 ∈ p.Ns}))
    fun p q hpq ↦ by
      simp only [Prod.mk.injEq] at hpq
      refine ext hpq.1 (Set.ext fun N ↦ ⟨fun hN ↦ ?_, fun hN ↦ ?_⟩)
      · have hmem : (⟨N, p.mem_SM N hN⟩ : SM) ∈ {x : SM | x.1 ∈ p.Ns} := hN
        rw [hpq.2] at hmem
        exact hmem
      · have hmem : (⟨N, q.mem_SM N hN⟩ : SM) ∈ {x : SM | x.1 ∈ q.Ns} := hN
        rw [← hpq.2] at hmem
        exact hmem

/-! ### Codes of conditions -/

section Code

variable [Encodable β]

/-- The code `⟨⌜X_p⌝, ⌜N_p⌝⟩` of a condition. -/
noncomputable def code (p : SCond β SM adm passes) : ZFSet.{u} :=
  ZFSet.pair (setCode p.X) (ccode p.Ns p.finite_Ns.countable)

theorem code_injective : Function.Injective (code : SCond β SM adm passes → ZFSet.{u}) := by
  intro p q hpq
  obtain ⟨hX, hNs⟩ := ZFSet.pair_inj.mp hpq
  exact ext (setCode_injective hX) (ccode_injective _ _ hNs)

/-- **G3 Z4(a), (b), 22.11.** A condition lies in a basic-closed `M` iff its nodes and its side
models lie in `M`. -/
theorem code_mem_iff {M : Set ZFSet.{u}} (hM : IsBasic M) (p : SCond β SM adm passes) :
    p.code ∈ M ↔ (∀ t ∈ p.X, nodeCode t ∈ M) ∧ p.Ns ⊆ M := by
  rw [code, hM.pair_mem_iff, hM.setCode_mem_iff_of_finite p.finite_X,
    hM.ccode_mem_iff p.finite_Ns]

/-- **G3 Z4(e)**: if the side models are elements of `H(κ)` (`κ` regular uncountable), so are the
codes of the conditions. For `κ = θ₁`: `∂(K) ⊆ H(θ₁)`. -/
theorem code_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hSM : SM ⊆ H_ κ) (p : SCond β SM adm passes) : p.code ∈ H_ κ := by
  refine kuratowskiPair_mem_hereditarilyLt h1.le ?_ ?_
  · exact hereditarilyLt_mono (aleph_one_le_iff.mpr h1)
      (setCode_mem_aleph_one_of_countable p.finite_X.countable)
  · exact ccode_mem_hereditarilyLt hκ h1 fun N hN ↦ hSM (p.mem_SM N hN)

end Code

/-! ### Restriction (G3 P1) and adding a model (G3 Cor. C) -/

/-- **Heredity** of `adm` and `passes` in `X` (G3 R1, from [M06] 5.15: if `X′ ⊆ X` and `X` passes at
`N`, then `X′` passes at `N`; `X ⊆ T` and `∧(X) ⊆ K` are hereditary). -/
structure Hered (adm : Set (Node.{u} β) → Prop) (passes : Set (Node.{u} β) → ZFSet.{u} → Prop) :
    Prop where
  adm_mono : ∀ ⦃X Y : Set (Node.{u} β)⦄, Y ⊆ X → adm X → adm Y
  passes_mono : ∀ ⦃X Y : Set (Node.{u} β)⦄, Y ⊆ X → ∀ N, passes X N → passes Y N

section Restrict

variable [Encodable β]

/-- **Restriction** `p↾A := (X_p ∩ A, N_p ∩ A)` (G3 Fact P1 for `A = N ∈ N_p`; G3 22.3 for
`A = M`), where `X_p ∩ A` is the set of nodes of `X_p` coded in `A`. It is a condition by heredity
(G3 R1). -/
noncomputable def restrict (hh : Hered adm passes) (p : SCond β SM adm passes)
    (A : Set ZFSet.{u}) : SCond β SM adm passes where
  X := {t ∈ p.X | nodeCode t ∈ A}
  Ns := {N ∈ p.Ns | N ∈ A}
  finite_X := p.finite_X.subset (Set.sep_subset _ _)
  finite_Ns := p.finite_Ns.subset (Set.sep_subset _ _)
  adm_X := hh.adm_mono (Set.sep_subset _ _) p.adm_X
  mem_SM N hN := p.mem_SM N hN.1
  isEpsChain := p.isEpsChain.mono (Set.sep_subset _ _)
  passes_X N hN := hh.passes_mono (Set.sep_subset _ _) N (p.passes_X N hN.1)

variable (hh : Hered adm passes) (p : SCond β SM adm passes) (A : Set ZFSet.{u})

@[simp]
theorem restrict_X : (p.restrict hh A).X = {t ∈ p.X | nodeCode t ∈ A} :=
  rfl

@[simp]
theorem restrict_Ns : (p.restrict hh A).Ns = {N ∈ p.Ns | N ∈ A} :=
  rfl

/-- **G3 P1**: `p ≤ p↾A`. -/
theorem le_restrict : p ≤ p.restrict hh A :=
  ⟨Set.sep_subset _ _, Set.sep_subset _ _⟩

/-- **G3 P1**: `p↾N ∈ N` for a basic-closed `N` (similarly `r0 = r↾M ∈ M` in G3 22.3). -/
theorem code_restrict_mem (hA : IsBasic A) : (p.restrict hh A).code ∈ A :=
  (code_mem_iff hA _).mpr ⟨fun _ ht ↦ ht.2, fun _ hN ↦ hN.2⟩

/-- A condition that lies in a basic-closed `M` is its own restriction to `M`. -/
theorem restrict_eq_self (hA : IsBasic A) (hp : p.code ∈ A) : p.restrict hh A = p := by
  obtain ⟨hX, hNs⟩ := (code_mem_iff hA p).mp hp
  exact ext (Set.sep_eq_self_iff_mem_true.mpr hX) (Set.sep_eq_self_iff_mem_true.mpr hNs)

theorem restrict_mono {q : SCond β SM adm passes} (hqp : q ≤ p) :
    q.restrict hh A ≤ p.restrict hh A :=
  ⟨fun _ ht ↦ ⟨hqp.1 ht.1, ht.2⟩, fun _ hN ↦ ⟨hqp.2 hN.1, hN.2⟩⟩

end Restrict

/-- **Adding a model on top** (G3 Cor. C step 3, Observation 5.2.1): `(X_p, N_p ∪ {N})`, when
`N ∈ SM`, every member of `N_p` is an element of `N`, and `X_p` passes at `N`. -/
def addTop (p : SCond β SM adm passes) (N : ZFSet.{u}) (hSM : N ∈ SM)
    (hmem : ∀ N' ∈ p.Ns, N' ∈ N) (hpass : passes p.X N) : SCond β SM adm passes where
  X := p.X
  Ns := insert N p.Ns
  finite_X := p.finite_X
  finite_Ns := p.finite_Ns.insert N
  adm_X := p.adm_X
  mem_SM N' hN' := by
    rcases hN' with rfl | hN'
    · exact hSM
    · exact p.mem_SM N' hN'
  isEpsChain := p.isEpsChain.insert_of_forall_mem hmem
  passes_X N' hN' := by
    rcases hN' with rfl | hN'
    · exact hpass
    · exact p.passes_X N' hN'

section AddTop

variable (p : SCond β SM adm passes) {N : ZFSet.{u}} (hSM : N ∈ SM)
  (hmem : ∀ N' ∈ p.Ns, N' ∈ N) (hpass : passes p.X N)

@[simp]
theorem addTop_X : (p.addTop N hSM hmem hpass).X = p.X :=
  rfl

@[simp]
theorem addTop_Ns : (p.addTop N hSM hmem hpass).Ns = insert N p.Ns :=
  rfl

theorem addTop_le : p.addTop N hSM hmem hpass ≤ p :=
  ⟨subset_rfl, Set.subset_insert _ _⟩

theorem mem_addTop_Ns : N ∈ (p.addTop N hSM hmem hpass).Ns :=
  Set.mem_insert _ _

end AddTop

/-! ### `∂H(K) ⊆ ∂(K)` -/

/-- The inclusion of the conditions with the stronger admissibility predicate `adm'` (G3: `∂H(K)`)
into those with `adm` (G3: `∂(K)`). -/
def embed (hadm : ∀ X, adm' X → adm X) (p : SCond β SM adm' passes) : SCond β SM adm passes where
  X := p.X
  Ns := p.Ns
  finite_X := p.finite_X
  finite_Ns := p.finite_Ns
  adm_X := hadm _ p.adm_X
  mem_SM := p.mem_SM
  isEpsChain := p.isEpsChain
  passes_X := p.passes_X

section Embed

variable (hadm : ∀ X, adm' X → adm X)

@[simp]
theorem embed_X (p : SCond β SM adm' passes) : (embed hadm p).X = p.X :=
  rfl

@[simp]
theorem embed_Ns (p : SCond β SM adm' passes) : (embed hadm p).Ns = p.Ns :=
  rfl

/-- `embed` is an order embedding: the order of `∂H(K)` is the one induced from `∂(K)`. -/
@[simp]
theorem embed_le_embed {p q : SCond β SM adm' passes} : embed hadm q ≤ embed hadm p ↔ q ≤ p :=
  Iff.rfl

theorem embed_injective :
    Function.Injective (embed hadm : SCond β SM adm' passes → SCond β SM adm passes) :=
  fun _ _ hpq ↦ by
    have hX := congrArg SCond.X hpq
    have hNs := congrArg SCond.Ns hpq
    exact ext hX hNs

/-- `embed` as an order embedding. -/
def embedOrderEmbedding : SCond β SM adm' passes ↪o SCond β SM adm passes :=
  OrderEmbedding.ofMapLEIff (embed hadm) fun _ _ ↦ Iff.rfl

/-- A condition with `adm X` is in the image of `embed` iff `adm' X`. -/
theorem exists_embed_eq_iff {p : SCond β SM adm passes} :
    (∃ q : SCond β SM adm' passes, embed hadm q = p) ↔ adm' p.X := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.adm_X, fun h' ↦ ⟨⟨p.X, p.Ns, p.finite_X, p.finite_Ns, h',
    p.mem_SM, p.isEpsChain, p.passes_X⟩, rfl⟩⟩

@[simp]
theorem code_embed [Encodable β] (p : SCond β SM adm' passes) : (embed hadm p).code = p.code :=
  rfl

end Embed

end SCond

/-! ### Canonical properness and Corollary C -/

section Canonical

variable {P : Type v} [Preorder P] [Small.{u} P]

/-- `p` is **`(M, P)`-generic** (G3 §1.3; [KM] Def 11.5) for the code map `enc`: for every dense
`D ⊆ P` with `⌜D⌝ ∈ M`, the set `D ∩ M = {d ∈ D | ⌜d⌝ ∈ M}` is predense below `p`. -/
def IsMGeneric (enc : P → ZFSet.{u}) (M : ZFSet.{u}) (p : P) : Prop :=
  ∀ D : Set P, IsDense D → encCode enc D ∈ M → IsPredenseBelow p {d | d ∈ D ∧ enc d ∈ M}

/-- **Canonical properness** (G3 Def 5.19′) on the ZFSet carrier. `𝔐` is the family of the
countable `h`-closed `M ⊆ S` (G3: `S = H(λ)` and `h` the `λ`-level witness list, with the
constants `∂(K)`, `∂H(K)`, `T`, `K`, `W⃗`), and `N_M := M ∩ H(κ)` (G3: `κ = θ₁`). The poset is
canonically proper if every condition `p` with `N_M ∈ sides p` is `(M, P)`-generic. -/
def IsCanonicallyProper (enc : P → ZFSet.{u}) (sides : P → Set ZFSet.{u}) (h : Skolem.{u})
    (S : ZFSet.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
    ∀ p : P, M ∩ H_ κ ∈ sides p → IsMGeneric enc M p

/-- **G1c IO-1.** Canonical properness for the witness list `h` gives canonical properness for
every larger list `h'`: closure under `h'` implies closure under `h`, so there are fewer models. -/
theorem IsCanonicallyProper.mono {enc : P → ZFSet.{u}} {sides : P → Set ZFSet.{u}}
    {h h' : Skolem.{u}} {S : ZFSet.{u}} {κ : Cardinal.{u}} (hle : h ≤ h')
    (hcan : IsCanonicallyProper enc sides h S κ) : IsCanonicallyProper enc sides h' S κ :=
  fun M hMc hMS hM ↦ hcan M hMc hMS (hM.anti hle)

end Canonical

namespace SCond

variable {β : Type} [Encodable β] {SM : ZFSet.{u}} {adm : Set (Node.{u} β) → Prop}
  {passes : Set (Node.{u} β) → ZFSet.{u} → Prop}

/-- **G3 Corollary C (§3.3) for side-condition posets: canonically proper ⇒ `IsProper`.**
Hypotheses, for the countable `h`-closed `M ⊆ S` (`h ≥ basic`):
* side models are elements of `H(κ)`, and every subset of `H(κ)` is an element of `S` (G3:
  `κ = θ₁`, `S = H(λ)`; Z4(e));
* `N_M := M ∩ H(κ)` is a side model (G3 §1.3, `inter_mem_sideModels`);
* if `p ∈ M`, then `X_p` passes at `N_M` (G3 Cor. C step 3: by `E_{X_p} ∈ N_M` and [M06] 5.17);
* canonical properness.

Then for `p ∈ M` the condition `q = (X_p, N_p ∪ {N_M})` is below `p` (G3 Z4(f)) and
`(M, P)`-generic, which is the hypothesis of `isProper_of_enc_generic`. -/
theorem isProper_of_isCanonicallyProper (h : Skolem.{u}) (hb : basic ≤ h) {S : ZFSet.{u}}
    (hS : Closed h S) {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hSM : SM ⊆ H_ κ)
    (hκS : ∀ x : ZFSet.{u}, x ⊆ H_ κ → x ∈ S)
    (hNM : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M → M ∩ H_ κ ∈ SM)
    (hpass : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p : SCond β SM adm passes, p.code ∈ M → passes p.X (M ∩ H_ κ))
    (hcan : IsCanonicallyProper (code : SCond β SM adm passes → ZFSet.{u}) Ns h S κ) :
    IsProper (SCond β SM adm passes) := by
  have hcodeκ : ∀ p : SCond β SM adm passes, p.code ∈ H_ κ :=
    code_mem_hereditarilyLt hκ h1 hSM
  have hsubκ : encSet (code : SCond β SM adm passes → ZFSet.{u}) ⊆ H_ κ := fun x hx ↦ by
    obtain ⟨p, rfl⟩ := mem_encSet.mp hx
    exact hcodeκ p
  refine isProper_of_enc_generic code_injective h hS
    (fun x hx ↦ hκS x fun _ hy ↦ (isTransitive_hereditarilyLt κ).mem_trans hy (hsubκ hx))
    (fun D hD ↦ hκS D (hD.trans hsubκ)) fun M hMc hMS hM p hpM ↦ ?_
  have hmem : ∀ N ∈ p.Ns, N ∈ M ∩ H_ κ := fun N hN ↦
    ZFSet.mem_inter.mpr ⟨((code_mem_iff (hM.isBasic hb) p).mp hpM).2 hN, hSM (p.mem_SM N hN)⟩
  refine ⟨p.addTop (M ∩ H_ κ) (hNM M hMc hMS hM) hmem (hpass M hMc hMS hM p hpM), addTop_le .., ?_⟩
  exact fun D hD _ hDM ↦ hcan M hMc hMS hM _ (mem_addTop_Ns ..) D hD hDM

/-- **PFA for canonically proper side-condition posets** (G3 22.10; G1c A.3): under the hypotheses
of `isProper_of_isCanonicallyProper`, every `p₀` and every family of at most `ℵ₁` sets dense below
`p₀` admit a generic filter containing `p₀`. -/
theorem exists_generic_mem_of_isCanonicallyProper (hpfa : ProperForcingAxiom.{u})
    (h : Skolem.{u}) (hb : basic ≤ h) {S : ZFSet.{u}} (hS : Closed h S) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hSM : SM ⊆ H_ κ)
    (hκS : ∀ x : ZFSet.{u}, x ⊆ H_ κ → x ∈ S)
    (hNM : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M → M ∩ H_ κ ∈ SM)
    (hpass : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p : SCond β SM adm passes, p.code ∈ M → passes p.X (M ∩ H_ κ))
    (hcan : IsCanonicallyProper (code : SCond β SM adm passes → ZFSet.{u}) Ns h S κ)
    (p₀ : SCond β SM adm passes) (𝒟 : Set (Set (SCond β SM adm passes)))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (SCond β SM adm passes), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := isProper_of_isCanonicallyProper h hb hS hκ h1 hSM hκS hNM hpass hcan
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

end SCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
