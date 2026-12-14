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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Finite

/-!
# Carrier B4-Z, part 15: codes of functions and of `W⃗`

G3 §1.2: `W⃗ = ⟨W^n : 1 ≤ n < ω⟩`, where `W^n = (U^n, V^n, E^n)` is a witness of K5 for `T^[n]`:
two functions `U^n, V^n : ω₁ → P(T^[n])` and a club `E^n ⊆ ω₁` (the data of `PhiProp`,
`Univ/DefsProps.lean`, at `β = Fin n → Bool`). G3 notes `W⃗ ∈ H(ℵ₂)`. Models use `W⃗` through
applications (`U ξ ∈ P` for `ξ ∈ P`, ledger EL-14; "`Σ_j` application", EL-9).

* `graphCode c d f = {⟨⌜a⌝, ⌜f a⌝⟩ | a}`, the graph of `f` along codes `c`, `d`:
  `pair_mem_graphCode`, `graphCode_injective`, and sizes (`graphCode_mem_hereditarilyLt`,
  `graphCode_mem_hereditarilyLt_of_countable`).
* `zfApp` and `skApp`, the application witness `[F, x] ↦ F(x)`: `zfApp_graphCode`,
  `Closed.app_mem`; every `H(κ)` is closed under it (`closed_skApp_hereditarilyLt`).
* `IsBasic.app_mem_of_countable`: for a countable domain no application witness is needed.
* `imgCode c s = {⌜a⌝ | a ∈ s}` (for instance a club `E ⊆ ω₁`).
* `witCode U V E`, the code of `W^n`, and `seqCode w`, the code of `⟨w n : n < ω⟩`. Sizes:
  `witCode_mem_aleph_two` and `seqCode_mem_hereditarilyLt` give `W⃗ ∈ H(ℵ₂)`. Retrieval:
  `IsBasic.mem_of_seqCode_mem`, `IsBasic.witCode_mem_iff`, `Closed.setCode_app_mem`.
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal ZFSet

/-! ### Graphs of functions -/

section Graph

variable {α : Type v} {γ : Type*} [Small.{u} α] {c : α → ZFSet.{u}} {d : γ → ZFSet.{u}}
  {f : α → γ}

/-- The **graph code** `{⟨⌜a⌝, ⌜f a⌝⟩ | a ∈ α}` of `f : α → γ` along the codes `c`, `d`. -/
noncomputable def graphCode (c : α → ZFSet.{u}) (d : γ → ZFSet.{u}) (f : α → γ) : ZFSet.{u} :=
  ZFSet.range fun a ↦ ZFSet.pair (c a) (d (f a))

theorem mem_graphCode {z : ZFSet.{u}} :
    z ∈ graphCode c d f ↔ ∃ a, ZFSet.pair (c a) (d (f a)) = z :=
  ZFSet.mem_range

theorem pair_mem_graphCode_self (c : α → ZFSet.{u}) (d : γ → ZFSet.{u}) (f : α → γ) (a : α) :
    ZFSet.pair (c a) (d (f a)) ∈ graphCode c d f :=
  ZFSet.mem_range_self a

theorem pair_mem_graphCode (hc : Function.Injective c) {a : α} {y : ZFSet.{u}} :
    ZFSet.pair (c a) y ∈ graphCode c d f ↔ y = d (f a) := by
  rw [mem_graphCode]
  constructor
  · rintro ⟨a', h⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
    rw [hc h1] at h2
    exact h2.symm
  · rintro rfl
    exact ⟨a, rfl⟩

theorem graphCode_injective (hc : Function.Injective c) (hd : Function.Injective d) :
    Function.Injective (graphCode c d) := by
  intro f g hfg
  funext a
  have hmem := pair_mem_graphCode_self c d f a
  rw [hfg, pair_mem_graphCode hc] at hmem
  exact hd hmem

theorem countable_graphCode [Countable α] : (graphCode c d f : Set ZFSet.{u}).Countable := by
  rw [graphCode, ZFSet.coe_range]
  exact Set.countable_range _

/-- For a countable domain, a basic-closed `M` containing the graph contains the arguments and the
values. -/
theorem IsBasic.app_mem_of_countable [Countable α] {M : Set ZFSet.{u}} (hM : IsBasic M)
    (hF : graphCode c d f ∈ M) (a : α) : c a ∈ M ∧ d (f a) ∈ M :=
  hM.pair_mem_iff.mp (hM.mem_of_mem hF countable_graphCode (pair_mem_graphCode_self c d f a))

/-- Graphs with countable domain are elements of `H(κ)` (`κ` regular uncountable) when the
arguments and values are. -/
theorem graphCode_mem_hereditarilyLt_of_countable [Countable α] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) (hc : ∀ a, c a ∈ H_ κ) (hd : ∀ a, d (f a) ∈ H_ κ) :
    graphCode c d f ∈ H_ κ := by
  refine mem_hereditarilyLt_of_countable hκ h1 (fun z hz ↦ ?_) countable_graphCode
  obtain ⟨a, rfl⟩ := mem_graphCode.mp hz
  exact kuratowskiPair_mem_hereditarilyLt h1.le (hc a) (hd a)

end Graph

/-- Graphs with a domain of size `< κ` are elements of `H(κ)` (`κ` regular) when the arguments and
values are. -/
theorem graphCode_mem_hereditarilyLt {α : Type u} {γ : Type*} {c : α → ZFSet.{u}}
    {d : γ → ZFSet.{u}} {f : α → γ} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hα : #α < κ)
    (hc : ∀ a, c a ∈ H_ κ) (hd : ∀ a, d (f a) ∈ H_ κ) : graphCode c d f ∈ H_ κ := by
  refine mem_hereditarilyLt_of_subset_of_card_lt hκ (fun z hz ↦ ?_) ?_
  · obtain ⟨a, rfl⟩ := mem_graphCode.mp hz
    exact kuratowskiPair_mem_hereditarilyLt hκ.aleph0_le (hc a) (hd a)
  · have h := lift_card_range_le (f := fun a ↦ ZFSet.pair (c a) (d (f a)))
    rw [Cardinal.lift_le] at h
    exact h.trans_lt hα

/-! ### Application -/

section App

open scoped Classical in
/-- **Application** of a ZFSet relation: `zfApp F x` is some `y` with `⟨x, y⟩ ∈ F`, if there is one,
and `∅` otherwise. -/
noncomputable def zfApp (F x : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ y, ZFSet.pair x y ∈ F then h.choose else ∅

theorem zfApp_spec {F x : ZFSet.{u}} (h : ∃ y, ZFSet.pair x y ∈ F) :
    ZFSet.pair x (zfApp F x) ∈ F := by
  simp only [zfApp, h, ↓reduceDIte]
  exact h.choose_spec

/-- The **application witness** `[F, x] ↦ {F(x)}` (G3 ledger EL-9, EL-14). -/
noncomputable def skApp : Skolem.{u} :=
  skFn2 zfApp

variable {α : Type v} {γ : Type*} [Small.{u} α] {c : α → ZFSet.{u}} {d : γ → ZFSet.{u}}
  {f : α → γ}

theorem zfApp_graphCode (hc : Function.Injective c) (a : α) :
    zfApp (graphCode c d f) (c a) = d (f a) :=
  (pair_mem_graphCode hc).mp (zfApp_spec ⟨_, pair_mem_graphCode_self c d f a⟩)

/-- **Closure under application**: if `⌜f⌝ ∈ M` and `⌜a⌝ ∈ M`, then `⌜f a⌝ ∈ M`. -/
theorem Closed.app_mem (hc : Function.Injective c) {M : Set ZFSet.{u}} (hM : Closed skApp M)
    (hF : graphCode c d f ∈ M) {a : α} (ha : c a ∈ M) : d (f a) ∈ M := by
  have := closed_skFn2.mp hM _ hF _ ha
  rwa [zfApp_graphCode hc] at this

/-- Every `H(κ)` (`κ` regular uncountable) is closed under application. -/
theorem closed_skApp_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    Closed skApp (H_ κ : Set ZFSet.{u}) := by
  have htr := isTransitive_hereditarilyLt κ
  refine closed_skFn2.mpr fun F hF x _ ↦ ?_
  by_cases h : ∃ y, ZFSet.pair x y ∈ F
  · have hp : ZFSet.pair x (zfApp F x) ∈ H_ κ := htr.mem_trans (zfApp_spec h) hF
    have h2 : ({x, zfApp F x} : ZFSet.{u}) ∈ H_ κ := htr.mem_trans (by simp [ZFSet.pair]) hp
    exact htr.mem_trans (by simp) h2
  · simp only [zfApp, h, ↓reduceDIte]
    exact (isBasic_hereditarilyLt hκ h1).empty_mem

end App

/-! ### Codes of subsets -/

section Img

variable {α : Type v} [Small.{u} α] {c : α → ZFSet.{u}}

/-- The code `{⌜a⌝ | a ∈ s}` of a set `s ⊆ α` along the code `c`. -/
noncomputable def imgCode (c : α → ZFSet.{u}) (s : Set α) : ZFSet.{u} :=
  ZFSet.range fun a : s ↦ c a.1

theorem mem_imgCode {s : Set α} {x : ZFSet.{u}} : x ∈ imgCode c s ↔ ∃ a ∈ s, c a = x := by
  rw [imgCode, ZFSet.mem_range]
  exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩

theorem apply_mem_imgCode (hc : Function.Injective c) {s : Set α} {a : α} :
    c a ∈ imgCode c s ↔ a ∈ s :=
  mem_imgCode.trans ⟨fun ⟨_, hb, hba⟩ ↦ hc hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

theorem imgCode_injective (hc : Function.Injective c) : Function.Injective (imgCode c) :=
  fun s t hst ↦ Set.ext fun a ↦ by rw [← apply_mem_imgCode hc, hst, apply_mem_imgCode hc]

end Img

/-- A set of countable ordinals is coded in `H(ℵ₂)`. -/
theorem imgCode_ordCode_mem_aleph_two (E : Set Omega1.{u}) :
    imgCode ordCode E ∈ H_ (aleph 2 : Cardinal.{u}) := by
  refine mem_hereditarilyLt_of_subset_of_card_lt isRegular_aleph_two (fun x hx ↦ ?_) ?_
  · obtain ⟨ξ, -, rfl⟩ := mem_imgCode.mp hx
    exact hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one ξ)
  · have h := lift_card_range_le (f := fun ξ : E ↦ ordCode ξ.1)
    rw [Cardinal.lift_le] at h
    refine h.trans_lt ((mk_set_le E).trans_lt ?_)
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact aleph_lt_aleph.mpr one_lt_two

theorem mk_omega1 : #Omega1.{u} = ℵ₁ := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

/-! ### Codes of K5 witnesses and of `W⃗` -/

section Wit

variable {β : Type} [Encodable β]

/-- The code `⟨⌜U⌝, ⟨⌜V⌝, ⌜E⌝⟩⟩` of a K5 witness `W = (U, V, E)` (G3 §1.2, `W^n = (U^n, V^n, E^n)`),
with `U, V : ω₁ → P(β^{<ω₁})` coded by their graphs and `E ⊆ ω₁` by its set of codes. -/
noncomputable def witCode (U V : Omega1.{u} → Set (Node.{u} β)) (E : Set Omega1.{u}) :
    ZFSet.{u} :=
  ZFSet.pair (graphCode ordCode setCode U)
    (ZFSet.pair (graphCode ordCode setCode V) (imgCode ordCode E))

theorem witCode_inj {U V U' V' : Omega1.{u} → Set (Node.{u} β)} {E E' : Set Omega1.{u}} :
    witCode U V E = witCode U' V' E' ↔ U = U' ∧ V = V' ∧ E = E' := by
  refine ⟨fun h ↦ ?_, fun ⟨hU, hV, hE⟩ ↦ by rw [hU, hV, hE]⟩
  obtain ⟨hU, h'⟩ := ZFSet.pair_inj.mp h
  obtain ⟨hV, hE⟩ := ZFSet.pair_inj.mp h'
  have hinj : Function.Injective
      (graphCode ordCode setCode : (Omega1.{u} → Set (Node.{u} β)) → ZFSet.{u}) :=
    graphCode_injective ordCode_injective setCode_injective
  have hinjE : Function.Injective (imgCode ordCode : Set Omega1.{u} → ZFSet.{u}) :=
    imgCode_injective ordCode_injective
  exact ⟨hinj hU, hinj hV, hinjE hE⟩

/-- A function `ω₁ → P(β^{<ω₁})` whose values have at most `ℵ₁` elements is coded in `H(ℵ₂)`. -/
theorem graphCode_ordCode_setCode_mem_aleph_two {U : Omega1.{u} → Set (Node.{u} β)}
    (hU : ∀ ξ, #(U ξ) ≤ ℵ₁) : graphCode ordCode setCode U ∈ H_ (aleph 2 : Cardinal.{u}) :=
  graphCode_mem_hereditarilyLt isRegular_aleph_two
    (by rw [mk_omega1]; exact aleph_lt_aleph.mpr one_lt_two)
    (fun ξ ↦ hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one ξ))
    fun ξ ↦ setCode_mem_aleph_two (hU ξ)

/-- **G3 §1.2: `W^n ∈ H(ℵ₂)`.** Each `U ξ`, `V ξ` is a set of at most `ℵ₁` nodes (a subset of the
A-tree `T^[n]`, `card_le_aleph_one_of_countable_level`). -/
theorem witCode_mem_aleph_two {U V : Omega1.{u} → Set (Node.{u} β)} (E : Set Omega1.{u})
    (hU : ∀ ξ, #(U ξ) ≤ ℵ₁) (hV : ∀ ξ, #(V ξ) ≤ ℵ₁) :
    witCode U V E ∈ H_ (aleph 2 : Cardinal.{u}) :=
  kuratowskiPair_mem_hereditarilyLt aleph0_lt_aleph_two.le
    (graphCode_ordCode_setCode_mem_aleph_two hU)
    (kuratowskiPair_mem_hereditarilyLt aleph0_lt_aleph_two.le
      (graphCode_ordCode_setCode_mem_aleph_two hV) (imgCode_ordCode_mem_aleph_two E))

/-- A basic-closed `M` contains the code of `W = (U, V, E)` iff it contains the codes of `U`, `V`
and `E`. -/
theorem IsBasic.witCode_mem_iff {M : Set ZFSet.{u}} (hM : IsBasic M)
    {U V : Omega1.{u} → Set (Node.{u} β)} {E : Set Omega1.{u}} :
    witCode U V E ∈ M ↔ graphCode ordCode setCode U ∈ M ∧ graphCode ordCode setCode V ∈ M ∧
      imgCode ordCode E ∈ M := by
  rw [witCode, hM.pair_mem_iff, hM.pair_mem_iff]

/-- **G3 ledger EL-14** (`U ξ ∈ P` for `ξ ∈ P`): closure under application gives the values of a
coded function `U : ω₁ → P(β^{<ω₁})` at the ordinals of `M`. -/
theorem Closed.setCode_app_mem {M : Set ZFSet.{u}} (hM : Closed skApp M)
    {U : Omega1.{u} → Set (Node.{u} β)} (hU : graphCode ordCode setCode U ∈ M) {ξ : Omega1.{u}}
    (hξ : ordCode ξ ∈ M) : setCode (U ξ) ∈ M :=
  hM.app_mem ordCode_injective hU hξ

end Wit

/-! ### Sequences -/

section Seq

/-- The code `{⟨n, w n⟩ | n < ω}` of a sequence of ZFSets (G3: `W⃗ = ⟨W^n⟩`, coded as
`seqCode fun n ↦ witCode (U n) (V n) (E n)`). -/
noncomputable def seqCode (w : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  graphCode entryCode id w

theorem seqCode_injective : Function.Injective (seqCode : (ℕ → ZFSet.{u}) → ZFSet.{u}) :=
  graphCode_injective entryCode_injective Function.injective_id

/-- The terms of a sequence coded in a basic-closed `M` lie in `M`. -/
theorem IsBasic.mem_of_seqCode_mem {M : Set ZFSet.{u}} (hM : IsBasic M) {w : ℕ → ZFSet.{u}}
    (hw : seqCode w ∈ M) (n : ℕ) : w n ∈ M :=
  (hM.app_mem_of_countable hw n).2

/-- **G3 §1.2: `W⃗ ∈ H(ℵ₂)`**: a sequence of elements of `H(κ)` (`κ` regular uncountable) is an
element of `H(κ)`. -/
theorem seqCode_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    {w : ℕ → ZFSet.{u}} (hw : ∀ n, w n ∈ H_ κ) : seqCode w ∈ H_ κ :=
  graphCode_mem_hereditarilyLt_of_countable hκ h1
    (fun n ↦ hereditarilyLt_mono (aleph_one_le_iff.mpr h1) (entryCode_mem_aleph_one n)) hw

end Seq

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
