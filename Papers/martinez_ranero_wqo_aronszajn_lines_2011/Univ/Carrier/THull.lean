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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.SideModel
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Code
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.Hull

/-!
# Carrier B4-Z, part 9: T-models from ZFSet hull models (G1b Lemma 0 and §5.3)

G1b §5.3 lists the witness (Skolem) functions `w0`–`w7` that make a hull model a T-model.
`Univ/Moore2006/Hull.lean` packages the instances of (E1)–(E3) used in G1b Lemma 0 as the
structure `Moore2006.THull T c`, and proves Lemma 0 itself as `THull.toTModel`. This file builds
the witness list on the ZFSet codes of `Code.lean` and instantiates `THull`.

* `tWit T c : Skolem`, the witness list of G1b §5.3:
  - `basic` gives (E1), (E2) and `w0` (`Hull.lean`);
  - `w1` is `α ↦ T_α`, `w1′` is `v ↦ len v`, `w2` is `v ↦ cone(v)`;
  - `w3` is `(Z, ξ) ↦ σ_ξ[Z ∩ T]`, and `w4` is `(Z₀, Z₁) ↦ M_c(Z₀ ∩ T, Z₁, n)`, one function for
    each `n ∈ ω`;
  - `w5` is `Z ↦ {v, w}` with `v ≠ w` in `↓Z` of equal height (`splitCode`), `w6` is `Z ↦` a bound
    of the heights in `Z` (`boundOf`), and `w7` is `(Z, v) ↦` a node of `Z` above `v`
    (`aboveCode`).

  The choices in `w5`–`w7` are made in `V` with `Classical.choice`: they are Skolem functions for
  the three formulas to which Lemma 0 applies (E3). In `w3` and `w4` the argument `Z` is first
  intersected with `T`. This does not change them on subsets of `T`, which are the only arguments
  Lemma 0 uses, and it makes every `H(κ)` with `κ ≥ ℵ₂` regular closed under the list
  (`closed_tWit_hereditarilyLt`).
* `TClosed T c M`: the closure properties that `tWit T c` gives, stated on codes. A countable `M`
  closed under any `h ≥ tWit T c` satisfies them (`Closed.tClosed`).
* `TClosed.toTHull`: **G1b Lemma 0, input side.** For a countable `TClosed` set `M` and a tree `T`
  with countable levels ((H2)), the following data form a `Moore2006.THull T c`:
  `ords = {α | ⌜α⌝ ∈ M}`, `nodes = {v | ⌜v⌝ ∈ M}`, `sets = {Z | ⌜Z⌝ ∈ M}`. Its `δ` is `δ_M`
  (`toTHull_δ`).
* `TClosed.toTModel`: the resulting T-model (via `THull.toTModel`, for an A-tree `T`), with
  `δ = δ_M` and `sets = {Z | ⌜Z⌝ ∈ M}`. `TClosed.nodeCode_mem_iff` is (C1), equivalently G3 Z4(a):
  `T_{<δ_M} ⊆ M`, and `ht t < δ_M` for `t ∈ T ∩ M`.
* `closed_tWit_hereditarilyLt` and `IsTrace.tClosed`: `H(κ)` (`κ ≥ ℵ₂` regular) is closed under
  `tWit T c`, so the trace `M ∩ H(κ)` of a closed `M` is `TClosed`. In particular side models
  `N_M = M ∩ H(θ₁)` and their parts `N ∩ H(ℵ₂)` are T-models (G3 Z4(b), G1c IO-2).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Set Moore2006
open scoped ZFSet

/-! ### Sizes of sets of nodes -/

/-- A set of nodes with countable levels has at most `ℵ₁` elements. This is a copy of
`ClubIso.mk_le_aleph_one_of_countable_level` (`Univ/ClubIso/Basic.lean`), re-proved here to keep
the carrier independent of `Univ/ClubIso/`. -/
theorem card_le_aleph_one_of_countable_level {β : Type} {T : Set (Node.{u} β)}
    (hT : ∀ α, (level T α).Countable) : #T ≤ ℵ₁ := by
  have hsub : T ⊆ ⋃ α : Omega1.{u}, level T α := fun t ht ↦ mem_iUnion.mpr ⟨t.len, ht, rfl⟩
  calc #T ≤ #(⋃ α : Omega1.{u}, level T α) := mk_le_mk_of_subset hsub
    _ ≤ #Omega1.{u} * ⨆ α, #(level T α) := mk_iUnion_le _
    _ ≤ ℵ₁ * ℵ₀ := mul_le_mul' (by rw [mk_toType, card_ord])
        (ciSup_le' fun α ↦ le_aleph0_iff_set_countable.mpr (hT α))
    _ = ℵ₁ := mul_aleph0_eq (aleph0_le_aleph 1)

/-- The code of a countable set of nodes is countable. -/
theorem countable_setCode {β : Type} [Encodable β] {Z : Set (Node.{u} β)} (hZ : Z.Countable) :
    (setCode Z : Set ZFSet.{u}).Countable := by
  rw [setCode, ZFSet.coe_range]
  have := hZ.to_subtype
  exact Set.countable_range _

/-- A set of at most `ℵ₁` nodes lies in `H(κ)` for every `κ ≥ ℵ₂`. -/
theorem setCode_mem_hereditarilyLt {β : Type} [Encodable β] {κ : Cardinal.{u}}
    (h2 : aleph 2 ≤ κ) {Z : Set (Node.{u} β)} (hZ : #Z ≤ ℵ₁) : setCode Z ∈ H_ κ :=
  ZFSet.hereditarilyLt_mono h2 (setCode_mem_aleph_two hZ)

/-! ### The choices behind `w5`–`w7` -/

section Choices

open scoped Classical in
/-- `w5` (G1b §5.3, (C5)): the code `{⌜v⌝, ⌜w⌝}` of two distinct nodes `v, w ∈ ↓Z` of the same
height, if there are such nodes, and `∅` otherwise. -/
noncomputable def splitCode (Z : Set (Node.{u} Bool)) : ZFSet.{u} :=
  code (if h : ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len then
    Set.CountableSubset.ofList [nodeCode h.choose, nodeCode h.choose_spec.2.choose] else ⊥)

theorem countable_splitCode (Z : Set (Node.{u} Bool)) :
    (splitCode Z : Set ZFSet.{u}).Countable :=
  countable_coe_code _

/-- The members of `splitCode Z` are node codes. -/
theorem exists_eq_nodeCode_of_mem_splitCode {Z : Set (Node.{u} Bool)} {y : ZFSet.{u}}
    (hy : y ∈ splitCode Z) : ∃ v : Node.{u} Bool, nodeCode v = y := by
  unfold splitCode at hy
  split_ifs at hy with hex
  · rw [mem_code, Set.CountableSubset.mem_ofList_iff] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact absurd (mem_code.mp hy) Set.CountableSubset.notMem_bot

/-- `w5` is a Skolem function for (C5): it picks two distinct nodes of `↓Z` of equal height. -/
theorem splitCode_spec {Z : Set (Node.{u} Bool)}
    (h : ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len) :
    ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len ∧
      nodeCode v ∈ splitCode Z ∧ nodeCode w ∈ splitCode Z := by
  obtain ⟨hv, hw⟩ := h.choose_spec
  obtain ⟨hw', hne, hlen⟩ := hw.choose_spec
  refine ⟨_, hv, _, hw', hne, hlen, ?_, ?_⟩ <;>
  · simp only [splitCode, h, ↓reduceDIte, mem_code, Set.CountableSubset.mem_ofList_iff]
    simp

open scoped Classical in
/-- `w6` (G1b §5.3, (C6)): a strict bound `γ < ω₁` of the heights of the nodes of `Z`, if there is
one, and `⊥` otherwise. -/
noncomputable def boundOf (Z : Set (Node.{u} Bool)) : Omega1.{u} :=
  if h : ∃ γ : Omega1.{u}, ∀ s ∈ Z, s.len < γ then h.choose else ⊥

/-- `w6` is a Skolem function for (C6). -/
theorem boundOf_spec {Z : Set (Node.{u} Bool)} (h : ∃ γ : Omega1.{u}, ∀ s ∈ Z, s.len < γ) :
    ∀ s ∈ Z, s.len < boundOf Z := by
  simp only [boundOf, h, ↓reduceDIte]
  exact h.choose_spec

open scoped Classical in
/-- `w7` (G1b §5.3, (C7)): the code of a node `s ∈ Z` with `v ≤ s`, if there is one, and `∅`
otherwise. -/
noncomputable def aboveCode (Z : Set (Node.{u} Bool)) (v : Node.{u} Bool) : ZFSet.{u} :=
  if h : ∃ s ∈ Z, v ≤ s then nodeCode h.choose else ∅

/-- `w7` is a Skolem function for (C7). -/
theorem aboveCode_spec {Z : Set (Node.{u} Bool)} {v : Node.{u} Bool} (h : ∃ s ∈ Z, v ≤ s) :
    ∃ s ∈ Z, v ≤ s ∧ aboveCode Z v = nodeCode s := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  simp only [aboveCode, h, ↓reduceDIte]

end Choices

/-! ### The witness list and its closure properties -/

section Witness

variable (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)

/-- **The T-witness list** (G1b §5.3, on the ZFSet codes of `Code.lean`): `basic` ((E1), (E2),
`w0`), `w1` (`α ↦ T_α`), `w1′` (`v ↦ len v`), `w2` (`v ↦ cone(v)`), `w3` (`(Z, ξ) ↦ σ_ξ[Z ∩ T]`),
`w4` (`(Z₀, Z₁) ↦ M_c(Z₀ ∩ T, Z₁, n)` for each `n`), `w5` (`splitCode`), `w6` (`boundOf`) and `w7`
(`aboveCode`). `T` and `c` are fixed parameters (G1b §5.3: "c fixed globally"). -/
noncomputable def tWit : Skolem.{u} :=
  basic ⊔ skMap ordCode setCode (level T) ⊔
    skMap nodeCode ordCode (fun v : Node.{u} Bool ↦ v.len) ⊔
    skMap nodeCode setCode (cone T) ⊔
    skMap2 setCode ordCode setCode (fun Z (ξ : Omega1.{u}) ↦ Node.flip ξ '' (Z ∩ T)) ⊔
    skISup (fun n : ℕ ↦ skMap2 setCode setCode setCode fun Z₀ Z₁ ↦ meetSpec c (Z₀ ∩ T) Z₁ n) ⊔
    skMap setCode id splitCode ⊔ skMap setCode ordCode boundOf ⊔
    skMap2 setCode nodeCode id aboveCode

/-- The closure properties given by the T-witness list `tWit T c`, on codes: (E1), (E2) (`IsBasic`)
and closure under `w1`–`w7` (G1b §5.3). -/
structure TClosed (M : Set ZFSet.{u}) : Prop where
  /-- (E1), (E2) and `w0`. -/
  isBasic : IsBasic M
  /-- `w1`: `T_α ∈ M` for `α ∈ M`. -/
  level_mem : ∀ α, ordCode α ∈ M → setCode (level T α) ∈ M
  /-- `w1′`: `len v ∈ M` for `v ∈ M`. -/
  len_mem : ∀ v : Node.{u} Bool, nodeCode v ∈ M → ordCode v.len ∈ M
  /-- `w2`: `cone(v) ∈ M` for `v ∈ M`. -/
  cone_mem : ∀ v, nodeCode v ∈ M → setCode (cone T v) ∈ M
  /-- `w3`: `σ_ξ[Z ∩ T] ∈ M` for `Z, ξ ∈ M`. -/
  flip_mem : ∀ Z ξ, setCode Z ∈ M → ordCode ξ ∈ M → setCode (Node.flip ξ '' (Z ∩ T)) ∈ M
  /-- `w4`: `M_c(Z₀ ∩ T, Z₁, n) ∈ M` for `Z₀, Z₁ ∈ M`. -/
  meetSpec_mem : ∀ Z₀ Z₁ (n : ℕ), setCode Z₀ ∈ M → setCode Z₁ ∈ M →
    setCode (meetSpec c (Z₀ ∩ T) Z₁ n) ∈ M
  /-- `w5`: `splitCode Z ∈ M` for `Z ∈ M`. -/
  splitCode_mem : ∀ Z, setCode Z ∈ M → splitCode Z ∈ M
  /-- `w6`: `boundOf Z ∈ M` for `Z ∈ M`. -/
  boundOf_mem : ∀ Z, setCode Z ∈ M → ordCode (boundOf Z) ∈ M
  /-- `w7`: `aboveCode Z v ∈ M` for `Z, v ∈ M`. -/
  aboveCode_mem : ∀ Z v, setCode Z ∈ M → nodeCode v ∈ M → aboveCode Z v ∈ M

variable {T c}

/-- A set closed under a Skolem family `h ≥ tWit T c` has the closure properties `TClosed T c`. -/
theorem Closed.tClosed {h : Skolem.{u}} (hh : tWit T c ≤ h) {M : Set ZFSet.{u}}
    (hM : Closed h M) : TClosed T c M := by
  have hW : Closed (tWit T c) M := hM.anti hh
  simp only [tWit, closed_sup, closed_skISup] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, h1⟩, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hW
  exact
    { isBasic := closed_basic_iff.mp hb
      level_mem := fun _ hα ↦ h1.skMap_mem ordCode_injective hα
      len_mem := fun _ hv ↦ h1'.skMap_mem nodeCode_injective hv
      cone_mem := fun _ hv ↦ h2.skMap_mem nodeCode_injective hv
      flip_mem := fun _ _ hZ hξ ↦ h3.skMap2_mem setCode_injective ordCode_injective hZ hξ
      meetSpec_mem := fun _ _ n hZ₀ hZ₁ ↦
        (h4 n).skMap2_mem setCode_injective setCode_injective hZ₀ hZ₁
      splitCode_mem := fun _ hZ ↦ h5.skMap_mem setCode_injective hZ
      boundOf_mem := fun _ hZ ↦ h6.skMap_mem setCode_injective hZ
      aboveCode_mem := fun _ _ hZ hv ↦ h7.skMap2_mem setCode_injective nodeCode_injective hZ hv }

/-- A coded unary map is bounded by any `A ∋ ∅` that contains all its values. -/
theorem closed_skMap_of {α γ : Type*} {e : α → ZFSet.{u}} {d : γ → ZFSet.{u}} {f : α → γ}
    {A : Set ZFSet.{u}} (h0 : (∅ : ZFSet.{u}) ∈ A) (hd : ∀ a, d (f a) ∈ A) :
    Closed (skMap e d f) A := by
  refine closed_skFn1.mpr fun x _ ↦ ?_
  cases decode e x with
  | none => exact h0
  | some a => exact hd a

/-- A coded binary map is bounded by any `A ∋ ∅` that contains all its values. -/
theorem closed_skMap2_of {α α' γ : Type*} {e : α → ZFSet.{u}} {e' : α' → ZFSet.{u}}
    {d : γ → ZFSet.{u}} {f : α → α' → γ} {A : Set ZFSet.{u}} (h0 : (∅ : ZFSet.{u}) ∈ A)
    (hd : ∀ a b, d (f a b) ∈ A) : Closed (skMap2 e e' d f) A := by
  refine closed_skFn2.mpr fun x _ y _ ↦ ?_
  cases decode e x with
  | none => exact h0
  | some a =>
    cases decode e' y with
    | none => exact h0
    | some b => exact hd a b

/-- **`H(κ)` is closed under the T-witness list** for every regular `κ ≥ ℵ₂`, if the levels of `T`
are countable. So the trace `M ∩ H(κ)` of a set closed under `tWit T c` is again closed under it
(`Closed.inter`). -/
theorem closed_tWit_hereditarilyLt (hT : ∀ α, (level T α).Countable) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h2 : aleph 2 ≤ κ) : Closed (tWit T c) (H_ κ : Set ZFSet.{u}) := by
  have h1 : ℵ₀ < κ := aleph0_lt_aleph_two.trans_le h2
  have hA1 : (ℵ₁ : Cardinal.{u}) ≤ κ := (aleph_le_aleph.mpr one_le_two).trans h2
  have hbasic := isBasic_hereditarilyLt hκ h1
  have h0 : (∅ : ZFSet.{u}) ∈ (H_ κ : Set ZFSet.{u}) := hbasic.empty_mem
  have hord : ∀ ξ, ordCode ξ ∈ H_ κ := fun ξ ↦
    ZFSet.hereditarilyLt_mono hA1 (ordCode_mem_aleph_one ξ)
  have hnode : ∀ v : Node.{u} Bool, nodeCode v ∈ H_ κ := fun v ↦
    ZFSet.hereditarilyLt_mono h2 (nodeCode_mem_aleph_two v)
  have hTc : #T ≤ ℵ₁ := card_le_aleph_one_of_countable_level hT
  have hset : ∀ Z ⊆ T, setCode Z ∈ H_ κ := fun Z hZ ↦
    setCode_mem_hereditarilyLt h2 ((mk_le_mk_of_subset hZ).trans hTc)
  simp only [tWit, closed_sup, closed_skISup]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨closed_basic_iff.mpr hbasic, closed_skMap_of h0 fun _ ↦ hset _ fun _ ht ↦ ht.1⟩,
    closed_skMap_of h0 fun _ ↦ hord _⟩, closed_skMap_of h0 fun _ ↦ hset _ fun _ ht ↦ ht.1⟩,
    closed_skMap2_of h0 fun Z _ ↦ setCode_mem_hereditarilyLt h2
      (mk_image_le.trans ((mk_le_mk_of_subset inter_subset_right).trans hTc))⟩,
    fun _ ↦ closed_skMap2_of h0 fun _ _ ↦ hset _ fun _ ht ↦ ht.1.2⟩,
    closed_skMap_of h0 fun Z ↦ ?_⟩, closed_skMap_of h0 fun _ ↦ hord _⟩,
    closed_skMap2_of h0 fun Z v ↦ ?_⟩
  · refine mem_hereditarilyLt_of_countable hκ h1 (fun y hy ↦ ?_) (countable_splitCode Z)
    obtain ⟨v, rfl⟩ := exists_eq_nodeCode_of_mem_splitCode hy
    exact hnode v
  · unfold aboveCode
    split_ifs
    · exact hnode _
    · exact h0

end Witness

/-! ### G1b Lemma 0 for hull models: the `THull` and the T-model -/

section Lemma0

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {M : Set ZFSet.{u}}

/-- **G1b Lemma 0, input side** (Step 0, (E1)–(E3); witness table §5.3). For a countable set `M`
with the closure properties `TClosed T c` and a tree `T` with countable levels ((H2)), the ordinals,
nodes and sets of nodes coded in `M` form a `THull T c` (`Univ/Moore2006/Hull.lean`). -/
noncomputable def TClosed.toTHull (hT : ∀ α, (level T α).Countable) (hM : TClosed T c M)
    (hMc : M.Countable) : THull T c where
  ords := {α | ordCode α ∈ M}
  nodes := {v | nodeCode v ∈ M}
  sets := {Z | setCode Z ∈ M}
  ords_lower _ hα _ hβ := (hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mpr
    (hβ.trans ((hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mp hα))
  succ_mem_ords _ hα := (hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mpr
    ((hM.isBasic.isSuccLimit_delta1 hMc).succ_lt
      ((hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mp hα))
  bot_mem_ords := (hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mpr
    (hM.isBasic.isSuccLimit_delta1 hMc).bot_lt
  exists_notMem_ords := ⟨delta1 M hMc, fun h ↦
    lt_irrefl _ ((hM.isBasic.ordCode_mem_iff_lt_delta1 hMc).mp h)⟩
  level_subset α hα _ hv :=
    hM.isBasic.mem_of_mem (hM.level_mem α hα) (countable_setCode (hT α))
      (nodeCode_mem_setCode.mpr hv)
  len_mem_ords v hv _ := hM.len_mem v hv
  cone_mem v hv _ := hM.cone_mem v hv
  flip_mem Z hZ hZT ξ hξ := by
    have := hM.flip_mem Z ξ hZ hξ
    rwa [inter_eq_left.mpr hZT] at this
  meetSpec_mem Z₀ hZ₀ Z₁ hZ₁ hZ₀T _ n := by
    have := hM.meetSpec_mem Z₀ Z₁ n hZ₀ hZ₁
    rwa [inter_eq_left.mpr hZ₀T] at this
  split_refl Z hZ _ hex := by
    obtain ⟨v, hv, w, hw, hne, hlen, hvc, hwc⟩ := splitCode_spec hex
    have hsc := hM.splitCode_mem Z hZ
    exact ⟨v, hv, w, hw, hne, hlen,
      hM.len_mem v (hM.isBasic.mem_of_mem hsc (countable_splitCode Z) hvc)⟩
  bound_refl Z hZ _ hex := ⟨boundOf Z, hM.boundOf_mem Z hZ, boundOf_spec hex⟩
  above_refl Z hZ _ v hv hex := by
    obtain ⟨s, hs, hvs, hsc⟩ := aboveCode_spec hex
    exact ⟨s, hs, hM.len_mem s (hsc ▸ hM.aboveCode_mem Z v hZ hv), hvs⟩

variable (hT : ∀ α, (level T α).Countable) (hM : TClosed T c M) (hMc : M.Countable)

@[simp]
theorem TClosed.mem_toTHull_ords {α : Omega1.{u}} :
    α ∈ (hM.toTHull hT hMc).ords ↔ ordCode α ∈ M :=
  Iff.rfl

@[simp]
theorem TClosed.mem_toTHull_nodes {v : Node.{u} Bool} :
    v ∈ (hM.toTHull hT hMc).nodes ↔ nodeCode v ∈ M :=
  Iff.rfl

@[simp]
theorem TClosed.mem_toTHull_sets {Z : Set (Node.{u} Bool)} :
    Z ∈ (hM.toTHull hT hMc).sets ↔ setCode Z ∈ M :=
  Iff.rfl

/-- The `δ` of the hull data is `δ_M` (G1b (E2): `P ∩ ω₁ = δ`). -/
@[simp]
theorem TClosed.toTHull_δ : (hM.toTHull hT hMc).δ = delta1 M hMc :=
  eq_of_forall_lt_iff fun _ ↦ by
    rw [← THull.mem_ords_iff]
    exact hM.isBasic.ordCode_mem_iff_lt_delta1 hMc

/-- **(C1)**, equivalently G3 Z4(a) for trees: for `v ∈ T`, `⌜v⌝ ∈ M ↔ ht v < δ_M`. So
`T_{<δ_M} ⊆ M`, and every node of `T` in `M` has height `< δ_M`. -/
theorem TClosed.nodeCode_mem_iff (hT : ∀ α, (level T α).Countable) (hM : TClosed T c M)
    (hMc : M.Countable) {v : Node.{u} Bool} (hv : v ∈ T) :
    nodeCode v ∈ M ↔ v.len < delta1 M hMc := by
  rw [← hM.toTHull_δ hT hMc]
  exact (hM.toTHull hT hMc).mem_nodes_iff hv

end Lemma0

section TModel

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {M : Set ZFSet.{u}}

/-- **G1b Lemma 0 for ZFSet hull models.** A countable `TClosed` set `M` is a T-model for `c`
(`Moore2006.TModel`, via `THull.toTModel`), for every A-tree `T`. Its `δ` is `δ_M` and its sets
are the sets of nodes coded in `M`. -/
noncomputable def TClosed.toTModel (hT : IsATree T) (hM : TClosed T c M) (hMc : M.Countable) :
    TModel T c :=
  (hM.toTHull hT.countable_level hMc).toTModel hT

variable (hT : IsATree T) (hM : TClosed T c M) (hMc : M.Countable)

@[simp]
theorem TClosed.toTModel_δ : (hM.toTModel hT hMc).δ = delta1 M hMc :=
  hM.toTHull_δ hT.countable_level hMc

@[simp]
theorem TClosed.mem_toTModel_sets {Z : Set (Node.{u} Bool)} :
    Z ∈ (hM.toTModel hT hMc).sets ↔ setCode Z ∈ M :=
  Iff.rfl

end TModel

/-! ### Traces of closed models are T-models -/

/-- **Side models are T-models** (G3 Z4(b); G1c IO-2). If `h ≥ tWit T c`, the levels of `T` are
countable and `κ ≥ ℵ₂` is regular, then every `H(κ)`-trace `N = M ∩ H(κ)` of a countable `M`
closed under `h` has the closure properties `TClosed T c`. With `κ = θ₁` this covers the side
models `N_M`, and with `κ = ℵ₂` their parts `N ∩ H(ℵ₂)`. -/
theorem IsTrace.tClosed {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {h : Skolem.{u}}
    (hh : tWit T c ≤ h) (hT : ∀ α, (level T α).Countable) {κ' κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h2 : aleph 2 ≤ κ) {N : ZFSet.{u}} (hN : IsTrace h κ' κ N) :
    TClosed T c N := by
  obtain ⟨M, -, -, hM, rfl⟩ := hN
  rw [ZFSet.coe_inter]
  exact ((hM.anti hh).inter (closed_tWit_hereditarilyLt hT hκ h2)).tClosed le_rfl

/-- The `H(κ)`-trace of a countable `M` closed under `h ≥ tWit T c` is a T-model, for an A-tree `T`
and a regular `κ ≥ ℵ₂`. -/
noncomputable def IsTrace.toTModel {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
    {h : Skolem.{u}} (hh : tWit T c ≤ h) (hT : IsATree T) {κ' κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h2 : aleph 2 ≤ κ) {N : ZFSet.{u}} (hN : IsTrace h κ' κ N) :
    TModel T c :=
  (hN.tClosed hh hT.countable_level hκ h2).toTModel hT hN.countable

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
