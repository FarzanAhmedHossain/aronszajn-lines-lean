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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Levels
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsTree

/-!
# Carrier B4-Z, part 6: ZFSet codes of ordinals, nodes and sets of nodes

G3 §5.2 lists the costs of route B4-Z: "ZFSet codes for nodes, T, K and W⃗". This file provides
them, together with the decoding combinators that turn functions on coded objects into Skolem
functions (G1b §5.3 witness table: "every function returns ∅ on arguments of the wrong shape").

* `decode`, `skMap`, `skMap2`, `skMapSet`: coded Skolem functions, with `Closed.skMap_mem`,
  `Closed.skMap2_mem`, `Closed.skMapSet_mem`.
* `ord1`, `ordCode`: `ξ : Omega1` as a countable ordinal and its von Neumann code;
  `IsBasic.ordCode_mem_iff_lt_delta1` (G1b (E2)): for a countable basic-closed `M`,
  `⌜ξ⌝ ∈ M ↔ ξ < δ_M`, where `delta1 M : Omega1` is `δ_M`; `isSuccLimit_delta1` (G1b (C0)).
* `entryCode` (entries of an `Encodable` type), `nodeCode` (a node `t : β^{<ω₁}` is coded by
  `⟨⌜len t⌝, {⟨⌜ξ⌝, ⌜t ξ⌝⟩ : ξ < len t}⟩`), `nodeCode_injective`, `nodeCode_mem_aleph_one`.
* `setCode` (sets of nodes), `setCode_injective`, `setCode_mem_theta1`, `setCode_mem_aleph_two`
  (sets of at most `ℵ₁` nodes, e.g. subsets of an Aronszajn tree, lie in `H(ℵ₂)`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Ordinal ZFSet

/-! ### Decoding and coded Skolem functions -/

section Coding

variable {α α' γ : Type*}

open scoped Classical in
/-- Decoding along a map `c : α → ZFSet` (meaningful for injective `c`): `c a ↦ some a`, and `none`
off the range of `c`. -/
noncomputable def decode (c : α → ZFSet.{u}) (x : ZFSet.{u}) : Option α :=
  if h : ∃ a, c a = x then some h.choose else none

theorem decode_apply {c : α → ZFSet.{u}} (hc : Function.Injective c) (a : α) :
    decode c (c a) = some a := by
  have h : ∃ a', c a' = c a := ⟨a, rfl⟩
  simp only [decode, h, ↓reduceDIte, Option.some.injEq]
  exact hc h.choose_spec

/-- A function between coded types as a unary Skolem function (`∅` off the range of the coding). -/
noncomputable def skMap (c : α → ZFSet.{u}) (d : γ → ZFSet.{u}) (f : α → γ) : Skolem.{u} :=
  skFn1 fun x ↦ (decode c x).elim ∅ fun a ↦ d (f a)

theorem Closed.skMap_mem {c : α → ZFSet.{u}} {d : γ → ZFSet.{u}} {f : α → γ}
    (hc : Function.Injective c) {M : Set ZFSet.{u}} (hM : Closed (skMap c d f) M) {a : α}
    (ha : c a ∈ M) : d (f a) ∈ M := by
  have := closed_skFn1.mp hM (c a) ha
  rwa [decode_apply hc] at this

/-- A binary function between coded types as a Skolem function. -/
noncomputable def skMap2 (c : α → ZFSet.{u}) (c' : α' → ZFSet.{u}) (d : γ → ZFSet.{u})
    (f : α → α' → γ) : Skolem.{u} :=
  skFn2 fun x y ↦ (decode c x).elim ∅ fun a ↦ (decode c' y).elim ∅ fun b ↦ d (f a b)

theorem Closed.skMap2_mem {c : α → ZFSet.{u}} {c' : α' → ZFSet.{u}} {d : γ → ZFSet.{u}}
    {f : α → α' → γ} (hc : Function.Injective c) (hc' : Function.Injective c')
    {M : Set ZFSet.{u}} (hM : Closed (skMap2 c c' d f) M) {a : α} {b : α'} (ha : c a ∈ M)
    (hb : c' b ∈ M) : d (f a b) ∈ M := by
  have := closed_skFn2.mp hM (c a) ha (c' b) hb
  rwa [decode_apply hc, decode_apply hc'] at this

/-- A countable-set-valued function between coded types as a unary Skolem function. -/
noncomputable def skMapSet (c : α → ZFSet.{u}) (d : γ → ZFSet.{u}) (f : α → Set γ)
    (hf : ∀ a, (f a).Countable) : Skolem.{u} :=
  skUnary fun x ↦ (decode c x).elim ⊥ fun a ↦ ⟨d '' f a, (hf a).image d⟩

theorem Closed.skMapSet_mem {c : α → ZFSet.{u}} {d : γ → ZFSet.{u}} {f : α → Set γ}
    {hf : ∀ a, (f a).Countable} (hc : Function.Injective c) {M : Set ZFSet.{u}}
    (hM : Closed (skMapSet c d f hf) M) {a : α} (ha : c a ∈ M) {g : γ} (hg : g ∈ f a) :
    d g ∈ M := by
  refine closed_skUnary.mp hM (c a) ha (d g) ?_
  rw [decode_apply hc]
  exact ⟨g, hg, rfl⟩

end Coding

/-! ### Countable ordinals -/

section Ordinals

/-- `ξ : Omega1` as an ordinal `< ω₁`. -/
noncomputable def ord1 (ξ : Omega1.{u}) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm ξ : Set.Iio (aleph 1).ord).1

theorem ord1_lt (ξ : Omega1.{u}) : ord1 ξ < ω₁ := by
  have h : ord1 ξ < (aleph 1).ord := (Ordinal.ToType.mk.symm ξ : Set.Iio (aleph 1).ord).2
  exact h.trans_eq (ord_aleph 1)

@[simp]
theorem ord1_lt_ord1 {ξ η : Omega1.{u}} : ord1 ξ < ord1 η ↔ ξ < η := by
  rw [ord1, ord1, Subtype.coe_lt_coe, OrderIso.lt_iff_lt]

@[simp]
theorem ord1_le_ord1 {ξ η : Omega1.{u}} : ord1 ξ ≤ ord1 η ↔ ξ ≤ η := by
  rw [ord1, ord1, Subtype.coe_le_coe, OrderIso.le_iff_le]

theorem ord1_injective : Function.Injective (ord1 : Omega1.{u} → Ordinal.{u}) := fun _ _ h ↦
  le_antisymm (ord1_le_ord1.mp h.le) (ord1_le_ord1.mp h.ge)

/-- The element of `Omega1` with a given countable ordinal. -/
noncomputable def ofOrd1 (α : Ordinal.{u}) (hα : α < ω₁) : Omega1.{u} :=
  Ordinal.ToType.mk ⟨α, by rwa [ord_aleph]⟩

@[simp]
theorem ord1_ofOrd1 (α : Ordinal.{u}) (hα : α < ω₁) : ord1 (ofOrd1 α hα) = α := by
  simp [ord1, ofOrd1]

theorem exists_ord1_eq {α : Ordinal.{u}} (hα : α < ω₁) : ∃ ξ : Omega1.{u}, ord1 ξ = α :=
  ⟨ofOrd1 α hα, ord1_ofOrd1 α hα⟩

/-- The von Neumann code `⌜ξ⌝` of `ξ : Omega1`. -/
noncomputable def ordCode (ξ : Omega1.{u}) : ZFSet.{u} :=
  (ord1 ξ).toZFSet

theorem ordCode_injective : Function.Injective (ordCode : Omega1.{u} → ZFSet.{u}) :=
  fun _ _ h ↦ ord1_injective (toZFSet_injective h)

@[simp]
theorem ordCode_mem_ordCode {ξ η : Omega1.{u}} : ordCode ξ ∈ ordCode η ↔ ξ < η := by
  rw [ordCode, ordCode, toZFSet_mem_toZFSet_iff, ord1_lt_ord1]

theorem ordCode_mem_aleph_one (ξ : Omega1.{u}) : ordCode ξ ∈ H_ (ℵ₁ : Cardinal.{u}) :=
  toZFSet_mem_hereditarilyLt (by rw [ord_aleph]; exact ord1_lt ξ)

/-- `δ_M` as an element of `ω₁`, for countable `M`. -/
noncomputable def delta1 (M : Set ZFSet.{u}) (hc : M.Countable) : Omega1.{u} :=
  ofOrd1 (delta M) (delta_lt_omega_one hc)

@[simp]
theorem ord1_delta1 (M : Set ZFSet.{u}) (hc : M.Countable) : ord1 (delta1 M hc) = delta M :=
  ord1_ofOrd1 _ _

/-- **G1b (E2) in `ω₁`.** For a countable basic-closed `M`: `⌜ξ⌝ ∈ M ↔ ξ < δ_M`. -/
theorem IsBasic.ordCode_mem_iff_lt_delta1 {M : Set ZFSet.{u}} (hM : IsBasic M)
    (hc : M.Countable) {ξ : Omega1.{u}} : ordCode ξ ∈ M ↔ ξ < delta1 M hc := by
  rw [ordCode, hM.toZFSet_mem_iff_lt_delta hc (ord1_lt ξ), ← ord1_lt_ord1, ord1_delta1]

/-- **G1b (C0).** `δ_M` is a limit point of `ω₁` (not minimal and not a successor). -/
theorem IsBasic.isSuccLimit_delta1 {M : Set ZFSet.{u}} (hM : IsBasic M) (hc : M.Countable) :
    Order.IsSuccLimit (delta1 M hc) := by
  have hδ := hM.isSuccLimit_delta hc
  refine ⟨fun hmin ↦ ?_, fun ξ hcov ↦ ?_⟩
  · have h0 : (0 : Ordinal.{u}) < ω₁ := omega_pos 1
    have hlt : ofOrd1 0 h0 < delta1 M hc := by
      rw [← ord1_lt_ord1, ord1_ofOrd1, ord1_delta1]
      exact hδ.bot_lt
    exact hmin.not_lt hlt
  · have hξ : ord1 ξ < delta M := by
      rw [← ord1_delta1 M hc, ord1_lt_ord1]
      exact hcov.lt
    have h1 : ord1 ξ + 1 < delta M := by
      rw [← Order.succ_eq_add_one]
      exact hδ.succ_lt hξ
    have h1' : ord1 ξ + 1 < ω₁ := h1.trans (delta_lt_omega_one hc)
    refine hcov.2 (c := ofOrd1 (ord1 ξ + 1) h1') ?_ ?_
    · rw [← ord1_lt_ord1, ord1_ofOrd1]
      exact Order.lt_add_one_iff.mpr le_rfl
    · rw [← ord1_lt_ord1, ord1_ofOrd1, ord1_delta1]
      exact h1

end Ordinals

/-! ### Nodes and sets of nodes -/

section Nodes

variable {β : Type} [Encodable β]

/-- The code of an entry `b : β` (`β` encodable): the von Neumann natural `encode b`. -/
noncomputable def entryCode (b : β) : ZFSet.{u} :=
  ((Encodable.encode b : ℕ) : Ordinal.{u}).toZFSet

theorem entryCode_injective : Function.Injective (entryCode : β → ZFSet.{u}) := fun _ _ h ↦
  Encodable.encode_injective (Nat.cast_injective (toZFSet_injective h))

theorem entryCode_mem_aleph_one (b : β) : entryCode b ∈ H_ (ℵ₁ : Cardinal.{u}) :=
  toZFSet_mem_hereditarilyLt ((natCast_lt_omega0 _).trans (by
    rw [ord_aleph]; exact omega0_lt_omega_one))

/-- The graph `{⟨⌜ξ⌝, ⌜t ξ⌝⟩ : ξ < len t}` of a node. -/
noncomputable def nodeGraph (t : Node.{u} β) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio t.len ↦ ZFSet.pair (ordCode i.1) (entryCode (t.val i))

/-- The code `⟨⌜len t⌝, graph t⟩` of a node `t : β^{<ω₁}` (G3 §5.2: "ZFSet codes for nodes"). -/
noncomputable def nodeCode (t : Node.{u} β) : ZFSet.{u} :=
  ZFSet.pair (ordCode t.len) (nodeGraph t)

theorem nodeCode_injective : Function.Injective (nodeCode : Node.{u} β → ZFSet.{u}) := by
  intro s t hst
  obtain ⟨hlen, hval⟩ := ZFSet.pair_inj.mp hst
  have hlen' : s.len = t.len := ordCode_injective hlen
  refine Order.EndExtensionTree.ext hlen' fun i hi ↦ ?_
  have hmem : ZFSet.pair (ordCode i) (entryCode (s.val ⟨i, hi⟩)) ∈ nodeGraph t := by
    rw [← hval]
    exact mem_range_self
      (f := fun i : Set.Iio s.len ↦ ZFSet.pair (ordCode i.1) (entryCode (s.val i))) ⟨i, hi⟩
  obtain ⟨⟨j, hj⟩, hj'⟩ := ZFSet.mem_range.mp hmem
  obtain ⟨hij, hv⟩ := ZFSet.pair_inj.mp hj'
  obtain rfl : j = i := ordCode_injective hij
  exact (entryCode_injective hv).symm

theorem countable_nodeGraph (t : Node.{u} β) : (nodeGraph t : Set ZFSet.{u}).Countable := by
  rw [nodeGraph, coe_range]
  have := (Omega1.countable_Iio t.len).to_subtype
  exact Set.countable_range _

theorem nodeGraph_mem_aleph_one (t : Node.{u} β) : nodeGraph t ∈ H_ (ℵ₁ : Cardinal.{u}) := by
  refine mem_hereditarilyLt_of_countable isRegular_aleph_one aleph0_lt_aleph_one ?_
    (countable_nodeGraph t)
  intro x hx
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hx
  exact kuratowskiPair_mem_hereditarilyLt (aleph0_le_aleph 1) (ordCode_mem_aleph_one _)
    (entryCode_mem_aleph_one _)

/-- Nodes are hereditarily countable. -/
theorem nodeCode_mem_aleph_one (t : Node.{u} β) : nodeCode t ∈ H_ (ℵ₁ : Cardinal.{u}) :=
  kuratowskiPair_mem_hereditarilyLt (aleph0_le_aleph 1) (ordCode_mem_aleph_one _)
    (nodeGraph_mem_aleph_one t)

theorem hereditarilyLt_aleph_one_subset_aleph_two :
    H_ (ℵ₁ : Cardinal.{u}) ⊆ H_ (aleph 2 : Cardinal.{u}) :=
  hereditarilyLt_mono (aleph_lt_aleph.mpr one_lt_two).le

theorem nodeCode_mem_aleph_two (t : Node.{u} β) : nodeCode t ∈ H_ (aleph 2 : Cardinal.{u}) :=
  hereditarilyLt_aleph_one_subset_aleph_two (nodeCode_mem_aleph_one t)

/-- The code of a set of nodes. -/
noncomputable def setCode (Z : Set (Node.{u} β)) : ZFSet.{u} :=
  ZFSet.range fun t : Z ↦ nodeCode t.1

@[simp]
theorem mem_setCode {Z : Set (Node.{u} β)} {x : ZFSet.{u}} :
    x ∈ setCode Z ↔ ∃ t ∈ Z, nodeCode t = x := by
  simp [setCode]

theorem nodeCode_mem_setCode {Z : Set (Node.{u} β)} {t : Node.{u} β} :
    nodeCode t ∈ setCode Z ↔ t ∈ Z := by
  rw [mem_setCode]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ nodeCode_injective hst ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩

theorem setCode_injective : Function.Injective (setCode : Set (Node.{u} β) → ZFSet.{u}) := by
  intro Z Z' h
  ext t
  rw [← nodeCode_mem_setCode (Z := Z), h, nodeCode_mem_setCode]

theorem setCode_subset_aleph_one (Z : Set (Node.{u} β)) : setCode Z ⊆ H_ (ℵ₁ : Cardinal.{u}) := by
  intro x hx
  obtain ⟨t, -, rfl⟩ := mem_setCode.mp hx
  exact nodeCode_mem_aleph_one t

/-- Every set of nodes lies in `H(θ₁)` (G3 Z4(e)). -/
theorem setCode_mem_theta1 (Z : Set (Node.{u} β)) : setCode Z ∈ H_ (theta1 : Cardinal.{u}) :=
  mem_theta1_of_subset_aleph_two fun _ hx ↦
    hereditarilyLt_aleph_one_subset_aleph_two (setCode_subset_aleph_one Z hx)

/-- A set of at most `ℵ₁` nodes (e.g. a subset of an Aronszajn tree) lies in `H(ℵ₂)`. -/
theorem setCode_mem_aleph_two {Z : Set (Node.{u} β)} (hZ : #Z ≤ ℵ₁) :
    setCode Z ∈ H_ (aleph 2 : Cardinal.{u}) := by
  refine mem_hereditarilyLt_of_subset_of_card_lt isRegular_aleph_two
    (fun _ hx ↦ hereditarilyLt_aleph_one_subset_aleph_two (setCode_subset_aleph_one Z hx)) ?_
  have h := lift_card_range_le (f := fun t : Z ↦ nodeCode t.1)
  rw [Cardinal.lift_le] at h
  exact h.trans_lt (hZ.trans_lt (aleph_lt_aleph.mpr one_lt_two))

end Nodes

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
