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

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Carrier B4-Z, part 3: hull models over `ZFSet`

G3 §5.1 replaces every use of elementarity by one closure property ("Every 'elementarity' step in
§3 is one closure property in this list. No other use of ≺ occurs."). This file sets up the models
given by closure properties on the ZFSet carrier (G3 §5.2, route B4-Z, BR-2):

* `code a`: the ZFSet with the same members as a countable set `a` of ZFSets. Side models are
  ZFSets, so membership of side models in side models is literal `ZFSet` membership (G3 §5.2,
  Consequence 5.2.2).
* `Skolem`: finitary Skolem families `List ZFSet → Set.CountableSubset ZFSet` (the format of
  PaperLib's `skolemClosedSet`/`skolemClosure`), the closure predicate `Closed h M`, the combinators
  `skConst`, `skUnary`, `skFn1`, `skBinary`, `skFn2`, `skList`, `skISup` with their closure
  characterizations, and the club/hull facts `isClub_closed`, `closed_hull`, `subset_hull`.
* `basic` and `IsBasic`: the basic witness list (`w_enum` = `skElems`; finite sets; `⋃₀`; `∩`; `ω`;
  `δ`) and its closure property, unpacked (`closed_basic_iff`).
* `delta M` (`δ_M = M ∩ ω₁`, G3 §1.1; G1b (E2)): `IsBasic.toZFSet_mem_iff_lt_delta`,
  `delta_lt_omega_one`, `IsBasic.isSuccLimit_delta`, `IsBasic.omega0_lt_delta`.
* Models of models (G3 Z4(a)–(c)): `IsBasic.subset_of_mem`, `IsBasic.code_mem_of_finite`,
  `IsBasic.delta_lt_delta_of_mem`, and traces `Closed.inter`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Set.CountableSubset Cardinal Ordinal

/-! ### ZFSet codes of small and of countable sets -/

section Codes

/-- The ZFSet whose members are exactly the elements of a `u`-small set of ZFSets. -/
noncomputable def ofSmall (s : Set ZFSet.{u}) [Small.{u} s] : ZFSet.{u} :=
  ZFSet.range (Subtype.val : s → ZFSet.{u})

@[simp]
theorem mem_ofSmall {s : Set ZFSet.{u}} [Small.{u} s] {x : ZFSet.{u}} :
    x ∈ ofSmall s ↔ x ∈ s := by
  simp [ofSmall]

@[simp, norm_cast]
theorem coe_ofSmall (s : Set ZFSet.{u}) [Small.{u} s] : (ofSmall s : Set ZFSet.{u}) = s :=
  Set.ext fun _ ↦ mem_ofSmall

/-- The ZFSet code of a countable set of ZFSets. It has the same members, so membership of codes in
codes is literal `ZFSet` membership (G3 §5.2 (C1)–(C2)). -/
noncomputable def code (a : Set.CountableSubset ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : a ↦ (x : ZFSet.{u})

@[simp]
theorem mem_code {a : Set.CountableSubset ZFSet.{u}} {x : ZFSet.{u}} : x ∈ code a ↔ x ∈ a := by
  simp [code]

@[simp]
theorem coe_code (a : Set.CountableSubset ZFSet.{u}) : (code a : Set ZFSet.{u}) = a :=
  Set.ext fun _ ↦ mem_code

theorem code_injective :
    Function.Injective (code : Set.CountableSubset ZFSet.{u} → ZFSet.{u}) := fun a b hab ↦
  Set.CountableSubset.ext fun x ↦ by rw [← mem_code, hab, mem_code]

@[simp]
theorem code_inj {a b : Set.CountableSubset ZFSet.{u}} : code a = code b ↔ a = b :=
  code_injective.eq_iff

@[simp]
theorem code_subset_code {a b : Set.CountableSubset ZFSet.{u}} : code a ⊆ code b ↔ a ≤ b :=
  ⟨fun h _ hx ↦ mem_code.mp (h (mem_code.mpr hx)), fun h _ hx ↦ mem_code.mpr (h (mem_code.mp hx))⟩

theorem countable_coe_code (a : Set.CountableSubset ZFSet.{u}) :
    (code a : Set ZFSet.{u}).Countable := by
  rw [coe_code]
  exact countable_coe a

/-- A ZFSet with countably many members, as a `Set.CountableSubset`. -/
def toCountableSubset (x : ZFSet.{u}) (hx : (x : Set ZFSet.{u}).Countable) :
    Set.CountableSubset ZFSet.{u} :=
  ⟨x, hx⟩

@[simp]
theorem mem_toCountableSubset {x y : ZFSet.{u}} {hx : (x : Set ZFSet.{u}).Countable} :
    y ∈ toCountableSubset x hx ↔ y ∈ x :=
  Iff.rfl

@[simp]
theorem code_toCountableSubset (x : ZFSet.{u}) (hx : (x : Set ZFSet.{u}).Countable) :
    code (toCountableSubset x hx) = x :=
  ZFSet.ext fun _ ↦ by simp

theorem code_ofList_nil : code (ofList ([] : List ZFSet.{u})) = ∅ :=
  ZFSet.ext fun _ ↦ by simp

theorem code_ofList_singleton (x : ZFSet.{u}) : code (ofList [x]) = {x} :=
  ZFSet.ext fun _ ↦ by simp

theorem code_ofList_pair (x y : ZFSet.{u}) : code (ofList [x, y]) = {x, y} :=
  ZFSet.ext fun _ ↦ by simp

end Codes

/-! ### Skolem families and closed sets -/

section Skolem

/-- A **Skolem family**: a finitary function from lists of ZFSets to countable sets of ZFSets, in
the format of PaperLib's `Set.CountableSubset.skolemClosedSet`. A witness list of G3 §5.1 is one
Skolem family: the countable join (`skISup`) of its members. -/
abbrev Skolem : Type (u + 1) :=
  List ZFSet.{u} → Set.CountableSubset ZFSet.{u}

/-- `M` is **closed** under the Skolem family `h`: for every list `l` of members of `M`, every
member of `h l` lies in `M`. This is the hull-model replacement of "`M ≺ H(θ)` contains the
witnesses" (G3 §5.1). -/
def Closed (h : Skolem.{u}) (M : Set ZFSet.{u}) : Prop :=
  ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ M) → ∀ y ∈ h l, y ∈ M

variable {h h₁ h₂ : Skolem.{u}} {M : Set ZFSet.{u}}

theorem closed_iff : Closed h M ↔ ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ M) → ∀ y ∈ h l, y ∈ M :=
  Iff.rfl

/-- PaperLib's `skolemClosedSet h` is the family of countable `h`-closed sets. -/
theorem mem_skolemClosedSet_iff_closed {a : Set.CountableSubset ZFSet.{u}} :
    a ∈ skolemClosedSet h ↔ Closed h a :=
  ⟨fun H l hl _ hy ↦ H l hl hy, fun H l hl _ hy ↦ H l hl _ hy⟩

/-- The countable `h`-closed sets form a club in `[ZFSet]^ℵ₀` (PaperLib
`isClub_skolemClosedSet`). -/
theorem isClub_closed (h : Skolem.{u}) :
    IsClub {a : Set.CountableSubset ZFSet.{u} | Closed h a} := by
  have heq : {a : Set.CountableSubset ZFSet.{u} | Closed h a} = skolemClosedSet h :=
    Set.ext fun _ ↦ mem_skolemClosedSet_iff_closed.symm
  rw [heq]
  exact isClub_skolemClosedSet h

/-- Closure under a larger Skolem family implies closure under a smaller one. -/
theorem Closed.anti (h12 : h₁ ≤ h₂) (hM : Closed h₂ M) : Closed h₁ M :=
  fun l hl y hy ↦ hM l hl y (h12 l hy)

@[simp]
theorem closed_sup : Closed (h₁ ⊔ h₂) M ↔ Closed h₁ M ∧ Closed h₂ M :=
  ⟨fun H ↦ ⟨H.anti le_sup_left, H.anti le_sup_right⟩, fun ⟨H₁, H₂⟩ l hl y hy ↦
    (mem_sup_iff.mp hy).elim (H₁ l hl y) (H₂ l hl y)⟩

/-- Intersections of closed sets are closed. -/
theorem Closed.inter {M' : Set ZFSet.{u}} (hM : Closed h M) (hM' : Closed h M') :
    Closed h (M ∩ M') :=
  fun l hl y hy ↦ ⟨hM l (fun x hx ↦ (hl x hx).1) y hy, hM' l (fun x hx ↦ (hl x hx).2) y hy⟩

/-- **Traces.** If `h` maps lists from `A` to subsets of `A`, the trace `M ∩ A` of an `h`-closed set
is `h`-closed (G3 Z4(d): `M ∩ H(θ₂)` is closed under the `θ₂`-level list). -/
theorem Closed.inter_of_bounded {A : Set ZFSet.{u}}
    (hA : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ A) → ∀ y ∈ h l, y ∈ A) (hM : Closed h M) :
    Closed h (M ∩ A) :=
  hM.inter hA

/-- The `h`-hull of a countable set `a`: the least countable `h`-closed set containing `a`. -/
noncomputable def hull (h : Skolem.{u}) (a : Set.CountableSubset ZFSet.{u}) : ZFSet.{u} :=
  code (skolemClosure h a)

theorem closed_hull (h : Skolem.{u}) (a : Set.CountableSubset ZFSet.{u}) :
    Closed h (hull h a : Set ZFSet.{u}) := by
  rw [hull, coe_code]
  exact mem_skolemClosedSet_iff_closed.mp (skolemClosure_mem_skolemClosedSet h a)

theorem subset_hull (h : Skolem.{u}) (a : Set.CountableSubset ZFSet.{u}) :
    (a : Set ZFSet.{u}) ⊆ hull h a := by
  rw [hull, coe_code]
  exact le_skolemClosure h a

theorem countable_hull (h : Skolem.{u}) (a : Set.CountableSubset ZFSet.{u}) :
    (hull h a : Set ZFSet.{u}).Countable :=
  countable_coe_code _

theorem hull_subset {a : Set.CountableSubset ZFSet.{u}} (hM : Closed h M)
    (haM : (a : Set ZFSet.{u}) ⊆ M) (hMc : M.Countable) : (hull h a : Set ZFSet.{u}) ⊆ M := by
  rw [hull, coe_code]
  exact skolemClosure_le_of_mem_skolemClosedSet (c := ⟨M, hMc⟩)
    (mem_skolemClosedSet_iff_closed.mpr hM) haM

/-- Countable join of Skolem families. -/
def skISup {ι : Sort*} [Countable ι] (hs : ι → Skolem.{u}) : Skolem.{u} := fun l ↦
  ⟨⋃ i, (hs i l : Set ZFSet.{u}), Set.countable_iUnion fun i ↦ countable_coe (hs i l)⟩

@[simp]
theorem closed_skISup {ι : Sort*} [Countable ι] {hs : ι → Skolem.{u}} :
    Closed (skISup hs) M ↔ ∀ i, Closed (hs i) M :=
  ⟨fun H i l hl y hy ↦ H l hl y (Set.mem_iUnion.mpr ⟨i, hy⟩), fun H l hl y hy ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact H i l hl y hi⟩

/-- The constant Skolem family: closure means `x ∈ M`. -/
def skConst (x : ZFSet.{u}) : Skolem.{u} := fun _ ↦ singleton x

@[simp]
theorem closed_skConst {x : ZFSet.{u}} : Closed (skConst x) M ↔ x ∈ M :=
  ⟨fun H ↦ H [] (by simp) x rfl, fun hx _ _ y hy ↦ (mem_singleton_iff.mp hy) ▸ hx⟩

/-- A unary countable-set-valued Skolem function (`⊥` on lists of length `≠ 1`). -/
def skUnary (f : ZFSet.{u} → Set.CountableSubset ZFSet.{u}) : Skolem.{u}
  | [x] => f x
  | _ => ⊥

@[simp]
theorem closed_skUnary {f : ZFSet.{u} → Set.CountableSubset ZFSet.{u}} :
    Closed (skUnary f) M ↔ ∀ x ∈ M, ∀ y ∈ f x, y ∈ M := by
  refine ⟨fun H x hx y hy ↦ H [x] (by simpa using hx) y hy, fun H l hl y hy ↦ ?_⟩
  match l, hl, hy with
  | [], _, hy => exact absurd hy notMem_bot
  | [x], hl, hy => exact H x (hl x (List.mem_singleton_self x)) y hy
  | _ :: _ :: _, _, hy => exact absurd hy notMem_bot

/-- A unary function as a Skolem family. -/
def skFn1 (f : ZFSet.{u} → ZFSet.{u}) : Skolem.{u} :=
  skUnary fun x ↦ singleton (f x)

@[simp]
theorem closed_skFn1 {f : ZFSet.{u} → ZFSet.{u}} : Closed (skFn1 f) M ↔ ∀ x ∈ M, f x ∈ M := by
  simp only [skFn1, closed_skUnary, mem_singleton_iff, forall_eq]

/-- A binary countable-set-valued Skolem function (`⊥` on lists of length `≠ 2`). -/
def skBinary (f : ZFSet.{u} → ZFSet.{u} → Set.CountableSubset ZFSet.{u}) : Skolem.{u}
  | [x, y] => f x y
  | _ => ⊥

@[simp]
theorem closed_skBinary {f : ZFSet.{u} → ZFSet.{u} → Set.CountableSubset ZFSet.{u}} :
    Closed (skBinary f) M ↔ ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ f x y, z ∈ M := by
  refine ⟨fun H x hx y hy z hz ↦ H [x, y] (by simp [hx, hy]) z hz, fun H l hl z hz ↦ ?_⟩
  match l, hl, hz with
  | [], _, hz => exact absurd hz notMem_bot
  | [_], _, hz => exact absurd hz notMem_bot
  | [x, y], hl, hz => exact H x (hl x (by simp)) y (hl y (by simp)) z hz
  | _ :: _ :: _ :: _, _, hz => exact absurd hz notMem_bot

/-- A binary function as a Skolem family. -/
def skFn2 (f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Skolem.{u} :=
  skBinary fun x y ↦ singleton (f x y)

@[simp]
theorem closed_skFn2 {f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} :
    Closed (skFn2 f) M ↔ ∀ x ∈ M, ∀ y ∈ M, f x y ∈ M := by
  simp only [skFn2, closed_skBinary, mem_singleton_iff, forall_eq]

/-- A list function as a Skolem family. -/
def skList (f : List ZFSet.{u} → ZFSet.{u}) : Skolem.{u} := fun l ↦ singleton (f l)

@[simp]
theorem closed_skList {f : List ZFSet.{u} → ZFSet.{u}} :
    Closed (skList f) M ↔ ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ M) → f l ∈ M :=
  ⟨fun H l hl ↦ H l hl _ rfl, fun H l hl _ hy ↦ (mem_singleton_iff.mp hy) ▸ H l hl⟩

end Skolem

/-! ### `δ_M` -/

section Delta

/-- `δ_M`: the least ordinal whose von Neumann code is not in `M` (G3 §1.1 `δ_N := N ∩ ω₁`; G1b §5.3
"δ_M := the least ordinal not coded in M"). For a countable `IsBasic` set, `α.toZFSet ∈ M ↔ α < δ_M`
for `α < ω₁` (`IsBasic.toZFSet_mem_iff_lt_delta`). -/
noncomputable def delta (M : Set ZFSet.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | α.toZFSet ∉ M}

variable {M : Set ZFSet.{u}}

/-- A countable set of ZFSets misses the code of some countable ordinal. -/
theorem exists_lt_omega_one_toZFSet_notMem (hc : M.Countable) : ∃ α < ω₁, α.toZFSet ∉ M := by
  by_contra! H
  have hI : (Set.Iio (ω₁ : Ordinal.{u})).Countable :=
    Set.MapsTo.countable_of_injOn (f := Ordinal.toZFSet) (fun α hα ↦ H α hα)
      Ordinal.toZFSet_injective.injOn hc
  have h1 := hI.le_aleph0
  rw [cardinalMk_Iio, card_omega, lift_le_aleph0] at h1
  exact absurd h1 (not_le.mpr aleph0_lt_aleph_one)

theorem nonempty_toZFSet_notMem (hc : M.Countable) :
    {α : Ordinal.{u} | α.toZFSet ∉ M}.Nonempty :=
  let ⟨α, _, hα⟩ := exists_lt_omega_one_toZFSet_notMem hc
  ⟨α, hα⟩

theorem toZFSet_delta_notMem (hc : M.Countable) : (delta M).toZFSet ∉ M :=
  csInf_mem (nonempty_toZFSet_notMem hc)

theorem toZFSet_mem_of_lt_delta {α : Ordinal.{u}} (hα : α < delta M) : α.toZFSet ∈ M := by
  by_contra H
  exact notMem_of_lt_csInf' hα H

theorem delta_le_of_toZFSet_notMem {α : Ordinal.{u}} (hα : α.toZFSet ∉ M) : delta M ≤ α :=
  csInf_le' hα

/-- `δ_M < ω₁` for countable `M`. -/
theorem delta_lt_omega_one (hc : M.Countable) : delta M < ω₁ :=
  let ⟨_, hα, hαM⟩ := exists_lt_omega_one_toZFSet_notMem hc
  (delta_le_of_toZFSet_notMem hαM).trans_lt hα

theorem delta_mono {M' : Set ZFSet.{u}} (hMM' : M ⊆ M') (hc' : M'.Countable) :
    delta M ≤ delta M' :=
  delta_le_of_toZFSet_notMem fun h ↦ toZFSet_delta_notMem hc' (hMM' h)

end Delta

/-! ### The basic witness list -/

section Basic

open scoped Classical in
/-- `w_enum` (G3 §3.7; G1b (E1)): `[x] ↦ x` when `x` has countably many members. Closure under it
means that countable members of `M` are subsets of `M` (G3 Z4(a)). -/
noncomputable def skElems : Skolem.{u} :=
  skUnary fun x ↦ if hx : (x : Set ZFSet.{u}).Countable then toCountableSubset x hx else ⊥

theorem closed_skElems {M : Set ZFSet.{u}} :
    Closed skElems M ↔ ∀ x ∈ M, (x : Set ZFSet.{u}).Countable → (x : Set ZFSet.{u}) ⊆ M := by
  rw [skElems, closed_skUnary]
  refine ⟨fun H x hx hc y hy ↦ H x hx y (by simp only [hc, ↓reduceDIte]; exact hy),
    fun H x hx y hy ↦ ?_⟩
  split_ifs at hy with hc
  · exact H x hx hc hy
  · exact absurd hy notMem_bot

/-- Finite sets (G3 Z4(a)): `l ↦ {code l}`. -/
noncomputable def skFin : Skolem.{u} :=
  skList fun l ↦ code (ofList l)

/-- `[x] ↦ {δ_x}` (G3 Z4(c): `δ_N ∈ N′` for `N ∈ N′`). -/
noncomputable def skDelta : Skolem.{u} :=
  skFn1 fun x ↦ (delta (x : Set ZFSet.{u})).toZFSet

/-- The **basic witness list**: `w_enum`, finite sets, `⋃₀`, binary `∩`, the constant `ω`, and `δ`.
Every model of G3 and G1b is closed under it (G1b (E1)–(E2); G3 Z4(a)–(c)). -/
noncomputable def basic : Skolem.{u} :=
  skElems ⊔ skFin ⊔ skFn1 ZFSet.sUnion ⊔ skFn2 (· ∩ ·) ⊔ skConst omega0.toZFSet ⊔ skDelta

/-- The closure property of `basic`, unpacked (`closed_basic_iff`). -/
structure IsBasic (M : Set ZFSet.{u}) : Prop where
  /-- Countable members are subsets (`w_enum`; G3 Z4(a), G1b (E1)). -/
  subset_of_mem : ∀ x ∈ M, (x : Set ZFSet.{u}).Countable → (x : Set ZFSet.{u}) ⊆ M
  /-- Finite subsets, given as lists, are members (G3 Z4(a)). -/
  code_ofList_mem : ∀ l : List ZFSet.{u}, (∀ y ∈ l, y ∈ M) → code (ofList l) ∈ M
  /-- Closure under `⋃₀`. -/
  sUnion_mem : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  /-- Closure under binary `∩` (traces `N ∩ H(ℵ₂)`, G3 Z4(c)). -/
  inter_mem : ∀ x ∈ M, ∀ y ∈ M, x ∩ y ∈ M
  /-- `ω ∈ M` (G1b (E2): `δ_M > ω`). -/
  omega0_mem : omega0.toZFSet ∈ M
  /-- Closure under `δ` (G3 Z4(c)). -/
  delta_mem : ∀ x ∈ M, (delta (x : Set ZFSet.{u})).toZFSet ∈ M

theorem closed_basic_iff {M : Set ZFSet.{u}} : Closed basic M ↔ IsBasic M := by
  simp only [basic, closed_sup, closed_skElems, skFin, closed_skList, closed_skFn1, closed_skFn2,
    closed_skConst, skDelta]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- A Skolem family above `basic` gives basic-closed models. -/
theorem Closed.isBasic {h : Skolem.{u}} (hh : basic ≤ h) {M : Set ZFSet.{u}} (hM : Closed h M) :
    IsBasic M :=
  closed_basic_iff.mp (hM.anti hh)

namespace IsBasic

variable {M : Set ZFSet.{u}} (hM : IsBasic M)
include hM

theorem mem_of_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hc : (x : Set ZFSet.{u}).Countable)
    (hy : y ∈ x) : y ∈ M :=
  hM.subset_of_mem x hx hc hy

theorem empty_mem : (∅ : ZFSet.{u}) ∈ M := by
  rw [← code_ofList_nil]
  exact hM.code_ofList_mem [] (by simp)

theorem singleton_mem {x : ZFSet.{u}} (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M := by
  rw [← code_ofList_singleton]
  exact hM.code_ofList_mem [x] (by simpa using hx)

theorem upair_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := by
  rw [← code_ofList_pair]
  exact hM.code_ofList_mem [x, y] (by simp [hx, hy])

/-- Kuratowski pairs. -/
theorem pair_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.upair_mem (hM.singleton_mem hx) (hM.upair_mem hx hy)

theorem union_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := by
  rw [← ZFSet.sUnion_pair]
  exact hM.sUnion_mem _ (hM.upair_mem hx hy)

theorem insert_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M := by
  rw [ZFSet.insert_eq]
  exact hM.union_mem (hM.singleton_mem hx) hy

theorem toZFSet_add_one_mem {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (α + 1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact hM.insert_mem hα hα

theorem natCast_toZFSet_mem (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ M := by
  induction n with
  | zero => simpa [Ordinal.toZFSet_zero] using hM.empty_mem
  | succ n ih => simpa using hM.toZFSet_add_one_mem ih

/-- Finite subsets of `M` are members of `M` (G3 Z4(a)). -/
theorem code_mem_of_finite {a : Set.CountableSubset ZFSet.{u}} (ha : (a : Set ZFSet.{u}).Finite)
    (haM : (a : Set ZFSet.{u}) ⊆ M) : code a ∈ M := by
  obtain ⟨s, hs⟩ := ha.exists_finset_coe
  have hmem : ∀ x, x ∈ s.toList ↔ x ∈ (a : Set ZFSet.{u}) := fun x ↦ by
    rw [Finset.mem_toList, ← Finset.mem_coe, hs]
  have heq : a = ofList s.toList :=
    Set.CountableSubset.ext fun x ↦ by rw [mem_ofList_iff, hmem]; rfl
  rw [heq]
  exact hM.code_ofList_mem _ fun y hy ↦ haM ((hmem y).mp hy)

/-- **G1b (E2) / G3 §1.1**: for a countable basic-closed `M` and `α < ω₁`, `α ∈ M ↔ α < δ_M`. So
`M ∩ ω₁ = δ_M`. -/
theorem toZFSet_mem_iff_lt_delta (hc : M.Countable) {α : Ordinal.{u}} (hα : α < ω₁) :
    α.toZFSet ∈ M ↔ α < delta M := by
  refine ⟨fun hαM ↦ ?_, toZFSet_mem_of_lt_delta⟩
  by_contra! hle
  have hcα : (α.toZFSet : Set ZFSet.{u}).Countable := by
    rw [Ordinal.coe_toZFSet]
    exact (countable_Iio_of_lt_omega_one hα).image _
  rcases hle.lt_or_eq with hlt | heq
  · exact toZFSet_delta_notMem hc
      (hM.subset_of_mem _ hαM hcα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
  · exact toZFSet_delta_notMem hc (by rw [heq]; exact hαM)

/-- `δ_M` is a limit ordinal (G1b (C0), (E2)). -/
theorem isSuccLimit_delta (hc : M.Countable) : Order.IsSuccLimit (delta M) := by
  have hlt := delta_lt_omega_one hc
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨fun h0 ↦ toZFSet_delta_notMem hc (by rw [h0, Ordinal.toZFSet_zero]; exact hM.empty_mem),
    fun a ha ↦ ?_⟩
  have ha1 : Order.succ a < ω₁ := (isSuccLimit_omega 1).succ_lt (ha.trans hlt)
  rw [← hM.toZFSet_mem_iff_lt_delta hc ha1, Order.succ_eq_add_one]
  exact hM.toZFSet_add_one_mem (toZFSet_mem_of_lt_delta ha)

/-- `ω < δ_M` (G1b (E2)). -/
theorem omega0_lt_delta (hc : M.Countable) : omega0 < delta M :=
  (hM.toZFSet_mem_iff_lt_delta hc omega0_lt_omega_one).mp hM.omega0_mem

/-- **G3 Z4(c)**: if `N ∈ M` has countably many members, then `δ_N < δ_M`. -/
theorem delta_lt_delta_of_mem (hc : M.Countable) {N : ZFSet.{u}} (hNM : N ∈ M)
    (hNc : (N : Set ZFSet.{u}).Countable) : delta (N : Set ZFSet.{u}) < delta M :=
  (hM.toZFSet_mem_iff_lt_delta hc (delta_lt_omega_one hNc)).mp (hM.delta_mem N hNM)

end IsBasic

/-- `δ_M = M ∩ ω₁` as ZFSets (G3 §1.1, `δ_N := N ∩ ω1`). -/
theorem toZFSet_delta_eq_inter {M : ZFSet.{u}} (hM : IsBasic (M : Set ZFSet.{u}))
    (hc : (M : Set ZFSet.{u}).Countable) :
    (delta (M : Set ZFSet.{u})).toZFSet = M ∩ (ω₁ : Ordinal.{u}).toZFSet := by
  ext x
  simp only [ZFSet.mem_inter, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨toZFSet_mem_of_lt_delta hβ, β, hβ.trans (delta_lt_omega_one hc), rfl⟩
  · rintro ⟨hxM, β, hβ, rfl⟩
    exact ⟨β, (hM.toZFSet_mem_iff_lt_delta hc hβ).mp hxM, rfl⟩

end Basic

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
