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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.SumTools
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Shared definitions, part 1: `ω₁`, closure points, strict accumulation points, `nextE`

`ω₁` is `Omega1.{u} := (Cardinal.aleph.{u} 1).ord.ToType` (`SumTools.lean`), which is the same
`abbrev` term as PaperLib's `Ω₁` (`MappingReflectionPoset.lean`). Clubs are Mathlib's
`IsClub` (`DirSupClosed` and `IsCofinal`).

## Contents

* `Omega1.countable_Iio`, `Omega1.countable_Iic`, `Omega1.exists_gt_of_countable`,
  `Omega1.cof_eq`, `Omega1.cof_ne_aleph0`: the basic facts listed in GF6 §1.1 and K §1.1, with
  short proofs. PaperLib states some of them for the same type in modules that this file does not
  import: `Forcing.MappingReflection.exists_gt_of_countable_Ω₁` in `MappingReflectionPoset`
  (which in turn imports `ClubFilter` and `UlamMatrix`) and
  `Order.cof_aleph_one_ord_toType_ne_aleph0` in `ClubFilter`.
* Scoped instances (active inside `namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`
  or after `open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`): `Nonempty`, `Uncountable`,
  `NoMaxOrder`, `IsRegularCardinalOrder` and a `ConditionallyCompleteLinearOrderBot` on `Omega1`.
  The last one is Mathlib's `WellFoundedLT.conditionallyCompleteLinearOrderBot`, exactly as
  Mathlib's own `Club.lean` installs it locally. It provides `sInf`, `sSup` and `⊥`.
* `closurePoints`, `isClub_closurePoints`, `isClub_closurePoints_nat`: **F1′** (K §3.9 Step 2).
* `acc`, `acc_subset`, `isClub_acc`: **Lemma ACC** (K §3.10.2) for the **strict** accumulation
  points fixed by Decision D-acc (K §1.1, §5.1; GF6 F1 as amended by erratum E-acc).
* `clubClosure`, `isClub_clubClosure`: the closure `C ∪ acc C` of an unbounded set is a club (G1a
  Lemma 10).
* `nextE` (GF6 §1.1; blueprint F1) with `nextE_mem`, `lt_nextE`, `nextE_le` and (RE)
  `nextE_eq_nextE_iff`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Cardinal Order Set

/-! ### Basic facts about `Omega1` -/

namespace Omega1

/-- Every proper initial segment `Iio ν` of `ω₁` is countable (`countable_Iio_omega1`). -/
theorem countable_Iio (ν : Omega1.{u}) : (Iio ν).Countable :=
  countable_Iio_omega1 ν

/-- Every `Iic ν` in `ω₁` is countable. -/
theorem countable_Iic (ν : Omega1.{u}) : (Iic ν).Countable := by
  rw [← Iio_union_right]
  exact (countable_Iio ν).union (countable_singleton ν)

/-- `ω₁` is uncountable, as a set. -/
theorem not_countable_univ : ¬ (univ : Set Omega1.{u}).Countable := fun h ↦
  not_countable_omega1 (countable_univ_iff.mp h)

/-- `ω₁` is uncountable (`not_countable_omega1`). -/
theorem uncountable : Uncountable Omega1.{u} :=
  ⟨not_countable_omega1⟩

/-- `ω₁` is nonempty. Re-proved from `Lemma47Defs.nonempty_omega1` (that module is not
imported here). -/
theorem nonempty : Nonempty Omega1.{u} := by
  by_contra h
  exact not_countable_omega1 (by rw [not_nonempty_iff] at h; infer_instance)

/-- Every countable subset of `ω₁` has a strict upper bound. This is PaperLib's
`Forcing.MappingReflection.exists_gt_of_countable_Ω₁` (`MappingReflectionPoset.lean`), re-proved
here so as not to import that module (and with it `ClubFilter` and `UlamMatrix`). -/
theorem exists_gt_of_countable {S : Set Omega1.{u}} (hS : S.Countable) :
    ∃ x, ∀ s ∈ S, s < x := by
  have hc : (⋃ s ∈ S, Iic s).Countable := hS.biUnion fun s _ ↦ countable_Iic s
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ s ∈ S, Iic s := by
    by_contra h
    push Not at h
    exact not_countable_univ (hc.mono fun x _ ↦ h x)
  refine ⟨x, fun s hs ↦ ?_⟩
  by_contra hle
  exact hx (mem_biUnion hs (not_lt.mp hle))

/-- A countable subset of `ω₁` is bounded above. -/
theorem bddAbove_of_countable {S : Set Omega1.{u}} (hS : S.Countable) : BddAbove S := by
  obtain ⟨x, hx⟩ := exists_gt_of_countable hS
  exact ⟨x, fun s hs ↦ (hx s hs).le⟩

/-- Every element of `ω₁` has a strict upper bound. -/
theorem exists_gt (ν : Omega1.{u}) : ∃ x, ν < x := by
  obtain ⟨x, hx⟩ := exists_gt_of_countable (countable_singleton ν)
  exact ⟨x, hx ν rfl⟩

/-- `ω₁` has no maximum. -/
theorem noMaxOrder : NoMaxOrder Omega1.{u} :=
  ⟨exists_gt⟩

/-- The cofinality of `ω₁` is `ℵ₁`. -/
theorem cof_eq : Order.cof Omega1.{u} = ℵ₁ := by
  rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]

/-- The cofinality of `ω₁` is not `ℵ₀`; this is the hypothesis of Mathlib's `IsClub.inter`. -/
theorem cof_ne_aleph0 : Order.cof Omega1.{u} ≠ ℵ₀ := by
  rw [cof_eq]
  exact aleph0_lt_aleph_one.ne'

/-- `ω₁` is a regular cardinal order. Re-proved: PaperLib's lemma for `ℵ₁` in `ClubFilter.lean` is
private, and the general `Cardinal.isRegularCardinalOrder_ord_toType` (same proof) is in
`GeneralizedBaire/Combinatorics.lean`, which this file does not import. -/
theorem isRegularCardinalOrder : IsRegularCardinalOrder Omega1.{u} :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]⟩

end Omega1

/-! ### Scoped instances on `Omega1`

These are scoped to `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`, so that no global
instance is declared on the upstream type `Omega1` (the modules for [MR] Section 4 follow the
same convention, see `Lemma47Defs.nonempty_omega1`). -/

/-- `ω₁` is nonempty (scoped instance). -/
scoped instance instNonemptyOmega1 : Nonempty Omega1.{u} := Omega1.nonempty

/-- `ω₁` is uncountable (scoped instance). -/
scoped instance instUncountableOmega1 : Uncountable Omega1.{u} := Omega1.uncountable

/-- `ω₁` has no maximum (scoped instance). -/
scoped instance instNoMaxOrderOmega1 : NoMaxOrder Omega1.{u} := Omega1.noMaxOrder

/-- `ω₁` is a regular cardinal order (scoped instance; needed by Mathlib's Fodor lemma
`exists_isStationary_preimage_singleton` and `IsClub.diag`). -/
scoped instance instIsRegularCardinalOrderOmega1 : IsRegularCardinalOrder Omega1.{u} :=
  Omega1.isRegularCardinalOrder

/-- `ω₁` is a conditionally complete linear order with a bottom element (scoped instance). This is
Mathlib's `WellFoundedLT.conditionallyCompleteLinearOrderBot`, built on the existing `LinearOrder`,
exactly as Mathlib's `Club.lean` installs it locally. It provides `sInf`, `sSup` and `⊥ = 0`. -/
noncomputable scoped instance instConditionallyCompleteLinearOrderBotOmega1 :
    ConditionallyCompleteLinearOrderBot Omega1.{u} :=
  @WellFoundedLT.conditionallyCompleteLinearOrderBot Omega1.{u} _
    (WellFoundedLT.toOrderBot Omega1.{u}) _

namespace Omega1

/-- In `ω₁`, `IsMin ν` means `ν = 0`. -/
theorem isMin_iff_eq_bot {ν : Omega1.{u}} : IsMin ν ↔ ν = ⊥ :=
  _root_.isMin_iff_eq_bot

/-- Clubs of `ω₁` are closed under binary intersections (Mathlib `IsClub.inter` with
`cof_ne_aleph0`). -/
theorem isClub_inter {s t : Set Omega1.{u}} (hs : IsClub s) (ht : IsClub t) : IsClub (s ∩ t) :=
  hs.inter cof_ne_aleph0 ht

/-- Clubs of `ω₁` are closed under countable intersections. -/
theorem isClub_iInter {ι : Sort*} [Countable ι] {f : ι → Set Omega1.{u}}
    (hf : ∀ i, IsClub (f i)) : IsClub (⋂ i, f i) :=
  IsClub.iInter_of_countable cof_ne_aleph0 hf

/-- An ω-sequence in `ω₁` is bounded above. -/
theorem bddAbove_range_nat (a : ℕ → Omega1.{u}) : BddAbove (range a) :=
  bddAbove_of_countable (countable_range a)

/-- If `ζ` is below the supremum of an ω-sequence, it is below some term. -/
theorem exists_lt_of_lt_iSup {a : ℕ → Omega1.{u}} {ζ : Omega1.{u}} (h : ζ < ⨆ n, a n) :
    ∃ n, ζ < a n :=
  exists_lt_of_lt_ciSup h

/-- Each term of an ω-sequence is below its supremum. -/
theorem le_iSup (a : ℕ → Omega1.{u}) (n : ℕ) : a n ≤ ⨆ n, a n :=
  le_ciSup (bddAbove_range_nat a) n

end Omega1

/-! ### F1′: closure points (K §3.9 Step 2) -/

/-- The **nonzero closure points** of a family `ℋ` of maps `ω₁ → ω₁`:
`{ν : ν ≠ 0 ∧ ∀ h ∈ ℋ, ∀ ζ < ν, h ζ < ν}` (K §3.9 Step 2; GF6 F1). "`ν ≠ 0`" is written `¬ IsMin ν`
(`Omega1.isMin_iff_eq_bot`). For countable `ℋ` this is a club (`isClub_closurePoints`, F1′). -/
def closurePoints (ℋ : Set (Omega1.{u} → Omega1.{u})) : Set Omega1.{u} :=
  {ν | ¬ IsMin ν ∧ ∀ h ∈ ℋ, ∀ ζ < ν, h ζ < ν}

theorem mem_closurePoints {ℋ : Set (Omega1.{u} → Omega1.{u})} {ν : Omega1.{u}} :
    ν ∈ closurePoints ℋ ↔ ¬ IsMin ν ∧ ∀ h ∈ ℋ, ∀ ζ < ν, h ζ < ν :=
  Iff.rfl

/-- If `ν` is the least upper bound of a nonempty set `d` and `ζ < ν`, then some element of `d`
exceeds `ζ`. -/
theorem exists_gt_of_isLUB {d : Set Omega1.{u}} {ν ζ : Omega1.{u}} (hν : IsLUB d ν)
    (hζ : ζ < ν) : ∃ δ ∈ d, ζ < δ := by
  by_contra hc
  push Not at hc
  exact absurd (hν.2 fun x hx ↦ hc x hx) (not_le.mpr hζ)

/-- The least upper bound of a nonempty set of non-minimal elements is not minimal. -/
theorem not_isMin_of_isLUB {d : Set Omega1.{u}} {ν : Omega1.{u}} (hν : IsLUB d ν)
    {δ : Omega1.{u}} (hδ : δ ∈ d) (hδmin : ¬ IsMin δ) : ¬ IsMin ν :=
  fun hmin ↦ hδmin (hmin.mono (hν.1 hδ))

/-- **F1′** (K §3.9 Step 2): for a countable family `ℋ` of maps `ω₁ → ω₁`, the nonzero closure
points form a club. `DirSupClosed` needs no directedness; cofinality is an ω-iteration of
`Omega1.exists_gt_of_countable`. -/
theorem isClub_closurePoints {ℋ : Set (Omega1.{u} → Omega1.{u})} (hℋ : ℋ.Countable) :
    IsClub (closurePoints ℋ) where
  dirSupClosed := by
    intro d hd hne _ ν hν
    obtain ⟨δ, hδ⟩ := hne
    refine ⟨not_isMin_of_isLUB hν hδ (hd hδ).1, fun h hh ζ hζ ↦ ?_⟩
    obtain ⟨δ', hδ', hζδ'⟩ := exists_gt_of_isLUB hν hζ
    exact ((hd hδ').2 h hh ζ hζδ').trans_le (hν.1 hδ')
  isCofinal := by
    intro α
    -- the countable set of values to be dominated after `x`
    have hS : ∀ x : Omega1.{u}, (insert x (⋃ h ∈ ℋ, h '' Iic x)).Countable := fun x ↦
      ((hℋ.biUnion fun h _ ↦ (Omega1.countable_Iic x).image h)).insert x
    choose step hstep using fun x : Omega1.{u} ↦ Omega1.exists_gt_of_countable (hS x)
    let a : ℕ → Omega1.{u} := fun n ↦ Nat.rec α (fun _ y ↦ step y) n
    have ha0 : a 0 = α := rfl
    have haS : ∀ n, a (n + 1) = step (a n) := fun _ ↦ rfl
    refine ⟨⨆ n, a n, ⟨?_, fun h hh ζ hζ ↦ ?_⟩, ha0 ▸ Omega1.le_iSup a 0⟩
    · have h01 : a 0 < a 1 := hstep _ _ (mem_insert _ _)
      exact not_isMin_of_lt (h01.trans_le (Omega1.le_iSup a 1))
    · obtain ⟨n, hn⟩ := Omega1.exists_lt_of_lt_iSup hζ
      have hmem : h ζ ∈ insert (a n) (⋃ h ∈ ℋ, h '' Iic (a n)) :=
        mem_insert_of_mem _ (mem_biUnion hh (mem_image_of_mem h (mem_Iic.mpr hn.le)))
      have : h ζ < a (n + 1) := by rw [haS]; exact hstep _ _ hmem
      exact this.trans_le (Omega1.le_iSup a (n + 1))

/-- **F1′**, ℕ-indexed form (K §5.1): for `h : ℕ → ω₁ → ω₁`, the nonzero common closure points form
a club. -/
theorem isClub_closurePoints_nat (h : ℕ → Omega1.{u} → Omega1.{u}) :
    IsClub {ν : Omega1.{u} | ¬ IsMin ν ∧ ∀ n, ∀ ζ < ν, h n ζ < ν} := by
  convert isClub_closurePoints (countable_range h) using 1
  ext ν
  refine ⟨fun hν ↦ ⟨hν.1, ?_⟩, fun hν ↦ ⟨hν.1, fun n ↦ hν.2 _ (mem_range_self n)⟩⟩
  rintro _ ⟨n, rfl⟩
  exact hν.2 n

/-- Blueprint F1 form: the closure points of countably many maps, `0` included, form a club. -/
theorem isClub_setOf_forall_lt (h : ℕ → Omega1.{u} → Omega1.{u}) :
    IsClub {ν : Omega1.{u} | ∀ n, ∀ ζ < ν, h n ζ < ν} := by
  have hc := isClub_closurePoints_nat h
  refine ⟨?_, hc.isCofinal.mono ?_⟩
  swap
  · intro ν hν
    exact hν.2
  intro d hd hne _ ν hν n ζ hζ
  obtain ⟨δ', hδ', hζδ'⟩ := exists_gt_of_isLUB hν hζ
  exact (hd hδ' n ζ hζδ').trans_le (hν.1 hδ')

/-- If `succ ∈ ℋ`, every nonzero closure point of `ℋ` is a limit (K §3.9 Step 2, "E ⊆ Lim"). -/
theorem isSuccLimit_of_mem_closurePoints {ℋ : Set (Omega1.{u} → Omega1.{u})}
    (hsucc : (Order.succ : Omega1.{u} → Omega1.{u}) ∈ ℋ) {ν : Omega1.{u}}
    (hν : ν ∈ closurePoints ℋ) : Order.IsSuccLimit ν := by
  refine ⟨hν.1, fun ζ hζν ↦ ?_⟩
  exact hζν.2 (Order.lt_succ ζ) (hν.2 _ hsucc ζ hζν.lt)

/-! ### Strict accumulation points (Decision D-acc; K §3.10.2, §5.1) -/

/-- Strict nonzero accumulation points of `E` (Decision D-acc; GF6 F1 as amended by K §3.10.3,
erratum E-acc): `acc E = {ν : ν ≠ 0 ∧ ∀ η < ν, ∃ ξ ∈ E, η < ξ < ν}`.
Deliberately not `AccPt ν (𝓟 E)` (`Omega1` carries no `TopologicalSpace`/`OrderTopology` instance)
and not Mathlib's `IsCofinal` of `E ∩ Iio ν` (the weak reading `η ≤ ξ`, which K §3.10.2 (c) shows
breaks GF6 K5T step 4 and K6.3–K6.4). -/
def acc (E : Set Omega1.{u}) : Set Omega1.{u} :=
  {ν | ¬ IsMin ν ∧ ∀ η < ν, ∃ ξ ∈ E, η < ξ ∧ ξ < ν}

theorem mem_acc {E : Set Omega1.{u}} {ν : Omega1.{u}} :
    ν ∈ acc E ↔ ¬ IsMin ν ∧ ∀ η < ν, ∃ ξ ∈ E, η < ξ ∧ ξ < ν :=
  Iff.rfl

theorem acc_mono {E E' : Set Omega1.{u}} (h : E ⊆ E') : acc E ⊆ acc E' := fun _ hν ↦
  ⟨hν.1, fun η hη ↦ (hν.2 η hη).imp fun _ hξ ↦ ⟨h hξ.1, hξ.2⟩⟩

/-- Points of `acc E` are limits: a successor (or `0`) is never a strict accumulation point. -/
theorem isSuccLimit_of_mem_acc {E : Set Omega1.{u}} {ν : Omega1.{u}} (hν : ν ∈ acc E) :
    Order.IsSuccLimit ν := by
  refine ⟨hν.1, fun ζ hζν ↦ ?_⟩
  obtain ⟨ξ, -, hζξ, hξν⟩ := hν.2 ζ hζν.lt
  exact hζν.2 hζξ hξν

/-- **Lemma ACC (a)** (K §3.10.2): if `E` is closed (`DirSupClosed`), then `acc E ⊆ E`. The proof
uses strictness: `ν` is the least upper bound of `E ∩ Iio ν`. -/
theorem acc_subset {E : Set Omega1.{u}} (hE : DirSupClosed E) : acc E ⊆ E := by
  intro ν hν
  obtain ⟨hmin, hacc⟩ := hν
  have hne : (E ∩ Iio ν).Nonempty := by
    obtain ⟨η, hη⟩ := not_isMin_iff.mp hmin
    obtain ⟨ξ, hξE, -, hξν⟩ := hacc η hη
    exact ⟨ξ, hξE, hξν⟩
  refine hE inter_subset_left hne (DirectedOn.of_linearOrder _)
    ⟨fun x hx ↦ hx.2.le, fun b hb ↦ ?_⟩
  by_contra hbν
  push Not at hbν
  obtain ⟨ξ, hξE, hbξ, hξν⟩ := hacc b hbν
  exact absurd (hb ⟨hξE, hξν⟩) (not_le.mpr hbξ)

/-- `acc E` is always closed (`DirSupClosed`); directedness is not needed (K §3.10.2 (b)). -/
theorem dirSupClosed_acc (E : Set Omega1.{u}) : DirSupClosed (acc E) := by
  intro d hd hne _ ν hν
  obtain ⟨δ, hδ⟩ := hne
  refine ⟨not_isMin_of_isLUB hν hδ (hd hδ).1, fun η hη ↦ ?_⟩
  obtain ⟨δ', hδ', hηδ'⟩ := exists_gt_of_isLUB hν hη
  obtain ⟨ξ, hξE, hηξ, hξδ'⟩ := (hd hδ').2 η hηδ'
  exact ⟨ξ, hξE, hηξ, hξδ'.trans_le (hν.1 hδ')⟩

/-- If `E` is unbounded, `acc E` is unbounded (K §3.10.2 (b), cofinality part). -/
theorem isCofinal_acc {E : Set Omega1.{u}} (hE : IsCofinal E) : IsCofinal (acc E) := by
  intro α
  have hnext : ∀ x : Omega1.{u}, ∃ y ∈ E, x < y := fun x ↦ by
    obtain ⟨y, hy, hle⟩ := hE (Order.succ x)
    exact ⟨y, hy, (Order.lt_succ x).trans_le hle⟩
  choose step hstepE hstep using hnext
  let a : ℕ → Omega1.{u} := fun n ↦ Nat.rec α (fun _ y ↦ step y) n
  have haS : ∀ n, a (n + 1) = step (a n) := fun _ ↦ rfl
  have hmono : ∀ n, a n < a (n + 1) := fun n ↦ by rw [haS]; exact hstep _
  refine ⟨⨆ n, a n, ⟨?_, fun η hη ↦ ?_⟩, Omega1.le_iSup a 0⟩
  · exact not_isMin_of_lt ((hmono 0).trans_le (Omega1.le_iSup a 1))
  · obtain ⟨n, hn⟩ := Omega1.exists_lt_of_lt_iSup hη
    refine ⟨a (n + 1), by rw [haS]; exact hstepE _, hn.trans (hmono n), ?_⟩
    exact (hmono (n + 1)).trans_le (Omega1.le_iSup a (n + 2))

/-- **Lemma ACC (b)** (K §3.10.2): if `E` is a club, so is `acc E`. Only unboundedness of `E` is
used (`isCofinal_acc`). -/
theorem isClub_acc {E : Set Omega1.{u}} (hE : IsClub E) : IsClub (acc E) :=
  ⟨dirSupClosed_acc E, isCofinal_acc hE.isCofinal⟩

/-- Lemma ACC, combined (K §3.10.2, used in GF6 K5T step 4 and K6.3): for a club `E`, `acc E` is a
club contained in `E`. -/
theorem isClub_acc_and_subset {E : Set Omega1.{u}} (hE : IsClub E) :
    IsClub (acc E) ∧ acc E ⊆ E :=
  ⟨isClub_acc hE, acc_subset hE.dirSupClosed⟩

/-! ### The closure of an unbounded set (G1a Lemma 10) -/

/-- The closure `cl(C) = C ∪ {γ > 0 : ∀ ξ < γ, ∃ c ∈ C, ξ < c < γ}` of a set `C ⊆ ω₁`
(G1a Lemma 10), i.e. `C ∪ acc C`. -/
def clubClosure (C : Set Omega1.{u}) : Set Omega1.{u} :=
  C ∪ acc C

theorem subset_clubClosure (C : Set Omega1.{u}) : C ⊆ clubClosure C :=
  subset_union_left

/-- The closure of any set is closed. -/
theorem dirSupClosed_clubClosure (C : Set Omega1.{u}) : DirSupClosed (clubClosure C) := by
  intro d hd hne _ ν hν
  by_cases hνd : ν ∈ d
  · exact hd hνd
  have hlt : ∀ δ ∈ d, δ < ν := fun δ hδ ↦ (hν.1 hδ).lt_of_ne fun h ↦ hνd (h ▸ hδ)
  obtain ⟨δ, hδ⟩ := hne
  refine Or.inr ⟨not_isMin_of_lt (hlt δ hδ), fun η hη ↦ ?_⟩
  obtain ⟨δ', hδ', hηδ'⟩ := exists_gt_of_isLUB hν hη
  rcases hd hδ' with hC | hacc
  · exact ⟨δ', hC, hηδ', hlt δ' hδ'⟩
  · obtain ⟨ξ, hξC, hηξ, hξδ'⟩ := hacc.2 η hηδ'
    exact ⟨ξ, hξC, hηξ, hξδ'.trans (hlt δ' hδ')⟩

/-- **The closure of an unbounded set is a club** (G1a Lemma 10, Mathlib's club notion). -/
theorem isClub_clubClosure {C : Set Omega1.{u}} (hC : IsCofinal C) : IsClub (clubClosure C) :=
  ⟨dirSupClosed_clubClosure C, hC.mono (subset_clubClosure C)⟩

/-- `clubClosure C` is the least closed superset of `C`. -/
theorem clubClosure_subset {C E : Set Omega1.{u}} (hE : DirSupClosed E) (hCE : C ⊆ E) :
    clubClosure C ⊆ E :=
  union_subset hCE ((acc_mono hCE).trans (acc_subset hE))

/-- A closed set is its own closure. -/
theorem clubClosure_eq_self {C : Set Omega1.{u}} (hC : DirSupClosed C) : clubClosure C = C :=
  (clubClosure_subset hC subset_rfl).antisymm (subset_clubClosure C)

/-! ### `nextE` (GF6 §1.1; blueprint F1) -/

/-- `next_E(ξ) := min {ε ∈ E : ε > ξ}` (GF6 §1.1; blueprint `nextE E ξ = sInf (E ∩ Ioi ξ)`). It is
meaningful when `E` is unbounded (`nextE_mem`, `lt_nextE`). -/
noncomputable def nextE (E : Set Omega1.{u}) (ξ : Omega1.{u}) : Omega1.{u} :=
  sInf (E ∩ Ioi ξ)

theorem inter_Ioi_nonempty {E : Set Omega1.{u}} (hE : IsCofinal E) (ξ : Omega1.{u}) :
    (E ∩ Ioi ξ).Nonempty := by
  obtain ⟨y, hy, hle⟩ := hE (Order.succ ξ)
  exact ⟨y, hy, (Order.lt_succ ξ).trans_le hle⟩

theorem nextE_mem_inter_Ioi {E : Set Omega1.{u}} (hE : IsCofinal E) (ξ : Omega1.{u}) :
    nextE E ξ ∈ E ∩ Ioi ξ :=
  csInf_mem (inter_Ioi_nonempty hE ξ)

/-- `next_E(ξ) ∈ E` for unbounded `E`. -/
theorem nextE_mem {E : Set Omega1.{u}} (hE : IsCofinal E) (ξ : Omega1.{u}) : nextE E ξ ∈ E :=
  (nextE_mem_inter_Ioi hE ξ).1

/-- `ξ < next_E(ξ)` for unbounded `E`. -/
theorem lt_nextE {E : Set Omega1.{u}} (hE : IsCofinal E) (ξ : Omega1.{u}) : ξ < nextE E ξ :=
  (nextE_mem_inter_Ioi hE ξ).2

/-- `next_E(ξ)` is below every element of `E` above `ξ`. -/
theorem nextE_le {E : Set Omega1.{u}} {ξ ε : Omega1.{u}} (hε : ε ∈ E) (hξε : ξ < ε) :
    nextE E ξ ≤ ε :=
  csInf_le (OrderBot.bddBelow _) ⟨hε, hξε⟩

/-- For `ε ∈ E`: `ε < next_E(ξ) ↔ ε ≤ ξ`. -/
theorem lt_nextE_iff {E : Set Omega1.{u}} (hE : IsCofinal E) {ξ ε : Omega1.{u}} (hε : ε ∈ E) :
    ε < nextE E ξ ↔ ε ≤ ξ :=
  ⟨fun h ↦ not_lt.mp fun hξε ↦ (nextE_le hε hξε).not_gt h,
    fun h ↦ h.trans_lt (lt_nextE hE ξ)⟩

/-- `nextE` is monotone. -/
theorem nextE_mono {E : Set Omega1.{u}} (hE : IsCofinal E) {ξ ξ' : Omega1.{u}} (h : ξ ≤ ξ') :
    nextE E ξ ≤ nextE E ξ' :=
  nextE_le (nextE_mem hE ξ') (h.trans_lt (lt_nextE hE ξ'))

/-- **(RE)** (GF6 §1.1): for unbounded `E`, `(∀ ε ∈ E, u < ε ↔ v < ε) ↔ next_E(u) = next_E(v)`. -/
theorem nextE_eq_nextE_iff {E : Set Omega1.{u}} (hE : IsCofinal E) {u v : Omega1.{u}} :
    nextE E u = nextE E v ↔ ∀ ε ∈ E, (u < ε ↔ v < ε) := by
  constructor
  · intro h ε hε
    rw [← not_iff_not, not_lt, not_lt, ← lt_nextE_iff hE hε, ← lt_nextE_iff hE hε, h]
  · intro h
    unfold nextE
    congr 1
    ext ε
    exact ⟨fun hε ↦ ⟨hε.1, (h ε hε.1).mp hε.2⟩, fun hε ↦ ⟨hε.1, (h ε hε.1).mpr hε.2⟩⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
