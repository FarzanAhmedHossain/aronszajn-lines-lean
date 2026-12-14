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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Delta
import Mathlib.Data.Rat.Encodable

/-!
# Theorem F6 (Fact 2.3; GF6 §3.1): ℵ₁-dense non-stationary suborders of Aronszajn lines

Every Aronszajn line `L` has an uncountable subset `S` such that `↥S` is ℵ₁-dense and
non-stationary (`Univ.exists_aleph1Dense_nonStationary`).

* F6.1–F6.2: `x ≈ y` iff `[[x, y]]` is countable (`CntRel`). The classes are countable and convex;
  one representative of every class that is neither the least nor the greatest class gives `S₀`
  (`repSet`), which is ℵ₁-dense relative to `L` (`IsRelDense`, `isRelDense_repSet`).
* F6.3: the cells `cutCell M Z I` of a countable `Z` (the points of `M ∖ Z` whose cut in `Z` is
  `I`) are convex in `M` (a), countably many (b), and confined between the points of `Z` (c);
  every uncountable cell contains an endpoint-free countable block (d). The block is the image of
  a copy of `ℚ` (`exists_isBlock`) instead of the down/up sequences of the gate text.
* F6.4: the recursion `S_η = ⋃_{ζ<η} F(S_ζ)` (`stage`), with `F(Z) = Z ∪ ⋃_I X(Z,I)`
  (`growStep`); every point of `S = ⋃_η S_η` (`nsSet`) was added inside a block (F6.4(f)).
* F6.5: `S` is non-stationary with the filtration `ξ ↦ S_ξ` (`isNonStationary_nsSet`).
* F6.6: `S` is ℵ₁-dense (`isRelDense_nsSet`).

Steps F6.3–F6.6 are carried out relative to a set `M ⊆ L` (in the application `M = S₀`) rather
than on the subtype `↥S₀`: the final set is then a subset of `L` and no transport along order
isomorphisms is needed.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

variable {L : Type u} [LinearOrder L]

/-! ### Relative ℵ₁-density -/

/-- `M ⊆ L` is ℵ₁-dense relative to `L` (GF6 §1.2, read inside `M`): `M` is uncountable, and so
is `M ∩ (a,b)` for all `a < b` in `M ∪ {±∞}`. It gives `IsAleph1Dense ↥M`
(`IsRelDense.isAleph1Dense`). -/
def IsRelDense (M : Set L) : Prop :=
  ¬ M.Countable ∧ (∀ a ∈ M, ∀ b ∈ M, a < b → ¬ (M ∩ Ioo a b).Countable) ∧
    (∀ b ∈ M, ¬ (M ∩ Iio b).Countable) ∧ ∀ a ∈ M, ¬ (M ∩ Ioi a).Countable

theorem IsRelDense.isAleph1Dense {M : Set L} (h : IsRelDense M) : IsAleph1Dense M := by
  refine ⟨⟨fun hc ↦ h.1 (countable_coe_iff.mp hc)⟩, fun a b hab hc ↦ ?_, fun b hc ↦ ?_,
    fun a hc ↦ ?_⟩
  · refine h.2.1 a.1 a.2 b.1 b.2 hab ((hc.image Subtype.val).mono ?_)
    rintro x ⟨hxM, hx⟩
    exact ⟨⟨x, hxM⟩, hx, rfl⟩
  · refine h.2.2.1 b.1 b.2 ((hc.image Subtype.val).mono ?_)
    rintro x ⟨hxM, hx⟩
    exact ⟨⟨x, hxM⟩, hx, rfl⟩
  · refine h.2.2.2 a.1 a.2 ((hc.image Subtype.val).mono ?_)
    rintro x ⟨hxM, hx⟩
    exact ⟨⟨x, hxM⟩, hx, rfl⟩

theorem nonempty_of_not_countable_set {α : Type*} {s : Set α} (h : ¬ s.Countable) :
    s.Nonempty :=
  nonempty_iff_ne_empty.mpr fun he ↦ h (he ▸ countable_empty)

/-! ### F6.1: the relation `≈` -/

/-- `x ≈ y` (GF6 F6.1): the closed interval between `x` and `y` is countable. -/
def CntRel (x y : L) : Prop := (uIcc x y).Countable

theorem cntRel_refl (x : L) : CntRel x x := by simp [CntRel]

theorem CntRel.symm {x y : L} (h : CntRel x y) : CntRel y x := by
  rwa [CntRel, uIcc_comm]

/-- F6.1(a): `CntRel` is transitive (with `cntRel_refl` and `CntRel.symm`, an equivalence). -/
theorem CntRel.trans {x y z : L} (h1 : CntRel x y) (h2 : CntRel y z) : CntRel x z :=
  (h1.union h2).mono uIcc_subset_uIcc_union_uIcc

/-- F6.1(b): the classes are convex. -/
theorem CntRel.of_le_of_le_left {x y z : L} (h : CntRel x z) (hxy : x ≤ y) (hyz : y ≤ z) :
    CntRel x y :=
  h.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hxy, hyz⟩))

/-- F6.1(b): the classes are convex. -/
theorem CntRel.of_le_of_le_right {x y z : L} (h : CntRel x z) (hxy : x ≤ y) (hyz : y ≤ z) :
    CntRel y z :=
  h.mono (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hxy, hyz⟩) right_mem_uIcc)

/-- The equivalence relation `≈` of GF6 F6.1(a). -/
def cntSetoid (L : Type u) [LinearOrder L] : Setoid L where
  r := CntRel
  iseqv := ⟨cntRel_refl, CntRel.symm, CntRel.trans⟩

/-- F6.1(c): the `≈`-classes of an Aronszajn line are countable (via G2 L3). -/
theorem countable_setOf_cntRel (hL : Order.IsAronszajnLine L) (x : L) :
    {y | CntRel x y}.Countable := by
  obtain ⟨T, hTS, hT, hcof⟩ := exists_countable_cofinal' hL {y | CntRel x y ∧ x ≤ y}
  obtain ⟨T', hTS', hT', hcoi⟩ := exists_countable_coinitial' hL {y | CntRel x y ∧ y ≤ x}
  have h1 : (⋃ t ∈ T, uIcc x t).Countable := hT.biUnion fun t ht ↦ (hTS ht).1
  have h2 : (⋃ t ∈ T', uIcc x t).Countable := hT'.biUnion fun t ht ↦ (hTS' ht).1
  refine (h1.union h2).mono fun y hy ↦ ?_
  rcases le_total x y with hxy | hyx
  · obtain ⟨t, ht, hyt⟩ := hcof y ⟨hy, hxy⟩
    exact Or.inl (mem_biUnion ht (Icc_subset_uIcc ⟨hxy, hyt⟩))
  · obtain ⟨t, ht, hty⟩ := hcoi y ⟨hy, hyx⟩
    exact Or.inr (mem_biUnion ht (Icc_subset_uIcc' ⟨hty, hyx⟩))

/-- The chosen representative of the `≈`-class of `x` (GF6 F6.1). -/
noncomputable def cntRep (x : L) : L := (Quotient.mk (cntSetoid L) x).out

theorem cntRel_cntRep (x : L) : CntRel (cntRep x) x :=
  Quotient.mk_out (s := cntSetoid L) x

theorem cntRep_eq_iff {x y : L} : cntRep x = cntRep y ↔ CntRel x y :=
  Quotient.out_inj.trans Quotient.eq

theorem cntRep_cntRep (x : L) : cntRep (cntRep x) = cntRep x :=
  cntRep_eq_iff.mpr (cntRel_cntRep x)

/-- `S₀` (GF6 F6.1): the chosen representatives of the `≈`-classes that are neither the least nor
the greatest class (RM-11a). -/
def repSet (L : Type u) [LinearOrder L] : Set L :=
  {x | cntRep x = x ∧ (∃ u < x, ¬ CntRel u x) ∧ ∃ v, x < v ∧ ¬ CntRel x v}

/-- F6.1(e) and F6.2: if `u < v` and `u ≉ v`, uncountably many points of `S₀` lie in `(u,v)`. -/
theorem not_countable_repSet_inter (hL : Order.IsAronszajnLine L) {u v : L} (huv : u < v)
    (h : ¬ CntRel u v) : ¬ (repSet L ∩ Ioo u v).Countable := by
  intro hc
  apply h
  have hsub : cntRep '' Icc u v ⊆ (repSet L ∩ Ioo u v) ∪ {cntRep u, cntRep v} := by
    rintro _ ⟨y, ⟨huy, hyv⟩, rfl⟩
    by_cases hyu : CntRel y u
    · exact Or.inr (Or.inl (cntRep_eq_iff.mpr hyu))
    by_cases hyv' : CntRel y v
    · exact Or.inr (Or.inr (cntRep_eq_iff.mpr hyv'))
    left
    have hu : u < y := lt_of_le_of_ne huy fun e ↦ hyu (e ▸ cntRel_refl u)
    have hv : y < v := lt_of_le_of_ne hyv fun e ↦ hyv' (e ▸ cntRel_refl y)
    have hr := cntRel_cntRep y
    have hur : u < cntRep y := by
      by_contra hle
      exact hyu (hr.of_le_of_le_right (not_lt.mp hle) hu.le).symm
    have hrv : cntRep y < v := by
      by_contra hle
      exact hyv' (hr.symm.of_le_of_le_left hv.le (not_lt.mp hle))
    exact ⟨⟨cntRep_cntRep y, ⟨u, hur, fun h' ↦ hyu (h'.trans hr).symm⟩,
      ⟨v, hrv, fun h' ↦ hyv' (hr.symm.trans h')⟩⟩, hur, hrv⟩
  have himg : (cntRep '' Icc u v).Countable :=
    (hc.union ((countable_singleton _).insert _)).mono hsub
  have hU : (Icc u v).Countable := by
    refine (himg.biUnion fun r _ ↦ countable_setOf_cntRel hL r).mono fun y hy ↦ ?_
    exact mem_biUnion (mem_image_of_mem _ hy) (cntRel_cntRep y)
  rwa [CntRel, uIcc_of_le huv.le]

/-- F6.1(f): an Aronszajn line has two inequivalent points. -/
theorem exists_not_cntRel (hL : Order.IsAronszajnLine L) : ∃ u v : L, u < v ∧ ¬ CntRel u v := by
  have hU : Uncountable L := hL.1
  obtain ⟨x⟩ : Nonempty L := inferInstance
  obtain ⟨y, hy⟩ : ∃ y, ¬ CntRel x y := by
    by_contra! hall
    exact not_countable (α := L)
      (countable_univ_iff.mp ((countable_setOf_cntRel hL x).mono fun y _ ↦ hall y))
  rcases lt_or_gt_of_ne (show x ≠ y from fun e ↦ hy (e ▸ cntRel_refl x)) with hxy | hxy
  · exact ⟨x, y, hxy, hy⟩
  · exact ⟨y, x, hxy, fun h' ↦ hy h'.symm⟩

/-- **F6.2** (GF6 §3.1): `S₀` is ℵ₁-dense relative to `L`. -/
theorem isRelDense_repSet (hL : Order.IsAronszajnLine L) : IsRelDense (repSet L) := by
  refine ⟨fun hc ↦ ?_, fun a ha b hb hab ↦ ?_, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨u, v, huv, h⟩ := exists_not_cntRel hL
    exact not_countable_repSet_inter hL huv h (hc.mono inter_subset_left)
  · refine not_countable_repSet_inter hL hab fun h ↦ hab.ne ?_
    rw [← ha.1, ← hb.1]
    exact cntRep_eq_iff.mpr h
  · obtain ⟨u, hub, hu⟩ := hb.2.1
    exact fun hc ↦ not_countable_repSet_inter hL hub hu
      (hc.mono (inter_subset_inter_right _ Ioo_subset_Iio_self))
  · obtain ⟨v, hav, hv⟩ := ha.2.2
    exact fun hc ↦ not_countable_repSet_inter hL hav hv
      (hc.mono (inter_subset_inter_right _ Ioo_subset_Ioi_self))

/-! ### F6.3: cells of a countable set -/

/-- `M(Z,I)` (GF6 F6.3), relative to `M`: the points of `M ∖ Z` whose cut in `Z` is `I`. -/
def cutCell (M Z I : Set L) : Set L := {x | x ∈ M ∧ x ∉ Z ∧ Z ∩ Iio x = I}

/-- F6.3(a): cells are convex in `M`. -/
theorem mem_cutCell_of_le_of_le {M Z I : Set L} {x y x' : L} (hx : x ∈ cutCell M Z I)
    (hx' : x' ∈ cutCell M Z I) (hy : y ∈ M) (h1 : x ≤ y) (h2 : y ≤ x') : y ∈ cutCell M Z I := by
  obtain ⟨-, -, hxI⟩ := hx
  obtain ⟨-, hx'Z, hx'I⟩ := hx'
  have hyZ : y ∉ Z := by
    intro hyZ
    have hlt : y < x' := lt_of_le_of_ne h2 fun e ↦ hx'Z (e ▸ hyZ)
    have hmem : y ∈ Z ∩ Iio x' := ⟨hyZ, hlt⟩
    rw [hx'I, ← hxI] at hmem
    exact absurd hmem.2 (not_lt.mpr h1)
  refine ⟨hy, hyZ, ?_⟩
  rw [← hxI]
  ext z
  simp only [mem_inter_iff, mem_Iio]
  constructor
  · rintro ⟨hz, hzy⟩
    have hmem : z ∈ Z ∩ Iio x' := ⟨hz, hzy.trans_le h2⟩
    rw [hx'I, ← hxI] at hmem
    exact hmem
  · rintro ⟨hz, hzx⟩
    exact ⟨hz, hzx.trans_le h1⟩

/-- F6.3(c), lower confinement: a point of `Z` below one point of a cell is below all of it. -/
theorem lt_of_mem_cutCell {M Z I : Set L} {a x x' : L} (ha : a ∈ Z) (hx : x ∈ cutCell M Z I)
    (hx' : x' ∈ cutCell M Z I) (hax : a < x) : a < x' := by
  have hmem : a ∈ Z ∩ Iio x := ⟨ha, hax⟩
  rw [hx.2.2, ← hx'.2.2] at hmem
  exact hmem.2

/-- F6.3(c), upper confinement: a point of `Z` above one point of a cell is above all of it. -/
theorem lt_of_mem_cutCell' {M Z I : Set L} {b x x' : L} (hb : b ∈ Z) (hx : x ∈ cutCell M Z I)
    (hx' : x' ∈ cutCell M Z I) (hxb : x < b) : x' < b := by
  refine lt_of_le_of_ne (not_lt.mp fun hbx' ↦ ?_) fun e ↦ hx'.2.1 (e ▸ hb)
  have hmem : b ∈ Z ∩ Iio x' := ⟨hb, hbx'⟩
  rw [hx'.2.2, ← hx.2.2] at hmem
  exact absurd hmem.2 (not_lt.mpr hxb.le)

/-- F6.3(b): a countable set has only countably many realized cuts (via `countable_quotient_cut`,
the real-embedding argument of G2 L2). -/
theorem countable_setOf_cutCell_nonempty (hL : Order.IsAronszajnLine L) (M : Set L) {Z : Set L}
    (hZ : Z.Countable) : {I | (cutCell M Z I).Nonempty}.Countable := by
  have := countable_quotient_cut hL hZ
  let g : Quotient (cutSetoid Z) → Set L := Quotient.lift (fun x ↦ Z ∩ Iio x) fun x y h ↦ by
    ext z
    simp only [mem_inter_iff, mem_Iio]
    exact and_congr_right fun hz ↦ (cutSetoid_r.mp h) z hz
  refine (countable_range g).mono ?_
  rintro I ⟨x, -, -, rfl⟩
  exact ⟨Quotient.mk _ x, rfl⟩

/-- An endpoint-free block (GF6 F6.3(d)): a countable nonempty set with neither a least nor a
greatest element. -/
def IsBlock (X : Set L) : Prop :=
  X.Countable ∧ X.Nonempty ∧ (∀ x ∈ X, ∃ y ∈ X, y < x) ∧ ∀ x ∈ X, ∃ y ∈ X, x < y

/-- F6.3(d): an uncountable subset of an Aronszajn line contains a block, namely the image of a
copy of `ℚ` (`IsAronszajnLine.nonempty_rat_orderEmbedding`). -/
theorem exists_isBlock (hL : Order.IsAronszajnLine L) {C : Set L} (hC : ¬ C.Countable) :
    ∃ X ⊆ C, IsBlock X := by
  obtain ⟨e⟩ := IsAronszajnLine.nonempty_rat_orderEmbedding (IsAronszajnLine.subtype hL C hC)
  refine ⟨range fun q ↦ (e q : L), ?_, countable_range _, ⟨_, 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (e q).2
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q - 1, rfl⟩, e.strictMono (sub_one_lt q)⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q + 1, rfl⟩, e.strictMono (lt_add_one q)⟩

open Classical in
/-- The chosen block `X(Z,I)` inside a set (GF6 F6.3(d)); `∅` if the set contains no block. -/
noncomputable def cellBlock (C : Set L) : Set L :=
  if h : ∃ X ⊆ C, IsBlock X then h.choose else ∅

theorem cellBlock_spec (C : Set L) : cellBlock C ⊆ C ∧ (cellBlock C).Countable ∧
    (∀ x ∈ cellBlock C, ∃ y ∈ cellBlock C, y < x) ∧
    ∀ x ∈ cellBlock C, ∃ y ∈ cellBlock C, x < y := by
  unfold cellBlock
  split_ifs with h
  · exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2⟩
  · simp

theorem cellBlock_subset (C : Set L) : cellBlock C ⊆ C := (cellBlock_spec C).1

theorem cellBlock_nonempty (hL : Order.IsAronszajnLine L) {C : Set L} (hC : ¬ C.Countable) :
    (cellBlock C).Nonempty := by
  have h := exists_isBlock hL hC
  rw [cellBlock, dite_eq_left h]
  exact h.choose_spec.2.2.1

/-! ### F6.4: the recursion -/

/-- `F(Z) = Z ∪ ⋃_I X(Z,I)` (GF6 F6.4), relative to `M`. -/
noncomputable def growStep (M Z : Set L) : Set L := Z ∪ ⋃ I : Set L, cellBlock (cutCell M Z I)

theorem growStep_countable (hL : Order.IsAronszajnLine L) (M : Set L) {Z : Set L}
    (hZ : Z.Countable) : (growStep M Z).Countable := by
  have hU : (⋃ I ∈ {I | (cutCell M Z I).Nonempty}, cellBlock (cutCell M Z I)).Countable :=
    (countable_setOf_cutCell_nonempty hL M hZ).biUnion fun I _ ↦ (cellBlock_spec _).2.1
  refine hZ.union (hU.mono fun x hx ↦ ?_)
  obtain ⟨I, hI⟩ := mem_iUnion.mp hx
  exact mem_biUnion (show (cutCell M Z I).Nonempty from ⟨x, cellBlock_subset _ hI⟩) hI

theorem growStep_subset {M Z : Set L} (hZ : Z ⊆ M) : growStep M Z ⊆ M :=
  union_subset hZ (iUnion_subset fun _ ↦ (cellBlock_subset _).trans fun _ hx ↦ hx.1)

section Stage

variable {α : Type u}

/-- The recursion `S_η = ⋃_{ζ<η} F(S_ζ)` along `ω₁` (GF6 F6.4; the pattern of the private
definition `ALineBasic.closeSeq`). -/
noncomputable def stage (F : Set α → Set α) : Omega1.{u} → Set α :=
  (wellFounded_lt (α := Omega1.{u})).fix fun η IH ↦ ⋃ ζ : Iio η, F (IH ζ.1 ζ.2)

theorem stage_eq (F : Set α → Set α) (η : Omega1.{u}) :
    stage F η = ⋃ ζ : Iio η, F (stage F ζ.1) :=
  (wellFounded_lt (α := Omega1.{u})).fix_eq _ η

theorem step_stage_subset {F : Set α → Set α} {ζ η : Omega1.{u}} (h : ζ < η) :
    F (stage F ζ) ⊆ stage F η := by
  rw [stage_eq F η]
  exact subset_iUnion_of_subset (⟨ζ, h⟩ : Iio η) subset_rfl

/-- F6.4(b): the stages `S_η` increase with `η`. -/
theorem stage_mono (F : Set α → Set α) : Monotone (stage F) := by
  intro ζ η h x hx
  rw [stage_eq] at hx ⊢
  obtain ⟨θ, hθ⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨θ.1, lt_of_lt_of_le θ.2 h⟩, hθ⟩

/-- F6.4(a): if `F` maps countable sets to countable sets, then every stage `S_η` is countable. -/
theorem stage_countable {F : Set α → Set α} (hF : ∀ Z, Z.Countable → (F Z).Countable)
    (η : Omega1.{u}) : (stage F η).Countable := by
  induction η using WellFoundedLT.induction with
  | _ η ih =>
    rw [stage_eq]
    have : Countable (Iio η) := (Omega1.countable_Iio η).to_subtype
    exact countable_iUnion fun ζ ↦ hF _ (ih ζ.1 ζ.2)

theorem stage_subset {F : Set α → Set α} {M : Set α} (hF : ∀ Z ⊆ M, F Z ⊆ M)
    (η : Omega1.{u}) : stage F η ⊆ M := by
  induction η using WellFoundedLT.induction with
  | _ η ih =>
    rw [stage_eq]
    exact iUnion_subset fun ζ ↦ hF _ (ih ζ.1 ζ.2)

/-- F6.4(d): continuity at limits. -/
theorem stage_limit {F : Set α → Set α} {l : Omega1.{u}} (hl : IsSuccLimit l) :
    stage F l = ⋃ ξ < l, stage F ξ := by
  apply Subset.antisymm
  · intro x hx
    rw [stage_eq] at hx
    obtain ⟨ζ, hζ⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨succ ζ.1, hl.succ_lt ζ.2, step_stage_subset (lt_succ ζ.1) hζ⟩
  · exact iUnion₂_subset fun ξ hξ ↦ stage_mono F hξ.le

/-- F6.4(f), first half: a point of `S_η` was added at some stage `θ < η`. -/
theorem exists_lt_of_mem_stage {F : Set α → Set α} {η : Omega1.{u}} {y : α}
    (hy : y ∈ stage F η) : ∃ θ < η, y ∈ F (stage F θ) ∧ y ∉ stage F θ := by
  induction η using WellFoundedLT.induction with
  | _ η ih =>
    rw [stage_eq] at hy
    obtain ⟨ζ, hζ⟩ := mem_iUnion.mp hy
    by_cases h : y ∈ stage F ζ.1
    · obtain ⟨θ, hθ, h1, h2⟩ := ih ζ.1 ζ.2 h
      exact ⟨θ, lt_trans hθ ζ.2, h1, h2⟩
    · exact ⟨ζ.1, ζ.2, hζ, h⟩

end Stage

/-- `S = ⋃_η S_η` (GF6 F6.4), relative to `M`. -/
noncomputable def nsSet (M : Set L) : Set L := ⋃ η, stage (growStep M) η

theorem stage_growStep_countable (hL : Order.IsAronszajnLine L) (M : Set L) (η : Omega1.{u}) :
    (stage (growStep M) η).Countable :=
  stage_countable (fun _ hZ ↦ growStep_countable hL M hZ) η

theorem nsSet_subset (M : Set L) : nsSet M ⊆ M :=
  iUnion_subset (stage_subset fun _ hZ ↦ growStep_subset hZ)

theorem mem_nsSet_of_mem_cellBlock {M : Set L} {θ : Omega1.{u}} {I : Set L} {y : L}
    (hy : y ∈ cellBlock (cutCell M (stage (growStep M) θ) I)) : y ∈ nsSet M :=
  mem_iUnion.mpr ⟨succ θ, step_stage_subset (lt_succ θ) (Or.inr (mem_iUnion.mpr ⟨I, hy⟩))⟩

/-- F6.4(f): a point of `S` outside `S_ξ` lies in a block `X(S_θ,I)` with `ξ ≤ θ`. -/
theorem exists_cellBlock_of_not_mem {M : Set L} {ξ : Omega1.{u}} {y : L} (hy : y ∈ nsSet M)
    (hyξ : y ∉ stage (growStep M) ξ) :
    ∃ θ, ξ ≤ θ ∧ ∃ I, y ∈ cellBlock (cutCell M (stage (growStep M) θ) I) := by
  obtain ⟨η, hη⟩ := mem_iUnion.mp hy
  obtain ⟨θ, -, h1, h2⟩ := exists_lt_of_mem_stage hη
  refine ⟨θ, not_lt.mp fun hθξ ↦ hyξ (step_stage_subset hθξ h1), ?_⟩
  rcases h1 with h | h
  · exact absurd h h2
  · exact mem_iUnion.mp h

/-! ### F6.5: non-stationarity -/

/-- In `↥S`, the interval between two points of one cell of `S_θ` misses `S_ξ` for `ξ ≤ θ` (the
convexity step of GF6 F6.5). -/
theorem uIcc_subset_compl_stage {M : Set L} {θ ξ : Omega1.{u}} (hξθ : ξ ≤ θ) {I : Set L}
    {a b : nsSet M} (ha : a.1 ∈ cutCell M (stage (growStep M) θ) I)
    (hb : b.1 ∈ cutCell M (stage (growStep M) θ) I) :
    uIcc a b ⊆ (Subtype.val ⁻¹' stage (growStep M) ξ)ᶜ := by
  intro w hw hwξ
  have hw' : w.1 ∈ cutCell M (stage (growStep M) θ) I := by
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hw
      exact mem_cutCell_of_le_of_le ha hb (nsSet_subset M w.2) hw.1 hw.2
    · rw [uIcc_of_ge hab] at hw
      exact mem_cutCell_of_le_of_le hb ha (nsSet_subset M w.2) hw.1 hw.2
  exact hw'.2.1 (stage_mono _ hξθ hwξ)

/-- **F6.5** (GF6 §3.1): `S = ⋃_η S_η` is non-stationary, with the filtration `D_ξ = S_ξ`
(GF6 §5.6: `D ξ := Subtype.val ⁻¹' S_ξ`, components taken in `↥S`). -/
theorem isNonStationary_nsSet (hL : Order.IsAronszajnLine L) (M : Set L) :
    IsNonStationary (nsSet M) := by
  refine ⟨fun ξ ↦ Subtype.val ⁻¹' stage (growStep M) ξ,
    fun ξ ↦ (stage_growStep_countable hL M ξ).preimage Subtype.val_injective,
    fun ζ η h ↦ preimage_mono (stage_mono _ h), fun l hl ↦ ?_, ?_, fun ξ x _ ↦ ⟨?_, ?_⟩⟩
  · simp only [stage_limit (F := growStep M) hl, preimage_iUnion₂]
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨η, hη⟩ := mem_iUnion.mp x.2
    exact mem_iUnion.mpr ⟨η, hη⟩
  · rintro ⟨m, hmC, hmin⟩
    have hm : m.1 ∉ stage (growStep M) ξ := ordConnectedComponent_subset hmC
    obtain ⟨θ, hξθ, I, hI⟩ := exists_cellBlock_of_not_mem m.2 hm
    obtain ⟨y, hyB, hym⟩ := (cellBlock_spec _).2.2.1 _ hI
    have hyS : y ∈ nsSet M := mem_nsSet_of_mem_cellBlock hyB
    have hyC : (⟨y, hyS⟩ : nsSet M) ∈
        ordConnectedComponent (Subtype.val ⁻¹' stage (growStep M) ξ)ᶜ x :=
      mem_ordConnectedComponent_trans hmC (mem_ordConnectedComponent.mpr
        (uIcc_subset_compl_stage hξθ (cellBlock_subset _ hI) (cellBlock_subset _ hyB)))
    exact (not_le.mpr (show (⟨y, hyS⟩ : nsSet M) < m from hym)) (hmin hyC)
  · rintro ⟨m, hmC, hmax⟩
    have hm : m.1 ∉ stage (growStep M) ξ := ordConnectedComponent_subset hmC
    obtain ⟨θ, hξθ, I, hI⟩ := exists_cellBlock_of_not_mem m.2 hm
    obtain ⟨y, hyB, hmy⟩ := (cellBlock_spec _).2.2.2 _ hI
    have hyS : y ∈ nsSet M := mem_nsSet_of_mem_cellBlock hyB
    have hyC : (⟨y, hyS⟩ : nsSet M) ∈
        ordConnectedComponent (Subtype.val ⁻¹' stage (growStep M) ξ)ᶜ x :=
      mem_ordConnectedComponent_trans hmC (mem_ordConnectedComponent.mpr
        (uIcc_subset_compl_stage hξθ (cellBlock_subset _ hI) (cellBlock_subset _ hyB)))
    exact (not_le.mpr (show m < (⟨y, hyS⟩ : nsSet M) from hmy)) (hmax hyC)

/-! ### F6.6: ℵ₁-density -/

theorem not_countable_Ici_omega1 (η0 : Omega1.{u}) : ¬ (Ici η0).Countable := fun h ↦
  Omega1.not_countable_univ
    (((Omega1.countable_Iio η0).union h).mono fun ζ _ ↦ lt_or_ge ζ η0)

/-- **F6.6** (core, GF6 §3.1): if `M ∩ J` is uncountable and, from stage `η₀` on, every cell that
meets `J` lies inside `J`, then each stage `η ≥ η₀` adds a point of `J`, so `S ∩ J` is
uncountable. -/
theorem not_countable_nsSet_inter (hL : Order.IsAronszajnLine L) (M : Set L) {J : Set L}
    (hJ : ¬ (M ∩ J).Countable) (η0 : Omega1.{u})
    (hconf : ∀ η, η0 ≤ η → ∀ I x x', x ∈ cutCell M (stage (growStep M) η) I →
      x' ∈ cutCell M (stage (growStep M) η) I → x ∈ J → x' ∈ J) :
    ¬ (nsSet M ∩ J).Countable := by
  have hstep : ∀ η : Ici η0, ∃ p, p ∈ nsSet M ∩ J ∧ p ∉ stage (growStep M) η.1 ∧
      p ∈ stage (growStep M) (succ η.1) := by
    rintro ⟨η, hη⟩
    have hZ := stage_growStep_countable hL M η
    set Z := stage (growStep M) η with hZdef
    obtain ⟨I, hI⟩ : ∃ I, ¬ (cutCell M Z I ∩ J).Countable := by
      by_contra! hall
      apply hJ
      refine (hZ.union ((countable_setOf_cutCell_nonempty hL M hZ).biUnion
        fun I _ ↦ hall I)).mono ?_
      rintro x ⟨hxM, hxJ⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inl hxZ
      · exact Or.inr (mem_biUnion (show (cutCell M Z (Z ∩ Iio x)).Nonempty from
          ⟨x, hxM, hxZ, rfl⟩) ⟨⟨hxM, hxZ, rfl⟩, hxJ⟩)
    have hC : ¬ (cutCell M Z I).Countable := fun h ↦ hI (h.mono inter_subset_left)
    obtain ⟨p, hp⟩ := cellBlock_nonempty hL hC
    obtain ⟨x, hxC, hxJ⟩ := nonempty_of_not_countable_set hI
    have hpC := cellBlock_subset _ hp
    have hpS : p ∈ stage (growStep M) (succ η) :=
      step_stage_subset (lt_succ η) (Or.inr (mem_iUnion.mpr ⟨I, hp⟩))
    exact ⟨p, ⟨mem_iUnion.mpr ⟨succ η, hpS⟩, hconf η hη I x p hxC hpC hxJ⟩, hpC.2.1, hpS⟩
  choose p hp using hstep
  have hinj : Function.Injective p := by
    intro η η' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hp η').2.1
        (h ▸ stage_mono _ (succ_le_of_lt (show η.1 < η'.1 from hlt)) (hp η).2.2)
    · exact (hp η).2.1
        (h.symm ▸ stage_mono _ (succ_le_of_lt (show η'.1 < η.1 from hlt)) (hp η').2.2)
  intro hc
  have : Countable ↥(nsSet M ∩ J) := hc.to_subtype
  have hc' : Countable (Ici η0) :=
    Function.Injective.countable (f := fun η ↦ (⟨p η, (hp η).1⟩ : ↥(nsSet M ∩ J)))
      fun η η' h ↦ hinj (congrArg Subtype.val h)
  exact not_countable_Ici_omega1 η0 (countable_coe_iff.mp hc')

/-- **F6.6** (GF6 §3.1): if `M` is ℵ₁-dense relative to `L`, so is `S`. -/
theorem isRelDense_nsSet (hL : Order.IsAronszajnLine L) {M : Set L} (hM : IsRelDense M) :
    IsRelDense (nsSet M) := by
  have hsub := nsSet_subset M
  refine ⟨fun hc ↦ ?_, fun a ha b hb hab ↦ ?_, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · refine not_countable_nsSet_inter hL M (J := univ) (by rw [inter_univ]; exact hM.1) ⊥
      (fun _ _ _ _ _ _ _ _ ↦ mem_univ _) ?_
    rwa [inter_univ]
  · obtain ⟨ηa, ha'⟩ := mem_iUnion.mp ha
    obtain ⟨ηb, hb'⟩ := mem_iUnion.mp hb
    refine not_countable_nsSet_inter hL M (hM.2.1 a (hsub ha) b (hsub hb) hab) (max ηa ηb)
      fun η hη I x x' hx hx' hxJ ↦ ⟨?_, ?_⟩
    · exact lt_of_mem_cutCell (stage_mono _ ((le_max_left _ _).trans hη) ha') hx hx' hxJ.1
    · exact lt_of_mem_cutCell' (stage_mono _ ((le_max_right _ _).trans hη) hb') hx hx' hxJ.2
  · obtain ⟨ηb, hb'⟩ := mem_iUnion.mp hb
    exact not_countable_nsSet_inter hL M (hM.2.2.1 b (hsub hb)) ηb
      fun η hη I x x' hx hx' hxJ ↦ lt_of_mem_cutCell' (stage_mono _ hη hb') hx hx' hxJ
  · obtain ⟨ηa, ha'⟩ := mem_iUnion.mp ha
    exact not_countable_nsSet_inter hL M (hM.2.2.2 a (hsub ha)) ηa
      fun η hη I x x' hx hx' hxJ ↦ lt_of_mem_cutCell (stage_mono _ hη ha') hx hx' hxJ

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Minimality

/-- **Theorem F6** (Moore's Fact 2.3; GF6 §1.3, §3.1, §5.1): every Aronszajn line `A` has an
uncountable subset `S` such that `↥S` is ℵ₁-dense and non-stationary. -/
theorem exists_aleph1Dense_nonStationary {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) :
    ∃ S : Set A, ¬ S.Countable ∧ IsAleph1Dense S ∧ IsNonStationary S := by
  have hS := isRelDense_nsSet hA (isRelDense_repSet hA)
  exact ⟨_, hS.1, hS.isAleph1Dense, isNonStationary_nsSet hA _⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
