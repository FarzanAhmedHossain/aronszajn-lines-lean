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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsSanity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Group.Indicator

/-!
# The `Δ` calculus on Aronszajn lines (G2 §3.1, L1–L4)

Throughout, `L` is a linear order enumerated by `ι : L ≃ ω₁`, and `Δ = deltaA ι` (blueprint F2,
`DefsLine`). This file proves the ZFC facts of G2 §3.1 that GF6 §3 uses:

* `Sim ι γ x y` (`x ~_γ y`, G2 §1.4): no point of index `< γ` in `[min x y, max x y)`. It is an
  equivalence relation with convex classes (L1(f)); `le_deltaA_iff` relates it to `Δ`.
* L1 (a)–(e): `deltaA_le_ind_min`, `deltaA_eq_min_of_lt_of_lt`, `deltaA_le_deltaA`,
  `deltaA_eq_of_deltaA_lt` (with the order clause `lt_iff_of_deltaA_lt`).
* `countable_of_separated`: a set pairwise separated by points of a countable set is countable in
  an Aronszajn line (the real-embedding argument of G2 L2 and GF6 F6.3(b); adapted from the private
  lemma `ALineBasic.emb_real_of_separated`).
* L2: `countable_quotient_sim` (countably many `~_γ`-classes) and its generalization to cuts of a
  countable set, `countable_quotient_cut` (GF6 F6.3(b)).
* L3: `exists_countable_cofinal'`, `exists_countable_coinitial'` (`SumTools`).
* L4: `countable_deltaA_image` (`h_L(x) < ω₁`).

All helper declarations live in the namespace `…Univ.Minimality`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set Cardinal PaperLib.Order.Laver

/-! ### The relation `~_γ` -/

section Sim

variable {L : Type u} [LinearOrder L] (ι : L ≃ Omega1.{u})

/-- `x ~_γ y` (G2 §1.4): every point of `[min x y, max x y)` has index `≥ γ`. For `x ≠ y` this is
`γ ≤ Δ(x,y)` (`le_deltaA_iff`); for `x = y` it holds trivially. -/
def Sim (γ : Omega1.{u}) (x y : L) : Prop :=
  ∀ z, min x y ≤ z → z < max x y → γ ≤ ι z

variable {ι}

theorem sim_refl (γ : Omega1.{u}) (x : L) : Sim ι γ x x := fun _ h1 h2 ↦
  absurd (h1.trans_lt h2) (by simp)

theorem Sim.symm {γ : Omega1.{u}} {x y : L} (h : Sim ι γ x y) : Sim ι γ y x := by
  intro z h1 h2
  rw [min_comm] at h1
  rw [max_comm] at h2
  exact h z h1 h2

theorem sim_comm {γ : Omega1.{u}} {x y : L} : Sim ι γ x y ↔ Sim ι γ y x :=
  ⟨Sim.symm, Sim.symm⟩

/-- `Sim` on an ordered pair. -/
theorem sim_iff_of_le {γ : Omega1.{u}} {x y : L} (h : x ≤ y) :
    Sim ι γ x y ↔ ∀ z, x ≤ z → z < y → γ ≤ ι z := by
  simp only [Sim, min_eq_left h, max_eq_right h]

/-- Transitivity of `~_γ` (G2 L1(f)). -/
theorem Sim.trans {γ : Omega1.{u}} {x y z : L} (h1 : Sim ι γ x y) (h2 : Sim ι γ y z) :
    Sim ι γ x z := by
  intro w hw1 hw2
  rcases lt_or_ge w y with hwy | hwy
  · by_cases hm : min x y ≤ w
    · exact h1 w hm (lt_max_of_lt_right hwy)
    · have hxw : w < x := (lt_min_iff.mp (not_le.mp hm)).1
      have hzw : z ≤ w := by
        rcases min_le_iff.mp hw1 with h | h
        · exact absurd h (not_le.mpr hxw)
        · exact h
      exact h2 w ((min_le_right y z).trans hzw) (lt_max_of_lt_left hwy)
  · by_cases hm : w < max y z
    · exact h2 w ((min_le_left y z).trans hwy) hm
    · have hzw : z ≤ w := (max_le_iff.mp (not_lt.mp hm)).2
      have hwx : w < x := by
        rcases lt_max_iff.mp hw2 with h | h
        · exact h
        · exact absurd h (not_lt.mpr hzw)
      exact h1 w ((min_le_right x y).trans hwy) (lt_max_of_lt_left hwx)

/-- `~_γ'` refines `~_γ` for `γ ≤ γ'` (G2 L1(f)). -/
theorem Sim.mono {γ γ' : Omega1.{u}} {x y : L} (h : Sim ι γ' x y) (hγ : γ ≤ γ') :
    Sim ι γ x y := fun z h1 h2 ↦ hγ.trans (h z h1 h2)

/-- Convexity of `~_γ`-classes (G2 L1(f)): if `x ≤ y ≤ z` and `x ~_γ z`, then `x ~_γ y`. -/
theorem Sim.of_le_of_le {γ : Omega1.{u}} {x y z : L} (h : Sim ι γ x z) (hxy : x ≤ y)
    (hyz : y ≤ z) : Sim ι γ x y := by
  rw [sim_iff_of_le (hxy.trans hyz)] at h
  rw [sim_iff_of_le hxy]
  exact fun w h1 h2 ↦ h w h1 (h2.trans_le hyz)

/-- Convexity of `~_γ`-classes, right half: if `x ≤ y ≤ z` and `x ~_γ z`, then `y ~_γ z`. -/
theorem Sim.of_le_of_le' {γ : Omega1.{u}} {x y z : L} (h : Sim ι γ x z) (hxy : x ≤ y)
    (hyz : y ≤ z) : Sim ι γ y z := by
  rw [sim_iff_of_le (hxy.trans hyz)] at h
  rw [sim_iff_of_le hyz]
  exact fun w h1 h2 ↦ h w (hxy.trans h1) h2

/-- A point of index `< γ` cannot separate two `~_γ`-equivalent points. -/
theorem Sim.lt_iff_lt {γ : Omega1.{u}} {x y w : L} (h : Sim ι γ x y) (hw : ι w < γ) :
    w < x ↔ w < y := by
  constructor
  · intro hwx
    by_contra hwy
    have hyw : y ≤ w := not_lt.mp hwy
    exact absurd (h w ((min_le_right x y).trans hyw) (lt_max_of_lt_left hwx)) (not_le.mpr hw)
  · intro hwy
    by_contra hwx
    have hxw : x ≤ w := not_lt.mp hwx
    exact absurd (h w ((min_le_left x y).trans hxw) (lt_max_of_lt_right hwy)) (not_le.mpr hw)

/-- `~_γ` as a setoid. -/
def simSetoid (ι : L ≃ Omega1.{u}) (γ : Omega1.{u}) : Setoid L where
  r := Sim ι γ
  iseqv := ⟨sim_refl γ, Sim.symm, Sim.trans⟩

theorem simSetoid_r {γ : Omega1.{u}} {x y : L} : (simSetoid ι γ) x y ↔ Sim ι γ x y := Iff.rfl

end Sim

/-! ### L1: the `Δ` calculus -/

section Delta

variable {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}}

/-- `Δ(x,y) < γ` iff some point of `[min x y, max x y)` has index `< γ` (`x ≠ y`). -/
theorem deltaA_lt_iff {x y : L} (hxy : x ≠ y) {γ : Omega1.{u}} :
    deltaA ι x y < γ ↔ ∃ z, min x y ≤ z ∧ z < max x y ∧ ι z < γ := by
  constructor
  · intro h
    obtain ⟨z, hz, hzeq⟩ := deltaA_mem ι hxy
    exact ⟨z, hz.1, hz.2, hzeq ▸ h⟩
  · rintro ⟨z, h1, h2, h3⟩
    exact (deltaA_le ι ⟨h1, h2⟩).trans_lt h3

/-- `γ ≤ Δ(x,y)` iff `x ~_γ y` (`x ≠ y`). -/
theorem le_deltaA_iff {x y : L} (hxy : x ≠ y) {γ : Omega1.{u}} :
    γ ≤ deltaA ι x y ↔ Sim ι γ x y := by
  rw [← not_lt, deltaA_lt_iff hxy]
  simp only [Sim, not_exists, not_and, not_lt]

/-- `Δ(x,y) < γ` iff `x ≁_γ y` (`x ≠ y`). -/
theorem deltaA_lt_iff_not_sim {x y : L} (hxy : x ≠ y) {γ : Omega1.{u}} :
    deltaA ι x y < γ ↔ ¬ Sim ι γ x y := by
  rw [← le_deltaA_iff hxy, not_le]

/-- For `x < y`: `Δ(x,y) < γ` iff some `z ∈ [x,y)` has index `< γ`. -/
theorem deltaA_lt_iff_of_lt {x y : L} (hxy : x < y) {γ : Omega1.{u}} :
    deltaA ι x y < γ ↔ ∃ z, x ≤ z ∧ z < y ∧ ι z < γ := by
  rw [deltaA_lt_iff hxy.ne, min_eq_left hxy.le, max_eq_right hxy.le]

/-- **L1(a)**: `Δ(x,y) ≤ ‖min x y‖`. -/
theorem deltaA_le_ind_min {x y : L} (hxy : x ≠ y) : deltaA ι x y ≤ ι (min x y) :=
  deltaA_le ι ⟨le_rfl, min_lt_max.mpr hxy⟩

/-- **L1(a)** for an ordered pair: `Δ(x,y) ≤ ‖x‖` for `x < y`. -/
theorem deltaA_le_ind_left {x y : L} (hxy : x < y) : deltaA ι x y ≤ ι x := by
  simpa [min_eq_left hxy.le] using deltaA_le_ind_min (ι := ι) hxy.ne

/-- `Δ(x,y) ≤ ‖z‖` for `z ∈ [x,y)`. -/
theorem deltaA_le_of_mem {x y z : L} (hxz : x ≤ z) (hzy : z < y) : deltaA ι x y ≤ ι z :=
  deltaA_le ι ⟨(min_le_left x y).trans hxz, hzy.trans_le (le_max_right x y)⟩

/-- **L1(b)**: for `x < y < z`, `Δ(x,z) = min (Δ(x,y)) (Δ(y,z))`. -/
theorem deltaA_eq_min_of_lt_of_lt {x y z : L} (hxy : x < y) (hyz : y < z) :
    deltaA ι x z = min (deltaA ι x y) (deltaA ι y z) := by
  refine eq_of_forall_gt_iff fun γ ↦ ?_
  rw [min_lt_iff, deltaA_lt_iff_of_lt (hxy.trans hyz), deltaA_lt_iff_of_lt hxy,
    deltaA_lt_iff_of_lt hyz]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    rcases lt_or_ge w y with hwy | hwy
    · exact Or.inl ⟨w, h1, hwy, h3⟩
    · exact Or.inr ⟨w, hwy, h2, h3⟩
  · rintro (⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩)
    · exact ⟨w, h1, h2.trans hyz, h3⟩
    · exact ⟨w, hxy.le.trans h1, h2, h3⟩

/-- **L1(c)** (Moore Fact 2.1): if `x ≤ x' < y' ≤ y` then `Δ(x,y) ≤ Δ(x',y')`. -/
theorem deltaA_le_deltaA {x x' y' y : L} (hx : x ≤ x') (hxy : x' < y') (hy : y' ≤ y) :
    deltaA ι x y ≤ deltaA ι x' y' := by
  obtain ⟨z, hz, hzeq⟩ := deltaA_mem ι hxy.ne
  rw [min_eq_left hxy.le, max_eq_right hxy.le] at hz
  rw [← hzeq]
  exact deltaA_le_of_mem (hx.trans hz.1) (hz.2.trans_le hy)

/-- `Δ(x,y) = Δ(y,x)` (re-export of `deltaA_comm`). -/
theorem deltaA_symm (x y : L) : deltaA ι x y = deltaA ι y x := deltaA_comm ι x y

/-- **L1(e), position clause**: if `Δ(x,y) < Δ(x,x')`, then `y` is not between `x` and `x'`, so
`x < y ↔ x' < y`. -/
theorem lt_iff_of_deltaA_lt {x y x' : L} (hxy : x ≠ y) (hxx' : x ≠ x')
    (h : deltaA ι x y < deltaA ι x x') : x < y ↔ x' < y := by
  have hyx' : y ≠ x' := by rintro rfl; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne hxx' with hlt | hlt
  · -- `x < x'`
    constructor
    · intro hxy'
      by_contra hc
      have hyx'' : y < x' := lt_of_le_of_ne (not_lt.mp hc) hyx'
      exact absurd (deltaA_le_deltaA le_rfl hxy' hyx''.le) (not_le.mpr h)
    · intro h'
      rcases lt_or_gt_of_ne hxy with h'' | h''
      · exact h''
      · exact absurd (h''.trans hlt) (not_lt.mpr h'.le)
  · -- `x' < x`
    constructor
    · intro hxy'
      exact hlt.trans hxy'
    · intro hx'y
      rcases lt_or_gt_of_ne hxy with h'' | h''
      · exact h''
      · -- `x' < y < x`: then `Δ(x',x) ≤ Δ(y,x)`
        exfalso
        have := deltaA_le_deltaA (ι := ι) hx'y.le h'' le_rfl
        rw [deltaA_symm x' x, deltaA_symm y x] at this
        exact absurd this (not_le.mpr h)

/-- **L1(e)**: if `Δ(x,y) < Δ(x,x')` (with `x ≠ y`, `x ≠ x'`), then `Δ(x',y) = Δ(x,y)`. -/
theorem deltaA_eq_of_deltaA_lt {x y x' : L} (hxy : x ≠ y) (hxx' : x ≠ x')
    (h : deltaA ι x y < deltaA ι x x') : deltaA ι x' y = deltaA ι x y := by
  have hpos := lt_iff_of_deltaA_lt hxy hxx' h
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have hx'y : x' < y := hpos.mp hlt
    rcases lt_or_gt_of_ne hxx' with h' | h'
    · -- `x < x' < y`
      have e := deltaA_eq_min_of_lt_of_lt (ι := ι) h' hx'y
      rw [e] at h ⊢
      rcases le_total (deltaA ι x x') (deltaA ι x' y) with h2 | h2
      · rw [min_eq_left h2] at h; exact absurd h (lt_irrefl _)
      · rw [min_eq_right h2]
    · -- `x' < x < y`
      have e := deltaA_eq_min_of_lt_of_lt (ι := ι) h' hlt
      rw [e, deltaA_symm x' x, min_eq_right h.le]
  · have hyx' : y < x' := by
      by_contra hc
      have : x' < y := lt_of_le_of_ne (not_lt.mp hc) (by
        rintro rfl; exact lt_irrefl _ h)
      exact absurd (hpos.mpr this) (not_lt.mpr hlt.le)
    rcases lt_or_gt_of_ne hxx' with h' | h'
    · -- `y < x < x'`
      have e := deltaA_eq_min_of_lt_of_lt (ι := ι) hlt h'
      rw [deltaA_symm x y] at h
      rw [deltaA_symm x' y, e, deltaA_symm x y, min_eq_left h.le]
    · -- `y < x' < x`
      have e := deltaA_eq_min_of_lt_of_lt (ι := ι) hyx' h'
      rw [deltaA_symm x y, e, deltaA_symm x x'] at h
      rw [deltaA_symm x' y, deltaA_symm x y, e]
      rcases le_total (deltaA ι y x') (deltaA ι x' x) with h2 | h2
      · rw [min_eq_left h2]
      · rw [min_eq_right h2] at h; exact absurd h (lt_irrefl _)

end Delta

/-! ### Separation by a countable set; L2 -/

section Separated

variable {L : Type u} [LinearOrder L]

/-- **Separation lemma** (the real-embedding argument of G2 L2 and GF6 F6.3(b); adapted from the
private lemma `ALineBasic.emb_real_of_separated`, with the separation `r ≤ d < r'`). In an
Aronszajn line, a set `R` any two points `r < r'` of which are separated by some `d ∈ S` with
`r ≤ d < r'`, where `S` is countable, is countable. -/
theorem countable_of_separated (hL : Order.IsAronszajnLine L) {S : Set L} (hS : S.Countable)
    {R : Set L} (hsep : ∀ r ∈ R, ∀ r' ∈ R, r < r' → ∃ d ∈ S, r ≤ d ∧ d < r') : R.Countable := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hS
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hw : Summable w := summable_geometric_two
  let T : L → Set ℕ := fun r ↦ {n | ∃ d : S, e d = n ∧ (d : L) < r}
  let φ : L → ℝ := fun r ↦ ∑' n, (T r).indicator w n
  have hsum : ∀ r, Summable ((T r).indicator w) := fun r ↦ hw.indicator _
  have hmono : StrictMono (fun r : R ↦ φ r) := by
    intro r r' hrr'
    obtain ⟨d, hd, h1, h2⟩ := hsep r.1 r.2 r'.1 r'.2 hrr'
    refine Summable.tsum_lt_tsum (i := e ⟨d, hd⟩) (fun n ↦ ?_) ?_ (hsum _) (hsum _)
    · by_cases hn : n ∈ T r
      · have hn' : n ∈ T r' := by
          obtain ⟨d', hd'1, hd'2⟩ := hn
          exact ⟨d', hd'1, hd'2.trans hrr'⟩
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn']
      · rw [Set.indicator_of_notMem hn]
        exact Set.indicator_nonneg (fun n _ ↦ by positivity) n
    · have hn : e ⟨d, hd⟩ ∉ T r := by
        rintro ⟨d', hd'1, hd'2⟩
        have := he hd'1
        subst this
        exact absurd h1 (not_le.mpr hd'2)
      have hn' : e ⟨d, hd⟩ ∈ T r' := ⟨⟨d, hd⟩, rfl, h2⟩
      rw [Set.indicator_of_notMem hn, Set.indicator_of_mem hn']
      positivity
  exact IsAronszajnLine.countable_of_orderEmbedding_real hL R
    ⟨OrderEmbedding.ofStrictMono _ hmono⟩

/-- The cut relation of a set `Z` (GF6 F6.3): `x ≈_Z y` iff no `z ∈ Z` separates them. -/
def cutSetoid (Z : Set L) : Setoid L where
  r x y := ∀ z ∈ Z, z < x ↔ z < y
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h z hz ↦ (h z hz).symm,
    fun h1 h2 z hz ↦ (h1 z hz).trans (h2 z hz)⟩

theorem cutSetoid_r {Z : Set L} {x y : L} : (cutSetoid Z) x y ↔ ∀ z ∈ Z, z < x ↔ z < y :=
  Iff.rfl

/-- If the representatives of a setoid are pairwise separated by points of a countable set, the
quotient is countable. -/
theorem countable_quotient_of_separated (hL : Order.IsAronszajnLine L) (s : Setoid L)
    {S : Set L} (hS : S.Countable)
    (hsep : ∀ x y : L, x < y → ¬ s x y → ∃ d ∈ S, x ≤ d ∧ d < y) : Countable (Quotient s) := by
  have hR : (Set.range (fun K : Quotient s ↦ K.out)).Countable := by
    refine countable_of_separated hL hS ?_
    rintro _ ⟨K, rfl⟩ _ ⟨K', rfl⟩ hlt
    refine hsep _ _ hlt fun h ↦ ?_
    have : K = K' := by
      rw [← Quotient.out_eq K, ← Quotient.out_eq K']
      exact Quotient.sound h
    subst this
    exact lt_irrefl _ hlt
  have : Countable (Set.range (fun K : Quotient s ↦ K.out)) := hR.to_subtype
  exact Function.Injective.countable (f := fun K : Quotient s ↦
    (⟨K.out, K, rfl⟩ : Set.range (fun K : Quotient s ↦ K.out)))
    fun K K' h ↦ by
      have : K.out = K'.out := congrArg Subtype.val h
      rw [← Quotient.out_eq K, ← Quotient.out_eq K', this]

/-- **F6.3(b)**: the cuts of a countable set `Z` in an Aronszajn line are countably many. -/
theorem countable_quotient_cut (hL : Order.IsAronszajnLine L) {Z : Set L} (hZ : Z.Countable) :
    Countable (Quotient (cutSetoid Z)) := by
  refine countable_quotient_of_separated hL _ hZ fun x y hxy hn ↦ ?_
  rw [cutSetoid_r] at hn
  push Not at hn
  obtain ⟨z, hz, hzx⟩ := hn
  rcases hzx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (h1.trans hxy) (not_lt.mpr h2)
  · exact ⟨z, hz, h1, h2⟩

/-- **L2**: for every `γ`, an Aronszajn line has countably many `~_γ`-classes. -/
theorem countable_quotient_sim (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (γ : Omega1.{u}) : Countable (Quotient (simSetoid ι γ)) := by
  refine countable_quotient_of_separated hL _ ((Omega1.countable_Iio γ).preimage ι.injective)
    fun x y hxy hn ↦ ?_
  rw [simSetoid_r, sim_iff_of_le hxy.le] at hn
  push Not at hn
  obtain ⟨z, h1, h2, h3⟩ := hn
  exact ⟨z, h3, h1, h2⟩

end Separated

/-! ### L3 and L4 -/

section Bounds

variable {L : Type u} [LinearOrder L]

/-- An Aronszajn line has no copy of `ω₁` (in its own universe). -/
theorem not_emb_omega1 (hL : Order.IsAronszajnLine L) : ¬ Emb Omega1.{u} L := fun ⟨f⟩ ↦
  ((isAronszajnLine_iff_forall_countable.{u, u}.mp hL).2.1).false f

/-- An Aronszajn line has no copy of `ω₁*` (in its own universe). -/
theorem not_emb_omega1_dual (hL : Order.IsAronszajnLine L) : ¬ Emb (Omega1.{u})ᵒᵈ L :=
  fun ⟨f⟩ ↦ ((isAronszajnLine_iff_forall_countable.{u, u}.mp hL).2.2.1).false f

/-- **L3**: every subset of an Aronszajn line has a countable cofinal subset. -/
theorem exists_countable_cofinal' (hL : Order.IsAronszajnLine L) (S : Set L) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t :=
  exists_countable_cofinal (not_emb_omega1 hL) S

/-- **L3**: every subset of an Aronszajn line has a countable coinitial subset. -/
theorem exists_countable_coinitial' (hL : Order.IsAronszajnLine L) (S : Set L) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, t ≤ s :=
  exists_countable_coinitial (not_emb_omega1_dual hL) S

/-- **L4** (Fact 2.2): for every `x`, the values `Δ(x,y)`, `y ≠ x`, form a countable set; hence
`h_L(x) = sup {Δ(x,y) + 1} < ω₁`. -/
theorem countable_deltaA_image (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u}) (x : L) :
    {δ | ∃ y, y ≠ x ∧ deltaA ι x y = δ}.Countable := by
  obtain ⟨C, hCS, hC, hcof⟩ := exists_countable_cofinal' hL (Iio x)
  refine ((Omega1.countable_Iic (ι x)).union
    (hC.biUnion fun c _ ↦ Omega1.countable_Iic (deltaA ι c x))).mono ?_
  rintro _ ⟨y, hyx, rfl⟩
  rcases lt_or_gt_of_ne hyx with hlt | hlt
  · obtain ⟨c, hcC, hyc⟩ := hcof y hlt
    refine Or.inr (mem_biUnion hcC ?_)
    rw [mem_Iic, deltaA_symm]
    exact deltaA_le_deltaA hyc (hCS hcC) le_rfl
  · exact Or.inl (deltaA_le_ind_left hlt)

/-- Consequence of **L4**: a bound `h(x)` with `Δ(x,y) < h(x)` for all `y ≠ x`. -/
theorem exists_deltaA_bound (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u}) (x : L) :
    ∃ b : Omega1.{u}, ∀ y, y ≠ x → deltaA ι x y < b := by
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable (countable_deltaA_image hL ι x)
  exact ⟨b, fun y hy ↦ hb _ ⟨y, hy, rfl⟩⟩

end Bounds

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
