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

/-!
# G2 E1: the `Δ` calculus (G2 §1.4, §3.1 L1, L3, L4, L5)

Throughout, `L` is a linear order with an enumeration `ι : L ≃ ω₁`, and `Δ = deltaA ι` (shared
definition, blueprint F2): `Δ(x,y) = min {‖z‖ : min(x,y) ≤ z < max(x,y)}`.

* `Sim ι γ x y` is `x ~_γ y` of G2 §1.4: no point of index `< γ` lies in `[min(x,y), max(x,y))`.
  It is an equivalence relation with convex classes (L1(f): `Sim.trans`, `Sim.of_between`,
  `Sim.lt_iff_lt`), and `Sim ι γ x y ↔ γ ≤ Δ(x,y)` for `x ≠ y` (`sim_iff`).
* L1 (a)–(e): `deltaA_le_index_min`, `deltaA_trans_eq`, `deltaA_anti`, `min_le_deltaA`,
  `deltaA_eq_of_lt`, `deltaA_eq_and_lt_iff_of_lt`.
* L3 (countable cofinality, D6): `exists_countable_cofinal'`, `exists_countable_coinitial'`.
* L4 (Fact 2.2): `exists_hBound`; `IsHClosed ι ε` (`ε` is `h_L`-closed); L5:
  `IsHClosed.eq_of_sim`, `IsHClosed.le_index_of_le_deltaA`, `IsHClosed.sim_iff_mem_component`.
* `pick ι S β`: a point of `S` of index `≥ β` when there is one (used for `w±` and `χ` of G2 §3.3),
  and `exists_index_ge`: an uncountable set has points of arbitrarily large index.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set

section Sim

variable {L : Type u} [LinearOrder L] (ι : L ≃ Omega1.{u})

/-- `x ~_γ y` (G2 §1.4): every point of `[min(x,y), max(x,y))` has index `≥ γ`. For `x ≠ y` this
is `γ ≤ Δ(x,y)` (`sim_iff`); `x ~_γ x` always holds. -/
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

/-- `[min(x,z), max(x,z)) ⊆ [min(x,y), max(x,y)) ∪ [min(y,z), max(y,z))`. -/
theorem mem_Ico_or_mem_Ico {x y z w : L} (h1 : min x z ≤ w) (h2 : w < max x z) :
    (min x y ≤ w ∧ w < max x y) ∨ (min y z ≤ w ∧ w < max y z) := by
  simp only [min_le_iff, lt_max_iff] at *
  rcases lt_or_ge w y with hwy | hyw
  · rcases h1 with h | h
    · exact Or.inl ⟨Or.inl h, Or.inr hwy⟩
    · exact Or.inr ⟨Or.inr h, Or.inl hwy⟩
  · rcases h2 with h | h
    · exact Or.inl ⟨Or.inr hyw, Or.inl h⟩
    · exact Or.inr ⟨Or.inl hyw, Or.inr h⟩

/-- `~_γ` is transitive (G2 L1(f)). -/
theorem Sim.trans {γ : Omega1.{u}} {x y z : L} (h1 : Sim ι γ x y) (h2 : Sim ι γ y z) :
    Sim ι γ x z := by
  intro w hw1 hw2
  rcases mem_Ico_or_mem_Ico (y := y) hw1 hw2 with h | h
  · exact h1 w h.1 h.2
  · exact h2 w h.1 h.2

/-- `~_γ` is an equivalence relation (G2 L1(f)). -/
theorem sim_equivalence (γ : Omega1.{u}) : Equivalence (Sim ι γ) :=
  ⟨sim_refl γ, Sim.symm, Sim.trans⟩

/-- `~_{γ'}` refines `~_γ` for `γ ≤ γ'` (G2 L1(f)). -/
theorem Sim.mono {γ γ' : Omega1.{u}} {x y : L} (h : Sim ι γ' x y) (hγ : γ ≤ γ') :
    Sim ι γ x y := fun z h1 h2 ↦ hγ.trans (h z h1 h2)

/-- `~_γ`-classes are convex (G2 L1(f)). -/
theorem Sim.of_between {γ : Omega1.{u}} {x y z : L} (h : Sim ι γ x z) (hxy : x ≤ y)
    (hyz : y ≤ z) : Sim ι γ x y ∧ Sim ι γ y z := by
  have hxz : x ≤ z := hxy.trans hyz
  constructor
  · intro w h1 h2
    rw [min_eq_left hxy] at h1
    rw [max_eq_right hxy] at h2
    exact h w (by rw [min_eq_left hxz]; exact h1) (by rw [max_eq_right hxz]; exact h2.trans_le hyz)
  · intro w h1 h2
    rw [min_eq_left hyz] at h1
    rw [max_eq_right hyz] at h2
    exact h w (by rw [min_eq_left hxz]; exact hxy.trans h1) (by rw [max_eq_right hxz]; exact h2)

/-- If `x ~_γ x'` and `x ≁_γ y`, then `y` lies on the same side of `x` and `x'` (G2 L1(e),(f)). -/
theorem Sim.lt_iff_lt {γ : Omega1.{u}} {x x' y : L} (h : Sim ι γ x x') (hy : ¬ Sim ι γ x y) :
    x < y ↔ x' < y := by
  constructor
  · intro hxy
    by_contra hc
    push Not at hc
    exact hy (h.of_between hxy.le hc).1
  · intro hxy
    by_contra hc
    push Not at hc
    exact hy (h.symm.of_between hxy.le hc).2.symm

omit [LinearOrder L] in
/-- The set of points of index `< γ` is countable. -/
theorem countable_index_lt (ι : L ≃ Omega1.{u}) (γ : Omega1.{u}) : {z | ι z < γ}.Countable :=
  (Omega1.countable_Iio γ).preimage ι.injective

end Sim

/-! ### `Δ` and `~_γ` -/

section Delta

variable {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}}

theorem deltaA_self (x : L) : deltaA ι x x = ⊥ := by
  simp [deltaA, sInf]

theorem nonempty_image_Ico {x y : L} (hxy : x ≠ y) :
    (ι '' Ico (min x y) (max x y)).Nonempty :=
  ⟨ι (min x y), mem_image_of_mem ι ⟨le_rfl, min_lt_max.mpr hxy⟩⟩

/-- For `x ≠ y`: `x ~_γ y ↔ γ ≤ Δ(x,y)` (G2 §1.4). -/
theorem sim_iff {γ : Omega1.{u}} {x y : L} (hxy : x ≠ y) : Sim ι γ x y ↔ γ ≤ deltaA ι x y := by
  rw [deltaA, le_csInf_iff (OrderBot.bddBelow _) (nonempty_image_Ico hxy), forall_mem_image]
  exact ⟨fun h z hz ↦ h z hz.1 hz.2, fun h z h1 h2 ↦ h ⟨h1, h2⟩⟩

theorem sim_iff_eq_or {γ : Omega1.{u}} {x y : L} : Sim ι γ x y ↔ x = y ∨ γ ≤ deltaA ι x y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ sim_refl γ x⟩
  · rw [sim_iff hxy]
    simp [hxy]

/-- For `x ≠ y`: `Δ(x,y) < γ` iff some point of `[min(x,y), max(x,y))` has index `< γ`. -/
theorem deltaA_lt_iff {γ : Omega1.{u}} {x y : L} (hxy : x ≠ y) :
    deltaA ι x y < γ ↔ ∃ z, min x y ≤ z ∧ z < max x y ∧ ι z < γ := by
  rw [← not_le, ← sim_iff hxy, Sim]
  push Not
  rfl

theorem le_deltaA_of_sim {γ : Omega1.{u}} {x y : L} (hxy : x ≠ y) (h : Sim ι γ x y) :
    γ ≤ deltaA ι x y :=
  (sim_iff hxy).mp h

theorem sim_of_le_deltaA {γ : Omega1.{u}} {x y : L} (h : γ ≤ deltaA ι x y) : Sim ι γ x y := by
  by_cases hxy : x = y
  · subst hxy
    exact sim_refl γ x
  · exact (sim_iff hxy).mpr h

/-- `Δ(x,y) ≤ ‖z‖` for `z ∈ [x, y)`, `x < y`. -/
theorem deltaA_le_index {x y z : L} (hxz : x ≤ z) (hzy : z < y) : deltaA ι x y ≤ ι z := by
  have hxy : x ≤ y := hxz.trans hzy.le
  exact deltaA_le ι (by rw [min_eq_left hxy, max_eq_right hxy]; exact ⟨hxz, hzy⟩)

/-- **L1(a)**: `Δ(x,y) ≤ ‖min(x,y)‖`. -/
theorem deltaA_le_index_min {x y : L} (hxy : x ≠ y) : deltaA ι x y ≤ ι (min x y) :=
  deltaA_le ι ⟨le_rfl, min_lt_max.mpr hxy⟩

theorem deltaA_le_left {x y : L} (hxy : x < y) : deltaA ι x y ≤ ι x :=
  deltaA_le_index le_rfl hxy

theorem deltaA_le_right {x y : L} (hxy : y < x) : deltaA ι x y ≤ ι y := by
  rw [deltaA_comm]
  exact deltaA_le_left hxy

/-- **L1(c)** (Moore Fact 2.1): `x ≤ x' < y' ≤ y` implies `Δ(x,y) ≤ Δ(x',y')`. -/
theorem deltaA_anti {x x' y y' : L} (h1 : x ≤ x') (h2 : x' < y') (h3 : y' ≤ y) :
    deltaA ι x y ≤ deltaA ι x' y' := by
  obtain ⟨z, hz, hzeq⟩ := deltaA_mem ι h2.ne
  rw [min_eq_left h2.le, max_eq_right h2.le] at hz
  rw [← hzeq]
  exact deltaA_le_index (h1.trans hz.1) (hz.2.trans_le h3)

/-- **L1(d)**, inequality: `Δ(x,z) ≥ min(Δ(x,y), Δ(y,z))` (ultrametric inequality). -/
theorem min_le_deltaA {x z : L} (y : L) (hxz : x ≠ z) :
    min (deltaA ι x y) (deltaA ι y z) ≤ deltaA ι x z :=
  le_deltaA_of_sim hxz ((sim_of_le_deltaA (min_le_left _ _)).trans
    (sim_of_le_deltaA (min_le_right _ _)))

/-- **L1(b)**: if `x < y < z` then `Δ(x,z) = min(Δ(x,y), Δ(y,z))`. -/
theorem deltaA_trans_eq {x y z : L} (hxy : x < y) (hyz : y < z) :
    deltaA ι x z = min (deltaA ι x y) (deltaA ι y z) :=
  le_antisymm (le_min (deltaA_anti le_rfl hxy hyz.le) (deltaA_anti hxy.le hyz le_rfl))
    (min_le_deltaA y (hxy.trans hyz).ne)

/-- **L1(d)**, equality case: if `Δ(x,y) < Δ(y,z)` (and `x ≠ y`) then `Δ(x,z) = Δ(x,y)`. -/
theorem deltaA_eq_of_lt {x y z : L} (hxy : x ≠ y) (h : deltaA ι x y < deltaA ι y z) :
    deltaA ι x z = deltaA ι x y := by
  have hxz : x ≠ z := by
    rintro rfl
    rw [deltaA_comm] at h
    exact lt_irrefl _ h
  refine le_antisymm ?_ ((min_eq_left h.le).symm.le.trans (min_le_deltaA y hxz))
  by_contra hc
  push Not at hc
  have := min_le_deltaA (ι := ι) z hxy
  rw [deltaA_comm ι z y] at this
  exact absurd this (not_le.mpr (lt_min hc h))

/-- **L1(e)**: if `x ≠ y` and `Δ(x,y) < Δ(x,x')`, then `Δ(x',y) = Δ(x,y)` and `y` lies on the
same side of `x` and of `x'`. -/
theorem deltaA_eq_and_lt_iff_of_lt {x x' y : L} (hxy : x ≠ y)
    (h : deltaA ι x y < deltaA ι x x') :
    deltaA ι x' y = deltaA ι x y ∧ (x < y ↔ x' < y) := by
  have hxx' : x ≠ x' := by
    rintro rfl
    rw [deltaA_self] at h
    exact not_lt_bot h
  refine ⟨?_, ?_⟩
  · have h' : deltaA ι y x < deltaA ι x x' := by rwa [deltaA_comm]
    rw [deltaA_comm ι x' y, deltaA_eq_of_lt (Ne.symm hxy) h', deltaA_comm]
  · have hs : Sim ι (deltaA ι x x') x x' := sim_of_le_deltaA le_rfl
    have hns : ¬ Sim ι (deltaA ι x x') x y := fun hs' ↦
      absurd (le_deltaA_of_sim hxy hs') (not_le.mpr h)
    exact hs.lt_iff_lt hns

end Delta

/-! ### L3: countable cofinal and coinitial subsets (G2 D6) -/

section Cofinal

variable {L : Type u} [LinearOrder L]

/-- **L3**: in a line without a copy of `ω₁`, every subset has a countable cofinal subset
(`exists_countable_cofinal`). -/
theorem exists_countable_cofinal' (h1 : IsEmpty (Omega1.{u} ↪o L)) (S : Set L) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t :=
  exists_countable_cofinal (fun ⟨f⟩ ↦ h1.false f) S

/-- **L3**: in a line without a copy of `ω₁*`, every subset has a countable coinitial subset
(`exists_countable_coinitial`). -/
theorem exists_countable_coinitial' (h1 : IsEmpty (Omega1.{u}ᵒᵈ ↪o L)) (S : Set L) :
    ∃ T ⊆ S, T.Countable ∧ ∀ s ∈ S, ∃ t ∈ T, t ≤ s :=
  exists_countable_coinitial (fun ⟨f⟩ ↦ h1.false f) S

/-- An Aronszajn line has no copy of `ω₁` (in universe `u`). -/
theorem isEmpty_omega1_of_isAronszajnLine (hL : Order.IsAronszajnLine L) :
    IsEmpty (Omega1.{u} ↪o L) :=
  (isAronszajnLine_iff_forall_countable.{u, u}.mp hL).2.1

/-- An Aronszajn line has no copy of `ω₁*` (in universe `u`). -/
theorem isEmpty_omega1_dual_of_isAronszajnLine (hL : Order.IsAronszajnLine L) :
    IsEmpty (Omega1.{u}ᵒᵈ ↪o L) :=
  (isAronszajnLine_iff_forall_countable.{u, u}.mp hL).2.2.1

end Cofinal

/-! ### L4 (Fact 2.2) and L5 -/

section HClosed

variable {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}}

/-- **L4 (Moore Fact 2.2)**: in a line without a copy of `ω₁`, for every `x` the values `Δ(x,y)`
(`y ≠ x`) are bounded below `ω₁`. -/
theorem exists_hBound (h1 : IsEmpty (Omega1.{u} ↪o L)) (x : L) :
    ∃ b, ∀ y, y ≠ x → deltaA ι x y < b := by
  obtain ⟨C, hCsub, hCc, hCcof⟩ := exists_countable_cofinal' h1 (Iio x)
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable
    ((hCc.image fun c ↦ deltaA ι c x).insert (ι x))
  refine ⟨b, fun y hyx ↦ ?_⟩
  rcases lt_or_gt_of_ne hyx with hyx' | hxy
  · obtain ⟨c, hc, hyc⟩ := hCcof y hyx'
    have hcx : c < x := hCsub hc
    rw [deltaA_comm]
    exact (deltaA_anti hyc hcx le_rfl).trans_lt
      (hb _ (mem_insert_of_mem _ (mem_image_of_mem _ hc)))
  · exact (deltaA_le_left hxy).trans_lt (hb _ (mem_insert _ _))

/-- `ε` is **`h_L`-closed** (G2 L4): every `x` of index `< ε` has all its `Δ`-values `< ε`. -/
def IsHClosed (ι : L ≃ Omega1.{u}) (ε : Omega1.{u}) : Prop :=
  ∀ x y, x ≠ y → ι x < ε → deltaA ι x y < ε

/-- **L4**, consequence: at an `h_L`-closed `ε`, `Δ(x,y) ≥ ε` forces `‖x‖, ‖y‖ ≥ ε`. -/
theorem IsHClosed.le_index_of_le_deltaA {ε : Omega1.{u}} (hε : IsHClosed ι ε) {x y : L}
    (hxy : x ≠ y) (h : ε ≤ deltaA ι x y) : ε ≤ ι x ∧ ε ≤ ι y := by
  refine ⟨not_lt.mp fun hx ↦ absurd (hε x y hxy hx) (not_lt.mpr h), not_lt.mp fun hy ↦ ?_⟩
  rw [deltaA_comm] at h
  exact absurd (hε y x (Ne.symm hxy) hy) (not_lt.mpr h)

/-- **L5(a)**: at an `h_L`-closed `ε`, the class of a point of index `< ε` is a singleton. -/
theorem IsHClosed.eq_of_sim {ε : Omega1.{u}} (hε : IsHClosed ι ε) {x y : L} (hx : ι x < ε)
    (h : Sim ι ε x y) : x = y := by
  by_contra hxy
  exact absurd (hε x y hxy hx) (not_lt.mpr (le_deltaA_of_sim hxy h))

/-- **L5(b)**: at an `h_L`-closed `ε`, for `‖x‖ ≥ ε` the class `[x]_ε` is the convex component of
`x` in `L ∖ L_{<ε}`. -/
theorem IsHClosed.sim_iff_mem_component {ε : Omega1.{u}} (hε : IsHClosed ι ε) {x y : L}
    (hx : ε ≤ ι x) : Sim ι ε x y ↔ y ∈ ordConnectedComponent {z | ι z < ε}ᶜ x := by
  rw [mem_ordConnectedComponent, uIcc]
  constructor
  · intro h z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    by_cases hxy : x = y
    · subst hxy
      simp only [min_self, max_self, Icc_self, mem_singleton_iff] at hz
      exact hz ▸ hx
    rcases hz.2.lt_or_eq with hz2 | hz2
    · exact h z hz.1 hz2
    · have hy := (hε.le_index_of_le_deltaA hxy (le_deltaA_of_sim hxy h)).2
      rw [hz2]
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle]; exact hy
      · rw [max_eq_left hle]; exact hx
  · intro h z h1 h2
    have := h ⟨h1, h2.le⟩
    simpa using this

end HClosed

/-! ### Points of large index -/

section Pick

variable {L : Type u} (ι : L ≃ Omega1.{u})

/-- An uncountable set has points of every index bound (G2 §3.3, `w±`, `χ`; uncountable minus
countable). -/
theorem exists_index_ge {S : Set L} (hS : ¬ S.Countable) (β : Omega1.{u}) :
    ∃ w ∈ S, β ≤ ι w := by
  by_contra hc
  push Not at hc
  exact hS ((countable_index_lt ι β).mono fun w hw ↦ hc w hw)

open Classical in
/-- `pick ι S β`: a point of `S` of index `≥ β` if there is one, and `ι⁻¹ β` otherwise (G2 §3.3:
`w±(γ,ζ,β)` and `χ(μ̂,ζ̂,β)` are `pick` applied to the relevant sets). -/
noncomputable def pick (S : Set L) (β : Omega1.{u}) : L :=
  if h : ∃ w ∈ S, β ≤ ι w then h.choose else ι.symm β

variable {ι}

theorem pick_spec {S : Set L} {β : Omega1.{u}} (h : ∃ w ∈ S, β ≤ ι w) :
    pick ι S β ∈ S ∧ β ≤ ι (pick ι S β) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

end Pick

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
