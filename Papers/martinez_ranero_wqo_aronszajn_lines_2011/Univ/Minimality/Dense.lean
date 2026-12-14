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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Promise

/-!
# Prop DENS (GF6 §3.6.3; G2 Lemma 3.5 for the club `E`)

Let `E` be a club of admissible promises (`IsGood`, Lemma W), `D` ℵ₁-dense with non-stationarity
filtration `Dfil`, and `q` a finite order-preserving partial map `A ⇀ D` respecting every `ε ∈ E`.
For `a ∉ dom q` we find `d` such that `q ∪ {(a,d)}` is again order preserving and respects `E`
(`exists_extension`).

GF6 §3.6.3 derives this from G2 Lemma 3.5 applied to a finite set `c ⊆ E` that brackets the relevant
ordinals by `max (E ∩ [0,u])` and `next_E(u)`. We run G2's argument directly with the club `E`:
* the level `cl_c(u)` becomes the `E`-level of `u` (`SameLevel E`, GF6 (RE));
* `ε_k` (the largest element of `c` below `u`) becomes `botE E u = sup (E ∩ [0,u])`, and `ε_{k+1}`
  becomes `next_E(u)`. The bracketing `bot_E(u) ≤ v < next_E(u) ⟹ v has the level of u`
  (`sameLevel_of_botE_le`) is the one of GF6 §3.6.3;
* there is no formal top `ω₁`, so Case IV.1 of G2 does not occur;
* the witnesses `w±` (W-vi) are replaced by two applications of (W-iii) and `χ` (W-vii), and `Lo_D`
  by (W-iii) at `γ = 0`.

Cases (G2 §3.5 Step 3): `exists_left` (Case II, the left neighbour of `a` is missing or lies lower),
`exists_right` (Case III), `exists_middle` (Case IV); Case I is immediate. Step 1 (reduction to the
neighbours) is `step_left`, `step_right`, `orderCond_insert`, `respects_insert`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

/-! ### Levels relative to `E` -/

section Levels

variable {E : Set Omega1.{u}}

/-- `ξ` and `η` have the same `E`-level: no point of `E` separates them (GF6 §1.1 (RE)). -/
def SameLevel (E : Set Omega1.{u}) (ξ η : Omega1.{u}) : Prop := ∀ ε ∈ E, ξ < ε ↔ η < ε

theorem SameLevel.refl (ξ : Omega1.{u}) : SameLevel E ξ ξ := fun _ _ ↦ Iff.rfl

theorem SameLevel.symm {ξ η : Omega1.{u}} (h : SameLevel E ξ η) : SameLevel E η ξ :=
  fun ε hε ↦ (h ε hε).symm

theorem SameLevel.trans {ξ η ζ : Omega1.{u}} (h1 : SameLevel E ξ η) (h2 : SameLevel E η ζ) :
    SameLevel E ξ ζ := fun ε hε ↦ (h1 ε hε).trans (h2 ε hε)

/-- Levels commute with `min` (G2 §1.4: `cl` is monotone). -/
theorem SameLevel.min {ξ η ξ' η' : Omega1.{u}} (h : SameLevel E ξ η) (h' : SameLevel E ξ' η') :
    SameLevel E (min ξ ξ') (min η η') := fun ε hε ↦ by
  rw [min_lt_iff, min_lt_iff, h ε hε, h' ε hε]

/-- Two ordinals either have the same `E`-level, or a point of `E` separates them. -/
theorem sameLevel_or (ξ η : Omega1.{u}) :
    SameLevel E ξ η ∨ (∃ ε ∈ E, ξ < ε ∧ ε ≤ η) ∨ (∃ ε ∈ E, η < ε ∧ ε ≤ ξ) := by
  by_cases h1 : ∃ ε ∈ E, ξ < ε ∧ ε ≤ η
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∃ ε ∈ E, η < ε ∧ ε ≤ ξ
  · exact Or.inr (Or.inr h2)
  refine Or.inl fun ε hε ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h'
    exact h1 ⟨ε, hε, h, not_lt.mp h'⟩
  · by_contra h'
    exact h2 ⟨ε, hε, h, not_lt.mp h'⟩

/-- `botE E ξ = sup (E ∩ [0,ξ])`: the largest element of `E` below `ξ` when `E` is closed and
`E ∩ [0,ξ] ≠ ∅` (`botE_mem`), and `⊥` otherwise (GF6 §3.6.3, `ε0`). -/
noncomputable def botE (E : Set Omega1.{u}) (ξ : Omega1.{u}) : Omega1.{u} := sSup (E ∩ Iic ξ)

theorem bddAbove_inter_Iic (E : Set Omega1.{u}) (ξ : Omega1.{u}) : BddAbove (E ∩ Iic ξ) :=
  ⟨ξ, fun _ h ↦ h.2⟩

theorem botE_le (E : Set Omega1.{u}) (ξ : Omega1.{u}) : botE E ξ ≤ ξ :=
  csSup_le' fun _ h ↦ h.2

theorem le_botE {ε ξ : Omega1.{u}} (hε : ε ∈ E) (h : ε ≤ ξ) : ε ≤ botE E ξ :=
  le_csSup (bddAbove_inter_Iic E ξ) ⟨hε, h⟩

theorem botE_mem (hE : IsClub E) {ξ : Omega1.{u}} (h : (E ∩ Iic ξ).Nonempty) : botE E ξ ∈ E :=
  hE.dirSupClosed inter_subset_left h (DirectedOn.of_linearOrder _)
    (isLUB_csSup h (bddAbove_inter_Iic E ξ))

theorem botE_eq_bot {ξ : Omega1.{u}} (h : ¬ (E ∩ Iic ξ).Nonempty) : botE E ξ = ⊥ := by
  rw [not_nonempty_iff_eq_empty] at h
  rw [botE, h, csSup_empty]

theorem botE_lt_nextE (hE : IsCofinal E) (ξ : Omega1.{u}) : botE E ξ < nextE E ξ :=
  (botE_le E ξ).trans_lt (lt_nextE hE ξ)

/-- `ξ ≤ η < next_E(ξ)` implies that `η` has the `E`-level of `ξ`. -/
theorem sameLevel_of_le_of_lt_nextE {ξ η : Omega1.{u}} (h1 : ξ ≤ η) (h2 : η < nextE E ξ) :
    SameLevel E η ξ := fun _ hε ↦
  ⟨fun h ↦ h1.trans_lt h, fun h ↦ h2.trans_le (nextE_le hε h)⟩

/-- **Bracketing** (GF6 §3.6.3): `bot_E(ξ) ≤ η < next_E(ξ)` implies that `η` has the `E`-level
of `ξ`. -/
theorem sameLevel_of_botE_le {ξ η : Omega1.{u}} (h1 : botE E ξ ≤ η) (h2 : η < nextE E ξ) :
    SameLevel E η ξ := fun _ hε ↦
  ⟨fun h ↦ not_le.mp fun hεξ ↦ absurd ((le_botE hε hεξ).trans h1) (not_le.mpr h),
   fun h ↦ h2.trans_le (nextE_le hε h)⟩

end Levels

/-! ### The order condition and respect for `E` -/

section Cond

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- The order condition (O) of GF6 §3.6.1: `x < x' ↔ y < y'` for `(x,y), (x',y') ∈ q`, so `q` is
the graph of an order isomorphism between finite sets. -/
def OrderCond (q : Finset (A × D)) : Prop := ∀ p ∈ q, ∀ p' ∈ q, p.1 < p'.1 ↔ p.2 < p'.2

theorem OrderCond.eq_of_eq {q : Finset (A × D)} (hO : OrderCond q) {p p' : A × D} (hp : p ∈ q)
    (hp' : p' ∈ q) (h : p.1 = p'.1) : p.2 = p'.2 := by
  have h1 : ¬ p.2 < p'.2 := fun h' ↦ absurd ((hO p hp p' hp').mpr h') (by rw [h]; exact lt_irrefl _)
  have h2 : ¬ p'.2 < p.2 := fun h' ↦ absurd ((hO p' hp' p hp).mpr h') (by rw [h]; exact lt_irrefl _)
  exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

theorem OrderCond.le_of_le {q : Finset (A × D)} (hO : OrderCond q) {p p' : A × D} (hp : p ∈ q)
    (hp' : p' ∈ q) (h : p.1 ≤ p'.1) : p.2 ≤ p'.2 := by
  rcases h.lt_or_eq with h | h
  · exact ((hO p hp p' hp').mp h).le
  · exact (hO.eq_of_eq hp hp' h).le

theorem OrderCond.mono {q q' : Finset (A × D)} (hO : OrderCond q') (h : q ⊆ q') : OrderCond q :=
  fun p hp p' hp' ↦ hO p (h hp) p' (h hp')

variable {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {E : Set Omega1.{u}}

theorem Respects.mono {q q' : Finset (A × D)} {ε : Omega1.{u}} (hR : Respects ιA ιD q' ε)
    (h : q ⊆ q') : Respects ιA ιD q ε :=
  ⟨fun p hp ↦ hR.1 p (h hp), fun p hp p' hp' hne ↦ hR.2 p (h hp) p' (h hp') hne⟩

/-- Respecting every `ε ∈ E` is (R1E) + (R2E) (GF6 §3.6.1, via (RE)). -/
theorem respects_iff_sameLevel {q : Finset (A × D)} :
    (∀ ε ∈ E, Respects ιA ιD q ε) ↔ (∀ p ∈ q, SameLevel E (ιA p.1) (ιD p.2)) ∧
      ∀ p ∈ q, ∀ p' ∈ q, p.1 ≠ p'.1 →
        SameLevel E (deltaA ιA p.1 p'.1) (deltaA ιD p.2 p'.2) :=
  ⟨fun h ↦ ⟨fun p hp ε hε ↦ (h ε hε).1 p hp, fun p hp p' hp' hne ε hε ↦ (h ε hε).2 p hp p' hp' hne⟩,
    fun h ε hε ↦ ⟨fun p hp ↦ h.1 p hp ε hε, fun p hp p' hp' hne ↦ h.2 p hp p' hp' hne ε hε⟩⟩

/-- **Step 1, left side** (G2 §3.5): if `d` sits correctly above the left neighbour `p0` of `a`,
it sits correctly above every point of `q` left of `a` (by L1(b)). -/
theorem step_left {q : Finset (A × D)} (hO : OrderCond q)
    (hR : ∀ p ∈ q, ∀ p' ∈ q, p.1 ≠ p'.1 → SameLevel E (deltaA ιA p.1 p'.1) (deltaA ιD p.2 p'.2))
    {a : A} {d : D} {p0 : A × D} (hp0 : p0 ∈ q) (hp0a : p0.1 < a)
    (hmax : ∀ p ∈ q, p.1 < a → p.1 ≤ p0.1) (hd : p0.2 < d)
    (hlev : SameLevel E (deltaA ιD p0.2 d) (deltaA ιA p0.1 a)) :
    ∀ p ∈ q, p.1 < a → p.2 < d ∧ SameLevel E (deltaA ιA p.1 a) (deltaA ιD p.2 d) := by
  intro p hp hpa
  rcases (hmax p hp hpa).lt_or_eq with hlt | heq
  · have h2 : p.2 < p0.2 := (hO p hp p0 hp0).mp hlt
    refine ⟨h2.trans hd, ?_⟩
    rw [deltaA_eq_min_of_lt_of_lt hlt hp0a, deltaA_eq_min_of_lt_of_lt h2 hd]
    exact (hR p hp p0 hp0 hlt.ne).min hlev.symm
  · have h2 : p.2 = p0.2 := hO.eq_of_eq hp hp0 heq
    rw [heq, h2]
    exact ⟨hd, hlev.symm⟩

/-- **Step 1, right side** (G2 §3.5). -/
theorem step_right {q : Finset (A × D)} (hO : OrderCond q)
    (hR : ∀ p ∈ q, ∀ p' ∈ q, p.1 ≠ p'.1 → SameLevel E (deltaA ιA p.1 p'.1) (deltaA ιD p.2 p'.2))
    {a : A} {d : D} {p1 : A × D} (hp1 : p1 ∈ q) (hap1 : a < p1.1)
    (hmin : ∀ p ∈ q, a < p.1 → p1.1 ≤ p.1) (hd : d < p1.2)
    (hlev : SameLevel E (deltaA ιD d p1.2) (deltaA ιA a p1.1)) :
    ∀ p ∈ q, a < p.1 → d < p.2 ∧ SameLevel E (deltaA ιA a p.1) (deltaA ιD d p.2) := by
  intro p hp hap
  rcases (hmin p hp hap).lt_or_eq with hlt | heq
  · have h2 : p1.2 < p.2 := (hO p1 hp1 p hp).mp hlt
    refine ⟨hd.trans h2, ?_⟩
    rw [deltaA_eq_min_of_lt_of_lt hap1 hlt, deltaA_eq_min_of_lt_of_lt hd h2]
    exact hlev.symm.min (hR p1 hp1 p hp hlt.ne)
  · have h2 : p1.2 = p.2 := hO.eq_of_eq hp1 hp heq
    rw [← heq, ← h2]
    exact ⟨hd, hlev.symm⟩

/-- **Step 1, order condition** (G2 §3.5 (i)). -/
theorem orderCond_insert {q : Finset (A × D)} (hO : OrderCond q) {a : A} {d : D}
    (ha : ∀ p ∈ q, p.1 ≠ a) (hL : ∀ p ∈ q, p.1 < a → p.2 < d) (hR : ∀ p ∈ q, a < p.1 → d < p.2) :
    OrderCond (insert (a, d) q) := by
  have key : ∀ p ∈ q, (p.1 < a ↔ p.2 < d) ∧ (a < p.1 ↔ d < p.2) := by
    intro p hp
    rcases lt_or_gt_of_ne (ha p hp) with h | h
    · have h' := hL p hp h
      exact ⟨iff_of_true h h', iff_of_false (not_lt.mpr h.le) (not_lt.mpr h'.le)⟩
    · have h' := hR p hp h
      exact ⟨iff_of_false (not_lt.mpr h.le) (not_lt.mpr h'.le), iff_of_true h h'⟩
  intro p hp p' hp'
  rw [Finset.mem_insert] at hp hp'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact (key p' hp').2
  · exact (key p hp).1
  · exact hO p hp p' hp'

/-- **Step 1, respect** (G2 §3.5 (ii)–(iv)). -/
theorem respects_insert {q : Finset (A × D)} (hRq : ∀ ε ∈ E, Respects ιA ιD q ε) {a : A} {d : D}
    (ha : ∀ p ∈ q, p.1 ≠ a)
    (hL : ∀ p ∈ q, p.1 < a → SameLevel E (deltaA ιA p.1 a) (deltaA ιD p.2 d))
    (hR : ∀ p ∈ q, a < p.1 → SameLevel E (deltaA ιA a p.1) (deltaA ιD d p.2))
    (hd : SameLevel E (ιA a) (ιD d)) :
    ∀ ε ∈ E, Respects ιA ιD (insert (a, d) q) ε := by
  rw [respects_iff_sameLevel] at hRq ⊢
  have key : ∀ p ∈ q, SameLevel E (deltaA ιA a p.1) (deltaA ιD d p.2) := by
    intro p hp
    rcases lt_or_gt_of_ne (ha p hp) with h | h
    · rw [deltaA_symm a, deltaA_symm d]
      exact hL p hp h
    · exact hR p hp h
  refine ⟨fun p hp ↦ ?_, fun p hp p' hp' hne ↦ ?_⟩
  · rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hd
    · exact hRq.1 p hp
  · rw [Finset.mem_insert] at hp hp'
    rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
    · exact absurd rfl hne
    · exact key p' hp'
    · rw [deltaA_symm p.1, deltaA_symm p.2]
      exact key p hp
    · exact hRq.2 p hp p' hp' hne

end Cond

/-! ### Classes at levels of `E` (G2 L5, (W-ii)) -/

section Classes

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {ιA : A ≃ Omega1.{u}}
  {ιD : D ≃ Omega1.{u}} {Dfil : Omega1.{u} → Set D}

/-- The convex-component clause of `IsNonStationary` for a filtration `Dfil` (GF6 §1.2). -/
def NoEndpoints (Dfil : Omega1.{u} → Set D) : Prop :=
  ∀ ξ x, x ∉ Dfil ξ → (¬ ∃ m, IsLeast (ordConnectedComponent (Dfil ξ)ᶜ x) m) ∧
    (¬ ∃ m, IsGreatest (ordConnectedComponent (Dfil ξ)ᶜ x) m)

/-- **G2 L5(b) with (W-ii)**: for `γ` admissible and `‖x‖ ≥ γ`, the class `[x]_γ` is the convex
component of `x` in `D ∖ D_γ`. -/
theorem IsGood.sim_iff_mem {γ : Omega1.{u}} (hγ : IsGood ιA ιD Dfil γ) {x y : D}
    (hx : γ ≤ ιD x) : Sim ιD γ y x ↔ y ∈ ordConnectedComponent (Dfil γ)ᶜ x := by
  rw [mem_ordConnectedComponent]
  constructor
  · intro h z hz
    rw [mem_compl_iff, hγ.mem_fil, not_lt]
    rcases eq_or_ne y x with rfl | hyx
    · rw [uIcc_self, mem_singleton_iff] at hz
      rw [hz]
      exact hx
    · have hy : γ ≤ ιD y := by
        by_contra hc
        exact absurd ((le_deltaA_iff hyx).mpr h)
          (not_le.mpr (hγ.deltaD_lt y (not_le.mp hc) x hyx.symm))
      rw [mem_uIcc] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h2.lt_or_eq with h2 | rfl
        · exact h z ((min_le_right y x).trans h1) (h2.trans_le (le_max_left y x))
        · exact hy
      · rcases h2.lt_or_eq with h2 | rfl
        · exact h z ((min_le_left y x).trans h1) (h2.trans_le (le_max_right y x))
        · exact hx
  · intro h z h1 h2
    have hz : z ∈ uIcc x y := by
      rw [mem_uIcc]
      rcases le_total x y with hxy | hxy
      · rw [min_eq_right hxy] at h1
        rw [max_eq_left hxy] at h2
        exact Or.inl ⟨h1, h2.le⟩
      · rw [min_eq_left hxy] at h1
        rw [max_eq_right hxy] at h2
        exact Or.inr ⟨h1, h2.le⟩
    have := h hz
    rw [mem_compl_iff, hγ.mem_fil, not_lt] at this
    exact this

/-- (W-ii): a `~_γ`-class of a point of index `≥ γ` has no least element. -/
theorem IsGood.exists_sim_lt {γ : Omega1.{u}} (hγ : IsGood ιA ιD Dfil γ) (hne : NoEndpoints Dfil)
    {x y : D} (hx : γ ≤ ιD x) (hy : Sim ιD γ y x) : ∃ y', Sim ιD γ y' x ∧ y' < y := by
  have hxD : x ∉ Dfil γ := by rw [hγ.mem_fil, not_lt]; exact hx
  by_contra hc
  push Not at hc
  exact (hne γ x hxD).1 ⟨y, (hγ.sim_iff_mem hx).mp hy,
    fun y' hy' ↦ hc y' ((hγ.sim_iff_mem hx).mpr hy')⟩

/-- (W-ii): a `~_γ`-class of a point of index `≥ γ` has no greatest element. -/
theorem IsGood.exists_sim_gt {γ : Omega1.{u}} (hγ : IsGood ιA ιD Dfil γ) (hne : NoEndpoints Dfil)
    {x y : D} (hx : γ ≤ ιD x) (hy : Sim ιD γ y x) : ∃ y', Sim ιD γ y' x ∧ y < y' := by
  have hxD : x ∉ Dfil γ := by rw [hγ.mem_fil, not_lt]; exact hx
  by_contra hc
  push Not at hc
  exact (hne γ x hxD).2 ⟨y, (hγ.sim_iff_mem hx).mp hy,
    fun y' hy' ↦ hc y' ((hγ.sim_iff_mem hx).mpr hy')⟩

variable {E : Set Omega1.{u}}

/-- The class `[x]_{bot_E(δ)}` has no least element (by (W-ii) if `E ∩ [0,δ] ≠ ∅`, and trivially
otherwise, `~_0` being the total relation). -/
theorem exists_sim_lt_botE [NoMinOrder D] (hE : IsClub E)
    (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε) (hne : NoEndpoints Dfil) {δ : Omega1.{u}} {x y : D}
    (hx : botE E δ ≤ ιD x) (hy : Sim ιD (botE E δ) y x) :
    ∃ y', Sim ιD (botE E δ) y' x ∧ y' < y := by
  by_cases h : (E ∩ Iic δ).Nonempty
  · exact (hEW _ (botE_mem hE h)).exists_sim_lt hne hx hy
  · obtain ⟨y', hy'⟩ := exists_lt y
    refine ⟨y', ?_, hy'⟩
    rw [botE_eq_bot h]
    exact fun _ _ _ ↦ bot_le

/-- The class `[x]_{bot_E(δ)}` has no greatest element. -/
theorem exists_sim_gt_botE [NoMaxOrder D] (hE : IsClub E)
    (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε) (hne : NoEndpoints Dfil) {δ : Omega1.{u}} {x y : D}
    (hx : botE E δ ≤ ιD x) (hy : Sim ιD (botE E δ) y x) :
    ∃ y', Sim ιD (botE E δ) y' x ∧ y < y' := by
  by_cases h : (E ∩ Iic δ).Nonempty
  · exact (hEW _ (botE_mem hE h)).exists_sim_gt hne hx hy
  · obtain ⟨y', hy'⟩ := exists_gt y
    refine ⟨y', ?_, hy'⟩
    rw [botE_eq_bot h]
    exact fun _ _ _ ↦ bot_le

/-- If `α ∈ dom q` with image `e` (so (R1E) holds for `(α,e)`) and `x ≠ α`, then
`‖e‖ ≥ bot_E(Δ_A(x,α))` (G2 (F1)/(F2): L4 at an admissible level, then (R1)). -/
theorem botE_deltaA_le (hE : IsClub E) (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε) {x α : A}
    (hxα : x ≠ α) {e : D} (hR1 : SameLevel E (ιA α) (ιD e)) :
    botE E (deltaA ιA x α) ≤ ιD e := by
  by_cases h : (E ∩ Iic (deltaA ιA x α)).Nonempty
  · have hmem := botE_mem hE h
    rw [← not_lt, ← hR1 _ hmem]
    intro hlt
    have := (hEW _ hmem).deltaA_lt α hlt x hxα
    rw [deltaA_symm] at this
    exact absurd (botE_le E _) (not_le.mpr this)
  · rw [botE_eq_bot h]
    exact bot_le

end Classes

/-! ### The cases of G2 §3.5 Step 3 -/

section Cases

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {ιA : A ≃ Omega1.{u}}
  {ιD : D ≃ Omega1.{u}} {Dfil : Omega1.{u} → Set D} {E : Set Omega1.{u}}

/-- **Case II** (G2 §3.5, Cases II.1 and II.2 together): `a < α1 ∈ dom q` with image `e1`. With
`λ := bot_E(Δ_A(a,α1))` there is `d < e1` with `d ~_λ e1`, the `E`-level of `‖a‖`, and
`Δ_D(d,e1)` of the `E`-level of `Δ_A(a,α1)`. -/
theorem exists_left (hE : IsClub E) (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε)
    (hne : NoEndpoints Dfil) (hDd : IsAleph1Dense D) {a α1 : A} (ha : a < α1) {e1 : D}
    (hR1 : SameLevel E (ιA α1) (ιD e1)) :
    ∃ d, d < e1 ∧ SameLevel E (ιD d) (ιA a) ∧ botE E (deltaA ιA a α1) ≤ deltaA ιD d e1 ∧
      SameLevel E (deltaA ιD d e1) (deltaA ιA a α1) := by
  have := hDd.noMinOrder
  have hEc := hE.isCofinal
  set δ1 := deltaA ιA a α1 with hδ1
  set γ := botE E δ1 with hγ
  set ε' := nextE E δ1 with hε'
  set t := nextE E (ιA a) with ht
  have hε'E : ε' ∈ E := nextE_mem hEc δ1
  have htE : t ∈ E := nextE_mem hEc _
  have hγε' : γ < ε' := botE_lt_nextE hEc δ1
  have hε't : ε' ≤ t :=
    nextE_le htE ((deltaA_le_ind_left ha).trans_lt (lt_nextE hEc _))
  have he1 : γ ≤ ιD e1 := botE_deltaA_le hE hEW ha.ne hR1
  -- two points `ζ' < ζ < e1` of the class `[e1]_γ` of index `< ε'` ((W-ii), (W-iii))
  obtain ⟨z1, hz1s, hz1⟩ := exists_sim_lt_botE hE hEW hne he1 (sim_refl γ e1)
  obtain ⟨ζ, hζs, hζz1, hζ⟩ := (hEW ε' hε'E).class_lo γ hγε' e1 z1 hz1s
  obtain ⟨z2, hz2s, hz2⟩ := exists_sim_lt_botE hE hEW hne he1 hζs
  obtain ⟨ζ', hζ's, hζ'z2, hζ'⟩ := (hEW ε' hε'E).class_lo γ hγε' e1 z2 hz2s
  have hζ'ζ : ζ' < ζ := hζ'z2.trans_lt hz2
  have hζe1 : ζ < e1 := hζz1.trans_lt hz1
  -- `d ∈ (ζ', ζ)` with `bot_E ‖a‖ ≤ ‖d‖ < next_E ‖a‖` ((W-vii))
  obtain ⟨d, hζ'd, hdζ, hbd, hdt⟩ := (hEW t htE).between ζ' ζ hζ'ζ (hζ'.trans_le hε't)
    (hζ.trans_le hε't) (botE E (ιA a)) (botE_lt_nextE hEc _)
  have hde1 : d < e1 := hdζ.trans hζe1
  have hds : Sim ιD γ d e1 := hζ's.of_le_of_le' hζ'd.le hde1.le
  have hγd : γ ≤ deltaA ιD d e1 := (le_deltaA_iff hde1.ne).mpr hds
  have hdlt : deltaA ιD d e1 < ε' := (deltaA_le_of_mem hdζ.le hζe1).trans_lt hζ
  exact ⟨d, hde1, sameLevel_of_botE_le hbd hdt, hγd, sameLevel_of_botE_le hγd hdlt⟩

/-- **Case III** (G2 §3.5, Cases III.1 and III.2 together), the mirror image of `exists_left`:
`α0 < a` with image `e0`; there is `d > e0` with `e0 ~_λ d` for `λ := bot_E(Δ_A(α0,a))`, the
`E`-level of `‖a‖`, and `Δ_D(e0,d)` of the `E`-level of `Δ_A(α0,a)`. -/
theorem exists_right (hE : IsClub E) (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε)
    (hne : NoEndpoints Dfil) (hDd : IsAleph1Dense D) {a α0 : A} (ha : α0 < a) {e0 : D}
    (hR1 : SameLevel E (ιA α0) (ιD e0)) :
    ∃ d, e0 < d ∧ SameLevel E (ιD d) (ιA a) ∧ botE E (deltaA ιA α0 a) ≤ deltaA ιD e0 d ∧
      SameLevel E (deltaA ιD e0 d) (deltaA ιA α0 a) := by
  have := hDd.noMaxOrder
  have hEc := hE.isCofinal
  set δ0 := deltaA ιA α0 a with hδ0
  set γ := botE E δ0 with hγ
  set ε' := nextE E δ0 with hε'
  set t := nextE E (ιA a) with ht
  have hε'E : ε' ∈ E := nextE_mem hEc δ0
  have htE : t ∈ E := nextE_mem hEc _
  have hγε' : γ < ε' := botE_lt_nextE hEc δ0
  have hδ0t : δ0 < t := by
    have := (hEW t htE).deltaA_lt a (lt_nextE hEc _) α0 ha.ne
    rwa [deltaA_symm] at this
  have hε't : ε' ≤ t := nextE_le htE hδ0t
  have he0 : γ ≤ ιD e0 := by
    have := botE_deltaA_le hE hEW ha.ne' hR1
    rwa [deltaA_symm] at this
  -- two points `e0 < ζ < ζ2` of the class `[e0]_γ` of index `< ε'`
  obtain ⟨z1, hz1s, hz1⟩ := exists_sim_gt_botE hE hEW hne he0 (sim_refl γ e0)
  obtain ⟨ζ, hζs, hζz1, hζ⟩ := (hEW ε' hε'E).class_hi γ hγε' e0 z1 hz1s
  obtain ⟨z2, hz2s, hz2⟩ := exists_sim_gt_botE hE hEW hne he0 hζs
  obtain ⟨ζ2, hζ2s, hζ2z2, hζ2⟩ := (hEW ε' hε'E).class_hi γ hγε' e0 z2 hz2s
  have hζζ2 : ζ < ζ2 := hz2.trans_le hζ2z2
  have he0ζ : e0 < ζ := hz1.trans_le hζz1
  obtain ⟨d, hζd, hdζ2, hbd, hdt⟩ := (hEW t htE).between ζ ζ2 hζζ2 (hζ.trans_le hε't)
    (hζ2.trans_le hε't) (botE E (ιA a)) (botE_lt_nextE hEc _)
  have he0d : e0 < d := he0ζ.trans hζd
  have hds : Sim ιD γ e0 d := hζ2s.symm.of_le_of_le he0d.le hdζ2.le
  have hγd : γ ≤ deltaA ιD e0 d := (le_deltaA_iff he0d.ne).mpr hds
  have hdlt : deltaA ιD e0 d < ε' := (deltaA_le_of_mem he0ζ.le hζd).trans_lt hζ
  exact ⟨d, he0d, sameLevel_of_botE_le hbd hdt, hγd, sameLevel_of_botE_le hγd hdlt⟩

/-- **Case IV** (G2 §3.5, Case IV.2; IV.1 does not occur for a club): both neighbours exist and
`μ := Δ_D(e0,e1)` lies below `next_E ‖a‖`. Then some `d ∈ (e0,e1)` has the `E`-level of `‖a‖`,
and `Δ_D(e0,d)`, `Δ_D(d,e1)` have the `E`-level of `μ`. -/
theorem exists_middle (hE : IsClub E) (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε)
    (hDd : IsAleph1Dense D) (a : A) {e0 e1 : D} (he : e0 < e1)
    (hμ : deltaA ιD e0 e1 < nextE E (ιA a)) :
    ∃ d, e0 < d ∧ d < e1 ∧ SameLevel E (ιD d) (ιA a) ∧
      SameLevel E (deltaA ιD e0 d) (deltaA ιD e0 e1) ∧
      SameLevel E (deltaA ιD d e1) (deltaA ιD e0 e1) := by
  have := hDd.denselyOrdered
  have hEc := hE.isCofinal
  set μ := deltaA ιD e0 e1 with hμdef
  set t := nextE E (ιA a) with ht
  have htE : t ∈ E := nextE_mem hEc _
  have hε'E : nextE E μ ∈ E := nextE_mem hEc μ
  have hε't : nextE E μ ≤ t := nextE_le htE hμ
  -- the point `μ̇ ∈ [e0,e1)` of index `μ`
  obtain ⟨m, hm, hmμ⟩ := deltaA_mem ιD he.ne
  rw [min_eq_left he.le, max_eq_right he.le] at hm
  obtain ⟨z0, hmz0, hz0e1⟩ := exists_between hm.2
  obtain ⟨ζ, hmζ, hζz0, hζ⟩ := (hEW _ hε'E).succ_lo m (hmμ ▸ lt_nextE hEc μ) z0 hmz0
  obtain ⟨d, hmd, hdζ, hbd, hdt⟩ := (hEW t htE).between m ζ hmζ (hmμ ▸ hμ)
    (hζ.trans_le hε't) (botE E (ιA a)) (botE_lt_nextE hEc _)
  have hζe1 : ζ < e1 := hζz0.trans_lt hz0e1
  have he0d : e0 < d := hm.1.trans_lt hmd
  have hde1 : d < e1 := hdζ.trans hζe1
  refine ⟨d, he0d, hde1, sameLevel_of_botE_le hbd hdt, ?_, ?_⟩
  · have h1 : deltaA ιD e0 d ≤ μ := (deltaA_le_of_mem hm.1 hmd).trans_eq hmμ
    have h2 : μ ≤ deltaA ιD e0 d := deltaA_le_deltaA le_rfl he0d hde1.le
    rw [le_antisymm h1 h2]
    exact SameLevel.refl _
  · exact sameLevel_of_le_of_lt_nextE (deltaA_le_deltaA he0d.le hde1 le_rfl)
      ((deltaA_le_of_mem hdζ.le hζe1).trans_lt hζ)

end Cases

/-! ### Prop DENS -/

section Main

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {ιA : A ≃ Omega1.{u}}
  {ιD : D ≃ Omega1.{u}} {Dfil : Omega1.{u} → Set D} {E : Set Omega1.{u}}

/-- **Prop DENS core** (GF6 §3.6.3; G2 Lemma 3.5 run with the club `E`): a finite
order-preserving `q ⊆ A × D` respecting every `ε ∈ E` extends to any `a ∉ dom q`. -/
theorem exists_extension (hE : IsClub E) (hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε)
    (hne : NoEndpoints Dfil) (hDd : IsAleph1Dense D) {q : Finset (A × D)} (hO : OrderCond q)
    (hRq : ∀ ε ∈ E, Respects ιA ιD q ε) {a : A} (ha : ∀ p ∈ q, p.1 ≠ a) :
    ∃ d : D, OrderCond (insert (a, d) q) ∧ ∀ ε ∈ E, Respects ιA ιD (insert (a, d) q) ε := by
  have hEc := hE.isCofinal
  have hRq' := respects_iff_sameLevel.mp hRq
  -- the final assembly from the neighbour conditions
  have assemble : ∀ d : D,
      (∀ p ∈ q, p.1 < a → p.2 < d ∧ SameLevel E (deltaA ιA p.1 a) (deltaA ιD p.2 d)) →
      (∀ p ∈ q, a < p.1 → d < p.2 ∧ SameLevel E (deltaA ιA a p.1) (deltaA ιD d p.2)) →
      SameLevel E (ιD d) (ιA a) →
      OrderCond (insert (a, d) q) ∧ ∀ ε ∈ E, Respects ιA ιD (insert (a, d) q) ε :=
    fun d hL hR hd ↦ ⟨orderCond_insert hO ha (fun p hp h ↦ (hL p hp h).1)
      (fun p hp h ↦ (hR p hp h).1), respects_insert hRq ha (fun p hp h ↦ (hL p hp h).2)
      (fun p hp h ↦ (hR p hp h).2) hd.symm⟩
  set qL := q.filter (·.1 < a) with hqL
  set qR := q.filter (a < ·.1) with hqR
  by_cases hL : qL.Nonempty <;> by_cases hR : qR.Nonempty
  · -- both neighbours exist
    obtain ⟨p0, hp0L, hp0max⟩ := Finset.exists_max_image qL (·.1) hL
    obtain ⟨p1, hp1R, hp1min⟩ := Finset.exists_min_image qR (·.1) hR
    rw [Finset.mem_filter] at hp0L hp1R
    have hmax : ∀ p ∈ q, p.1 < a → p.1 ≤ p0.1 :=
      fun p hp h ↦ hp0max p (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hmin : ∀ p ∈ q, a < p.1 → p1.1 ≤ p.1 :=
      fun p hp h ↦ hp1min p (Finset.mem_filter.mpr ⟨hp, h⟩)
    have h01 : p0.1 < p1.1 := hp0L.2.trans hp1R.2
    have he : p0.2 < p1.2 := (hO p0 hp0L.1 p1 hp1R.1).mp h01
    have hF3 : SameLevel E (min (deltaA ιA p0.1 a) (deltaA ιA a p1.1)) (deltaA ιD p0.2 p1.2) := by
      rw [← deltaA_eq_min_of_lt_of_lt hp0L.2 hp1R.2]
      exact hRq'.2 p0 hp0L.1 p1 hp1R.1 h01.ne
    have htE : nextE E (ιA a) ∈ E := nextE_mem hEc _
    have hδ0t : deltaA ιA p0.1 a < nextE E (ιA a) := by
      have := (hEW _ htE).deltaA_lt a (lt_nextE hEc _) p0.1 hp0L.2.ne
      rwa [deltaA_symm] at this
    rcases sameLevel_or (E := E) (deltaA ιA p0.1 a) (deltaA ιA a p1.1) with
      hlev | ⟨ε, hεE, h0ε, hε1⟩ | ⟨ε, hεE, h1ε, hε0⟩
    · -- Case IV
      have hμ : SameLevel E (deltaA ιD p0.2 p1.2) (deltaA ιA p0.1 a) := by
        have := hF3.symm.trans ((SameLevel.refl _).min hlev.symm)
        rwa [min_self] at this
      obtain ⟨d, he0d, hde1, hd, hd0, hd1⟩ :=
        exists_middle hE hEW hDd a he ((hμ _ htE).mpr hδ0t)
      exact ⟨d, assemble d
        (step_left hO hRq'.2 hp0L.1 hp0L.2 hmax he0d (hd0.trans hμ))
        (step_right hO hRq'.2 hp1R.1 hp1R.2 hmin hde1 ((hd1.trans hμ).trans hlev)) hd⟩
    · -- Case II with the left neighbour present (`lev Δ(α0,a) < lev Δ(a,α1)`)
      obtain ⟨d, hde1, hd, hbot, hd1⟩ :=
        exists_left hE hEW hne hDd hp1R.2 (hRq'.1 p1 hp1R.1)
      have hμγ : deltaA ιD p1.2 p0.2 < deltaA ιD p1.2 d := by
        have h1 : deltaA ιD p0.2 p1.2 < ε := by
          have := (hF3 ε hεE).mp (by rw [min_lt_iff]; exact Or.inl h0ε)
          exact this
        rw [deltaA_symm p1.2 p0.2, deltaA_symm p1.2 d]
        exact h1.trans_le ((le_botE hεE hε1).trans hbot)
      have hpos := lt_iff_of_deltaA_lt he.ne' hde1.ne' hμγ
      have hed : p0.2 ≠ d := by
        rintro rfl
        exact lt_irrefl _ hμγ
      have he0d : p0.2 < d :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ absurd (hpos.mpr h) (not_lt.mpr he.le)) hed
      have heq := deltaA_eq_of_deltaA_lt he.ne' hde1.ne' hμγ
      have hd0 : SameLevel E (deltaA ιD p0.2 d) (deltaA ιA p0.1 a) := by
        rw [deltaA_symm p0.2 d, heq, deltaA_symm p1.2 p0.2]
        have h01' : deltaA ιA p0.1 a ≤ deltaA ιA a p1.1 :=
          (h0ε.trans_le hε1).le
        have := hF3.symm
        rwa [min_eq_left h01'] at this
      exact ⟨d, assemble d (step_left hO hRq'.2 hp0L.1 hp0L.2 hmax he0d hd0)
        (step_right hO hRq'.2 hp1R.1 hp1R.2 hmin hde1 hd1) hd⟩
    · -- Case III with the right neighbour present (`lev Δ(a,α1) < lev Δ(α0,a)`)
      obtain ⟨d, he0d, hd, hbot, hd0⟩ :=
        exists_right hE hEW hne hDd hp0L.2 (hRq'.1 p0 hp0L.1)
      have hμγ : deltaA ιD p0.2 p1.2 < deltaA ιD p0.2 d := by
        have h1 : deltaA ιD p0.2 p1.2 < ε :=
          (hF3 ε hεE).mp (by rw [min_lt_iff]; exact Or.inr h1ε)
        exact h1.trans_le ((le_botE hεE hε0).trans hbot)
      have hpos := lt_iff_of_deltaA_lt he.ne he0d.ne hμγ
      have hde1 : d < p1.2 := hpos.mp he
      have heq := deltaA_eq_of_deltaA_lt he.ne he0d.ne hμγ
      have hd1 : SameLevel E (deltaA ιD d p1.2) (deltaA ιA a p1.1) := by
        rw [heq]
        have h10' : deltaA ιA a p1.1 ≤ deltaA ιA p0.1 a := (h1ε.trans_le hε0).le
        have := hF3.symm
        rwa [min_eq_right h10'] at this
      exact ⟨d, assemble d (step_left hO hRq'.2 hp0L.1 hp0L.2 hmax he0d hd0)
        (step_right hO hRq'.2 hp1R.1 hp1R.2 hmin hde1 hd1) hd⟩
  · -- only the left neighbour: Case III
    obtain ⟨p0, hp0L, hp0max⟩ := Finset.exists_max_image qL (·.1) hL
    rw [Finset.mem_filter] at hp0L
    have hmax : ∀ p ∈ q, p.1 < a → p.1 ≤ p0.1 :=
      fun p hp h ↦ hp0max p (Finset.mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨d, he0d, hd, -, hd0⟩ := exists_right hE hEW hne hDd hp0L.2 (hRq'.1 p0 hp0L.1)
    refine ⟨d, assemble d (step_left hO hRq'.2 hp0L.1 hp0L.2 hmax he0d hd0) ?_ hd⟩
    intro p hp h
    exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩ hR
  · -- only the right neighbour: Case II
    obtain ⟨p1, hp1R, hp1min⟩ := Finset.exists_min_image qR (·.1) hR
    rw [Finset.mem_filter] at hp1R
    have hmin : ∀ p ∈ q, a < p.1 → p1.1 ≤ p.1 :=
      fun p hp h ↦ hp1min p (Finset.mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨d, hde1, hd, -, hd1⟩ := exists_left hE hEW hne hDd hp1R.2 (hRq'.1 p1 hp1R.1)
    refine ⟨d, assemble d ?_ (step_right hO hRq'.2 hp1R.1 hp1R.2 hmin hde1 hd1) hd⟩
    intro p hp h
    exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩ hL
  · -- no neighbours: Case I
    refine ⟨ιD.symm (ιA a), assemble (ιD.symm (ιA a)) ?_ ?_ ?_⟩
    · intro p hp h
      exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩ hL
    · intro p hp h
      exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩ hR
    · rw [Equiv.apply_symm_apply]
      exact SameLevel.refl _

end Main

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
