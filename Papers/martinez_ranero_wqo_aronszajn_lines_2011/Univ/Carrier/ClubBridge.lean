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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Club

/-!
# Carrier B4-Z, part 10: ZFSet-coded clubs versus PaperLib clubs

G3 uses clubs in two forms. Clubs that are members of models are ZFSets (`IsZFClub X E`,
`Club.lean`; G3 §1.2, Z3). The club calculus of G3 Z1 and Z2 (countable completeness, diagonal
intersections, pressing down) is PaperLib's, on `Set.CountableSubset`. This file translates between
the two, for the type `Sub X` of the members of a ZFSet `X`.

* `ofSub a`: the ZFSet of the members of `a : Set.CountableSubset (Sub X)`. `toSub P` is the
  converse for a countable `P ⊆ X`. The two maps are mutually inverse and `ofSub` is an order
  embedding (`ofSub_toSub`, `toSub_ofSub`, `ofSub_subset_ofSub`, `ofSub_omegaSup`).
* `IsZFClub.isClub`: a ZFSet club `C` in `[X]^ℵ₀` gives the PaperLib club `{a | ofSub a ∈ C}`.
* `zfCode 𝒞` and `isZFClub_zfCode`: a PaperLib club `𝒞` in `[Sub X]^ℵ₀` gives the ZFSet club
  `{ofSub a | a ∈ 𝒞}`, with `ofSub a ∈ zfCode 𝒞 ↔ a ∈ 𝒞`.
* `closedSubs h X` and `isZFClub_closedSubs`: the countable `h`-closed subsets of an `h`-closed `X`
  form a ZFSet club. This is the ZFSet form of `isClub_closed`. For `X = H(ℵ₂)` and an `h`
  containing the T-witness list `tWit T c`, it is G3's `E0`, and its members are T-models
  (`THull.lean`; G1c IO-4).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Set.CountableSubset
open scoped ZFSet

/-- The members of a ZFSet `X`, as a type. -/
abbrev Sub (X : ZFSet.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ X}

variable {X : ZFSet.{u}}

/-! ### Countable sets of members of `X` as ZFSets -/

/-- The ZFSet of the members of a countable set of members of `X`. -/
noncomputable def ofSub (a : Set.CountableSubset (Sub X)) : ZFSet.{u} :=
  code (map Subtype.val a)

@[simp]
theorem mem_ofSub {a : Set.CountableSubset (Sub X)} {y : ZFSet.{u}} :
    y ∈ ofSub a ↔ ∃ hy : y ∈ X, (⟨y, hy⟩ : Sub X) ∈ a := by
  rw [ofSub, mem_code, mem_map_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  · rintro ⟨hy, hya⟩
    exact ⟨_, hya, rfl⟩

theorem val_mem_ofSub {a : Set.CountableSubset (Sub X)} {x : Sub X} : x.1 ∈ ofSub a ↔ x ∈ a :=
  mem_ofSub.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

theorem ofSub_subset (a : Set.CountableSubset (Sub X)) : ofSub a ⊆ X := fun _ hy ↦
  (mem_ofSub.mp hy).1

theorem countable_ofSub (a : Set.CountableSubset (Sub X)) :
    (ofSub a : Set ZFSet.{u}).Countable :=
  countable_coe_code _

@[simp]
theorem ofSub_subset_ofSub {a b : Set.CountableSubset (Sub X)} : ofSub a ⊆ ofSub b ↔ a ≤ b :=
  ⟨fun h _ hx ↦ val_mem_ofSub.mp (h (val_mem_ofSub.mpr hx)), fun h _ hy ↦
    let ⟨hyX, hya⟩ := mem_ofSub.mp hy
    mem_ofSub.mpr ⟨hyX, h hya⟩⟩

theorem ofSub_injective :
    Function.Injective (ofSub : Set.CountableSubset (Sub X) → ZFSet.{u}) := fun _ _ h ↦
  le_antisymm (ofSub_subset_ofSub.mp fun _ hy ↦ h ▸ hy)
    (ofSub_subset_ofSub.mp fun _ hy ↦ h ▸ hy)

/-- The countable set of members of `X` that lie in a countable ZFSet `P`. -/
def toSub (P : ZFSet.{u}) (hP : (P : Set ZFSet.{u}).Countable) : Set.CountableSubset (Sub X) :=
  ⟨{x | x.1 ∈ P}, hP.preimage Subtype.val_injective⟩

@[simp]
theorem mem_toSub {P : ZFSet.{u}} {hP : (P : Set ZFSet.{u}).Countable} {x : Sub X} :
    x ∈ toSub P hP ↔ x.1 ∈ P :=
  Iff.rfl

theorem ofSub_toSub {P : ZFSet.{u}} (hPX : P ⊆ X) (hP : (P : Set ZFSet.{u}).Countable) :
    ofSub (toSub (X := X) P hP) = P :=
  ZFSet.ext fun _ ↦ ⟨fun hy ↦ (mem_ofSub.mp hy).2, fun hy ↦ mem_ofSub.mpr ⟨hPX hy, hy⟩⟩

theorem toSub_ofSub (a : Set.CountableSubset (Sub X)) : toSub (ofSub a) (countable_ofSub a) = a :=
  Set.CountableSubset.ext fun _ ↦ val_mem_ofSub

theorem ofSub_omegaSup (f : ℕ → Set.CountableSubset (Sub X)) :
    ofSub (omegaSup f) = ⋃ n, ofSub (f n) := by
  refine ZFSet.ext fun y ↦ ?_
  rw [ZFSet.mem_iUnion, mem_ofSub]
  constructor
  · rintro ⟨hy, hya⟩
    obtain ⟨n, hn⟩ := mem_omegaSup_iff.mp hya
    exact ⟨n, mem_ofSub.mpr ⟨hy, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨hy, hya⟩ := mem_ofSub.mp hn
    exact ⟨hy, mem_omegaSup_iff.mpr ⟨n, hya⟩⟩

/-! ### ZFSet clubs and PaperLib clubs -/

/-- **A ZFSet club gives a PaperLib club**: if `C` is a club in `[X]^ℵ₀` (as a ZFSet), then the
countable sets of members of `X` whose code lies in `C` form a club in PaperLib's sense. -/
theorem IsZFClub.isClub {C : ZFSet.{u}} (hC : IsZFClub X C) :
    IsClub {a : Set.CountableSubset (Sub X) | ofSub a ∈ C} := by
  refine ⟨fun f hf hfC ↦ ?_, fun a ↦ ?_⟩
  · change ofSub (omegaSup f) ∈ C
    rw [ofSub_omegaSup]
    exact hC.iUnion_mem _ (fun m n hmn ↦ ofSub_subset_ofSub.mpr (hf hmn)) hfC
  · obtain ⟨P, hPC, haP⟩ := hC.cofinal (ofSub a) (ofSub_subset a) (countable_ofSub a)
    obtain ⟨hPX, hPc⟩ := hC.subset_countable P hPC
    refine ⟨toSub P hPc, ?_, fun x hx ↦ haP (val_mem_ofSub.mpr hx)⟩
    change ofSub (toSub P hPc) ∈ C
    rw [ofSub_toSub hPX hPc]
    exact hPC

/-- The ZFSet `{ofSub a | a ∈ 𝒞}` coding a family of countable sets of members of `X`. -/
noncomputable def zfCode (𝒞 : Set (Set.CountableSubset (Sub X))) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ ∃ a ∈ 𝒞, ofSub a = P) X.powerset

theorem mem_zfCode {𝒞 : Set (Set.CountableSubset (Sub X))} {P : ZFSet.{u}} :
    P ∈ zfCode 𝒞 ↔ ∃ a ∈ 𝒞, ofSub a = P := by
  rw [zfCode, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨a, ha, hP⟩ ↦ ⟨hP ▸ ofSub_subset a, a, ha, hP⟩⟩

@[simp]
theorem ofSub_mem_zfCode {𝒞 : Set (Set.CountableSubset (Sub X))}
    {a : Set.CountableSubset (Sub X)} : ofSub a ∈ zfCode 𝒞 ↔ a ∈ 𝒞 :=
  mem_zfCode.trans ⟨fun ⟨_, hb, hba⟩ ↦ ofSub_injective hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- **A PaperLib club gives a ZFSet club**: if `𝒞` is a club in `[Sub X]^ℵ₀`, then `zfCode 𝒞` is a
club in `[X]^ℵ₀` (as a ZFSet). -/
theorem isZFClub_zfCode {𝒞 : Set (Set.CountableSubset (Sub X))} (h𝒞 : IsClub 𝒞) :
    IsZFClub X (zfCode 𝒞) where
  subset_countable P hP := by
    obtain ⟨a, -, rfl⟩ := mem_zfCode.mp hP
    exact ⟨ofSub_subset a, countable_ofSub a⟩
  iUnion_mem f hf hfC := by
    choose a ha hfa using fun n ↦ mem_zfCode.mp (hfC n)
    have hmono : Monotone a := fun m n hmn ↦ ofSub_subset_ofSub.mp (by
      rw [hfa m, hfa n]
      exact hf hmn)
    have hfa' : (fun n ↦ ofSub (a n)) = f := funext hfa
    have h1 := ofSub_mem_zfCode.mpr (h𝒞.1 a hmono ha)
    rw [ofSub_omegaSup, hfa'] at h1
    exact h1
  cofinal P hPX hPc := by
    obtain ⟨b, hb, hPb⟩ := h𝒞.2 (toSub P hPc)
    refine ⟨ofSub b, ofSub_mem_zfCode.mpr hb, fun y hy ↦ ?_⟩
    have hy' : (⟨y, hPX hy⟩ : Sub X) ∈ toSub P hPc := hy
    exact val_mem_ofSub.mpr (hPb hy')

/-! ### The club of closed countable subsets -/

/-- Monotone `ω`-unions of `h`-closed sets are `h`-closed (Skolem functions take finite lists). -/
theorem closed_iUnion {h : Skolem.{u}} {f : ℕ → ZFSet.{u}} (hf : Monotone f)
    (hc : ∀ n, Closed h (f n : Set ZFSet.{u})) :
    Closed h ((⋃ n, f n : ZFSet.{u}) : Set ZFSet.{u}) := by
  have key : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ (⋃ n, f n : ZFSet.{u})) →
      ∃ N, ∀ x ∈ l, x ∈ f N := by
    intro l
    induction l with
    | nil => exact fun _ ↦ ⟨0, fun _ hx ↦ absurd hx List.not_mem_nil⟩
    | cons a l ih =>
      intro hl
      obtain ⟨N, hN⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      obtain ⟨m, hm⟩ := ZFSet.mem_iUnion.mp (hl a (List.mem_cons.mpr (Or.inl rfl)))
      refine ⟨max N m, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hf (le_max_right N m) hm
      · exact hf (le_max_left N m) (hN x hx)
  intro l hl y hy
  obtain ⟨N, hN⟩ := key l hl
  exact ZFSet.mem_iUnion.mpr ⟨N, hc N l hN y hy⟩

/-- The ZFSet of the countable subsets of `X` closed under `h`. -/
noncomputable def closedSubs (h : Skolem.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ (P : Set ZFSet.{u}).Countable ∧ Closed h P) X.powerset

theorem mem_closedSubs {h : Skolem.{u}} {P : ZFSet.{u}} :
    P ∈ closedSubs h X ↔ P ⊆ X ∧ (P : Set ZFSet.{u}).Countable ∧ Closed h P := by
  rw [closedSubs, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- **The countable `h`-closed subsets of an `h`-closed `X` form a ZFSet club** (the ZFSet form of
`isClub_closed`). For `X = H(ℵ₂)` and an `h` containing the T-witness list, this is G3's `E0`
(G1c IO-4). -/
theorem isZFClub_closedSubs {h : Skolem.{u}} (hX : Closed h X) : IsZFClub X (closedSubs h X) where
  subset_countable _ hP := ⟨(mem_closedSubs.mp hP).1, (mem_closedSubs.mp hP).2.1⟩
  iUnion_mem f hf hfC := by
    refine mem_closedSubs.mpr ⟨fun y hy ↦ ?_, ?_,
      closed_iUnion hf fun n ↦ (mem_closedSubs.mp (hfC n)).2.2⟩
    · obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      exact (mem_closedSubs.mp (hfC n)).1 hn
    · refine (Set.countable_iUnion fun n ↦ (mem_closedSubs.mp (hfC n)).2.1).mono fun y hy ↦ ?_
      obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
  cofinal a haX hac := by
    let b := toCountableSubset a hac
    have hsub : (hull h b : Set ZFSet.{u}) ⊆ X := fun y hy ↦
      (hull_subset ((closed_hull h b).inter hX) (fun z hz ↦ ⟨subset_hull h b hz, haX hz⟩)
        ((countable_hull h b).mono Set.inter_subset_left) hy).2
    exact ⟨hull h b, mem_closedSubs.mpr ⟨fun y hy ↦ hsub hy, countable_hull h b, closed_hull h b⟩,
      fun y hy ↦ subset_hull h b hy⟩

/-! ### Stationary families (G3 Z1(b), Z2(b) on ZFSet models) -/

/-- A family `S` of ZFSets is **stationary in `[X]^ℵ₀`** if it meets every ZFSet club in
`[X]^ℵ₀`. -/
def IsZFStationary (X : ZFSet.{u}) (S : Set ZFSet.{u}) : Prop :=
  ∀ C : ZFSet.{u}, IsZFClub X C → ∃ P ∈ C, P ∈ S

/-- ZFSet stationarity is PaperLib stationarity of the decoded family. -/
theorem isZFStationary_iff {S : Set ZFSet.{u}} :
    IsZFStationary X S ↔ IsStationary {a : Set.CountableSubset (Sub X) | ofSub a ∈ S} := by
  constructor
  · intro hS 𝒞 h𝒞
    obtain ⟨P, hPC, hPS⟩ := hS _ (isZFClub_zfCode h𝒞)
    obtain ⟨a, ha, rfl⟩ := mem_zfCode.mp hPC
    exact ⟨a, hPS, ha⟩
  · intro hS C hC
    obtain ⟨a, haS, haC⟩ := hS _ hC.isClub
    exact ⟨ofSub a, haC, haS⟩

theorem IsZFStationary.mono {S S' : Set ZFSet.{u}} (hS : IsZFStationary X S) (h : S ⊆ S') :
    IsZFStationary X S' := fun C hC ↦
  let ⟨P, hPC, hPS⟩ := hS C hC
  ⟨P, hPC, h hPS⟩

/-- **G3 Z1(b)** for ZFSet-coded families: if a countable union is stationary, one of the pieces
is. -/
theorem exists_isZFStationary_of_iUnion {S : ℕ → Set ZFSet.{u}}
    (hS : IsZFStationary X (⋃ n, S n)) : ∃ n, IsZFStationary X (S n) := by
  rw [isZFStationary_iff] at hS
  have heq : {a : Set.CountableSubset (Sub X) | ofSub a ∈ ⋃ n, S n} =
      ⋃ n, {a : Set.CountableSubset (Sub X) | ofSub a ∈ S n} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq, isStationary_iUnion_nat_iff] at hS
  obtain ⟨n, hn⟩ := hS
  exact ⟨n, isZFStationary_iff.mpr hn⟩

/-- **G3 Z2(b), pressing down** for ZFSet-coded families: if `S` is stationary in `[X]^ℵ₀` and
`F P ∈ P` for every `P ∈ S`, then `F` is constant, with a value in `X`, on a stationary part of
`S`. -/
theorem exists_isZFStationary_fiber {S : Set ZFSet.{u}} (hS : IsZFStationary X S)
    {F : ZFSet.{u} → ZFSet.{u}} (hF : ∀ P ∈ S, F P ∈ P) :
    ∃ x₀ ∈ X, IsZFStationary X {P | P ∈ S ∧ F P = x₀} := by
  -- an element of `X`, to define the regressive function everywhere
  obtain ⟨P₀, hP₀, hP₀S⟩ := hS _ (isZFClub_closedSubs (h := ⊥) (X := X) fun _ _ _ hy ↦
    absurd hy notMem_bot)
  have hx₀ : F P₀ ∈ X := (mem_closedSubs.mp hP₀).1 (hF P₀ hP₀S)
  classical
  let f : Set.CountableSubset (Sub X) → Sub X := fun a ↦
    if h : F (ofSub a) ∈ X then ⟨F (ofSub a), h⟩ else ⟨F P₀, hx₀⟩
  have hfa : ∀ a (ha : ofSub a ∈ S), f a = ⟨F (ofSub a), ofSub_subset a (hF _ ha)⟩ :=
      fun a ha ↦ by
    simp only [f, ofSub_subset a (hF _ ha), ↓reduceDIte]
  have hreg : IsChoiceRegressiveOn f {a | ofSub a ∈ S} := fun a ha ↦ by
    rw [hfa a ha]
    exact val_mem_ofSub.mp (hF _ ha)
  obtain ⟨x₀, hx₀st⟩ :=
    exists_isStationary_fiber_of_isChoiceRegressiveOn (isZFStationary_iff.mp hS) hreg
  refine ⟨x₀.1, x₀.2, isZFStationary_iff.mpr (hx₀st.mono fun a ⟨ha, hfx⟩ ↦ ⟨ha, ?_⟩)⟩
  rw [← hfx, hfa a ha]

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
