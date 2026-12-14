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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.ClubBridge
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Levels

/-!
# Carrier B4-Z, part 17: club operations and model existence

The ZFC tools of G3 §3.0 for ZFSet-coded clubs (`IsZFClub X C`, `Club.lean`), and the
Löwenheim–Skolem step of G3 §1.5 (B7-iii) for hull models.

* `isZFClub_iff`: a ZFSet club is exactly a PaperLib club of countable sets of members of `X`.
* `countableSubs X` (the ZFSet `[X]^ℵ₀`) is a club; every club is a subset of it.
* **G3 Z1(a)**: `IsZFClub.inter`, and `IsZFClub.iInter` for countable families (`zfIInter`).
* **G3 Z2(a)**: `IsZFClub.diagInter` (`zfDiagInter`).
* **G1c §5.3 (IO-4, the club route)**: `clubSep E h'`, the members of `E` closed under `h'`, is a
  club if `X` is `h'`-closed (`IsZFClub.clubSep`). With `h' = skConst Z0 ⊔ W4 ⊔ W5` and
  `E = E0` this is `E⁺_{Z0}`, a club contained in `E0`.
* **G3 B7-iii, R2**: `clubAbove E x = {P ∈ E | x ∈ P}` (`E_x`) is a club (`IsZFClub.clubAbove`).
* **G3 Z5 (E′-lemma)**: `clubPrime E = {P ∈ E | P = ⋃(E ∩ P)}` is a club (`IsZFClub.clubPrime`).
* **G3 Z4(e)** for clubs: clubs in `[H(ℵ₂)]^ℵ₀` lie in `H(θ₁)` (`IsZFClub.mem_theta1`), clubs in
  `[H(θ₁)]^ℵ₀` in `H(θ₂)`, clubs in `[H(θ₂)]^ℵ₀` in `H(λ)` (`IsZFClub.mem_lam`); likewise any set
  of countable subsets (`mem_lam_of_subset_countableSubs`, ...).
* Witness functions for these operations (`clubAbove`, `clubSep`, `clubPrime`, `∩`, `w_cof`) map
  `H(κ)` into `H(κ)`, so they may be put into level-bounded witness lists
  (`closed_skFn2_hereditarilyLt_of_subset`, `closed_skCof_hereditarilyLt`).
* **Model existence (G3 B7-iii, Löwenheim–Skolem)**: `hull_subset_of_closed`,
  `exists_closed_superset`, `exists_closed_mem`, `exists_closed_mem_hereditarilyLt`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Set.CountableSubset ZFSet

variable {X : ZFSet.{u}}

/-! ### ZFSet clubs are PaperLib clubs -/

/-- A ZFSet `C` is a club in `[X]^ℵ₀` iff its members are countable subsets of `X` and the
decoded family `{a | ⌜a⌝ ∈ C}` is a PaperLib club (G1c IO-4). -/
theorem isZFClub_iff {C : ZFSet.{u}} :
    IsZFClub X C ↔ (∀ P ∈ C, P ⊆ X ∧ (P : Set ZFSet.{u}).Countable) ∧
      IsClub {a : Set.CountableSubset (Sub X) | ofSub a ∈ C} := by
  refine ⟨fun hC ↦ ⟨hC.subset_countable, hC.isClub⟩, fun ⟨hsub, hclub⟩ ↦ ?_⟩
  have heq : zfCode {a : Set.CountableSubset (Sub X) | ofSub a ∈ C} = C := by
    refine ZFSet.ext fun P ↦ ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := mem_zfCode.mp hP
      exact ha
    · obtain ⟨hPX, hPc⟩ := hsub P hP
      refine mem_zfCode.mpr ⟨toSub P hPc, ?_, ofSub_toSub hPX hPc⟩
      change ofSub (toSub P hPc) ∈ C
      rw [ofSub_toSub hPX hPc]
      exact hP
  exact heq ▸ isZFClub_zfCode hclub

/-! ### The club `[X]^ℵ₀` -/

/-- The ZFSet `[X]^ℵ₀` of the countable subsets of `X`. -/
noncomputable def countableSubs (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ (P : Set ZFSet.{u}).Countable) X.powerset

theorem mem_countableSubs {P : ZFSet.{u}} :
    P ∈ countableSubs X ↔ P ⊆ X ∧ (P : Set ZFSet.{u}).Countable := by
  rw [countableSubs, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem IsZFClub.subset_countableSubs {C : ZFSet.{u}} (hC : IsZFClub X C) :
    C ⊆ countableSubs X :=
  fun P hP ↦ mem_countableSubs.mpr (hC.subset_countable P hP)

/-- `[X]^ℵ₀` itself is a club in `[X]^ℵ₀`. -/
theorem isZFClub_countableSubs : IsZFClub X (countableSubs X) where
  subset_countable _ hP := mem_countableSubs.mp hP
  iUnion_mem f _ hf := by
    refine mem_countableSubs.mpr ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      exact (mem_countableSubs.mp (hf n)).1 hn
    · refine (Set.countable_iUnion fun n ↦ (mem_countableSubs.mp (hf n)).2).mono fun y hy ↦ ?_
      obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
  cofinal a haX hac := ⟨a, mem_countableSubs.mpr ⟨haX, hac⟩, fun _ hy ↦ hy⟩

/-! ### Countable intersections (G3 Z1(a)) -/

/-- **G3 Z1(a)**, binary case: the intersection of two clubs in `[X]^ℵ₀` is a club. -/
theorem IsZFClub.inter {C D : ZFSet.{u}} (hC : IsZFClub X C) (hD : IsZFClub X D) :
    IsZFClub X (C ∩ D) := by
  refine isZFClub_iff.mpr ⟨fun P hP ↦ hC.subset_countable P (ZFSet.mem_inter.mp hP).1, ?_⟩
  have heq : {a : Set.CountableSubset (Sub X) | ofSub a ∈ C ∩ D} =
      {a | ofSub a ∈ C} ∩ {a | ofSub a ∈ D} := by
    ext a
    change ofSub a ∈ C ∩ D ↔ ofSub a ∈ C ∧ ofSub a ∈ D
    exact ZFSet.mem_inter
  rw [heq]
  exact hC.isClub.inter hD.isClub

/-- The ZFSet `[X]^ℵ₀ ∩ ⋂ᵢ C i` (for empty `ι` this is `[X]^ℵ₀`). -/
noncomputable def zfIInter (X : ZFSet.{u}) {ι : Sort*} (C : ι → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ ∀ i, P ∈ C i) (countableSubs X)

theorem mem_zfIInter {ι : Sort*} {C : ι → ZFSet.{u}} {P : ZFSet.{u}} :
    P ∈ zfIInter X C ↔ (P ⊆ X ∧ (P : Set ZFSet.{u}).Countable) ∧ ∀ i, P ∈ C i := by
  rw [zfIInter, ZFSet.mem_sep, mem_countableSubs]

theorem zfIInter_subset {ι : Sort*} {C : ι → ZFSet.{u}} (i : ι) : zfIInter X C ⊆ C i :=
  fun _ hP ↦ (mem_zfIInter.mp hP).2 i

/-- **G3 Z1(a)**: the intersection of countably many clubs in `[X]^ℵ₀` is a club. -/
theorem IsZFClub.iInter {ι : Sort*} [Countable ι] {C : ι → ZFSet.{u}}
    (hC : ∀ i, IsZFClub X (C i)) : IsZFClub X (zfIInter X C) := by
  refine isZFClub_iff.mpr ⟨fun P hP ↦ (mem_zfIInter.mp hP).1, ?_⟩
  have heq : {a : Set.CountableSubset (Sub X) | ofSub a ∈ zfIInter X C} =
      ⋂ i, {a | ofSub a ∈ C i} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_zfIInter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ofSub_subset a, countable_ofSub a⟩, h⟩⟩
  rw [heq]
  exact IsClub.iInter_countable fun i ↦ (hC i).isClub

/-! ### Diagonal intersections (G3 Z2(a)) -/

/-- The ZFSet diagonal intersection `△_{x ∈ X} C x = {P ∈ [X]^ℵ₀ | ∀ x ∈ P, P ∈ C x}`. -/
noncomputable def zfDiagInter (X : ZFSet.{u}) (C : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ ∀ x ∈ P, P ∈ C x) (countableSubs X)

theorem mem_zfDiagInter {C : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u}} :
    P ∈ zfDiagInter X C ↔ (P ⊆ X ∧ (P : Set ZFSet.{u}).Countable) ∧ ∀ x ∈ P, P ∈ C x := by
  rw [zfDiagInter, ZFSet.mem_sep, mem_countableSubs]

/-- **G3 Z2(a)**: the diagonal intersection of clubs `C x` (`x ∈ X`) in `[X]^ℵ₀` is a club. -/
theorem IsZFClub.diagInter {C : ZFSet.{u} → ZFSet.{u}} (hC : ∀ x ∈ X, IsZFClub X (C x)) :
    IsZFClub X (zfDiagInter X C) := by
  refine isZFClub_iff.mpr ⟨fun P hP ↦ (mem_zfDiagInter.mp hP).1, ?_⟩
  have heq : {a : Set.CountableSubset (Sub X) | ofSub a ∈ zfDiagInter X C} =
      Set.CountableSubset.diagInter fun x : Sub X ↦ {a | ofSub a ∈ C x.1} := by
    ext a
    rw [Set.mem_ofPred_eq, mem_zfDiagInter, mem_diagInter_iff]
    refine ⟨fun h x hx ↦ h.2 x.1 (val_mem_ofSub.mpr hx),
      fun h ↦ ⟨⟨ofSub_subset a, countable_ofSub a⟩, fun y hy ↦ ?_⟩⟩
    obtain ⟨hyX, hya⟩ := mem_ofSub.mp hy
    exact h ⟨y, hyX⟩ hya
  rw [heq]
  exact IsClub.diagInter fun x ↦ (hC x.1 x.2).isClub

/-! ### Clubs are nonempty and stationary; stationary sets meet clubs stationarily -/

/-- A club in `[X]^ℵ₀` is nonempty. -/
theorem IsZFClub.nonempty {C : ZFSet.{u}} (hC : IsZFClub X C) : ∃ P, P ∈ C := by
  obtain ⟨P, hP, -⟩ := hC.cofinal ∅ (fun _ hy ↦ absurd hy (ZFSet.notMem_empty _))
    (by rw [ZFSet.coe_empty]; exact Set.countable_empty)
  exact ⟨P, hP⟩

/-- A club in `[X]^ℵ₀` is stationary (G3 §3.7, ST-1 to ST-6). -/
theorem IsZFClub.isZFStationary {C : ZFSet.{u}} (hC : IsZFClub X C) :
    IsZFStationary X {P | P ∈ C} := fun _ hD ↦
  let ⟨P, hP⟩ := (hD.inter hC).nonempty
  ⟨P, (ZFSet.mem_inter.mp hP).1, (ZFSet.mem_inter.mp hP).2⟩

/-- The intersection of a stationary family with a club is stationary (G3 31.5, 32.3: `B[X] ∩
{M : γ + 1 ⊆ M}`, `{M : N ∈ M}`). -/
theorem IsZFStationary.inter_club {S : Set ZFSet.{u}} (hS : IsZFStationary X S) {C : ZFSet.{u}}
    (hC : IsZFClub X C) : IsZFStationary X (S ∩ {P | P ∈ C}) := fun D hD ↦
  let ⟨P, hPD, hPS⟩ := hS (D ∩ C) (hD.inter hC)
  ⟨P, (ZFSet.mem_inter.mp hPD).1, hPS, (ZFSet.mem_inter.mp hPD).2⟩

/-! ### Clubs of closed members (G1c §5.3: `E⁺_{Z0}`) and `E_x` (G3 B7-iii, R2) -/

section Sep

variable {E : ZFSet.{u}} {h' : Skolem.{u}} {P x : ZFSet.{u}}

/-- The members of `E` that are closed under the Skolem family `h'`. For `E = E0` and
`h' = skConst Z0 ⊔ W4 ⊔ W5` this is G1c's `E⁺_{Z0}` (G1c §5.3, the club route). -/
noncomputable def clubSep (E : ZFSet.{u}) (h' : Skolem.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ Closed h' (P : Set ZFSet.{u})) E

theorem mem_clubSep : P ∈ clubSep E h' ↔ P ∈ E ∧ Closed h' (P : Set ZFSet.{u}) :=
  ZFSet.mem_sep

theorem clubSep_subset : clubSep E h' ⊆ E :=
  fun _ hP ↦ (mem_clubSep.mp hP).1

/-- **G1c §5.3 (IO-4, the club route).** If `X` is closed under `h'`, the `h'`-closed members of a
club `E` in `[X]^ℵ₀` form a club, contained in `E`. ("That set is closed under increasing
`ω`-unions and is cofinal (close off `ω` times), so `E⁺_{Z0}` is a club contained in `E0`.") -/
theorem IsZFClub.clubSep (hE : IsZFClub X E) (hX : Closed h' (X : Set ZFSet.{u})) :
    IsZFClub X (clubSep E h') := by
  have heq : Carrier.clubSep E h' = E ∩ closedSubs h' X := ZFSet.ext fun P ↦ by
    rw [mem_clubSep, ZFSet.mem_inter, mem_closedSubs]
    exact ⟨fun ⟨hPE, hP⟩ ↦ ⟨hPE, (hE.subset_countable P hPE).1, (hE.subset_countable P hPE).2, hP⟩,
      fun ⟨hPE, _, _, hP⟩ ↦ ⟨hPE, hP⟩⟩
  rw [heq]
  exact hE.inter (isZFClub_closedSubs hX)

/-- `E_x = {P ∈ E | x ∈ P}` (G3 B7-iii: `E_x = {P ∈ E0 : x ∈ P}`; G3 R2: `E_a`). -/
noncomputable def clubAbove (E x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ x ∈ P) E

theorem mem_clubAbove : P ∈ clubAbove E x ↔ P ∈ E ∧ x ∈ P :=
  ZFSet.mem_sep

theorem clubAbove_subset : clubAbove E x ⊆ E :=
  fun _ hP ↦ (mem_clubAbove.mp hP).1

theorem clubAbove_eq_clubSep : clubAbove E x = clubSep E (skConst x) :=
  ZFSet.ext fun _ ↦ mem_clubAbove.trans
    ((and_congr_right fun _ ↦ closed_skConst.symm).trans mem_clubSep.symm)

/-- **G3 B7-iii, R2.** For `x ∈ X`, `E_x = {P ∈ E | x ∈ P}` is a club in `[X]^ℵ₀`. -/
theorem IsZFClub.clubAbove (hE : IsZFClub X E) (hx : x ∈ X) : IsZFClub X (clubAbove E x) := by
  rw [clubAbove_eq_clubSep]
  exact hE.clubSep (closed_skConst.mpr hx)

end Sep

/-! ### The E′-lemma (G3 Z5) -/

section Prime

variable {E P : ZFSet.{u}}

/-- `E′ = {P ∈ E | P = ⋃(E ∩ P)}` (G3 Z5). -/
noncomputable def clubPrime (E : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun P ↦ P = ⋃₀ (E ∩ P)) E

theorem mem_clubPrime : P ∈ clubPrime E ↔ P ∈ E ∧ P = ⋃₀ (E ∩ P) :=
  ZFSet.mem_sep

theorem clubPrime_subset : clubPrime E ⊆ E :=
  fun _ hP ↦ (mem_clubPrime.mp hP).1

/-- One step of the chain of G3 Z5: some `P' ∈ E` contains `P ∪ {P}`. -/
theorem IsZFClub.cof_insert_self (hE : IsZFClub X E) (hEX : ∀ P ∈ E, P ∈ X) (hP : P ∈ E) :
    cof E (insert P P) ∈ E ∧ insert P P ⊆ cof E (insert P P) := by
  obtain ⟨hPX, hPc⟩ := hE.subset_countable P hP
  refine hE.cof_spec (fun z hz ↦ ?_) ?_
  · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact hEX _ hP
    · exact hPX hz
  · rw [ZFSet.coe_insert]
    exact hPc.insert P

/-- **G3 Z5 (E′-lemma).** Let `E` be a club in `[X]^ℵ₀` whose members are elements of `X` and
satisfy `Q ∈ E ∩ P ⇒ Q ⊆ P` (Z4(a) for `P ≺ H(ℵ₂)`; on the carrier: `P` basic-closed, see
`IsBasic.subset_of_mem`). Then `E′ = {P ∈ E | P = ⋃(E ∩ P)}` is a club. For `E ∈ M` also `E′ ∈ M`
once `M` is closed under `skFn1 clubPrime` (`closed_skClubPrime_hereditarilyLt`). -/
theorem IsZFClub.clubPrime (hE : IsZFClub X E) (hEX : ∀ P ∈ E, P ∈ X)
    (hsub : ∀ P ∈ E, ∀ Q ∈ E, Q ∈ P → Q ⊆ P) : IsZFClub X (clubPrime E) where
  subset_countable P hP := hE.subset_countable P (mem_clubPrime.mp hP).1
  iUnion_mem f hf hfE := by
    have hU : (⋃ n, f n) ∈ E := hE.iUnion_mem f hf fun n ↦ (mem_clubPrime.mp (hfE n)).1
    refine mem_clubPrime.mpr ⟨hU, ZFSet.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
    · obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      rw [(mem_clubPrime.mp (hfE n)).2] at hn
      obtain ⟨Q, hQ, hyQ⟩ := ZFSet.mem_sUnion.mp hn
      obtain ⟨hQE, hQf⟩ := ZFSet.mem_inter.mp hQ
      exact ZFSet.mem_sUnion.mpr
        ⟨Q, ZFSet.mem_inter.mpr ⟨hQE, ZFSet.mem_iUnion.mpr ⟨n, hQf⟩⟩, hyQ⟩
    · obtain ⟨Q, hQ, hyQ⟩ := ZFSet.mem_sUnion.mp hy
      obtain ⟨hQE, hQU⟩ := ZFSet.mem_inter.mp hQ
      exact hsub _ hU Q hQE hQU hyQ
  cofinal a haX hac := by
    -- G3 Z5: `P₀ ⊇ a`, `P_{n+1} ⊇ P_n ∪ {P_n}`, all in `E`; `P := ⋃ P_n`
    let F : ℕ → ZFSet.{u} := fun n ↦ Nat.rec (cof E a) (fun _ P ↦ cof E (insert P P)) n
    have hFs : ∀ n, F (n + 1) = cof E (insert (F n) (F n)) := fun _ ↦ rfl
    have hFE : ∀ n, F n ∈ E := by
      intro n
      induction n with
      | zero => exact (hE.cof_spec haX hac).1
      | succ n ih =>
        rw [hFs]
        exact (hE.cof_insert_self hEX ih).1
    have hFstep : ∀ n, insert (F n) (F n) ⊆ F (n + 1) := fun n ↦ by
      rw [hFs]
      exact (hE.cof_insert_self hEX (hFE n)).2
    have hmono : Monotone F := monotone_nat_of_le_succ fun n _ hy ↦
      hFstep n (ZFSet.mem_insert_of_mem _ hy)
    have hU : (⋃ n, F n) ∈ E := hE.iUnion_mem F hmono hFE
    refine ⟨⋃ n, F n, mem_clubPrime.mpr ⟨hU, ZFSet.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩,
      fun y hy ↦ ZFSet.mem_iUnion.mpr ⟨0, (hE.cof_spec haX hac).2 hy⟩⟩
    · obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
      have hFn : F n ∈ ⋃ n, F n :=
        ZFSet.mem_iUnion.mpr ⟨n + 1, hFstep n (ZFSet.mem_insert _ _)⟩
      exact ZFSet.mem_sUnion.mpr ⟨F n, ZFSet.mem_inter.mpr ⟨hFE n, hFn⟩, hn⟩
    · obtain ⟨Q, hQ, hyQ⟩ := ZFSet.mem_sUnion.mp hy
      obtain ⟨hQE, hQU⟩ := ZFSet.mem_inter.mp hQ
      exact hsub _ hU Q hQE hQU hyQ

end Prime

/-! ### Sizes of clubs (G3 Z4(e)) -/

section Sizes

variable {κ : Cardinal.{u}} {C : ZFSet.{u}}

/-- Countable subsets of `H(κ)` lie in `H(κ)` (`κ` regular uncountable). -/
theorem countableSubs_subset_hereditarilyLt (hκ : κ.IsRegular) (h1 : ℵ₀ < κ) :
    countableSubs (H_ κ) ⊆ H_ κ := fun _ hP ↦
  mem_hereditarilyLt_of_countable hκ h1 (mem_countableSubs.mp hP).1 (mem_countableSubs.mp hP).2

/-- Members of a club in `[H(κ)]^ℵ₀` lie in `H(κ)` (`κ` regular uncountable). -/
theorem IsZFClub.subset_hereditarilyLt (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hC : IsZFClub (H_ κ) C) : C ⊆ H_ κ :=
  fun _ hP ↦ countableSubs_subset_hereditarilyLt hκ h1 (hC.subset_countableSubs hP)

/-- **G3 Z4(e).** Sets of countable subsets of `H(ℵ₂)` lie in `H(θ₁)`. -/
theorem mem_theta1_of_subset_countableSubs (hC : C ⊆ countableSubs (H_ (aleph 2))) :
    C ∈ H_ theta1 :=
  mem_theta1_of_subset_aleph_two fun _ hP ↦
    countableSubs_subset_hereditarilyLt isRegular_aleph_two aleph0_lt_aleph_two (hC hP)

/-- **G3 Z4(e).** Sets of countable subsets of `H(θ₁)` lie in `H(θ₂)`. -/
theorem mem_theta2_of_subset_countableSubs (hC : C ⊆ countableSubs (H_ theta1)) :
    C ∈ H_ theta2 :=
  mem_theta2_of_subset_theta1 fun _ hP ↦
    countableSubs_subset_hereditarilyLt isRegular_theta1 aleph0_lt_theta1 (hC hP)

/-- **G3 Z4(e).** Sets of countable subsets of `H(θ₂)` lie in `H(λ)` ("subsets of
`[H(θ₂)]^ℵ₀` lie in `H(λ)`"). -/
theorem mem_lam_of_subset_countableSubs (hC : C ⊆ countableSubs (H_ theta2)) : C ∈ H_ lam :=
  mem_lam_of_subset_theta2 fun _ hP ↦
    countableSubs_subset_hereditarilyLt isRegular_theta2 aleph0_lt_theta2 (hC hP)

/-- **G3 Z4(e).** Clubs in `[H(ℵ₂)]^ℵ₀` lie in `H(θ₁)`. -/
theorem IsZFClub.mem_theta1 (hC : IsZFClub (H_ (aleph 2)) C) : C ∈ H_ theta1 :=
  mem_theta1_of_subset_countableSubs hC.subset_countableSubs

/-- **G3 Z4(e).** Clubs in `[H(θ₁)]^ℵ₀` lie in `H(θ₂)`. -/
theorem IsZFClub.mem_theta2 (hC : IsZFClub (H_ theta1) C) : C ∈ H_ theta2 :=
  mem_theta2_of_subset_countableSubs hC.subset_countableSubs

/-- **G3 Z4(e).** Clubs in `[H(θ₂)]^ℵ₀` lie in `H(λ)`. -/
theorem IsZFClub.mem_lam (hC : IsZFClub (H_ theta2) C) : C ∈ H_ lam :=
  mem_lam_of_subset_countableSubs hC.subset_countableSubs

end Sizes

/-! ### Level-bounded witness functions for the club operations -/

section Witnesses

variable {κ : Cardinal.{u}}

/-- `H(κ)` is closed under every unary operation `f` with `f x ⊆ x`. -/
theorem closed_skFn1_hereditarilyLt_of_subset {f : ZFSet.{u} → ZFSet.{u}} (hf : ∀ x, f x ⊆ x) :
    Closed (skFn1 f) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn1.mpr fun x hx ↦ mem_hereditarilyLt_of_subset (hf x) hx

/-- `H(κ)` is closed under every binary operation `f` with `f x y ⊆ x`. -/
theorem closed_skFn2_hereditarilyLt_of_subset {f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hf : ∀ x y, f x y ⊆ x) : Closed (skFn2 f) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn2.mpr fun x hx y _ ↦ mem_hereditarilyLt_of_subset (hf x y) hx

/-- The witness `(E, x) ↦ E_x` maps `H(κ)` into `H(κ)` (G3 B7-iii: `E_x` is definable from `x`). -/
theorem closed_skClubAbove_hereditarilyLt : Closed (skFn2 clubAbove) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn2_hereditarilyLt_of_subset fun _ _ ↦ clubAbove_subset

/-- The witness `E ↦ E′` maps `H(κ)` into `H(κ)` (G3 Z5: `E′ ∈ M` whenever `E ∈ M`). -/
theorem closed_skClubPrime_hereditarilyLt : Closed (skFn1 clubPrime) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn1_hereditarilyLt_of_subset fun _ ↦ clubPrime_subset

/-- The witness `E ↦ {P ∈ E | P is h'-closed}` maps `H(κ)` into `H(κ)` (G1c W3⁺ with
`E = E0`, for a family `h'` with parameter `Z0` supplied by `F`). -/
theorem closed_skClubSep_hereditarilyLt (F : ZFSet.{u} → Skolem.{u}) :
    Closed (skFn2 fun E z ↦ clubSep E (F z)) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn2_hereditarilyLt_of_subset fun _ _ ↦ clubSep_subset

/-- Binary intersection maps `H(κ)` into `H(κ)` (G3 R2: `E ∩ E_a ∈ N`). -/
theorem closed_skInter_hereditarilyLt : Closed (skFn2 (· ∩ ·)) (H_ κ : Set ZFSet.{u}) :=
  closed_skFn2_hereditarilyLt_of_subset fun _ _ _ hz ↦ (ZFSet.mem_inter.mp hz).1

/-- `w_cof` (G3 Z3) maps `H(κ)` into `H(κ)` for `κ ≥ ℵ₀`. -/
theorem closed_skCof_hereditarilyLt (hκ : ℵ₀ ≤ κ) : Closed skCof (H_ κ : Set ZFSet.{u}) := by
  refine closed_skFn2.mpr fun C hC a _ ↦ ?_
  by_cases h : ∃ P ∈ C, a ⊆ P
  · exact (isTransitive_hereditarilyLt κ).subset_of_mem hC (cof_spec h).1
  · simp only [cof, h, ↓reduceDIte]
    exact empty_mem_hereditarilyLt hκ

end Witnesses

/-! ### Existence of closed models (G3 B7-iii, Löwenheim–Skolem) -/

section Exist

variable {h : Skolem.{u}} {S : Set ZFSet.{u}}

/-- The hull of a countable subset of an `h`-closed set `S` lies in `S` (`S` need not be
countable). -/
theorem hull_subset_of_closed (hS : Closed h S) {a : Set.CountableSubset ZFSet.{u}}
    (haS : (a : Set ZFSet.{u}) ⊆ S) : (hull h a : Set ZFSet.{u}) ⊆ S := fun _ hy ↦
  (hull_subset ((closed_hull h a).inter hS) (fun _ hz ↦ ⟨subset_hull h a hz, haS hz⟩)
    ((countable_hull h a).mono Set.inter_subset_left) hy).2

/-- **Löwenheim–Skolem for hull models** (G3 B7-iii). Every countable subset `a` of an `h`-closed
set `S` lies in a countable `h`-closed ZFSet `M ⊆ S`. -/
theorem exists_closed_superset (hS : Closed h S) {a : Set ZFSet.{u}} (ha : a.Countable)
    (haS : a ⊆ S) :
    ∃ M : ZFSet.{u}, a ⊆ M ∧ (M : Set ZFSet.{u}) ⊆ S ∧ (M : Set ZFSet.{u}).Countable ∧
      Closed h (M : Set ZFSet.{u}) :=
  ⟨hull h ⟨a, ha⟩, subset_hull h ⟨a, ha⟩, hull_subset_of_closed hS haS, countable_hull h _,
    closed_hull h _⟩

/-- **G3 B7-iii** ("for every `x ∈ H(λ)` there is `M ∈ 𝔐` with `x ∈ M`"): every member of an
`h`-closed set `S` lies in a countable `h`-closed ZFSet `M ⊆ S`. -/
theorem exists_closed_mem (hS : Closed h S) {x : ZFSet.{u}} (hx : x ∈ S) :
    ∃ M : ZFSet.{u}, x ∈ M ∧ (M : Set ZFSet.{u}) ⊆ S ∧ (M : Set ZFSet.{u}).Countable ∧
      Closed h (M : Set ZFSet.{u}) := by
  obtain ⟨M, hxM, hMS, hMc, hM⟩ :=
    exists_closed_superset hS (Set.countable_singleton x) (Set.singleton_subset_iff.mpr hx)
  exact ⟨M, hxM rfl, hMS, hMc, hM⟩

/-- **G3 B7-iii at a level.** If `H(κ)` (`κ` regular uncountable) is `h`-closed, every countable
`a ⊆ H(κ)` lies in a countable `h`-closed `M ⊆ H(κ)`, and `M ∈ H(κ)`. -/
theorem exists_closed_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h1 : ℵ₀ < κ)
    (hS : Closed h (H_ κ : Set ZFSet.{u})) {a : Set ZFSet.{u}} (ha : a.Countable)
    (haS : a ⊆ H_ κ) :
    ∃ M : ZFSet.{u}, a ⊆ M ∧ M ⊆ H_ κ ∧ (M : Set ZFSet.{u}).Countable ∧
      Closed h (M : Set ZFSet.{u}) ∧ M ∈ H_ κ := by
  obtain ⟨M, haM, hMS, hMc, hM⟩ := exists_closed_superset hS ha haS
  exact ⟨M, haM, fun _ hy ↦ hMS hy, hMc, hM,
    mem_hereditarilyLt_of_countable hκ h1 (fun _ hy ↦ hMS hy) hMc⟩

end Exist

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
