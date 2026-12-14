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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma531Thin

/-!
# Claim 5.32′: the poset `Q` is ccc (G3 §3.6)

Setting (G3 31.2–31.5, packaged as `Setup531`): side models `A` with sets `Y(N)` that pass at `N`
and whose traces on `H(ℵ₂)` are stationary; a stationary `B` (after 31.2–31.4) whose `Y(M)` are
given as `(n+1)`-tuples `y M` of nodes of height `δ_M` that agree with `w0` below `ζ0` and differ
only below `ζ0` (31.3); and (4): `Y(N) ∪ Y(M)` fails at `N` for `N ∈ A ∩ M`.

* `tupCode`, `eCode`: codes of matrices of nodes and of `ω₁`-sequences of them (G3 32.7).
* `Good`, `Z0set` (`Z_0`, G3 32.8–32.9) and the witness function `skZ0` (`w_{Z0}`) putting
  `Z_0(e, ζ, u)` into every model containing `e`, `ζ`, `u`.
* `BX` (`B[X]`), `FSet` (`F`), `RelQ` (the relation of `Q`, G3 31.5–31.6), and the facts (U\*) for
  `x ∈ F` (`Setup531.len_eq`, `mem_T`, `trunc_w0`, `diff_sub`).
* `core`: **G3 32.2–32.11** for a thinned family; `claim_5_32'`: **Claim 5.32′**.

Deviations (strength-preserving):
1. `Z_0` is `{e_α(0,0) ↾ ξ : α, ξ with Good e ζ u α ξ}` for the parameters `e = ⟨F_ξ⟩`, `ζ` and
   `u = ⟨F_β(i,j) ↾ ζ⟩` (all in `P`). Distinct heights between `F_α` and `F_β` come from the
   block-increasing thinning (`hasCCC_of_cross`), and `α ≠ β` from `s ⊥ t`; so neither the choice
   function `α_ξ` (EL-24) nor the reflection EL-26 is needed, and the parameter `τ` of 32.6–32.8 is
   replaced by `u` (only `τ ↾ ζ` and `d ⊆ ζ` are used).
2. The tuple `g = ē_ν(k)` of 32.7 is not needed: `Z_0` quantifies over all levels `ξ`.
3. `E^+` contains `E ∩ ⋂ E_i ∩ E_{⟨F_ξ⟩} ∩ E_{ζ0}` (repair (ii)); `P` is found by Z3 in `N`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

/-! ### Codes of matrices of nodes and of `ω₁`-sequences of matrices (G3 32.7) -/

section Codes

variable {m n : ℕ}

theorem natCode_mem_aleph_two (k : ℕ) : natCode k ∈ H_ (aleph 2 : Cardinal.{u}) :=
  toZFSet_mem_hereditarilyLt_of_lt_omega_one aleph0_lt_aleph_two
    ((Ordinal.natCast_lt_omega0 k).trans Ordinal.omega0_lt_omega_one)

/-- The code `⟨⌜i⌝, ⌜j⌝⟩` of an index pair. -/
noncomputable def ijCode (p : Fin m × Fin n) : ZFSet.{u} :=
  ZFSet.pair (natCode p.1) (natCode p.2)

theorem ijCode_injective : Function.Injective (ijCode : Fin m × Fin n → ZFSet.{u}) := by
  intro p q h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (Fin.ext (natCode_injective h1)) (Fin.ext (natCode_injective h2))

/-- The code of an `m × n` matrix of nodes (G3 32.7). -/
noncomputable def tupCode (v : Fin m → Fin n → Node.{u} Bool) : ZFSet.{u} :=
  graphCode ijCode nodeCode fun p : Fin m × Fin n ↦ v p.1 p.2

theorem tupCode_injective :
    Function.Injective (tupCode : (Fin m → Fin n → Node.{u} Bool) → ZFSet.{u}) := by
  intro v w h
  have h' : (fun p : Fin m × Fin n ↦ v p.1 p.2) = fun p ↦ w p.1 p.2 :=
    graphCode_injective (c := (ijCode : Fin m × Fin n → ZFSet.{u}))
      (d := (nodeCode : Node.{u} Bool → ZFSet.{u})) ijCode_injective nodeCode_injective h
  funext i j
  exact congrFun h' (i, j)

/-- A basic-closed set contains the code of a matrix whose entries it contains. -/
theorem tupCode_mem {M : Set ZFSet.{u}} (hM : IsBasic M) {v : Fin m → Fin n → Node.{u} Bool}
    (hv : ∀ i j, nodeCode (v i j) ∈ M) : tupCode v ∈ M := by
  have hfin : (tupCode v : Set ZFSet.{u}).Finite := by
    rw [tupCode, graphCode, ZFSet.coe_range]
    exact finite_range _
  rw [hM.mem_iff_subset_of_finite hfin]
  intro z hz
  obtain ⟨p, rfl⟩ := mem_graphCode.mp hz
  exact hM.pair_mem (hM.pair_mem (natCode_mem hM _) (natCode_mem hM _)) (hv p.1 p.2)

theorem tupCode_mem_aleph_two (v : Fin m → Fin n → Node.{u} Bool) :
    tupCode v ∈ H_ (aleph 2 : Cardinal.{u}) :=
  graphCode_mem_hereditarilyLt_of_countable isRegular_aleph_two aleph0_lt_aleph_two
    (fun _ ↦ ZFSet.kuratowskiPair_mem_hereditarilyLt aleph0_lt_aleph_two.le
      (natCode_mem_aleph_two _) (natCode_mem_aleph_two _))
    fun _ ↦ nodeCode_mem_aleph_two _

/-- The code of an `ω₁`-sequence of matrices (G3 32.2: `⟨F_ξ : ξ < ω₁⟩ ∈ H(ℵ₂)`). -/
noncomputable def eCode (e : Omega1.{u} → Fin m → Fin n → Node.{u} Bool) : ZFSet.{u} :=
  graphCode ordCode tupCode e

theorem eCode_injective :
    Function.Injective (eCode : (Omega1.{u} → Fin m → Fin n → Node.{u} Bool) → ZFSet.{u}) :=
  graphCode_injective ordCode_injective tupCode_injective

theorem eCode_mem_aleph_two (e : Omega1.{u} → Fin m → Fin n → Node.{u} Bool) :
    eCode e ∈ H_ (aleph 2 : Cardinal.{u}) :=
  graphCode_mem_hereditarilyLt isRegular_aleph_two
    (by rw [mk_omega1]; exact aleph_lt_aleph.mpr one_lt_two)
    (fun ξ ↦ hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one ξ))
    fun ξ ↦ tupCode_mem_aleph_two (e ξ)

end Codes

/-! ### `Z_0` and its witness function (G3 32.8–32.9) -/

section Z0

variable {m n : ℕ}

/-- The clauses of `Ξ_0` (G3 32.8) for the index `α` at the level `ξ`, relative to the parameters
`e = ⟨F_ξ⟩`, `ζ` and `u = ⟨F_β(i,j) ↾ ζ⟩`: `ζ ≤ ξ`, the heights in `e α` are `≥ ξ` (P1),
`e α (i,j) ↾ ζ = u (i,j)` (P2), and `diff(e α (i,j) ↾ ξ, e α (0,0) ↾ ξ) ⊆ ζ` (from (P3) and
`d ⊆ ζ`). -/
def Good (e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) (ζ : Omega1.{u})
    (u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) (α ξ : Omega1.{u}) : Prop :=
  ζ ≤ ξ ∧ (∀ i j, ξ ≤ (e α i j).len) ∧ (∀ i j, (e α i j).trunc ζ = u i j) ∧
    ∀ i j, Node.diff ((e α i j).trunc ξ) ((e α 0 0).trunc ξ) ⊆ Iio ζ

/-- **`Z_0`** (G3 32.9): the nodes `e α (0,0) ↾ ξ` with `Good e ζ u α ξ`. -/
def Z0set (e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) (ζ : Omega1.{u})
    (u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) : Set (Node.{u} Bool) :=
  {s | ∃ α ξ, Good e ζ u α ξ ∧ s = (e α 0 0).trunc ξ}

theorem mk_Z0set_le (e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool)
    (ζ : Omega1.{u}) (u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) :
    #(Z0set e ζ u) ≤ ℵ₁ := by
  have h : Z0set e ζ u ⊆ range fun p : Omega1.{u} × Omega1.{u} ↦ (e p.1 0 0).trunc p.2 := by
    rintro s ⟨α, ξ, -, rfl⟩
    exact ⟨(α, ξ), rfl⟩
  refine (mk_le_mk_of_subset h).trans (mk_range_le.trans ?_)
  rw [mk_prod, lift_id, mk_omega1]
  exact (mul_eq_self (aleph0_le_aleph 1)).le

/-- The relation of the witness function `w_{Z0}` (G3 32.9; it replaces EL-24):
`[⌜m⌝, ⌜n⌝, ⌜e⌝, ⌜ζ⌝, ⌜u⌝]` is related to `⌜Z_0(e, ζ, u)⌝`. -/
def z0Rel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (m n : ℕ) (e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool) (ζ : Omega1.{u})
    (u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool),
    l = [natCode m, natCode n, eCode e, ordCode ζ, tupCode u] ∧ y = setCode (Z0set e ζ u)

/-- **`w_{Z0}`** (G3 32.9): `(e, ζ, u) ↦ ⌜Z_0(e, ζ, u)⌝`. -/
noncomputable def skZ0 : Skolem.{u} :=
  skWit (H_ (aleph 2) : Set ZFSet.{u}) z0Rel

/-- `w_{Z0}` is bounded at every `H(κ)` with `κ ≥ ℵ₂`. -/
theorem closed_skZ0_hereditarilyLt {κ : Cardinal.{u}} (hκ : aleph 2 ≤ κ) :
    Closed skZ0 (H_ κ : Set ZFSet.{u}) :=
  closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2) hκ

/-- A basic-closed set closed under `w_{Z0}` that contains `e`, `ζ`, `u` contains `Z_0(e, ζ, u)`
(G3 32.9: `Z_0 ∈ P`). -/
theorem setCode_Z0set_mem {M : Set ZFSet.{u}} (hM : Closed skZ0 M) (hMb : IsBasic M)
    {e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool} {ζ : Omega1.{u}}
    {u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool} (he : eCode e ∈ M) (hζ : ordCode ζ ∈ M)
    (hu : tupCode u ∈ M) : setCode (Z0set e ζ u) ∈ M := by
  have hl : ∀ x ∈ [natCode m, natCode n, eCode e, ordCode ζ, tupCode u], x ∈ M := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact natCode_mem hMb m
    · exact natCode_mem hMb n
    · exact he
    · exact hζ
    · exact hu
  obtain ⟨y, hyM, -, m', n', e', ζ', u', hl', rfl⟩ := hM.exists_mem_of_exists hl
    ⟨setCode (Z0set e ζ u), setCode_mem_aleph_two (mk_Z0set_le e ζ u), m, n, e, ζ, u, rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨hm, hn, he', hζ', hu'⟩ := hl'
  obtain rfl := natCode_injective hm
  obtain rfl := natCode_injective hn
  obtain rfl := eCode_injective he'
  obtain rfl := ordCode_injective hζ'
  obtain rfl := tupCode_injective hu'
  exact hyM

end Z0

/-! ### Small tree facts -/

section TreeFacts

variable {β : Type}

/-- `diff(s ↾ γ, t ↾ γ) ⊆ diff(s, t)`. -/
theorem diff_trunc_subset (s t : Node.{u} β) (γ : Omega1.{u}) :
    Node.diff (s.trunc γ) (t.trunc γ) ⊆ Node.diff s t := fun _ hα ↦
  (mem_diff_iff_of_le (Univ.Node.trunc_le s γ) (Univ.Node.trunc_le t γ)
    (Node.diff_subset_Iio_left _ _ hα) (Node.diff_subset_Iio_right _ _ hα)).mp hα

/-- Two restrictions of one node are comparable. -/
theorem not_isTreeIncompatible_trunc (x : Node.{u} β) (ξ ν : Omega1.{u}) :
    ¬ IsTreeIncompatible (x.trunc ξ) (x.trunc ν) := by
  rintro ⟨h1, h2⟩
  rcases le_total ξ ν with h | h
  · have := Univ.Node.trunc_le (x.trunc ν) ξ
    rw [Univ.Node.trunc_trunc, min_eq_right h] at this
    exact h1 this
  · have := Univ.Node.trunc_le (x.trunc ξ) ν
    rw [Univ.Node.trunc_trunc, min_eq_right h] at this
    exact h2 this

end TreeFacts

/-! ### Finite intersections of clubs in a side model (G3 32.5) -/

/-- **G3 32.5** (Z3 for `E^+`): a side model `N` meets every finite intersection of clubs of `𝓔`
that lie in `N`. -/
theorem exists_mem_of_isClubE_fin {tw : Tower.{u}} {N : ZFSet.{u}} (hN : N ∈ tw.SM) :
    ∀ {m : ℕ} (E : Fin m → ZFSet.{u}), (∀ i, tw.IsClubE (E i)) → (∀ i, E i ∈ N) →
      ∀ {E' : ZFSet.{u}}, tw.IsClubE E' → E' ∈ N → ∃ P ∈ E', P ∈ N ∧ ∀ i, P ∈ E i
  | 0, _, _, _, _, hE', hE'N => by
    obtain ⟨P, hP, hPN⟩ := exists_mem_of_isClubE_of_mem_SM hE' hN hE'N
    exact ⟨P, hP, hPN, fun i ↦ i.elim0⟩
  | _ + 1, E, hE, hEN, E', hE', hE'N => by
    obtain ⟨P, hP, hPN, hPi⟩ := exists_mem_of_isClubE_fin hN (fun i ↦ E i.succ)
      (fun i ↦ hE i.succ) (fun i ↦ hEN i.succ) (hE'.inter (hE 0))
      ((tw.isBasic_of_mem_SM hN).inter_mem E' hE'N (E 0) (hEN 0))
    rw [ZFSet.mem_inter] at hP
    exact ⟨P, hP.1, hPN, Fin.cases hP.2 hPi⟩

/-! ### The family `F` and the poset `Q` (G3 31.5–31.6) -/

section FSet

variable {n : ℕ}

/-- The height of an `(n+1)`-tuple of nodes of one height: the height of its first entry. -/
def tht (x : Fin (n + 1) → Node.{u} Bool) : Omega1.{u} :=
  (x 0).len

/-- **`B[X]`** (G3 31.5), for tuples: the `M ∈ B` with `ht x < δ_M` and
`y M (j) ↾ ht x = x j` for all `j`. -/
def BX (B : Set ZFSet.{u}) (y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool)
    (x : Fin (n + 1) → Node.{u} Bool) : Set ZFSet.{u} :=
  {M | M ∈ B ∧ tht x < dlt M ∧ ∀ j, (y M j).trunc (tht x) = x j}

/-- **`F`** (G3 31.5), for tuples: the `x` of height `> ζ0` with `B[x]` stationary. -/
def FSet (B : Set ZFSet.{u}) (y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool) (ζ0 : Omega1.{u}) :
    Set (Fin (n + 1) → Node.{u} Bool) :=
  {x | ζ0 < tht x ∧ IsZFStationary (H_ theta2) (BX B y x)}

/-- The relation of **`Q`** (G3 31.6): different heights and `bad(x, x′)`. -/
def RelQ (K : Set (Node.{u} Bool)) (x x' : Fin (n + 1) → Node.{u} Bool) : Prop :=
  tht x ≠ tht x' ∧ Bad K x x'

theorem RelQ.symm {K : Set (Node.{u} Bool)} {x x' : Fin (n + 1) → Node.{u} Bool}
    (h : RelQ K x x') : RelQ K x' x :=
  ⟨h.1.symm, h.2.symm⟩

theorem FSet.exists_mem_BX {B : Set ZFSet.{u}} {y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool}
    {ζ0 : Omega1.{u}} {x : Fin (n + 1) → Node.{u} Bool} (hx : x ∈ FSet B y ζ0) :
    ∃ M, M ∈ BX B y x := by
  obtain ⟨M, -, hMB⟩ := hx.2 _ (isZFClub_countableSubs (X := H_ theta2))
  exact ⟨M, hMB⟩

end FSet

/-! ### The setting of Claim 5.32′ (G3 31.2–31.5) -/

/-- **The setting of Claim 5.32′** (G3 31.2–31.5): `A ⊆ SM` with stationary traces on `H(ℵ₂)`
(5.24⁺ (1)), `Y(N)` finite, `⊆ T` and passing at `N` (5.24⁺ (3)); `B` with `Y(M) = ran (y M)` of
height `δ_M` (5.24⁺ (5)), `y M (j) ↾ ζ0 = w0 j` and `diff(Y(M)) ⊆ ζ0` (31.3); and 5.24⁺ (4). -/
structure Setup531 (tw : Tower.{u}) (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ)
    (K : Set (Node.{u} Bool)) (A : Set ZFSet.{u}) (YA : ZFSet.{u} → Set (Node.{u} Bool))
    (B : Set ZFSet.{u}) (n : ℕ) (y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool)
    (ζ0 : Omega1.{u}) (w0 : Fin (n + 1) → Node.{u} Bool) : Prop where
  A_SM : ∀ N ∈ A, N ∈ tw.SM
  A_stat : IsZFStationary (H_ (aleph 2)) {P | ∃ N ∈ A, P = N ∩ H_ (aleph 2)}
  YA_finite : ∀ N ∈ A, (YA N).Finite
  YA_T : ∀ N ∈ A, YA N ⊆ T
  YA_passes : ∀ N ∈ A, Passes tw T c K (YA N) N
  y_len : ∀ M ∈ B, ∀ j, (y M j).len = dlt M
  y_T : ∀ M ∈ B, ∀ j, y M j ∈ T
  y_w0 : ∀ M ∈ B, ∀ j, (y M j).trunc ζ0 = w0 j
  y_diff : ∀ M ∈ B, ∀ j j', Node.diff (y M j) (y M j') ⊆ Iio ζ0
  fails : ∀ M ∈ B, ∀ N ∈ A, N ∈ M → ¬ Passes tw T c K (YA N ∪ range (y M)) N

namespace Setup531

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {A : Set ZFSet.{u}} {YA : ZFSet.{u} → Set (Node.{u} Bool)}
  {B : Set ZFSet.{u}} {n : ℕ} {y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool} {ζ0 : Omega1.{u}}
  {w0 : Fin (n + 1) → Node.{u} Bool} {x : Fin (n + 1) → Node.{u} Bool}

/-- (U\*) (G3 31.5): the entries of `x ∈ F` have height `ht x`. -/
theorem len_eq (hS : Setup531 tw T c K A YA B n y ζ0 w0) (hx : x ∈ FSet B y ζ0)
    (j : Fin (n + 1)) : (x j).len = tht x := by
  obtain ⟨M, hMB, hlt, hM⟩ := FSet.exists_mem_BX hx
  rw [← hM j, Univ.Node.len_trunc_of_le (by rw [hS.y_len M hMB j]; exact hlt.le)]

/-- The entries of `x ∈ F` lie in `T`. -/
theorem mem_T (hS : Setup531 tw T c K A YA B n y ζ0 w0) (hT : IsATree T)
    (hx : x ∈ FSet B y ζ0) (j : Fin (n + 1)) : x j ∈ T := by
  obtain ⟨M, hMB, -, hM⟩ := FSet.exists_mem_BX hx
  rw [← hM j]
  exact hT.isLowerSet (Univ.Node.trunc_le _ _) (hS.y_T M hMB j)

/-- (U\*) (G3 31.5): `x(j) ↾ ζ0 = w0(j)`. -/
theorem trunc_w0 (hS : Setup531 tw T c K A YA B n y ζ0 w0) (hx : x ∈ FSet B y ζ0)
    (j : Fin (n + 1)) : (x j).trunc ζ0 = w0 j := by
  obtain ⟨M, hMB, -, hM⟩ := FSet.exists_mem_BX hx
  rw [← hM j, trunc_trunc_of_le hx.1.le]
  exact hS.y_w0 M hMB j

/-- (U\*) (G3 31.5): `diff(x) ⊆ ζ0`. -/
theorem diff_sub (hS : Setup531 tw T c K A YA B n y ζ0 w0) (hx : x ∈ FSet B y ζ0)
    (j j' : Fin (n + 1)) : Node.diff (x j) (x j') ⊆ Iio ζ0 := by
  obtain ⟨M, hMB, -, hM⟩ := FSet.exists_mem_BX hx
  rw [← hM j, ← hM j']
  exact (diff_trunc_subset _ _ _).trans (hS.y_diff M hMB j j')

/-- The levels of `F` are countable (G3 31.5): only countably many `x ∈ F` have height `≤ γ`. -/
theorem countable_le (hS : Setup531 tw T c K A YA B n y ζ0 w0) (hT : IsATree T)
    (γ : Omega1.{u}) : {x | x ∈ FSet B y ζ0 ∧ tht x ≤ γ}.Countable := by
  have h : {x | x ∈ FSet B y ζ0 ∧ tht x ≤ γ} ⊆
      ⋃ γ' ∈ Iic γ, {x : Fin (n + 1) → Node.{u} Bool | ∀ j, x j ∈ level T γ'} := by
    rintro x ⟨hx, hxγ⟩
    exact mem_biUnion (x := tht x) hxγ fun j ↦ ⟨hS.mem_T hT hx j, hS.len_eq hx j⟩
  refine ((Omega1.countable_Iic γ).biUnion fun γ' _ ↦ ?_).mono h
  exact Set.countable_pi fun _ ↦ hT.countable_level γ'

end Setup531

/-! ### Claim 5.32′ (G3 32.2–32.12) -/

section Claim

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)} {W : ∀ m : ℕ, KWit T K m} {A : Set ZFSet.{u}}
  {YA : ZFSet.{u} → Set (Node.{u} Bool)} {B : Set ZFSet.{u}} {n : ℕ}
  {y : ZFSet.{u} → Fin (n + 1) → Node.{u} Bool} {ζ0 : Omega1.{u}}
  {w0 : Fin (n + 1) → Node.{u} Bool}

/-- **G3 32.2–32.11** for a thinned family `e = ⟨F_ξ⟩` (blocks of size `m+1`, distinct heights
across blocks, heights `≥ ξ` in `F_ξ`): some `F_α`, `F_β` (`α ≠ β`) have all cross pairs in the
relation of `Q`.

32.2: `N ∈ A` with `⌜e⌝, ζ0 ∈ N`, `β = δ_N`. 32.3: `M_i ∈ B[F_β(i)]` with `N ∈ M_i`. 32.4: Lemma U
(a) at `N` and (4) give `E_i` on which `Y(N) ∪ Y(M_i)` is rejected. 32.5: `P ∈ N` in
`E ∩ ⋂ E_i ∩ E_{⌜e⌝} ∩ E_{ζ0}`, `ν = δ_P`. 32.6: `ζ0 ≤ ζ < ν` with `diff(U) ⊆ ζ`. 32.8–32.9:
`t = F_β(0,0) ↾ ν ∈ Z_0 ∈ P`, G1b-5.9 gives `Z`. 32.10: `s ∈ Z` with `s ⊥ t`,
`γ = Δ(s,t) ∈ K(Y(N)) \ ⋃ K(Y(N) ∪ Y(M_i))`. 32.11: `bad_cross`. -/
theorem core (hAd : Adequate tw T c K W) (hZ : skZ0 ≤ tw.L₀.h) (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (hS : Setup531 tw T c K A YA B n y ζ0 w0) {m : ℕ}
    (e : Omega1.{u} → Fin (m + 1) → Fin (n + 1) → Node.{u} Bool)
    (heF : ∀ ξ i, e ξ i ∈ FSet B y ζ0) (heR : ∀ ξ i i', i ≠ i' → RelQ K (e ξ i) (e ξ i'))
    (heht : ∀ ξ η, ξ ≠ η → ∀ i i', tht (e ξ i) ≠ tht (e η i'))
    (heξ : ∀ ξ i, ξ ≤ tht (e ξ i)) :
    ∃ α β, α ≠ β ∧ ∀ i i', RelQ K (e α i) (e β i') := by
  -- (U*) for the entries
  have hlen : ∀ ξ i j, (e ξ i j).len = tht (e ξ i) := fun ξ i j ↦ hS.len_eq (heF ξ i) j
  have heT : ∀ ξ i j, e ξ i j ∈ T := fun ξ i j ↦ hS.mem_T hT.aTree (heF ξ i) j
  have hew : ∀ ξ i j, (e ξ i j).trunc ζ0 = w0 j := fun ξ i j ↦ hS.trunc_w0 (heF ξ i) j
  have hed : ∀ ξ i j j', Node.diff (e ξ i j) (e ξ i j') ⊆ Iio ζ0 := fun ξ i j j' ↦
    hS.diff_sub (heF ξ i) j j'
  -- 32.2: the side model `N`
  have heH : eCode e ∈ H_ (aleph 2) := eCode_mem_aleph_two e
  have hζH : ordCode ζ0 ∈ H_ (aleph 2) :=
    hereditarilyLt_aleph_one_subset_aleph_two (ordCode_mem_aleph_one ζ0)
  obtain ⟨P0, hP0C, N, hNA, hP0N⟩ :=
    hS.A_stat _ ((isZFClub_countableSubs.clubAbove heH).clubAbove hζH)
  have hN := hS.A_SM N hNA
  rw [mem_clubAbove, mem_clubAbove] at hP0C
  obtain ⟨⟨-, heP0⟩, hζP0⟩ := hP0C
  rw [hP0N, ZFSet.mem_inter] at heP0 hζP0
  have heN : eCode e ∈ N := heP0.1
  have hζN : ordCode ζ0 ∈ N := hζP0.1
  set β := dlt N with hβ
  -- 32.3: the models `M_i`
  have hNθ : N ∈ H_ theta2 := mem_theta2_of_subset_theta1 (tw.mem_SM.mp hN).subset
  have hMi : ∀ i, ∃ M, M ∈ BX B y (e β i) ∧ N ∈ M := by
    intro i
    obtain ⟨M, hMC, hMB⟩ := (heF β i).2 _ (isZFClub_countableSubs.clubAbove hNθ)
    exact ⟨M, hMB, (mem_clubAbove.mp hMC).2⟩
  choose Ms hMsB hNMs using hMi
  -- 32.4: Lemma U (a) at `N` and (4)
  have hEi : ∀ i, ∃ E, tw.IsClubE E ∧ E ∈ N ∧
      ∀ P ∈ E, P ∈ N → Rej T c K (YA N ∪ range (y (Ms i))) P := by
    intro i
    have hMB := (hMsB i).1
    obtain ⟨E, hE, hEN, h | h⟩ := lemmaU_a hAd hT hc
      ((hS.YA_finite N hNA).union (finite_range _))
      (union_subset (hS.YA_T N hNA) (range_subset_iff.mpr (hS.y_T _ hMB))) hN
    · exact ⟨E, hE, hEN, h⟩
    · exact absurd ⟨E, hE, hEN, h⟩ (hS.fails _ hMB N hNA (hNMs i))
  choose Es hEs hEsN hEsrej using hEi
  -- `Y(N)` passes at `N` (3)
  obtain ⟨E, hE, hEN, hEnot⟩ := hS.YA_passes N hNA
  -- 32.5: the model `P`
  have hNb := tw.isBasic_of_mem_SM hN
  have hE' : tw.IsClubE (E ∩ clubAbove tw.E0 (eCode e) ∩ clubAbove tw.E0 (ordCode ζ0)) :=
    (hE.inter (tw.isClubE_clubAbove heH)).inter (tw.isClubE_clubAbove hζH)
  have hE'N : E ∩ clubAbove tw.E0 (eCode e) ∩ clubAbove tw.E0 (ordCode ζ0) ∈ N :=
    hNb.inter_mem _ (hNb.inter_mem _ hEN _ (tw.clubAbove_mem_of_mem_SM hN heH heN)) _
      (tw.clubAbove_mem_of_mem_SM hN hζH hζN)
  obtain ⟨P, hPE', hPN, hPEs⟩ := exists_mem_of_isClubE_fin hN Es hEs hEsN hE' hE'N
  simp only [ZFSet.mem_inter, mem_clubAbove] at hPE'
  obtain ⟨⟨hPE, hPE0, heP⟩, -, hζP⟩ := hPE'
  have hPT := tClosed_of_mem_E0 hAd.tWit_le hPE0
  have hPc := countable_of_mem_E0 hPE0
  have hPb := isBasic_of_mem_E0 hPE0
  set ν := delta1 (P : Set ZFSet.{u}) hPc with hνdef
  have hνN : ν < β := by
    rw [hβ, dlt_eq (tw.countable_of_mem_SM hN)]
    exact delta1_lt_of_mem_E0_of_mem_SM hN hPE0 hPN
  have hζ0ν : ζ0 < ν := (hPb.ordCode_mem_iff_lt_delta1 hPc).mp hζP
  have hν : IsSuccLimit ν := hPb.isSuccLimit_delta1 hPc
  -- (a), (b) of 32.5
  have ha : ¬ Rej T c K (YA N) P := hEnot P hPE hPN
  have hb : ∀ i, Rej T c K (YA N ∪ range (y (Ms i))) P := fun i ↦ hEsrej i P (hPEs i) hPN
  -- heights in `F_β` are `≥ β > ν`
  have hβht : ∀ i j, ν ≤ (e β i j).len := fun i j ↦ by
    rw [hlen]
    exact hνN.le.trans (heξ β i)
  have hβT : ∀ i j γ, (e β i j).trunc γ ∈ T := fun i j γ ↦
    hT.aTree.isLowerSet (Univ.Node.trunc_le _ _) (heT β i j)
  -- 32.6: the level `ζ`
  obtain ⟨ζ', hζ'ν, hζ'⟩ : ∃ ζ' < ν, (⋃ p : (Fin (m + 1) × Fin (n + 1)) ×
      (Fin (m + 1) × Fin (n + 1)), Node.diff ((e β p.1.1 p.1.2).trunc ν)
        ((e β p.2.1 p.2.2).trunc ν)) ⊆ Iio ζ' := by
    refine exists_lt_of_finite_subset_Iio (finite_iUnion fun p ↦ ?_) hν
      (iUnion_subset fun p ↦ ?_)
    · exact hT.coherent (hβT _ _ _) (hβT _ _ _)
    · refine (Node.diff_subset_Iio_left _ _).trans ?_
      rw [Univ.Node.len_trunc_of_le (hβht _ _)]
  set ζ := ζ0 ⊔ ζ' with hζdef
  have hζν : ζ < ν := max_lt hζ0ν hζ'ν
  have hU : ∀ i j i' j', Node.diff ((e β i j).trunc ν) ((e β i' j').trunc ν) ⊆ Iio ζ :=
    fun i j i' j' ↦ (subset_iUnion (fun p : (Fin (m + 1) × Fin (n + 1)) ×
      (Fin (m + 1) × Fin (n + 1)) ↦ Node.diff ((e β p.1.1 p.1.2).trunc ν)
        ((e β p.2.1 p.2.2).trunc ν)) ((i, j), (i', j'))).trans
      (hζ'.trans (Iio_subset_Iio le_sup_right))
  -- 32.8–32.9: `Z_0` and `t`
  set u : Fin (m + 1) → Fin (n + 1) → Node.{u} Bool := fun i j ↦ (e β i j).trunc ζ with hudef
  set t := (e β 0 0).trunc ν with htdef
  have hgood : Good e ζ u β ν := ⟨hζν.le, hβht, fun _ _ ↦ rfl, fun i j ↦ hU i j 0 0⟩
  have htZ0 : t ∈ Z0set e ζ u := ⟨β, ν, hgood, rfl⟩
  have hZ0T : Z0set e ζ u ⊆ T := by
    rintro s ⟨α, ξ, -, rfl⟩
    exact hT.aTree.isLowerSet (Univ.Node.trunc_le _ _) (heT α 0 0)
  have htT : t ∈ T := hZ0T htZ0
  have htlen : t.len = ν := Univ.Node.len_trunc_of_le (hβht 0 0)
  have hZ0P : setCode (Z0set e ζ u) ∈ P := by
    refine setCode_Z0set_mem ((tw.mem_E0.mp hPE0).closed.anti hZ) hPb heP
      ((hPb.ordCode_mem_iff_lt_delta1 hPc).mpr hζν) (tupCode_mem hPb fun i j ↦ ?_)
    refine (hPT.nodeCode_mem_iff hT.aTree.countable_level hPc (hβT i j ζ)).mpr ?_
    rw [Univ.Node.len_trunc_of_le (hζν.le.trans (hβht i j))]
    exact hζν
  -- 32.5 (c): the ideal `I`
  set M' := hPT.toTModel hT.aTree hPc with hM'
  have hI : (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      kSet K (YA N ∪ range (y (Ms i)))) ∈ IdealP M' :=
    prop_5_10_biUnion hT hc M' Finset.univ _ fun i _ ↦ (rej_iff hT.aTree hPT hPc).mp (hb i)
  -- 32.9: G1b-5.9
  obtain ⟨Z, hZP, hZZ0, htZ, hdisj⟩ := prop_5_9 hT hc M' hI hZ0P hZ0T htT
    (by rw [TClosed.toTModel_δ, htlen]) (subset_lowerClosure htZ0)
  -- 32.10: the key observation
  have hnd : ¬ Disjoint (deltaSet Z t) (kSet K (YA N)) := fun hd ↦
    ha ((rej_iff hT.aTree hPT hPc).mpr ((mem_IdealP_iff' M').mpr
      ⟨Z, hZP, hZZ0.trans hZ0T, t, htT, by rw [TClosed.toTModel_δ, htlen], htZ, hd⟩))
  obtain ⟨γ, hγΔ, hγK⟩ := Set.not_disjoint_iff.mp hnd
  have hγI : γ ∉ ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      kSet K (YA N ∪ range (y (Ms i))) := fun h ↦ Set.disjoint_left.mp hdisj hγΔ h
  obtain ⟨s, hsZ, hst, rfl⟩ := mem_deltaSet.mp hγΔ
  obtain ⟨α, ξ, hgα, rfl⟩ := hZZ0 hsZ
  have hαβ : α ≠ β := by
    intro h
    rw [h] at hst
    exact not_isTreeIncompatible_trunc (e β 0 0) ξ ν hst
  have hγν : Node.delta ((e α 0 0).trunc ξ) t < ν := by
    have := Node.delta_lt_len_right hst
    rwa [htlen] at this
  -- 32.10 (iii)
  have hK : ∀ i, ∃ j, (e β i j).trunc (Node.delta ((e α 0 0).trunc ξ) t) ∉ K := by
    intro i
    have hγi : Node.delta ((e α 0 0).trunc ξ) t ∉ kSet K (YA N ∪ range (y (Ms i))) :=
      fun h ↦ hγI (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, h⟩)
    obtain ⟨x, hx, hγx, hxK⟩ : ∃ x ∈ YA N ∪ range (y (Ms i)),
        Node.delta ((e α 0 0).trunc ξ) t < x.len ∧
          x.trunc (Node.delta ((e α 0 0).trunc ξ) t) ∉ K := by
      by_contra hcon
      refine hγi fun x hx hlt ↦ ?_
      by_contra hxK
      exact hcon ⟨x, hx, hlt, hxK⟩
    rcases hx with hx | ⟨j, rfl⟩
    · exact absurd (hγK x hx hγx) hxK
    · refine ⟨j, ?_⟩
      obtain ⟨-, -, hMj⟩ := hMsB i
      rw [← hMj j, trunc_trunc_of_le (hγν.le.trans (hνN.le.trans (heξ β i)))]
      exact hxK
  -- 32.11
  have hcross := bad_cross (K := K) (ζ0 := ζ0) (w0 := w0) (ea := e α) (eb := e β) (i0 := 0)
    (j0 := 0) le_sup_left hζν hgα.1 hβht (hew β) (hed β) hU hgα.2.1 hgα.2.2.1 hgα.2.2.2
    (fun i i' h ↦ (heR α i i' h).2) hst hK
  exact ⟨α, β, hαβ, fun i i' ↦ ⟨heht α β hαβ i i', hcross i i'⟩⟩

/-- **Claim 5.32′** (G3 §3.6): `Q = QPoset F RelQ` is ccc. -/
theorem claim_5_32' (hAd : Adequate tw T c K W) (hZ : skZ0 ≤ tw.L₀.h)
    (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hS : Setup531 tw T c K A YA B n y ζ0 w0) :
    HasCCC (QPoset (FSet B y ζ0) (RelQ K)) :=
  hasCCC_of_cross (fun _ _ h ↦ h.symm) tht (hS.countable_le hT.aTree)
    fun _ e heF heR heht heξ ↦ core hAd hZ hT hc hS e heF heR heht heξ

end Claim

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
