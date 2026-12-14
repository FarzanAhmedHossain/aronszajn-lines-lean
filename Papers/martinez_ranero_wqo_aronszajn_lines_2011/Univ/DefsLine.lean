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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsOmega1
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# Shared definitions, part 3: order notions on lines

* `IsAleph1Dense` (GF6 §1.2, with the `±∞` clauses; G2 §1.2 (AD)).
* `IsNonStationary` (GF6 §1.2; G2 §1.2; blueprint F6).
* `deltaA` (blueprint F2; GF6 §1.1; G2 §1.4): `Δ_L(x,y) = min {‖z‖ : min(x,y) ≤ z < max(x,y)}` for
  an enumeration `ι : L ≃ ω₁`.
* `Respects` (G2 §5, GF6 §1.1): Moore's Def 3.2, conditions (R1) and (R2).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

/-! ### `ℵ₁`-dense lines (GF6 §1.2) -/

/-- **ℵ₁-dense** ([U] p.10003; GF6 §1.2, settling G2 [UNSURE-2]): every interval `(a,b)` with
`a < b` in `L ∪ {−∞,+∞}` is uncountable. For lines of size `≤ ℵ₁` this is Moore's
"`|(a,b)_L| = ℵ₁`". -/
def IsAleph1Dense (L : Type*) [LinearOrder L] : Prop :=
  Uncountable L ∧ (∀ a b : L, a < b → ¬ (Set.Ioo a b).Countable) ∧
  (∀ b : L, ¬ (Set.Iio b).Countable) ∧ (∀ a : L, ¬ (Set.Ioi a).Countable)

/-! ### Non-stationary lines (GF6 §1.2) -/

/-- **Non-stationary** ([U] p.10003; GF6 §1.2; G2 §1.2): a continuous increasing filtration
`(D ξ)_{ξ<ω₁}` of `L` by countable sets such that, for every `ξ` and `x ∉ D ξ`, the convex component
of `x` in `L ∖ D ξ` has neither a least nor a greatest element. On a subset `S`, apply it to the
subtype `↥S` (GF6 §5.6). -/
def IsNonStationary (L : Type u) [LinearOrder L] : Prop :=
  ∃ D : Omega1.{u} → Set L, (∀ ξ, (D ξ).Countable) ∧ Monotone D ∧
    (∀ l, Order.IsSuccLimit l → D l = ⋃ ξ < l, D ξ) ∧ (⋃ ξ, D ξ) = Set.univ ∧
    ∀ ξ x, x ∉ D ξ → (¬ ∃ m, IsLeast (Set.ordConnectedComponent (D ξ)ᶜ x) m) ∧
                     (¬ ∃ m, IsGreatest (Set.ordConnectedComponent (D ξ)ᶜ x) m)

/-! ### `Δ` and respect (G2 §1.4, §5; GF6 §1.1) -/

/-- `Δ_L(x,y) := min {‖z‖ : min(x,y) ≤ z < max(x,y)}` for an enumeration `ι : L ≃ ω₁` (blueprint F2;
G2 §1.4; GF6 §1.1). The value at `x = y` (`⊥`) is never used. -/
noncomputable def deltaA {L : Type*} [LinearOrder L] (ι : L ≃ Omega1.{u}) (x y : L) : Omega1.{u} :=
  sInf (ι '' Set.Ico (min x y) (max x y))

/-- A finite partial map `q ⊆ A × D` respects `ε` (Moore Def 3.2; G2 §1.4, §5; GF6 §1.1):
(R1) `‖x‖ < ε ↔ ‖q x‖ < ε`, and (R2) `Δ_A(x,y) < ε ↔ Δ_D(q x, q y) < ε` for `x ≠ y` in `dom q`. -/
def Respects {A D : Type*} [LinearOrder A] [LinearOrder D] (ιA : A ≃ Omega1.{u})
    (ιD : D ≃ Omega1.{u}) (q : Finset (A × D)) (ε : Omega1.{u}) : Prop :=
  (∀ p ∈ q, ιA p.1 < ε ↔ ιD p.2 < ε) ∧
  ∀ p ∈ q, ∀ p' ∈ q, p.1 ≠ p'.1 → (deltaA ιA p.1 p'.1 < ε ↔ deltaA ιD p.2 p'.2 < ε)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
