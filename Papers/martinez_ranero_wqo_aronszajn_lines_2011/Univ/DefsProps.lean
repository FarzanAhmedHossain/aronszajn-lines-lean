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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsTree
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreStatements

/-!
# Shared definitions, part 4: the interface propositions

The propositions through which the parts of the proof talk to each other:

* `EmbedOfH` (G2 §1.3, Theorem A; proved as `embedOfH`).
* `BasisN` (blueprint §2.4; G1c §1.4, verbatim; proved as `basisN_of (hK : PhiPFA)`).
* `PhiProp` ([U] Thm 4.2 for `F`; blueprint K5 row), `KLMVPhi` ([KLMV]'s `ϕ(F)` as (N1)–(N3);
  GF6 §5.1, with `acc` the strict accumulation points of Decision D-acc), and `PhiPFA` (R1 = K5;
  GF6 §5.1; K §0; proved as `phiPFA`).

These are plain `@[expose] def`s used as theorem arguments; each is proved unconditionally
(`embedOfH`, `BasisN.basisN`, `phiPFA`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

/-- **`EmbedOfH`** (G2 §1.3, Theorem A): under PFA, if `A` is an Aronszajn line and `D` is a
Countryman, ℵ₁-dense, non-stationary line such that every uncountable `X ⊆ A` contains a copy of `D`
(hypothesis (H)(A,D)), then `A ↪o D`. -/
def EmbedOfH : Prop := Forcing.ProperForcingAxiom.{u} →
  ∀ (A : Type u) [LinearOrder A] (D : Type u) [LinearOrder D], Order.IsAronszajnLine A →
    IsCountryman D → IsAleph1Dense D → IsNonStationary D →
    (∀ X : Set A, ¬ X.Countable → Nonempty (D ↪o X)) → Nonempty (A ↪o D)

/-- **`BasisN`** (blueprint §2.4; G1c §1.4, verbatim): the Aronszajn half of Moore's five-element
basis, as used in [U] Lemma 4.4. Under PFA, for every Countryman `C`, every Aronszajn line contains
a copy of `C` or of `Cᵒᵈ`. -/
def BasisN : Prop := Forcing.ProperForcingAxiom.{u} →
  ∀ (C : Type u) [LinearOrder C], IsCountryman C →
    ∀ (X : Type u) [LinearOrder X], Order.IsAronszajnLine X →
      Nonempty (C ↪o X) ∨ Nonempty (Cᵒᵈ ↪o X)

/-- **`PhiProp T F`**: the conclusion of [U] Thm 4.2 for the family `F` (blueprint K5 row; GF6 §1.3,
Lemma K5T). There are `U_ξ ∈ F ∪ {∅}`, `V_ξ ∈ F^⊥ ∪ {∅}` and a club `E` such that every `t ∈ T` with
`len t ∈ E` lies in some `V_ξ` with `ξ < len t`, or there is `δ_t < len t` such that for all
`ν ∈ E ∩ (δ_t, len t)` some `U_ξ` with `ξ < ν` contains `t ↾ ν`. -/
def PhiProp {β : Type} (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) : Prop :=
  ∃ (U V : Omega1.{u} → Set (Node.{u} β)) (E : Set Omega1.{u}), IsClub E ∧
    (∀ ξ, U ξ ∈ F ∨ U ξ = ∅) ∧ (∀ ξ, V ξ ∈ perp T F ∨ V ξ = ∅) ∧
    ∀ t ∈ T, t.len ∈ E →
      (∃ ξ < t.len, t ∈ V ξ) ∨
        ∃ δt < t.len, ∀ ν ∈ E, δt < ν → ν < t.len → ∃ ξ < ν, t.trunc ν ∈ U ξ

/-- **`KLMVPhi T F`**: [KLMV]'s `ϕ(F)` (§2) read as (N1)–(N3) (GF6 §3.11.0, §5.1; K §3.9).
There are a club `E` and `N : ω₁ → Set (Set (Node β))` with (N1) `N ν` countable and
`⊆ F ∪ F^⊥` for `ν ∈ E`; (N2) `N ν = ⋃_{ξ ∈ E ∩ ν} N ξ` at strict accumulation points `ν ∈ acc E`
(Decision D-acc); (N3) every `t ∈ T` with `len t = ν ∈ E` has its restrictions to the points of `E`
in a final segment of `ν` in members of `F ∩ N ξ`, or lies in a member of `F^⊥ ∩ N ν`. -/
def KLMVPhi {β : Type} (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) : Prop :=
  ∃ (E : Set Omega1.{u}) (N : Omega1.{u} → Set (Set (Node.{u} β))), IsClub E ∧
    (∀ ν ∈ E, (N ν).Countable ∧ N ν ⊆ F ∪ perp T F) ∧
    (∀ ν ∈ acc E, N ν = ⋃ ξ ∈ E ∩ Set.Iio ν, N ξ) ∧
    ∀ ν ∈ E, ∀ t ∈ T, t.len = ν →
      (∃ νt < ν, ∀ ξ ∈ E, νt < ξ → ξ < ν → ∃ A ∈ F ∩ N ξ, t.trunc ξ ∈ A) ∨
      ∃ B ∈ perp T F ∩ N ν, t ∈ B

/-- **`PhiPFA`** (R1 = K5; GF6 §5.1; K §0): under PFA, for every countable alphabet `β`, every
A-tree `T ⊆ β^{<ω₁}` and every family `F` of subtrees of `T`, `PhiProp T F` holds. `β : Type` covers
both uses (`Bool` in GF6 K6, `Fin n → Bool` in G3 U.3). -/
def PhiPFA : Prop := Forcing.ProperForcingAxiom.{u} →
  ∀ (β : Type) [Countable β] (T : Set (Node.{u} β)), IsATree T →
    ∀ F : Set (Set (Node.{u} β)), (∀ U ∈ F, IsSubtree T U) → PhiProp T F

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
