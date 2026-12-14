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
   This module is part of a new proof of Moore's dichotomy (J. T. Moore, Math. Res. Lett. 16
   (2009), Proposition 6.1, stated there without proof), which [MR] cites as Theorem 3.12; the
   proof is not adapted from [MR] or from Moore's paper.
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Facts
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Oriented

/-!
# Moore's dichotomy, part 1: admissible points, room-making, pointed intervals

First file of the proof of Moore's dichotomy (Moore 2009, Proposition 6.1, corrected; cited as
[MR] Theorem 3.12): under `PFA`, every Aronszajn line `A` is bi-embeddable with `η_C`, or has a
nonempty interval bi-embeddable with `C` or with `C*`. The proof outline is in the module
docstring of `Univ/Dichotomy/Main.lean`.

This file contains the basic notions and the two lemmas that do not involve the fusion.

* **Lemma AP** (ZFC, `exists_admissible`): every uncountable subset `S` of an Aronszajn line has
  an *admissible* point, a point `x ∈ S` with uncountably many points of `S` on each side.
* **Lemma F** (`MA(ℵ₁)`, `exists_family`): a copy of a Countryman line `C` inside an interval `K`
  gives a family `(J_c)_{c ∈ C}` of uncountable intervals inside `K`, ordered as `C`. This is
  where `MA(ℵ₁)` enters, through [MR] Fact 3.11 (`C ×ₗ C ⪯ C`).
* **Definitions**: pointed intervals (`PInt`) and `C`-mixed lines (`Mixed`).

## Main declarations

- `exists_admissible`: Lemma AP.
- `exists_family`: Lemma F.
- `PInt`: pointed intervals `(J, x)`.
- `Mixed`: every uncountable interval contains copies of `C` and of `C*`.
- `zeta_cases`: case split on the elements of `ζ_C = C* ⊕ₗ (1 ⊕ₗ C)`.
- `incl`: inclusion of sets as an order embedding.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Fact 3.11 and Theorem 3.12.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open PaperLib.Order.Laver Set

namespace Dichotomy

section Admissible

variable {A : Type u} [LinearOrder A]

/-- **Lemma AP** (admissible points; ZFC). In an Aronszajn line `A`, every uncountable set `S`
has a point `x ∈ S` with uncountably many points of `S` on each side.

Proof: the points of `S` with countably many points of `S` below form a set with a countable
cofinal subset (`A` has no copy of `ω₁`), so they are countably many; dually for the points with
countably many points of `S` above (no copy of `ω₁*`). Any other point of `S` works. -/
theorem exists_admissible (hA : Order.IsAronszajnLine A) {S : Set A} (hS : ¬ S.Countable) :
    ∃ x ∈ S, ¬ (S ∩ Iio x).Countable ∧ ¬ (S ∩ Ioi x).Countable := by
  obtain ⟨-, h1, h2, -⟩ := isAronszajnLine_iff_forall_countable.{u, u}.mp hA
  have h1' : ¬ Emb Omega1.{u} A := fun ⟨f⟩ ↦ h1.false f
  have h2' : ¬ Emb (Omega1.{u})ᵒᵈ A := fun ⟨f⟩ ↦ h2.false f
  let L : Set A := {x | x ∈ S ∧ (S ∩ Iio x).Countable}
  let R : Set A := {x | x ∈ S ∧ (S ∩ Ioi x).Countable}
  have hL : L.Countable := by
    obtain ⟨T, hTL, hTc, hcof⟩ := exists_countable_cofinal h1' L
    refine (hTc.biUnion fun t ht ↦ (hTL ht).2.union (countable_singleton t)).mono ?_
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcof x hx
    refine mem_biUnion ht ?_
    rcases hxt.lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr h
  have hR : R.Countable := by
    obtain ⟨T, hTR, hTc, hcoi⟩ := exists_countable_coinitial h2' R
    refine (hTc.biUnion fun t ht ↦ (hTR ht).2.union (countable_singleton t)).mono ?_
    intro x hx
    obtain ⟨t, ht, htx⟩ := hcoi x hx
    refine mem_biUnion ht ?_
    rcases htx.lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr h.symm
  obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S, x ∉ L ∪ R := by
    by_contra h
    push Not at h
    exact hS ((hL.union hR).mono fun x hx ↦ h x hx)
  exact ⟨x, hxS, fun hc ↦ hx (Or.inl ⟨hxS, hc⟩), fun hc ↦ hx (Or.inr ⟨hxS, hc⟩)⟩

end Admissible

section Family

variable {A : Type u} [LinearOrder A]

/-- **Lemma F** (room-making; `MA(ℵ₁)`). A copy `e : C ↪o K` of a Countryman line `C` inside an
order-convex set `K` yields a `C`-indexed family `(J_c)_{c ∈ C}` of uncountable order-convex
subsets of `K` with `J_c < J_{c'}` whenever `c < c'`.

Proof: [MR] Fact 3.11 (`fact_3_11`, from Moore's minimality theorem and `MA(ℵ₁)`) gives
`g : C ×ₗ C ↪o C`; take `J_c` to be the convex hull of `e (g ({c} × C))`. -/
theorem exists_family (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {K : Set A} (hK : K.OrdConnected)
    (e : C ↪o K) :
    ∃ J : C → Set A, (∀ c, (J c).OrdConnected) ∧ (∀ c, ¬ (J c).Countable) ∧ (∀ c, J c ⊆ K) ∧
      ∀ c c', c < c' → ∀ y ∈ J c, ∀ y' ∈ J c', y < y' := by
  obtain ⟨-, ⟨g⟩⟩ := fact_3_11 hMA hC
  let h : C ×ₗ C → A := fun p ↦ ((e (g p) : K) : A)
  have hh : StrictMono h := fun p q hpq ↦ by
    change ((e (g p) : K) : A) < ((e (g q) : K) : A)
    exact Subtype.coe_lt_coe.mpr (e.strictMono (g.strictMono hpq))
  have hmem : ∀ p, h p ∈ K := fun p ↦ (e (g p)).2
  let J : C → Set A := fun c ↦ {y | ∃ a b : C, h (toLex (c, a)) ≤ y ∧ y ≤ h (toLex (c, b))}
  refine ⟨J, fun c ↦ ⟨?_⟩, fun c ↦ ?_, fun c ↦ ?_, ?_⟩
  · rintro y ⟨a, b, hay, -⟩ y' ⟨a', b', -, hyb'⟩ z ⟨hyz, hzy'⟩
    exact ⟨a, b', hay.trans hyz, hzy'.trans hyb'⟩
  · have : Uncountable C := hC.uncountable
    have hinj : Function.Injective fun a : C ↦ h (toLex (c, a)) := fun a b hab ↦ by
      replace hab : h (toLex (c, a)) = h (toLex (c, b)) := hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hh (show (toLex (c, a) : C ×ₗ C) < toLex (c, b) from
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩))).ne hab
      · exact (hh (show (toLex (c, b) : C ×ₗ C) < toLex (c, a) from
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩))).ne hab.symm
    intro hc
    refine Universality.not_countable_range hinj (hc.mono ?_)
    rintro _ ⟨a, rfl⟩
    exact ⟨a, a, le_rfl, le_rfl⟩
  · rintro y ⟨a, b, hay, hyb⟩
    exact hK.out (hmem _) (hmem _) ⟨hay, hyb⟩
  · rintro c c' hcc' y ⟨a, b, -, hyb⟩ y' ⟨a', b', ha'y', -⟩
    exact hyb.trans_lt ((hh (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hcc'))).trans_le ha'y')

end Family

/-- A *pointed interval* `(J, x)` of `A`: an order-convex set `J` with a point `x ∈ J` that has
uncountably many points of `J` on each side. The fusion of `Fusion.lean` runs through pointed
intervals. -/
structure PInt (A : Type u) [LinearOrder A] where
  /-- The interval. -/
  J : Set A
  /-- The base point. -/
  x : A
  /-- The base point lies in the interval. -/
  mem : x ∈ J
  /-- The interval is order-convex. -/
  conn : J.OrdConnected
  /-- Uncountably many points of `J` lie below `x`. -/
  left : ¬ (J ∩ Iio x).Countable
  /-- Uncountably many points of `J` lie above `x`. -/
  right : ¬ (J ∩ Ioi x).Countable

/-- `A` is *`C`-mixed*: every uncountable interval `I` of `A` contains a copy of `C` and a copy of
`C*`. The two cases of the dichotomy are "`A` is `C`-mixed" (then `η_C ⪯ A`, `emb_of_mixed`) and
"some uncountable interval omits `C` or `C*`" (then that interval is bi-embeddable with `C*` or
`C`, `equi_of_isEmpty_orderDual`). -/
def Mixed (C : Type u) [LinearOrder C] (A : Type u) [LinearOrder A] : Prop :=
  ∀ I : Set A, I.OrdConnected → ¬ I.Countable → Nonempty (C ↪o I) ∧ Nonempty (Cᵒᵈ ↪o I)

section Split

variable {A : Type u} [LinearOrder A] {C : Type u} [LinearOrder C]

omit [LinearOrder C] in
/-- Every element of `ζ_C = C* ⊕ₗ (1 ⊕ₗ C)` (`MooreZeta C`) is in the left copy `C*`, is the
centre `0` (`MooreZeta.zero C`), or is in the right copy `C`. -/
theorem zeta_cases (z : MooreZeta C) :
    (∃ d : Cᵒᵈ, z = toLex (Sum.inl d)) ∨ z = MooreZeta.zero C ∨
      ∃ c : C, z = toLex (Sum.inr (toLex (Sum.inr c))) := by
  rcases z with d | w
  · exact Or.inl ⟨d, rfl⟩
  · rcases w with u | c
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨c, rfl⟩)

end Split

/-- Inclusion `S ⊆ T` of subsets of a linear order, as an order embedding `S ↪o T`. -/
def incl {A : Type u} [LinearOrder A] {S T : Set A} (h : S ⊆ T) : S ↪o T :=
  OrderEmbedding.ofStrictMono (Set.inclusion h) fun _ _ hab ↦ hab

end Dichotomy

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
