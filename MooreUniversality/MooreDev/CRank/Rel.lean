/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.SumTools
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Rat.Encodable

/-!
# [MR] §4: the condensation relation `x ∼ y`

For a linear order `X` and a fixed line `C`, `condRel C X x y` says that the closed interval
`[x, y]` embeds into a sum `∑_{i ∈ I} A_i` with `I ⪯ ℚ` and every `A_i ∈ {C, C*}` ([MR] §4,
before Definition 4.2). The summands are encoded by a labelling `s : I → Bool` and the type family
`piece C : Bool → Type u` (`piece C true = C`, `piece C false = Cᵒᵈ`).

## Main declarations

- `piece`: the summands `C` and `C*`.
- `condRel`: the relation `x ∼ y`.
- `condRel_refl`, `condRel_symm`, `condRel_trans`: `∼` is an equivalence relation (the first one
  needs `Nonempty C`).
- `condRel_of_le_of_le`: classes of `∼` are convex.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, §4.
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank

open PaperLib.Order.Laver Sum

/-- The summands allowed in a condensation sum: `piece C true = C`, `piece C false = C*`. -/
def piece (C : Type u) [LinearOrder C] : Bool → Type u
  | true => C
  | false => Cᵒᵈ

instance instLinearOrderPiece (C : Type u) [LinearOrder C] : ∀ b, LinearOrder (piece C b)
  | true => inferInstanceAs (LinearOrder C)
  | false => inferInstanceAs (LinearOrder Cᵒᵈ)

instance instNonemptyPiece (C : Type u) [LinearOrder C] [Nonempty C] :
    ∀ b, Nonempty (piece C b)
  | true => inferInstanceAs (Nonempty C)
  | false => inferInstanceAs (Nonempty Cᵒᵈ)

/-- **The condensation relation** ([MR] §4): `x ∼ y` iff `[x, y] ⪯ ∑_{i ∈ I} A_i` for some
`I ⪯ ℚ` and summands `A_i ∈ {C, C*}`. Here `[x, y]` is the unordered interval `Set.uIcc x y`. -/
def condRel (C : Type u) [LinearOrder C] (X : Type v) [LinearOrder X] (x y : X) : Prop :=
  ∃ (I : Type u) (_ : LinearOrder I) (s : I → Bool),
    Emb I ℚ ∧ Emb (Set.uIcc x y) (Σₗ i, piece C (s i))

variable {C : Type u} [LinearOrder C] {X : Type v} [LinearOrder X]

/-- `∼` passes to subintervals. -/
theorem condRel_of_subset {x y a b : X} (h : condRel C X x y)
    (hab : Set.uIcc a b ⊆ Set.uIcc x y) : condRel C X a b := by
  obtain ⟨I, _, s, hI, hS⟩ := h
  exact ⟨I, _, s, hI, (Emb.ofStrictMono (Set.inclusion hab) fun _ _ h ↦ h).trans hS⟩

/-- `∼` is reflexive (when `C` is nonempty). -/
theorem condRel_refl [Nonempty C] (x : X) : condRel C X x x := by
  obtain ⟨c⟩ := ‹Nonempty C›
  refine ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ true,
    Emb.ofStrictMono (fun _ ↦ (0 : ℚ)) fun a b h ↦ absurd h (by simp), ?_⟩
  refine Emb.ofStrictMono (fun _ ↦ toLex (⟨PUnit.unit, (c : piece C true)⟩ :
    Σ _ : PUnit.{u + 1}, piece C true)) fun a b h ↦ ?_
  have ha : a.1 = x := by simpa using a.2
  have hb : b.1 = x := by simpa using b.2
  exact absurd (Subtype.ext (ha.trans hb.symm)) h.ne

/-- `∼` is symmetric. -/
theorem condRel_symm {x y : X} (h : condRel C X x y) : condRel C X y x :=
  condRel_of_subset h (Set.uIcc_comm y x).le

/-- Classes of `∼` are convex: `x ≤ y ≤ z` and `x ∼ z` imply `x ∼ y`. -/
theorem condRel_of_le_of_le {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) (h : condRel C X x z) :
    condRel C X x y :=
  condRel_of_subset h (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.Icc_subset_uIcc ⟨hxy, hyz⟩))

/-- Gluing: if `x ≤ y ≤ z`, then `[x, z] ⪯ [x, y] + [y, z]`, up to embeddings of the pieces. -/
theorem emb_Icc_glue {x y z : X} {P : Type*} {Q : Type*} [LinearOrder P] [LinearOrder Q]
    (hP : Emb (Set.Icc x y) P) (hQ : Emb (Set.Icc y z) Q) : Emb (Set.Icc x z) (P ⊕ₗ Q) := by
  classical
  obtain ⟨f⟩ := hP
  obtain ⟨g⟩ := hQ
  refine Emb.ofStrictMono (fun p ↦ if h : p.1 < y then toLex (Sum.inl (f ⟨p.1, p.2.1, h.le⟩))
    else toLex (Sum.inr (g ⟨p.1, not_lt.mp h, p.2.2⟩))) fun p q hpq ↦ ?_
  have hpq' : p.1 < q.1 := hpq
  by_cases hp : p.1 < y <;> by_cases hq : q.1 < y <;> simp only [hp, hq, dite_true, dite_false]
  · exact Lex.inl_strictMono (f.strictMono hpq')
  · exact Lex.inl_lt_inr _ _
  · exact absurd (hpq'.trans hq) hp
  · exact Lex.inr_strictMono (g.strictMono hpq')

/-- Two condensation sums side by side form a condensation sum over `I ⊕ₗ J`. -/
theorem emb_sum_sigma {I J : Type u} [LinearOrder I] [LinearOrder J] (s : I → Bool)
    (t : J → Bool) :
    Emb ((Σₗ i, piece C (s i)) ⊕ₗ (Σₗ j, piece C (t j)))
      (Σₗ k : I ⊕ₗ J, piece C (Sum.elim s t (ofLex k))) := by
  let T := Σₗ k : I ⊕ₗ J, piece C (Sum.elim s t (ofLex k))
  let eL : (Σₗ i, piece C (s i)) → T := fun a ↦ toLex
    (⟨toLex (inl (ofLex a).1), (ofLex a).2⟩ : Σ k : I ⊕ₗ J, piece C (Sum.elim s t (ofLex k)))
  let eR : (Σₗ j, piece C (t j)) → T := fun b ↦ toLex
    (⟨toLex (inr (ofLex b).1), (ofLex b).2⟩ : Σ k : I ⊕ₗ J, piece C (Sum.elim s t (ofLex k)))
  have heL : StrictMono eL := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ (Lex.inl_strictMono h)
    · exact Sigma.Lex.right _ _ h
  have heR : StrictMono eR := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ (Lex.inr_strictMono h)
    · exact Sigma.Lex.right _ _ h
  refine Emb.ofStrictMono (fun w ↦ Sum.elim eL eR (ofLex w)) ?_
  rintro (a | b) (a' | b') h
  · exact heL (Lex.inl_lt_inl_iff.1 h)
  · exact Sigma.Lex.left _ _ (Lex.inl_lt_inr _ _)
  · exact absurd h Lex.not_inr_lt_inl
  · exact heR (Lex.inr_lt_inr_iff.1 h)

/-- `I, J ⪯ ℚ` implies `I ⊕ₗ J ⪯ ℚ`. -/
theorem emb_sumLex_rat {I J : Type u} [LinearOrder I] [LinearOrder J] (hI : Emb I ℚ)
    (hJ : Emb J ℚ) : Emb (I ⊕ₗ J) ℚ := by
  obtain ⟨f⟩ := hI
  obtain ⟨g⟩ := hJ
  have : Countable I := f.injective.countable
  have : Countable J := g.injective.countable
  have : Countable (I ⊕ₗ J) := inferInstanceAs (Countable (I ⊕ J))
  exact Order.embedding_from_countable_to_dense (I ⊕ₗ J) ℚ

/-- Transitivity in the main case `x ≤ y ≤ z`. -/
theorem condRel_trans_of_le {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) (h₁ : condRel C X x y)
    (h₂ : condRel C X y z) : condRel C X x z := by
  obtain ⟨I, _, s, hI, hS⟩ := h₁
  obtain ⟨J, _, t, hJ, hT⟩ := h₂
  refine ⟨I ⊕ₗ J, inferInstance, fun k ↦ Sum.elim s t (ofLex k), emb_sumLex_rat hI hJ, ?_⟩
  rw [Set.uIcc_of_le hxy] at hS
  rw [Set.uIcc_of_le hyz] at hT
  rw [Set.uIcc_of_le (hxy.trans hyz)]
  exact (emb_Icc_glue hS hT).trans (emb_sum_sigma s t)

/-- Transitivity, for `x ≤ z`. -/
private theorem condRel_trans_aux {x y z : X} (hxz : x ≤ z) (h₁ : condRel C X x y)
    (h₂ : condRel C X y z) : condRel C X x z := by
  rcases lt_or_ge y x with hyx | hxy
  · exact condRel_of_subset h₂ (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨hyx.le, hxz⟩)
      Set.right_mem_uIcc)
  rcases le_or_gt y z with hyz | hzy
  · exact condRel_trans_of_le hxy hyz h₁ h₂
  · exact condRel_of_subset h₁ (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.Icc_subset_uIcc ⟨hxz, hzy.le⟩))

/-- `∼` is transitive. -/
theorem condRel_trans {x y z : X} (h₁ : condRel C X x y) (h₂ : condRel C X y z) :
    condRel C X x z := by
  rcases le_total x z with hxz | hzx
  · exact condRel_trans_aux hxz h₁ h₂
  · exact condRel_symm (condRel_trans_aux hzx (condRel_symm h₂) (condRel_symm h₁))

/-- `∼` is an equivalence relation (when `C` is nonempty). -/
theorem condRel_equivalence [Nonempty C] : Equivalence (condRel C X) :=
  ⟨condRel_refl, condRel_symm, condRel_trans⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.CRank
