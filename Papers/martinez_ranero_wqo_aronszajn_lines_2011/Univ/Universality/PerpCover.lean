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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Closure

/-!
# Theorem K6 (Moore Thm 4.3 from two instances of Thm 4.2; GF6 §3.11)

Let `T` be an A-tree and `F` a family with `F^⊥⊥ = F`. From `PhiProp T F` and `PhiProp T F^⊥`
(two instances of K5 = [U] Thm 4.2) we get `(U ξ)_{ξ<ω₁} ⊆ F ∪ F^⊥` and a club `E` such that every
`t ∈ T` with `len t ∈ E` lies in some `U ξ` with `ξ < len t` (`exists_cover_of_phiProp`; ZFC).
Under PFA and with `β` countable, both instances come from `PhiPFA` (`exists_cover_of_perp_perp`).

* K6.1–K6.2: the two instances; `(F^⊥)^⊥ = F` turns `V′ ξ ∈ (F^⊥)^⊥ ∪ {∅}` into `V′ ξ ∈ F ∪ {∅}`.
* K6.3 (`exists_bound_inter`): `U ξ ∩ U′ ξ′` is countable; `g` bounds the lengths, `E₃` is the
  set of closure points of `g`, and `D = acc (E₁ ∩ E₂ ∩ E₃)` (strict `acc`, ED1).
* K6.4: at `len t ∈ D`, the alternatives (b) and (b′) of the two instances exclude each other.
* K6.5: interleaving by a bijection `π : ω₁ ⊔ ω₁ ≃ ω₁` (`nonempty_sum_equiv_omega1`) and the club
  `E₄` of closure points of `ζ ↦ π (inl ζ)` and `ζ ↦ π (inr ζ)`.
* K6.6 (the padding fix): empty slots are padded with a fixed `P ∈ F ∪ F^⊥`, which exists since
  `F^⊥ = ∅` forces `F = ∅^⊥ ∋ T`. (Padding with `T` itself, as in two earlier notes, is wrong when
  `F ≠ ∅ ≠ F^⊥`.)
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

namespace Universality

variable {β : Type}

/-- A bijection `π : ω₁ ⊔ ω₁ ≃ ω₁` (GF6 §3.11 K6.5). -/
theorem nonempty_sum_equiv_omega1 : Nonempty (Omega1.{u} ⊕ Omega1.{u} ≃ Omega1.{u}) := by
  refine Cardinal.eq.mp ?_
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk _)]

/-- **K6.3** (GF6 §3.11), the bound `g`: if every `A ξ ∩ B ξ′` is countable, there is
`g : ω₁ → ω₁` with `len t < g ζ` for every `t ∈ A ξ ∩ B ξ′` with `ξ, ξ′ ≤ ζ`. -/
theorem exists_bound_inter {A B : Omega1.{u} → Set (Node.{u} β)}
    (h : ∀ ξ ξ', (A ξ ∩ B ξ').Countable) :
    ∃ g : Omega1.{u} → Omega1.{u}, ∀ ζ ξ ξ', ξ ≤ ζ → ξ' ≤ ζ → ∀ t ∈ A ξ ∩ B ξ', t.len < g ζ := by
  have hc : ∀ ζ : Omega1.{u}, ((fun t : Node.{u} β ↦ t.len) ''
      ⋃ ξ ∈ Iic ζ, ⋃ ξ' ∈ Iic ζ, A ξ ∩ B ξ').Countable := fun ζ ↦
    ((Omega1.countable_Iic ζ).biUnion fun ξ _ ↦
      (Omega1.countable_Iic ζ).biUnion fun ξ' _ ↦ h ξ ξ').image _
  choose g hg using fun ζ ↦ Omega1.exists_gt_of_countable (hc ζ)
  exact ⟨g, fun ζ ξ ξ' hξ hξ' t ht ↦ hg ζ _ ⟨t, mem_biUnion hξ (mem_biUnion hξ' ht), rfl⟩⟩

/-- **K6.6** (GF6 §3.11, the padding fix): if `F^⊥⊥ = F`, then `F ∪ F^⊥ ≠ ∅`. If `F^⊥ = ∅`, then
`F = ∅^⊥` is the set of all subtrees, which contains `T`. -/
theorem nonempty_union_perp {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))} (hT : IsATree T)
    (hF : perp T (perp T F) = F) : (F ∪ perp T F).Nonempty := by
  by_cases h : (perp T F).Nonempty
  · obtain ⟨P, hP⟩ := h
    exact ⟨P, Or.inr hP⟩
  · rw [not_nonempty_iff_eq_empty] at h
    refine ⟨T, Or.inl ?_⟩
    rw [← hF, h, perp_empty]
    exact hT.isSubtree_self

end Universality

open Universality

variable {β : Type}

/-- **Theorem K6** (Moore Thm 4.3 from two instances of Thm 4.2; GF6 §1.3, §3.11, §5.1; ZFC). Let
`T` be an A-tree and `F` a family with `F^⊥⊥ = F`. If `PhiProp T F` and `PhiProp T F^⊥` hold, there
are `U : ω₁ → P(T)` with each `U ξ ∈ F ∪ F^⊥` and a club `E` such that every `t ∈ T` with
`len t ∈ E` lies in some `U ξ` with `ξ < len t` (the strict form used by U5.1). -/
theorem exists_cover_of_phiProp {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}
    (hT : IsATree T) (hF : perp T (perp T F) = F) (h₁ : PhiProp T F)
    (h₂ : PhiProp T (perp T F)) :
    ∃ (U : Omega1.{u} → Set (Node.{u} β)) (E : Set Omega1.{u}), IsClub E ∧
      (∀ ξ, U ξ ∈ F ∪ perp T F) ∧ ∀ t ∈ T, t.len ∈ E → ∃ ξ < t.len, t ∈ U ξ := by
  -- K6.1, K6.2: the two instances
  obtain ⟨U, V, E₁, hE₁, hU, hV, hcov₁⟩ := h₁
  obtain ⟨U', V', E₂, hE₂, hU', hV', hcov₂⟩ := h₂
  rw [hF] at hV'
  -- K6.3: `U ξ ∩ U′ ξ′` is countable; the bound `g`, the clubs `E₃` and `D`
  have hUU' : ∀ ξ ξ', (U ξ ∩ U' ξ').Countable := by
    intro ξ ξ'
    rcases hU ξ with h | h
    · rcases hU' ξ' with h' | h'
      · rw [inter_comm]
        exact h'.2 _ h
      · rw [h', inter_empty]
        exact countable_empty
    · rw [h, empty_inter]
      exact countable_empty
  obtain ⟨g, hg⟩ := exists_bound_inter hUU'
  have hE₁₂₃ : IsClub (E₁ ∩ E₂ ∩ closurePoints {g}) :=
    Omega1.isClub_inter (Omega1.isClub_inter hE₁ hE₂) (isClub_closurePoints (countable_singleton g))
  have hD : IsClub (acc (E₁ ∩ E₂ ∩ closurePoints {g})) := isClub_acc hE₁₂₃
  have hDsub : acc (E₁ ∩ E₂ ∩ closurePoints {g}) ⊆ E₁ ∩ E₂ ∩ closurePoints {g} :=
    acc_subset hE₁₂₃.dirSupClosed
  -- K6.4: at `len t ∈ D`, (a) or (a′) holds
  have hK64 : ∀ t ∈ T, t.len ∈ acc (E₁ ∩ E₂ ∩ closurePoints {g}) →
      (∃ ξ < t.len, t ∈ V ξ) ∨ ∃ ξ < t.len, t ∈ V' ξ := by
    intro t ht htD
    rcases hcov₁ t ht (hDsub htD).1.1 with ha | ⟨δt, hδt, hb⟩
    · exact Or.inl ha
    rcases hcov₂ t ht (hDsub htD).1.2 with ha' | ⟨δt', hδt', hb'⟩
    · exact Or.inr ha'
    exfalso
    obtain ⟨ν, ⟨⟨hν₁, hν₂⟩, hν₃⟩, hδν, hνt⟩ := htD.2 (max δt δt') (max_lt hδt hδt')
    obtain ⟨ξ, hξν, hξ⟩ := hb ν hν₁ ((le_max_left _ _).trans_lt hδν) hνt
    obtain ⟨ξ', hξ'ν, hξ'⟩ := hb' ν hν₂ ((le_max_right _ _).trans_lt hδν) hνt
    have h1 := hg (max ξ ξ') ξ ξ' (le_max_left _ _) (le_max_right _ _) _ ⟨hξ, hξ'⟩
    rw [Node.len_trunc_of_le hνt.le] at h1
    exact lt_asymm h1 (hν₃.2 g rfl (max ξ ξ') (max_lt hξν hξ'ν))
  -- K6.5: interleaving
  obtain ⟨π⟩ := nonempty_sum_equiv_omega1.{u}
  have hE₄ : IsClub (closurePoints {fun ζ ↦ π (Sum.inl ζ), fun ζ ↦ π (Sum.inr ζ)}) :=
    isClub_closurePoints ((countable_singleton _).insert _)
  let W : Omega1.{u} → Set (Node.{u} β) := fun α ↦ Sum.elim V V' (π.symm α)
  have hWl : ∀ ξ, W (π (Sum.inl ξ)) = V ξ := fun ξ ↦ by simp [W]
  have hWr : ∀ ξ, W (π (Sum.inr ξ)) = V' ξ := fun ξ ↦ by simp [W]
  -- K6.6: padding
  obtain ⟨P, hP⟩ := nonempty_union_perp hT hF
  refine ⟨fun α ↦ if W α = ∅ then P else W α, _, Omega1.isClub_inter hD hE₄, ?_, ?_⟩
  · intro α
    simp only
    split_ifs with h
    · exact hP
    · obtain ⟨ξ, hξ⟩ | ⟨ξ, hξ⟩ : (∃ ξ, π (Sum.inl ξ) = α) ∨ ∃ ξ, π (Sum.inr ξ) = α := by
        rcases hα : π.symm α with ξ | ξ
        · exact Or.inl ⟨ξ, by rw [← hα, Equiv.apply_symm_apply]⟩
        · exact Or.inr ⟨ξ, by rw [← hα, Equiv.apply_symm_apply]⟩
      · subst hξ
        rw [hWl] at h ⊢
        exact Or.inr ((hV ξ).resolve_right h)
      · subst hξ
        rw [hWr] at h ⊢
        exact Or.inl ((hV' ξ).resolve_right h)
  · intro t ht htE
    have hmem : ∀ α, t ∈ W α → t ∈ (if W α = ∅ then P else W α) := fun α hα ↦ by
      rw [ite_eq_right (nonempty_of_mem hα).ne_empty]
      exact hα
    rcases hK64 t ht htE.1 with ⟨ξ, hξ, htV⟩ | ⟨ξ, hξ, htV⟩
    · refine ⟨π (Sum.inl ξ), htE.2.2 (fun ζ ↦ π (Sum.inl ζ)) (mem_insert _ _) ξ hξ, hmem _ ?_⟩
      rw [hWl]
      exact htV
    · refine ⟨π (Sum.inr ξ), htE.2.2 (fun ζ ↦ π (Sum.inr ζ)) (mem_insert_of_mem _ rfl) ξ hξ,
        hmem _ ?_⟩
      rw [hWr]
      exact htV

/-- **Theorem K6**, PFA form ([U] Thm 4.3; GF6 §3.11 K6.0, §5.1): under PFA, with `PhiPFA` (K5) as
a hypothesis, for a countable alphabet `β`, an A-tree `T` and a family `F` with `F^⊥⊥ = F`, the
conclusion of `exists_cover_of_phiProp` holds. Both instances of K5 apply: members of `F^⊥` are
subtrees by definition, and so are members of `F = (F^⊥)^⊥`. -/
theorem exists_cover_of_perp_perp (hK : PhiPFA.{u}) (hPFA : Forcing.ProperForcingAxiom.{u})
    [Countable β] {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))} (hT : IsATree T)
    (hF : perp T (perp T F) = F) :
    ∃ (U : Omega1.{u} → Set (Node.{u} β)) (E : Set Omega1.{u}), IsClub E ∧
      (∀ ξ, U ξ ∈ F ∪ perp T F) ∧ ∀ t ∈ T, t.len ∈ E → ∃ ξ < t.len, t ∈ U ξ := by
  refine exists_cover_of_phiProp hT hF (hK hPFA β T hT F fun U hU ↦ ?_)
    (hK hPFA β T hT (perp T F) fun U hU ↦ hU.1)
  rw [← hF] at hU
  exact hU.1

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
