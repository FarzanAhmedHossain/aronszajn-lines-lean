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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Delta

/-!
# Clubs of closure points (GF6 §1.1 F1, used in G2 §3.3 and GF6 §3.2–§3.6)

`ClubMany P` says that the property `P` of countable ordinals holds on a club. The lemmas below are
the instances of F1 / F1′ (`isClub_closurePoints`, `DefsOmega1`) that `Univ/Minimality/` needs:

* closure under a function with countable values (`clubMany_closed₁`),
* closure under a ternary function (`clubMany_closed₃`),
* successor limits (`clubMany_isSuccLimit`),
* conjunctions and countable conjunctions (`ClubMany.and`, `clubMany_forall_nat`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

/-- The property `P` holds at every point of some club of `ω₁`. -/
def ClubMany (P : Omega1.{u} → Prop) : Prop :=
  ∃ C : Set Omega1.{u}, IsClub C ∧ ∀ ε ∈ C, P ε

theorem ClubMany.mono {P Q : Omega1.{u} → Prop} (hP : ClubMany P) (h : ∀ ε, P ε → Q ε) :
    ClubMany Q := by
  obtain ⟨C, hC, hCP⟩ := hP
  exact ⟨C, hC, fun ε hε ↦ h ε (hCP ε hε)⟩

theorem ClubMany.and {P Q : Omega1.{u} → Prop} (hP : ClubMany P) (hQ : ClubMany Q) :
    ClubMany fun ε ↦ P ε ∧ Q ε := by
  obtain ⟨C, hC, hCP⟩ := hP
  obtain ⟨C', hC', hCQ⟩ := hQ
  exact ⟨C ∩ C', Omega1.isClub_inter hC hC', fun ε hε ↦ ⟨hCP ε hε.1, hCQ ε hε.2⟩⟩

/-- Countable conjunctions of club-many properties are club-many. -/
theorem clubMany_forall_nat {P : ℕ → Omega1.{u} → Prop} (hP : ∀ n, ClubMany (P n)) :
    ClubMany fun ε ↦ ∀ n, P n ε := by
  choose C hC hCP using hP
  exact ⟨⋂ n, C n, Omega1.isClub_iInter hC, fun ε hε n ↦ hCP n ε (mem_iInter.mp hε n)⟩

/-- A club-many property holds on a club (unfolding). -/
theorem ClubMany.exists_club {P : Omega1.{u} → Prop} (hP : ClubMany P) :
    ∃ C : Set Omega1.{u}, IsClub C ∧ C ⊆ {ε | P ε} := by
  obtain ⟨C, hC, hCP⟩ := hP
  exact ⟨C, hC, hCP⟩

/-- **F1′** for one function with countable values: the nonzero `ε` with `Φ ζ ⊆ [0, ε)` for all
`ζ < ε` form a club. -/
theorem clubMany_closed₁ (Φ : Omega1.{u} → Set Omega1.{u}) (hΦ : ∀ ζ, (Φ ζ).Countable) :
    ClubMany fun ε ↦ ¬ IsMin ε ∧ ∀ ζ < ε, Φ ζ ⊆ Iio ε := by
  choose g hg using fun ζ ↦ Omega1.exists_gt_of_countable (hΦ ζ)
  refine ⟨closurePoints {g}, isClub_closurePoints (countable_singleton g), fun ε hε ↦
    ⟨hε.1, fun ζ hζ x hx ↦ (hg ζ x hx).trans (hε.2 g (mem_singleton g) ζ hζ)⟩⟩

/-- **F1′** for one function. -/
theorem clubMany_closed₁' (φ : Omega1.{u} → Omega1.{u}) :
    ClubMany fun ε ↦ ¬ IsMin ε ∧ ∀ ζ < ε, φ ζ < ε :=
  ⟨closurePoints {φ}, isClub_closurePoints (countable_singleton φ), fun _ hε ↦
    ⟨hε.1, hε.2 φ (mem_singleton φ)⟩⟩

/-- **F1′** for a ternary function: the `ε` closed under `φ` form a club. -/
theorem clubMany_closed₃ (φ : Omega1.{u} → Omega1.{u} → Omega1.{u} → Omega1.{u}) :
    ClubMany fun ε ↦ ∀ a < ε, ∀ b < ε, ∀ c < ε, φ a b c < ε := by
  -- dominate all values with arguments `≤ ζ` by one function of `ζ`
  have hcnt : ∀ ζ : Omega1.{u},
      ((fun p : Omega1.{u} × Omega1.{u} × Omega1.{u} ↦ φ p.1 p.2.1 p.2.2) ''
        (Iic ζ ×ˢ Iic ζ ×ˢ Iic ζ)).Countable := fun ζ ↦
    ((Omega1.countable_Iic ζ).prod ((Omega1.countable_Iic ζ).prod
      (Omega1.countable_Iic ζ))).image _
  refine (clubMany_closed₁ _ hcnt).mono fun ε hε a ha b hb c hc ↦ ?_
  have hm : max a (max b c) < ε := max_lt ha (max_lt hb hc)
  have h1 : a ≤ max a (max b c) := le_max_left _ _
  have h2 : b ≤ max a (max b c) := (le_max_left b c).trans (le_max_right _ _)
  have h3 : c ≤ max a (max b c) := (le_max_right b c).trans (le_max_right _ _)
  exact hε.2 _ hm ⟨(a, b, c), ⟨mem_Iic.mpr h1, mem_Iic.mpr h2, mem_Iic.mpr h3⟩, rfl⟩

/-- Club many countable ordinals are successor limits (closure points of `succ`). -/
theorem clubMany_isSuccLimit : ClubMany fun ε : Omega1.{u} ↦ IsSuccLimit ε :=
  ⟨closurePoints {Order.succ}, isClub_closurePoints (countable_singleton _), fun _ hε ↦
    isSuccLimit_of_mem_closurePoints (mem_singleton _) hε⟩

/-- Club many countable ordinals are nonzero. -/
theorem clubMany_not_isMin : ClubMany fun ε : Omega1.{u} ↦ ¬ IsMin ε :=
  clubMany_isSuccLimit.mono fun _ h ↦ h.1

/-- A club of `ω₁` is uncountable. -/
theorem IsClub.not_countable {C : Set Omega1.{u}} (hC : IsClub C) : ¬ C.Countable := by
  intro hc
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable hc
  obtain ⟨x, hxC, hbx⟩ := hC.isCofinal b
  exact absurd (hb x hxC) (not_lt.mpr hbx)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
