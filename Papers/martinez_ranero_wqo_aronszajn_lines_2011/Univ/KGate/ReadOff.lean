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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.ReflGeneric

/-!
# K-gate, part 7: Proposition K5a, the read-off of `KLMVPhi T F` (K §1.7, §3.9)

* `klmvPhi_of_chains` (ZFC; K §3.9 Steps 2–8): from chains `N_i` (one per `i ∈ ℕ`) with (cover),
  (cont) and (refl) for `Σ^i`, the club `E` of nonzero closure points of `succ`, `f_i`, `g_i` (F1′,
  `isClub_closurePoints`) and the sets `N(ν) := ⋃ {N₀(ζ) : ζ ∈ E, ζ ≤ ν}` witness `KLMVPhi T F`.
  The (mono) clause of the chains is not used: every inclusion between chain points ends at a
  point of `E ⊆ Lim`, where (cont) gives it ((E-mono)).
  - Step 3, exact levels: `gap (N_i ν) = ν` for `ν ∈ E`.
  - Step 6, (N2): proved at every `ν` with the *weak* condition `∀ η < ν, ∃ ξ ∈ E, η ≤ ξ < ν`,
    so it holds at the strict accumulation points `acc E` of Decision D-acc.
* **Proposition K5a** `klmvPhi_of_pfa` (PFA): one application of K4′ per `i` (Step 1).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset Forcing

variable {β : Type} {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}
  {τ : Omega1.{u} → ℕ → Node.{u} β}

/-- **K5a Steps 2–8** (ZFC; K §3.9). Let `N i : ω₁ → [X]^{≤ω}` (`i ∈ ℕ`) satisfy (cover), (cont)
and (refl) for `Σ^i`. Then `KLMVPhi T F` holds, with `E` the nonzero closure points of `succ`, the
`f_i` (`f_i(ζ) >` every `α` with `o(α) ∈ N_i(ζ)`) and the `g_i` (`o(γ) ∈ N_i(g_i(γ))`), and
`N(ν) := ⋃ {N₀(ζ) : ζ ∈ E, ζ ≤ ν}` with `N₀(ν) := {A ∈ F ∪ F^⊥ : ∃ i, c(A) ∈ N_i(ν)}`. -/
theorem klmvPhi_of_chains (hτ : IsLevelEnum T τ) (N : ℕ → Omega1.{u} → CountableSubset (KX.{u} β))
    (hcover : ∀ i γ, ∃ ξ, (Sum.inl γ : KX.{u} β) ∈ N i ξ)
    (hcont : ∀ i ξ, Order.IsSuccLimit ξ →
      (N i ξ : Set (KX.{u} β)) = ⋃ (η : Omega1.{u}) (_ : η < ξ), (N i η : Set (KX.{u} β)))
    (hrefl : ∀ i ξ, Order.IsSuccLimit ξ →
      ∃ ν₀ < ξ, ∀ ν, ν₀ < ν → ν < ξ → N i ν ∈ SigmaK T F τ i (N i ξ)) :
    KLMVPhi T F := by
  -- Step 2: the club `E` (F1′) and `E ⊆ Lim`.
  choose f hf using fun i ζ ↦ Omega1.exists_gt_of_countable
    ((N i ζ).countable_coe.preimage (Sum.inl_injective (α := Omega1.{u}) (β := Set (Node.{u} β))))
  choose g hg using hcover
  let ℋ : Set (Omega1.{u} → Omega1.{u}) := insert Order.succ (range f ∪ range g)
  have hℋ : ℋ.Countable := ((countable_range f).union (countable_range g)).insert _
  let E : Set Omega1.{u} := closurePoints ℋ
  have hE : IsClub E := isClub_closurePoints hℋ
  have hElim : ∀ ν ∈ E, Order.IsSuccLimit ν := fun ν hν ↦
    isSuccLimit_of_mem_closurePoints (mem_insert _ _) hν
  have hEf : ∀ ν ∈ E, ∀ i, ∀ ζ < ν, f i ζ < ν := fun ν hν i ζ hζ ↦
    hν.2 (f i) (mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)) ζ hζ
  have hEg : ∀ ν ∈ E, ∀ i, ∀ ζ < ν, g i ζ < ν := fun ν hν i ζ hζ ↦
    hν.2 (g i) (mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)) ζ hζ
  -- (E-mono): for `ν ∈ E` and `η < ν`, `N_i(η) ⊆ N_i(ν)`, by (cont) at the limit `ν`.
  have hEmono : ∀ i, ∀ ν ∈ E, ∀ η < ν, N i η ≤ N i ν := by
    intro i ν hν η hη x hx
    change x ∈ (N i ν : Set (KX.{u} β))
    rw [hcont i ν (hElim ν hν)]
    exact mem_iUnion₂.mpr ⟨η, hη, hx⟩
  -- Step 3: exact levels, `gap (N_i ν) = ν` for `ν ∈ E`.
  have hlev : ∀ i, ∀ ν ∈ E, ∀ α, (Sum.inl α : KX.{u} β) ∈ N i ν ↔ α < ν := by
    intro i ν hν α
    constructor
    · intro hα
      have hα' : (Sum.inl α : KX.{u} β) ∈ (N i ν : Set (KX.{u} β)) := hα
      rw [hcont i ν (hElim ν hν)] at hα'
      obtain ⟨η, hη, hαη⟩ := mem_iUnion₂.mp hα'
      exact (hf i η α hαη).trans (hEf ν hν i η hη)
    · intro hαν
      exact hEmono i ν hν (g i α) (hEg ν hν i α hαν) (hg i α)
  have hgap : ∀ i, ∀ ν ∈ E, gap (N i ν) = ν := fun i ν hν ↦ gap_eq_of (hlev i ν hν)
  -- Step 4: the sets `N₀` and `N`.
  let N₀ : Omega1.{u} → Set (Set (Node.{u} β)) := fun ν ↦
    {A | A ∈ F ∪ perp T F ∧ ∃ i, (Sum.inr A : KX.{u} β) ∈ N i ν}
  let Nset : Omega1.{u} → Set (Set (Node.{u} β)) := fun ν ↦ {A | ∃ ζ ∈ E, ζ ≤ ν ∧ A ∈ N₀ ζ}
  have hN₀mono : ∀ ζ ∈ E, ∀ ν ∈ E, ζ ≤ ν → N₀ ζ ⊆ N₀ ν := by
    rintro ζ - ν hν hζν A ⟨hAF, i, hAi⟩
    rcases hζν.lt_or_eq with hlt | rfl
    · exact ⟨hAF, i, hEmono i ν hν ζ hlt hAi⟩
    · exact ⟨hAF, i, hAi⟩
  have hNeq : ∀ ν ∈ E, Nset ν = N₀ ν := by
    intro ν hν
    ext A
    exact ⟨fun ⟨ζ, hζ, hζν, hA⟩ ↦ hN₀mono ζ hζ ν hν hζν hA, fun hA ↦ ⟨ν, hν, le_rfl, hA⟩⟩
  have hN₀sub : ∀ ν ∈ E, N₀ ν ⊆ Nset ν := fun ν hν A hA ↦ ⟨ν, hν, le_rfl, hA⟩
  -- Step 6: (N2) at every `ν` satisfying the weak accumulation condition.
  have hN2 : ∀ ν, (∀ η < ν, ∃ ξ ∈ E, η ≤ ξ ∧ ξ < ν) →
      Nset ν = ⋃ ξ ∈ E ∩ Iio ν, Nset ξ := by
    intro ν hν
    ext A
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨ζ, hζE, hζν, hA⟩
      rcases hζν.lt_or_eq with hlt | rfl
      · exact ⟨ζ, ⟨hζE, hlt⟩, hN₀sub ζ hζE hA⟩
      · obtain ⟨hAF, i, hAi⟩ := hA
        have hAi' : (Sum.inr A : KX.{u} β) ∈ (N i ζ : Set (KX.{u} β)) := hAi
        rw [hcont i ζ (hElim ζ hζE)] at hAi'
        obtain ⟨η, hη, hAη⟩ := mem_iUnion₂.mp hAi'
        obtain ⟨ξ, hξE, hηξ, hξζ⟩ := hν η hη
        have hAξ : (Sum.inr A : KX.{u} β) ∈ N i ξ := by
          rcases hηξ.lt_or_eq with hlt | rfl
          · exact hEmono i ξ hξE η hlt hAη
          · exact hAη
        exact ⟨ξ, ⟨hξE, hξζ⟩, hN₀sub ξ hξE ⟨hAF, i, hAξ⟩⟩
    · rintro ⟨ξ, ⟨-, hξν⟩, ζ, hζE, hζξ, hA⟩
      exact ⟨ζ, hζE, hζξ.trans hξν.le, hA⟩
  refine ⟨E, Nset, hE, ?_, ?_, ?_⟩
  · -- Step 5: (N1).
    intro ν hν
    rw [hNeq ν hν]
    refine ⟨(countable_iUnion fun i ↦
      (N i ν).countable_coe.preimage (Sum.inr_injective (α := Omega1.{u}))).mono ?_,
      fun A hA ↦ hA.1⟩
    rintro A ⟨-, i, hAi⟩
    exact mem_iUnion.mpr ⟨i, hAi⟩
  · -- Step 6: (N2) on `acc E` (strict, D-acc), via the weak condition.
    intro ν hν
    exact hN2 ν fun η hη ↦ (hν.2 η hη).imp fun ξ hξ ↦ ⟨hξ.1, hξ.2.1.le, hξ.2.2⟩
  · -- Step 7: (N3).
    intro ν hν t ht htν
    obtain ⟨i, hi⟩ := hτ.2 t ht
    rw [htν] at hi
    have htM : τ (gap (N i ν)) i = t := by rw [hgap i ν hν, hi]
    by_cases hP : Perp T F τ i (N i ν)
    · -- Case `Perp`: the right disjunct.
      obtain ⟨S, hSperp, hSM, htS⟩ := hP
      rw [htM] at htS
      exact Or.inr ⟨S, ⟨hSperp, hN₀sub ν hν ⟨Or.inr hSperp, i, hSM⟩⟩, htS⟩
    · -- Case `¬Perp`: (refl) at the limit `ν`; the left disjunct with `νt := ν₀`.
      obtain ⟨ν₀, hν₀, hrf⟩ := hrefl i ν (hElim ν hν)
      refine Or.inl ⟨ν₀, hν₀, fun ξ hξE hξ1 hξ2 ↦ ?_⟩
      rcases hrf ξ hξ1 hξ2 with hP' | ⟨A, hA, hAξ, hw⟩
      · exact (hP hP').elim
      · rw [htM, hgap i ξ hξE] at hw
        exact ⟨A, ⟨hA, hN₀sub ξ hξE ⟨Or.inl hA, i, hAξ⟩⟩, hw⟩

/-- **Proposition K5a** (PFA; K §1.7, §3.9). Under PFA, for every A-tree `T` and every family `F` of
subtrees of `T`, `KLMVPhi T F` holds (with `acc` strict, Decision D-acc). Step 1: K4′ applied to
`𝒫_i` for every `i ∈ ℕ` (one PFA application per `i`); then `klmvPhi_of_chains`. -/
theorem klmvPhi_of_pfa (hPFA : ProperForcingAxiom.{u}) (hT : IsATree T)
    (hF : ∀ U ∈ F, IsSubtree T U) : KLMVPhi T F := by
  obtain ⟨τ, hτ⟩ := hT.exists_isLevelEnum
  have hFl : ∀ A ∈ F, IsLowerSet A := fun A hA ↦ (hF A hA).2.1
  choose N _hmono hcover hcont hrefl using
    fun i : ℕ ↦ exists_reflecting_chain (T := T) (F := F) (τ := τ) (i := i) hPFA hT hFl hτ
  exact klmvPhi_of_chains hτ N hcover hcont hrefl

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
