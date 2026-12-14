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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.ReflProper

/-!
# K-gate, part 6: Proposition K4 and Corollary K4′ (K §1.7, §3.8)

* K4(a) `isDense_Dmem`: `D_mem(γ) := {p : o(γ) ∈ p̂}` is dense (`isDense_D_mem`,
  `PfaContinuumProof.lean`).
* **Lemma K4.1** (agreement) `ch_eq_of_compat`.
* **Lemma K4.2** (counting) `exists_le_top`: a pairwise compatible set meeting every `D_mem(γ)` has
  unbounded tops. This replaces the density of `D_len` (no `V[G]`, no induction).
* **Corollary K4′** `exists_reflecting_chain` (PFA): one PFA application to `𝒫_i` with the `ℵ₁`
  dense sets `D_mem(γ)` gives `N : ω₁ → [X]^{≤ω}` with (mono), (cover), (cont) and (refl)
  (`exists_generic_chain`, `PfaContinuumProof.lean`, minus `step_grow`, with `hlen` from
  K4.2).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset Forcing Cardinal

variable {β : Type} {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}
  {τ : Omega1.{u} → ℕ → Node.{u} β} {i : ℕ}

variable (T F τ i) in
/-- `D_mem(γ) := {p : o(γ) ∈ p̂}` (K §1.7 K4; `D_mem`, `PfaContinuumProof.lean`). -/
def Dmem (γ : Omega1.{u}) : Set (ReflCond T F τ i) :=
  {p | (Sum.inl γ : KX.{u} β) ∈ p.ch p.top}

/-- **K4(a)** (K §3.8): every `D_mem(γ)` is dense, via `ext(p, {o γ})`
(`isDense_D_mem`, `PfaContinuumProof.lean`). -/
theorem isDense_Dmem (γ : Omega1.{u}) : IsDense (Dmem T F τ i γ) := by
  rw [isDense_iff]
  intro p
  refine ⟨ext p (CountableSubset.singleton (Sum.inl γ)), ext_le p _, ?_⟩
  change (Sum.inl γ : KX.{u} β) ∈ (ext p _).ch (ext p _).top
  rw [ext_ch_top]
  exact Or.inr rfl

/-- **Lemma K4.1** (agreement; K §3.8, the template's `hagree`): compatible conditions have the
same chain below both tops. -/
theorem ch_eq_of_compat {p q : ReflCond T F τ i} (h : Compat p q) {ξ : Omega1.{u}}
    (hp : ξ ≤ p.top) (hq : ξ ≤ q.top) : p.ch ξ = q.ch ξ := by
  obtain ⟨w, hwp, hwq⟩ := compat_iff.mp h
  exact (hwp.2 ξ hp).symm.trans (hwq.2 ξ hq)

/-- **Lemma K4.2** (counting; K §3.8). If `G ⊆ 𝒫_i` is pairwise compatible and meets every
`D_mem(γ)`, then the tops of `G` are unbounded. Otherwise `o[ω₁]` would lie in the countable union
`⋃_{ξ<ξ₀} C(ξ)`. This is the in-`V` version of a step in the proof of [SMR] Theorem 3.1. -/
theorem exists_le_top (G : Set (ReflCond T F τ i)) (hG : ∀ p ∈ G, ∀ q ∈ G, Compat p q)
    (hmeet : ∀ γ, ∃ p ∈ G, p ∈ Dmem T F τ i γ) : ∀ ξ, ∃ p ∈ G, ξ ≤ p.top := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ξ₀, hξ₀⟩ := hcon
  choose g hgG hgD using hmeet
  -- `C(ξ)`: the common chain value at `ξ` of the members `g γ` of `G` with top `ξ`.
  let C : Omega1.{u} → CountableSubset (KX.{u} β) := fun ξ ↦
    open Classical in if h : ∃ γ, (g γ).top = ξ then (g h.choose).ch ξ else ⊥
  have hC : ∀ γ, (Sum.inl γ : KX.{u} β) ∈ C (g γ).top := by
    intro γ
    have hex : ∃ γ', (g γ').top = (g γ).top := ⟨γ, rfl⟩
    have hCeq : C (g γ).top = (g hex.choose).ch (g γ).top := by
      simp only [C, hex, ↓reduceDIte]
    rw [hCeq, ch_eq_of_compat (hG _ (hgG hex.choose) _ (hgG γ)) hex.choose_spec.ge le_rfl]
    exact hgD γ
  have hcount : (⋃ ξ ∈ Iio ξ₀, (Sum.inl ⁻¹' (C ξ : Set (KX.{u} β)) : Set Omega1.{u})).Countable :=
    (Omega1.countable_Iio ξ₀).biUnion fun ξ _ ↦ (C ξ).countable_coe.preimage Sum.inl_injective
  refine Omega1.not_countable_univ (hcount.mono fun γ _ ↦ ?_)
  exact mem_biUnion (mem_Iio.mpr (hξ₀ _ (hgG γ))) (hC γ)

/-- **Corollary K4′** (PFA; K §1.7, §3.8). Under PFA there is `N : ω₁ → [X]^{≤ω}` with (mono),
(cover) `∀ γ ∃ ξ, o(γ) ∈ N(ξ)`, (cont) at every limit, and (refl): below every limit `ξ`, `N(ν)`
reflects into `Σ^i(N ξ)` on a final segment. One PFA application to `𝒫_i`, with
`𝒟 = {D_mem(γ) : γ < ω₁}`; everything is in `V`. -/
theorem exists_reflecting_chain (hPFA : ProperForcingAxiom.{u}) (hT : IsATree T)
    (hFl : ∀ A ∈ F, IsLowerSet A) (hτ : IsLevelEnum T τ) :
    ∃ N : Omega1.{u} → CountableSubset (KX.{u} β), (∀ ξ η, ξ ≤ η → N ξ ≤ N η) ∧
      (∀ γ, ∃ ξ, (Sum.inl γ : KX.{u} β) ∈ N ξ) ∧
      (∀ ξ, Order.IsSuccLimit ξ →
        (N ξ : Set (KX.{u} β)) = ⋃ (η : Omega1.{u}) (_ : η < ξ), (N η : Set (KX.{u} β))) ∧
      (∀ ξ, Order.IsSuccLimit ξ →
        ∃ ν₀ < ξ, ∀ ν, ν₀ < ν → ν < ξ → N ν ∈ SigmaK T F τ i (N ξ)) := by
  let 𝒟 : Set (Set (ReflCond T F τ i)) := Set.range (Dmem T F τ i)
  have hdense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S ⟨γ, rfl⟩
    exact isDense_Dmem γ
  have hcard : #𝒟 ≤ Cardinal.aleph 1 := by
    calc #𝒟 ≤ #Omega1.{u} := Cardinal.mk_range_le
      _ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  obtain ⟨G, hG⟩ := @hPFA (ReflCond T F τ i) _ _ (isProper_reflCond hT hFl hτ) 𝒟 hdense hcard
  have hmeet : ∀ γ, ∃ p ∈ (G : Set (ReflCond T F τ i)), p ∈ Dmem T F τ i γ := fun γ ↦ by
    obtain ⟨p, hpD, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (Dmem T F τ i γ) ⟨γ, rfl⟩
    exact ⟨p, hpG, hpD⟩
  have hlen : ∀ ξ, ∃ p ∈ (G : Set (ReflCond T F τ i)), ξ ≤ p.top :=
    exists_le_top (G : Set (ReflCond T F τ i)) (fun p hp q hq ↦ G.compat hp hq) hmeet
  let N : Omega1.{u} → CountableSubset (KX.{u} β) := fun ξ ↦ (hlen ξ).choose.ch ξ
  have hN_eq : ∀ p ∈ (G : Set (ReflCond T F τ i)), ∀ ξ ≤ p.top, N ξ = p.ch ξ :=
    fun p hpG ξ hξ ↦ ch_eq_of_compat (G.compat (hlen ξ).choose_spec.1 hpG)
      (hlen ξ).choose_spec.2 hξ
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro ξ η hξη
    obtain ⟨p, hpG, hηp⟩ := hlen η
    rw [hN_eq p hpG ξ (hξη.trans hηp), hN_eq p hpG η hηp]
    exact p.mono ξ η hξη
  · intro γ
    obtain ⟨p, hpG, hpD⟩ := hmeet γ
    exact ⟨p.top, by rw [hN_eq p hpG p.top le_rfl]; exact hpD⟩
  · intro ξ hlim
    obtain ⟨p, hpG, hξp⟩ := hlen ξ
    rw [hN_eq p hpG ξ hξp, p.cont ξ hξp hlim]
    ext x
    simp only [mem_iUnion]
    refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
    rw [hN_eq p hpG η (hη.le.trans hξp)]
  · intro ξ hlim
    obtain ⟨p, hpG, hξp⟩ := hlen ξ
    obtain ⟨ν₀, hν₀, hrefl⟩ := p.refl ξ hξp hlim
    refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
    rw [hN_eq p hpG ν (hν2.le.trans hξp), hN_eq p hpG ξ hξp]
    exact hrefl ν hν1 hν2

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
