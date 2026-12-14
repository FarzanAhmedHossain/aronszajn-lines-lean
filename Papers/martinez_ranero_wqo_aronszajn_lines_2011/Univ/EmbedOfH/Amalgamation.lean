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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Poset

/-!
# G2 E8: the amalgamation lemma (G2 §3.6.1)

Lemma AL is pure finite combinatorics about two conditions `r = (cr, qr)` and `s = (cs, qs)`.
We prove it in a slightly more general form than G2 §3.6.1: instead of listing the new points of
`r` and `s` as `β₁ < … < β_k` and `x₁ < … < x_k` and pairing them by position, every new point `p`
of `s` (a point of `qs` outside `qr`) is given a *partner* `p'` in `qr` of index `≥ δ` satisfying
(A4). The proof of G2 only ever uses the partner of `x_i`, so this is the same argument; Theorem 3.6
supplies the positional pairing as the partner function.

Hypotheses (cf. G2 §3.6.1; `γs` is `γ*`):
* (A1) `δ ∈ cr`; `cr ∩ δ ⊆ γ* ∩ cs`; `cs ∩ γ* ⊆ cr`; `cs ∖ γ* ⊆ [δs, δ)`;
* (A2) every point of `qr` of `A`-index `< δ` lies in `qs`;
* (A3) all indices of points of `qs` are `< δ`;
* (A4) partners, as above;
* (A5) every `Δ` of `qr` (in `A` or in `D`) that is `< δ` is `< γ*`.
(The bound `δs ≤ ‖x_j‖` of (A3) and the bound on the indices of `q⁻` in (A2) are not needed.)
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

variable {A D : Type u} [LinearOrder A] [LinearOrder D]
  {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {W : Set Omega1.{u}}

theorem lt_iff_not_lt_of_ne {α : Type*} [LinearOrder α] {a b : α} (h : a ≠ b) :
    a < b ↔ ¬ b < a :=
  ⟨fun h1 h2 ↦ lt_asymm h1 h2, fun h1 ↦ lt_of_le_of_ne (not_lt.mp h1) h⟩

theorem index_min_lt {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}} {x y : L}
    {δ : Omega1.{u}} (hx : ι x < δ) (hy : ι y < δ) : ι (min x y) < δ := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

section Levels

variable {cs cr : Finset Omega1.{u}} {γs δs δ : Omega1.{u}}

/-- Two values in `[γ*, δs)` lie on the same side of every `ε ∈ cs ∪ cr` (G2 §3.6.1, cross pairs
with values `(ρᵢ, ρ'ᵢ)`). -/
theorem iff_of_mem_Ico (hδsδ : δs < δ) (hcr : ∀ ε ∈ cr, ε < δ → ε < γs)
    (hcs' : ∀ ε ∈ cs, γs ≤ ε → δs ≤ ε) {ρ ρ' : Omega1.{u}} (h1 : γs ≤ ρ) (h2 : ρ < δs)
    (h1' : γs ≤ ρ') (h2' : ρ' < δs) : ∀ ε ∈ cs ∪ cr, (ρ < ε ↔ ρ' < ε) := by
  intro ε hε
  rcases Finset.mem_union.mp hε with hεs | hεr
  · by_cases hεγ : ε < γs
    · exact iff_of_false (not_lt.mpr (hεγ.le.trans h1)) (not_lt.mpr (hεγ.le.trans h1'))
    · have h := hcs' ε hεs (not_lt.mp hεγ)
      exact iff_of_true (h2.trans_le h) (h2'.trans_le h)
  · by_cases hεδ : ε < δ
    · have h := hcr ε hεr hεδ
      exact iff_of_false (not_lt.mpr (h.le.trans h1)) (not_lt.mpr (h.le.trans h1'))
    · have h := hδsδ.le.trans (not_lt.mp hεδ)
      exact iff_of_true (h2.trans_le h) (h2'.trans_le h)

/-- Two values below `γ*` that agree on `cr` agree on `cs ∪ cr` (G2 §3.6.1, cross pairs with
values `(σ, σ')`). -/
theorem iff_of_lt_of_forall (hcs : ∀ ε ∈ cs, ε < γs → ε ∈ cr) {σ σ' : Omega1.{u}} (h : σ < γs)
    (h' : σ' < γs) (hr : ∀ ε ∈ cr, (σ < ε ↔ σ' < ε)) : ∀ ε ∈ cs ∪ cr, (σ < ε ↔ σ' < ε) := by
  intro ε hε
  rcases Finset.mem_union.mp hε with hεs | hεr
  · by_cases hεγ : ε < γs
    · exact hr ε (hcs ε hεs hεγ)
    · exact iff_of_true (h.trans_le (not_lt.mp hεγ)) (h'.trans_le (not_lt.mp hεγ))
  · exact hr ε hεr

end Levels

/-- **Lemma AL** (G2 §3.6.1), with partners instead of positional pairing (see the module
docstring): under (A1)–(A5), `t = (cs ∪ cr, qs ∪ qr) ∈ P`. -/
theorem isCond_union_of_amalgamation {cr cs : Finset Omega1.{u}} {qr qs : Finset (A × D)}
    {γs δs δ : Omega1.{u}} (hr : IsCond ιA ιD W cr qr) (hs : IsCond ιA ιD W cs qs)
    (hδsδ : δs < δ) (hδ : δ ∈ cr) (hcr : ∀ ε ∈ cr, ε < δ → ε < γs ∧ ε ∈ cs)
    (hcs : ∀ ε ∈ cs, ε < γs → ε ∈ cr) (hcs' : ∀ ε ∈ cs, γs ≤ ε → δs ≤ ε ∧ ε < δ)
    (hlow : ∀ p ∈ qr, ιA p.1 < δ → p ∈ qs)
    (hqs : ∀ p ∈ qs, ιA p.1 < δ ∧ ιD p.2 < δ)
    (hpart : ∀ p ∈ qs, p ∉ qr → ∃ p' ∈ qr, δ ≤ ιA p'.1 ∧
      γs ≤ deltaA ιA p.1 p'.1 ∧ deltaA ιA p.1 p'.1 < δs ∧
      γs ≤ deltaA ιD p.2 p'.2 ∧ deltaA ιD p.2 p'.2 < δs ∧ (p.1 < p'.1 ↔ p.2 < p'.2))
    (hA5A : ∀ p ∈ qr, ∀ p' ∈ qr, p.1 ≠ p'.1 → deltaA ιA p.1 p'.1 < δ →
      deltaA ιA p.1 p'.1 < γs)
    (hA5D : ∀ p ∈ qr, ∀ p' ∈ qr, p.1 ≠ p'.1 → deltaA ιD p.2 p'.2 < δ →
      deltaA ιD p.2 p'.2 < γs) :
    IsCond ιA ιD W (cs ∪ cr) (qs ∪ qr) := by
  have hR1δ : ∀ p ∈ qr, ιA p.1 < δ ↔ ιD p.2 < δ := (hr.resp δ hδ).1
  -- points of `qr` outside `qs` have both indices `≥ δ`
  have hbig : ∀ p ∈ qr, p ∉ qs → δ ≤ ιA p.1 ∧ δ ≤ ιD p.2 := fun p hp hns ↦ by
    have h1 : δ ≤ ιA p.1 := not_lt.mp fun h ↦ hns (hlow p hp h)
    exact ⟨h1, not_lt.mp fun h ↦ absurd ((hR1δ p hp).mpr h) (not_lt.mpr h1)⟩
  -- the cross-pair computation
  have hcross : ∀ p ∈ qs, p ∉ qr → ∀ p'' ∈ qr, p'' ∉ qs →
      p.1 ≠ p''.1 ∧ p.2 ≠ p''.2 ∧ (p.1 < p''.1 ↔ p.2 < p''.2) ∧
      ∀ ε ∈ cs ∪ cr, (deltaA ιA p.1 p''.1 < ε ↔ deltaA ιD p.2 p''.2 < ε) := by
    intro p hps hpr p'' hp''r hp''s
    obtain ⟨p', hp'r, hp'δ, hρ1, hρ2, hρ1', hρ2', hord⟩ := hpart p hps hpr
    have hxδ := (hqs p hps).1
    have hyδ := (hqs p hps).2
    have hdδ : δ ≤ ιD p'.2 :=
      not_lt.mp fun h ↦ absurd ((hR1δ p' hp'r).mpr h) (not_lt.mpr hp'δ)
    obtain ⟨hβ'δ, hd'δ⟩ := hbig p'' hp''r hp''s
    have hxβ' : p.1 ≠ p''.1 := fun h ↦ absurd (h ▸ hxδ) (not_lt.mpr hβ'δ)
    have hyd' : p.2 ≠ p''.2 := fun h ↦ absurd (h ▸ hyδ) (not_lt.mpr hd'δ)
    have hxβ : p.1 ≠ p'.1 := fun h ↦ absurd (h ▸ hxδ) (not_lt.mpr hp'δ)
    have hyd : p.2 ≠ p'.2 := fun h ↦ absurd (h ▸ hyδ) (not_lt.mpr hdδ)
    have hmid := iff_of_mem_Ico hδsδ (fun ε hε h ↦ (hcr ε hε h).1)
      (fun ε hε h ↦ (hcs' ε hε h).1) hρ1 hρ2 hρ1' hρ2'
    refine ⟨hxβ', hyd', ?_⟩
    by_cases hββ' : p'.1 = p''.1
    · -- the diagonal pair `(xᵢ, βᵢ)`
      have := hr.eq_of_fst_eq hp'r hp''r hββ'
      subst this
      exact ⟨hord, hmid⟩
    have hdd' : p'.2 ≠ p''.2 := fun h ↦
      hββ' (congrArg Prod.fst (hr.eq_of_snd_eq hp'r hp''r h))
    have hσ := (hr.resp δ hδ).2 p' hp'r p'' hp''r hββ'
    by_cases hσδ : deltaA ιA p'.1 p''.1 < δ
    · -- `σ, σ' < γ*`: L1(e) with `x = βᵢ`, `x' = xᵢ`, `y = βⱼ`
      have hσγ := hA5A p' hp'r p'' hp''r hββ' hσδ
      have hσγ' := hA5D p' hp'r p'' hp''r hββ' (hσ.mp hσδ)
      have k1 := deltaA_eq_and_lt_iff_of_lt (ι := ιA) (x' := p.1) hββ' (by
        rw [deltaA_comm ιA p'.1 p.1]; exact hσγ.trans_le hρ1)
      have k2 := deltaA_eq_and_lt_iff_of_lt (ι := ιD) (x' := p.2) hdd' (by
        rw [deltaA_comm ιD p'.2 p.2]; exact hσγ'.trans_le hρ1')
      refine ⟨by rw [← k1.2, ← k2.2]; exact hr.iso p' hp'r p'' hp''r, ?_⟩
      rw [k1.1, k2.1]
      exact iff_of_lt_of_forall hcs hσγ hσγ' fun ε hε ↦ (hr.resp ε hε).2 p' hp'r p'' hp''r hββ'
    · -- `σ, σ' ≥ δ`: L1(e) with `x = βᵢ`, `x' = βⱼ`, `y = xᵢ`
      have hσδ' : δ ≤ deltaA ιD p'.2 p''.2 := not_lt.mp fun h ↦ hσδ (hσ.mpr h)
      have k1 := deltaA_eq_and_lt_iff_of_lt (ι := ιA) (x' := p''.1) hxβ.symm (by
        rw [deltaA_comm ιA p'.1 p.1]; exact (hρ2.trans hδsδ).trans_le (not_lt.mp hσδ))
      have k2 := deltaA_eq_and_lt_iff_of_lt (ι := ιD) (x' := p''.2) hyd.symm (by
        rw [deltaA_comm ιD p'.2 p.2]; exact (hρ2'.trans hδsδ).trans_le hσδ')
      refine ⟨?_, ?_⟩
      · rw [lt_iff_not_lt_of_ne hxβ', ← k1.2, ← lt_iff_not_lt_of_ne hxβ, hord,
          lt_iff_not_lt_of_ne hyd, k2.2, ← lt_iff_not_lt_of_ne hyd']
      · rw [deltaA_comm ιA p.1 p''.1, k1.1, deltaA_comm ιA p'.1 p.1, deltaA_comm ιD p.2 p''.2,
          k2.1, deltaA_comm ιD p'.2 p.2]
        exact hmid
  have hcases : ∀ p ∈ qs ∪ qr, ∀ p' ∈ qs ∪ qr, (p ∈ qs ∧ p' ∈ qs) ∨ (p ∈ qr ∧ p' ∈ qr) ∨
      (p ∈ qs ∧ p ∉ qr ∧ p' ∈ qr ∧ p' ∉ qs) ∨ (p ∈ qr ∧ p ∉ qs ∧ p' ∈ qs ∧ p' ∉ qr) := by
    intro p hp p' hp'
    rw [Finset.mem_union] at hp hp'
    by_cases h1 : p ∈ qs <;> by_cases h2 : p ∈ qr <;> by_cases h3 : p' ∈ qs <;>
      by_cases h4 : p' ∈ qr <;> tauto
  refine ⟨fun ε hε ↦ (Finset.mem_union.mp hε).elim (hs.c_sub ε) (hr.c_sub ε), ?_,
    fun ε hε ↦ ⟨?_, ?_⟩⟩
  · -- the order condition
    intro p hp p' hp'
    rcases hcases p hp p' hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact hs.iso p h1 p' h2
    · exact hr.iso p h1 p' h2
    · exact (hcross p h1 h2 p' h3 h4).2.2.1
    · obtain ⟨hne1, hne2, hiff, -⟩ := hcross p' h3 h4 p h1 h2
      rw [lt_iff_not_lt_of_ne hne1.symm, lt_iff_not_lt_of_ne hne2.symm, hiff]
  · -- (R1)
    intro p hp
    rcases Finset.mem_union.mp hε with hεs | hεr <;> rcases Finset.mem_union.mp hp with hps | hpr
    · exact (hs.resp ε hεs).1 p hps
    · by_cases hεγ : ε < γs
      · exact (hr.resp ε (hcs ε hεs hεγ)).1 p hpr
      by_cases hps : p ∈ qs
      · exact (hs.resp ε hεs).1 p hps
      obtain ⟨h1, h2⟩ := hbig p hpr hps
      have hεδ := (hcs' ε hεs (not_lt.mp hεγ)).2
      exact iff_of_false (not_lt.mpr (hεδ.le.trans h1)) (not_lt.mpr (hεδ.le.trans h2))
    · by_cases hεδ : ε < δ
      · exact (hs.resp ε (hcr ε hεr hεδ).2).1 p hps
      exact iff_of_true ((hqs p hps).1.trans_le (not_lt.mp hεδ))
        ((hqs p hps).2.trans_le (not_lt.mp hεδ))
    · exact (hr.resp ε hεr).1 p hpr
  · -- (R2)
    intro p hp p' hp' hne
    rcases hcases p hp p' hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rcases Finset.mem_union.mp hε with hεs | hεr
      · exact (hs.resp ε hεs).2 p h1 p' h2 hne
      by_cases hεδ : ε < δ
      · exact (hs.resp ε (hcr ε hεr hεδ).2).2 p h1 p' h2 hne
      have hne2 : p.2 ≠ p'.2 := fun h ↦ hne (congrArg Prod.fst (hs.eq_of_snd_eq h1 h2 h))
      have hδε := not_lt.mp hεδ
      exact iff_of_true
        (((deltaA_le_index_min hne).trans_lt (index_min_lt (hqs p h1).1 (hqs p' h2).1)).trans_le
          hδε)
        (((deltaA_le_index_min hne2).trans_lt (index_min_lt (hqs p h1).2 (hqs p' h2).2)).trans_le
          hδε)
    · rcases Finset.mem_union.mp hε with hεs | hεr
      · by_cases hεγ : ε < γs
        · exact (hr.resp ε (hcs ε hεs hεγ)).2 p h1 p' h2 hne
        have hγε := not_lt.mp hεγ
        have hεδ := (hcs' ε hεs hγε).2
        have hσ := (hr.resp δ hδ).2 p h1 p' h2 hne
        by_cases hσδ : deltaA ιA p.1 p'.1 < δ
        · exact iff_of_true ((hA5A p h1 p' h2 hne hσδ).trans_le hγε)
            ((hA5D p h1 p' h2 hne (hσ.mp hσδ)).trans_le hγε)
        · exact iff_of_false (fun h ↦ hσδ (h.trans hεδ)) (fun h ↦ hσδ (hσ.mpr (h.trans hεδ)))
      · exact (hr.resp ε hεr).2 p h1 p' h2 hne
    · exact (hcross p h1 h2 p' h3 h4).2.2.2 ε hε
    · rw [deltaA_comm ιA, deltaA_comm ιD]
      exact (hcross p' h3 h4 p h1 h2).2.2.2 ε hε

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
