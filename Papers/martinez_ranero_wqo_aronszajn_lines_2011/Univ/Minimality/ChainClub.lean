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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Club
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Delta

/-!
# Lemmas M1 and M0 (GF6 §3.4, §3.5)

* **M1** (Moore Lemma 3.3 with the boundary case RM-9): for a chain `R ⊆ A × A` (product order),
  club many `δ` satisfy `Δ_A(α,α′) < δ ↔ Δ_A(β,β′) < δ` for `(α,β), (α′,β′) ∈ R` with `α ≠ α′`,
  `β ≠ β′` (`clubMany_chain_iff`), and the order clause `α < α′ → β < β′` holds
  (`chain_snd_lt_of_fst_lt`).
* **M0** (coherent enumerations): for `f : D ↪o A`, club many `δ` satisfy
  `Δ_D(u,v) < δ ↔ Δ_A(fu,fv) < δ` (`clubMany_coherent`).
* Headline forms (GF6 §5.1, namespace `Univ`): `exists_club_respects_of_isChain`,
  `exists_club_enum_coherent`.

The countability step M1.3 is proved with a countable cofinal subset of `B_≤` only: if
`β ≤ c ≤ β′` with `c` from the cofinal set, then either `c < β′` and `Δ(β,β′) ≤ ‖c‖`, or `c = β′`
and `Δ(β,β′)` is one of the countably many values `Δ(c,y)` (L4). The coinitial set `C_>` of GF6
is not needed.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

section M1

variable {A : Type u} [LinearOrder A]

/-- **M1.1** (GF6 §3.4): in a chain of `A × A`, the second coordinates are ordered like the first
ones (when they differ). -/
theorem chain_snd_le_of_fst_lt {R : Set (A × A)} (hR : IsChain (· ≤ ·) R) {p p' : A × A}
    (hp : p ∈ R) (hp' : p' ∈ R) (h1 : p.1 < p'.1) : p.2 ≤ p'.2 := by
  have hne : p ≠ p' := fun h ↦ (h ▸ h1).false
  rcases hR hp hp' hne with h | h
  · exact (Prod.le_def.mp h).2
  · exact absurd (Prod.le_def.mp h).1 (not_le.mpr h1)

/-- **M1(i)** (GF6 §3.4 Step M1.1). -/
theorem chain_snd_lt_of_fst_lt {R : Set (A × A)} (hR : IsChain (· ≤ ·) R) {p p' : A × A}
    (hp : p ∈ R) (hp' : p' ∈ R) (h1 : p.1 < p'.1) (h2 : p.2 ≠ p'.2) : p.2 < p'.2 :=
  lt_of_le_of_ne (chain_snd_le_of_fst_lt hR hp hp' h1) h2

/-- The set `H(z) = {Δ(β,β′) : (α,β), (α′,β′) ∈ R, α ≤ z < α′, β ≠ β′}` of GF6 §3.4 Step M1.2
(with the non-strict `α ≤ z`, RM-9). -/
def chainDeltas (ι : A ≃ Omega1.{u}) (R : Set (A × A)) (z : A) : Set Omega1.{u} :=
  {δ | ∃ p ∈ R, ∃ p' ∈ R, p.1 ≤ z ∧ z < p'.1 ∧ p.2 ≠ p'.2 ∧ deltaA ι p.2 p'.2 = δ}

/-- **M1.3** (GF6 §3.4): `H(z)` is countable. -/
theorem countable_chainDeltas (hA : Order.IsAronszajnLine A) (ι : A ≃ Omega1.{u})
    {R : Set (A × A)} (hR : IsChain (· ≤ ·) R) (z : A) : (chainDeltas ι R z).Countable := by
  obtain ⟨C, hCB, hC, hcof⟩ :=
    exists_countable_cofinal' hA {β | ∃ p ∈ R, p.1 ≤ z ∧ p.2 = β}
  refine (hC.biUnion fun c _ ↦ (Omega1.countable_Iic (ι c)).union
    (countable_deltaA_image hA ι c)).mono ?_
  rintro _ ⟨p, hp, p', hp', hpz, hzp', hne, rfl⟩
  have hlt : p.2 < p'.2 := chain_snd_lt_of_fst_lt hR hp hp' (hpz.trans_lt hzp') hne
  obtain ⟨c, hcC, hpc⟩ := hcof p.2 ⟨p, hp, hpz, rfl⟩
  obtain ⟨r, hr, hrz, hrc⟩ := hCB hcC
  have hcp' : c ≤ p'.2 := hrc ▸ chain_snd_le_of_fst_lt hR hr hp' (hrz.trans_lt hzp')
  refine mem_biUnion hcC ?_
  rcases hcp'.lt_or_eq with hcp' | rfl
  · exact Or.inl (deltaA_le_of_mem hpc hcp')
  · refine Or.inr ⟨p.2, hlt.ne, ?_⟩
    rw [deltaA_symm]

/-- One direction of **M1(ii)** (GF6 §3.4 Step M1.4). -/
theorem clubMany_chain (hA : Order.IsAronszajnLine A) (ι : A ≃ Omega1.{u}) {R : Set (A × A)}
    (hR : IsChain (· ≤ ·) R) :
    ClubMany fun δ ↦ ∀ p ∈ R, ∀ p' ∈ R, p.1 ≠ p'.1 → p.2 ≠ p'.2 →
      deltaA ι p.1 p'.1 < δ → deltaA ι p.2 p'.2 < δ := by
  refine (clubMany_closed₁ (fun ζ ↦ chainDeltas ι R (ι.symm ζ))
    fun ζ ↦ countable_chainDeltas hA ι hR _).mono fun δ hδ ↦ ?_
  -- the ordered case
  have key : ∀ p ∈ R, ∀ p' ∈ R, p.1 < p'.1 → p.2 ≠ p'.2 →
      deltaA ι p.1 p'.1 < δ → deltaA ι p.2 p'.2 < δ := by
    intro p hp p' hp' h1 h2 h
    obtain ⟨z, hz, hzeq⟩ := deltaA_mem ι h1.ne
    rw [min_eq_left h1.le, max_eq_right h1.le] at hz
    have hzδ : ι z < δ := hzeq ▸ h
    have := hδ.2 (ι z) hzδ ⟨p, hp, p', hp', by rw [Equiv.symm_apply_apply]; exact hz.1,
      by rw [Equiv.symm_apply_apply]; exact hz.2, h2, rfl⟩
    exact this
  intro p hp p' hp' h1 h2 h
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · exact key p hp p' hp' h1 h2 h
  · rw [deltaA_symm] at h ⊢
    exact key p' hp' p hp h1 h2.symm h

/-- **M1(ii)** (GF6 §3.4, Moore Lemma 3.3 with RM-9): for a chain `R`, club many `δ` satisfy
`Δ(α,α′) < δ ↔ Δ(β,β′) < δ` for `(α,β), (α′,β′) ∈ R` differing in both coordinates. -/
theorem clubMany_chain_iff (hA : Order.IsAronszajnLine A) (ι : A ≃ Omega1.{u})
    {R : Set (A × A)} (hR : IsChain (· ≤ ·) R) :
    ClubMany fun δ ↦ ∀ p ∈ R, ∀ p' ∈ R, p.1 ≠ p'.1 → p.2 ≠ p'.2 →
      (deltaA ι p.1 p'.1 < δ ↔ deltaA ι p.2 p'.2 < δ) := by
  have hR' : IsChain (· ≤ ·) (Prod.swap ⁻¹' R) := by
    intro p hp p' hp' hne
    have hne' : p.swap ≠ p'.swap := fun h ↦ hne (Prod.swap_injective h)
    rcases hR hp hp' hne' with h | h
    · exact Or.inl (Prod.le_def.mpr ⟨(Prod.le_def.mp h).2, (Prod.le_def.mp h).1⟩)
    · exact Or.inr (Prod.le_def.mpr ⟨(Prod.le_def.mp h).2, (Prod.le_def.mp h).1⟩)
  refine ((clubMany_chain hA ι hR).and (clubMany_chain hA ι hR')).mono fun δ hδ ↦ ?_
  intro p hp p' hp' h1 h2
  refine ⟨hδ.1 p hp p' hp' h1 h2, fun h ↦ ?_⟩
  exact hδ.2 p.swap (by simpa using hp) p'.swap (by simpa using hp') h2 h1 h

end M1

section M0

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- **M0** (GF6 §3.5, coherent enumerations): for `f : D ↪o A`, club many `δ` satisfy
`Δ_D(u,v) < δ ↔ Δ_A(fu,fv) < δ` for `u ≠ v`. -/
theorem clubMany_coherent (hD : Order.IsAronszajnLine D) (ιA : A ≃ Omega1.{u})
    (ιD : D ≃ Omega1.{u}) (f : D ↪o A) :
    ClubMany fun δ ↦ ∀ u v : D, u ≠ v → (deltaA ιD u v < δ ↔ deltaA ιA (f u) (f v) < δ) := by
  -- `C w`: a countable cofinal subset of `S_w = {z : f z ≤ w}`
  choose C hCS hC hcof using fun w : A ↦ exists_countable_cofinal' hD {z | f z ≤ w}
  refine ((clubMany_closed₁' fun ζ ↦ ιA (f (ιD.symm ζ))).and
    (clubMany_closed₁ (fun ζ ↦ ιD '' C (ιA.symm ζ)) fun ζ ↦ (hC _).image _)).mono
    fun δ hδ ↦ ?_
  have key : ∀ u v : D, u < v → (deltaA ιD u v < δ ↔ deltaA ιA (f u) (f v) < δ) := by
    intro u v huv
    have hf : f u < f v := f.lt_iff_lt.mpr huv
    rw [deltaA_lt_iff_of_lt huv, deltaA_lt_iff_of_lt hf]
    constructor
    · rintro ⟨z, h1, h2, h3⟩
      refine ⟨f z, f.le_iff_le.mpr h1, f.lt_iff_lt.mpr h2, ?_⟩
      have := hδ.1.2 (ιD z) h3
      rwa [Equiv.symm_apply_apply] at this
    · rintro ⟨w, h1, h2, h3⟩
      obtain ⟨c, hcC, huc⟩ := hcof w u h1
      have hcw : f c ≤ w := hCS w hcC
      have hcv : c < v := f.lt_iff_lt.mp (hcw.trans_lt h2)
      refine ⟨c, huc, hcv, ?_⟩
      have := hδ.2.2 (ιA w) h3 ⟨c, by rw [Equiv.symm_apply_apply]; exact hcC, rfl⟩
      exact this
  intro u v huv
  rcases lt_or_gt_of_ne huv with h | h
  · exact key u v h
  · rw [deltaA_symm u, deltaA_symm (f u)]
    exact key v u h

end M0

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Minimality

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- **Lemma M1(ii)** (GF6 §1.3, §3.4; headline form of GF6 §5.1): for a chain `R ⊆ A × A`
(product order) there is a club `E` such that `Δ_A(α,α′) < δ ↔ Δ_A(β,β′) < δ` for all `δ ∈ E`
and `(α,β), (α′,β′) ∈ R` with `α ≠ α′`, `β ≠ β′`. -/
theorem exists_club_respects_of_isChain (hA : Order.IsAronszajnLine A) (ι : A ≃ Omega1.{u})
    (R : Set (A × A)) (hR : IsChain (· ≤ ·) R) :
    ∃ E, IsClub E ∧ ∀ δ ∈ E, ∀ p ∈ R, ∀ p' ∈ R, p.1 ≠ p'.1 → p.2 ≠ p'.2 →
      (deltaA ι p.1 p'.1 < δ ↔ deltaA ι p.2 p'.2 < δ) :=
  clubMany_chain_iff hA ι hR

/-- **Lemma M0** (GF6 §1.3, §3.5; headline form of GF6 §5.1): for `f : D ↪o A` there is a club
`E` with `Δ_D(u,v) < δ ↔ Δ_A(fu,fv) < δ` for all `δ ∈ E` and `u ≠ v`. -/
theorem exists_club_enum_coherent (hD : Order.IsAronszajnLine D) (ιA : A ≃ Omega1.{u})
    (ιD : D ≃ Omega1.{u}) (f : D ↪o A) :
    ∃ E, IsClub E ∧ ∀ δ ∈ E, ∀ u v, u ≠ v → (deltaA ιD u v < δ ↔ deltaA ιA (f u) (f v) < δ) :=
  clubMany_coherent hD ιA ιD f

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
