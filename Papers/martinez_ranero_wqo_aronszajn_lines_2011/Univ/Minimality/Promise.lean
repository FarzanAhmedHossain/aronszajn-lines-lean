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

/-!
# The admissible promises `W` (G2 §3.3, Lemma W), in semantic form

G2 §3.3 fixes bookkeeping data (classes `K^D_γ(m)`, coinitial/cofinal sets `Lo`, `Hi`, `R(z)`,
`Lo_D`, `Hi_D`, the witnesses `w±` and `χ`, the maps `f1`, `f2`) and defines `W` as the set of
nonzero limits `ε` closed under the bookkeeping function `𝔣`. GF6 §3.6.1 replaces `W` by the club
`W′ ⊆ W`. Lemma W lists the closure properties (W-i)–(W-vii) that the density argument uses.

Here we state those closure properties directly, as the structure `IsGood`, and prove that they
hold on a club (`clubMany_isGood`). The bookkeeping data appear only inside the proof. Two
simplifications (both instances of the same closure principle):

* `Lo_D`, `Hi_D` (W-v) are the case `γ = 0` of (W-iii) (`~_0` has a single class);
* `w±` (W-vi) is replaced by two applications of (W-iii) followed by `χ` (W-vii), see `Dense.lean`.

Fields of `IsGood ιA ιD Dfil ε`:
* (W-i) `deltaA_lt`, `deltaD_lt`: `ε` is `h_A`- and `h_D`-closed (L4 applies at `ε`);
* (W-ii) `mem_fil`: `D_ε = D_{<ε}` for the non-stationarity filtration `Dfil`;
* (W-iii) `class_lo`, `class_hi`: for `γ < ε`, every `~_γ`-class has coinitial and cofinal points of
  index `< ε`;
* (W-iv) `succ_lo`: for `‖z‖ < ε`, the points of index `< ε` are coinitial in `(z, +∞)`;
* (W-vii) `between`, `below`, `above`: the witnesses `χ(μ̂, ζ̂, β)`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set

section Good

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- The closure properties (W-i)–(W-vii) of an admissible promise `ε` (G2 §3.3, Lemma W). -/
structure IsGood (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (Dfil : Omega1.{u} → Set D)
    (ε : Omega1.{u}) : Prop where
  not_isMin : ¬ IsMin ε
  deltaA_lt : ∀ x : A, ιA x < ε → ∀ y, y ≠ x → deltaA ιA x y < ε
  deltaD_lt : ∀ x : D, ιD x < ε → ∀ y, y ≠ x → deltaA ιD x y < ε
  mem_fil : ∀ z : D, z ∈ Dfil ε ↔ ιD z < ε
  class_lo : ∀ γ < ε, ∀ x x' : D, Sim ιD γ x' x → ∃ z, Sim ιD γ z x ∧ z ≤ x' ∧ ιD z < ε
  class_hi : ∀ γ < ε, ∀ x x' : D, Sim ιD γ x' x → ∃ z, Sim ιD γ z x ∧ x' ≤ z ∧ ιD z < ε
  succ_lo : ∀ z : D, ιD z < ε → ∀ x, z < x → ∃ w, z < w ∧ w ≤ x ∧ ιD w < ε
  between : ∀ μ ζ : D, μ < ζ → ιD μ < ε → ιD ζ < ε → ∀ β < ε,
    ∃ w, μ < w ∧ w < ζ ∧ β ≤ ιD w ∧ ιD w < ε
  below : ∀ ζ : D, ιD ζ < ε → ∀ β < ε, ∃ w, w < ζ ∧ β ≤ ιD w ∧ ιD w < ε
  above : ∀ μ : D, ιD μ < ε → ∀ β < ε, ∃ w, μ < w ∧ β ≤ ιD w ∧ ιD w < ε

/-! ### Existence of witnesses of large index (ℵ₁-density) -/

/-- In an ℵ₁-dense line, every interval `(μ, ζ)` has points of arbitrarily large index. -/
theorem exists_mem_Ioo_ind_ge (hD : IsAleph1Dense D) (ιD : D ≃ Omega1.{u}) {μ ζ : D}
    (h : μ < ζ) (β : Omega1.{u}) : ∃ w, μ < w ∧ w < ζ ∧ β ≤ ιD w := by
  by_contra hc
  push Not at hc
  exact hD.2.1 μ ζ h (((Omega1.countable_Iio β).preimage ιD.injective).mono
    fun w hw ↦ hc w hw.1 hw.2)

/-- In an ℵ₁-dense line, every ray `(-∞, ζ)` has points of arbitrarily large index. -/
theorem exists_lt_ind_ge (hD : IsAleph1Dense D) (ιD : D ≃ Omega1.{u}) (ζ : D)
    (β : Omega1.{u}) : ∃ w, w < ζ ∧ β ≤ ιD w := by
  by_contra hc
  push Not at hc
  exact hD.2.2.1 ζ (((Omega1.countable_Iio β).preimage ιD.injective).mono
    fun w hw ↦ hc w hw)

/-- In an ℵ₁-dense line, every ray `(μ, +∞)` has points of arbitrarily large index. -/
theorem exists_gt_ind_ge (hD : IsAleph1Dense D) (ιD : D ≃ Omega1.{u}) (μ : D)
    (β : Omega1.{u}) : ∃ w, μ < w ∧ β ≤ ιD w := by
  by_contra hc
  push Not at hc
  exact hD.2.2.2 μ (((Omega1.countable_Iio β).preimage ιD.injective).mono
    fun w hw ↦ hc w hw)

/-! ### Each closure property holds on a club -/

/-- (W-i) on a club: `ε` is `h_L`-closed (L4). -/
theorem clubMany_deltaA_lt {L : Type u} [LinearOrder L] (hL : Order.IsAronszajnLine L)
    (ι : L ≃ Omega1.{u}) :
    ClubMany fun ε ↦ ∀ x : L, ι x < ε → ∀ y, y ≠ x → deltaA ι x y < ε := by
  refine (clubMany_closed₁ (fun ζ ↦ {δ | ∃ y, y ≠ ι.symm ζ ∧ deltaA ι (ι.symm ζ) y = δ})
    fun ζ ↦ countable_deltaA_image hL ι _).mono fun ε hε x hx y hy ↦ ?_
  have := hε.2 (ι x) hx (show deltaA ι x y ∈ {δ | ∃ y, y ≠ ι.symm (ι x) ∧
      deltaA ι (ι.symm (ι x)) y = δ} by
    rw [Equiv.symm_apply_apply]; exact ⟨y, hy, rfl⟩)
  exact this

variable (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (Dfil : Omega1.{u} → Set D)

omit [LinearOrder D] in
/-- (W-ii) on a club: `D_ε = D_{<ε}`. -/
theorem clubMany_mem_fil (hfc : ∀ ξ, (Dfil ξ).Countable) (hfm : Monotone Dfil)
    (hfl : ∀ l, IsSuccLimit l → Dfil l = ⋃ ξ < l, Dfil ξ) (hfu : ⋃ ξ, Dfil ξ = univ) :
    ClubMany fun ε ↦ ∀ z : D, z ∈ Dfil ε ↔ ιD z < ε := by
  have hex : ∀ ξ : Omega1.{u}, ∃ ζ, ιD.symm ξ ∈ Dfil ζ := fun ξ ↦
    mem_iUnion.mp (hfu ▸ mem_univ (ιD.symm ξ))
  choose f1 hf1 using hex
  refine ((clubMany_isSuccLimit.and (clubMany_closed₁' f1)).and
    (clubMany_closed₁ (fun ζ ↦ ιD '' Dfil ζ) fun ζ ↦ (hfc ζ).image _)).mono
    fun ε ⟨⟨hlim, h1⟩, h2⟩ z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [hfl ε hlim] at hz
    obtain ⟨ζ, hζ, hzζ⟩ := mem_iUnion₂.mp hz
    exact h2.2 ζ hζ (mem_image_of_mem ιD hzζ)
  · have := hf1 (ιD z)
    rw [Equiv.symm_apply_apply] at this
    exact hfm (h1.2 _ hz).le this

/-- (W-iii) on a club: for `γ < ε`, every `~_γ`-class has coinitial and cofinal points of index
`< ε`. -/
theorem clubMany_class (hD : Order.IsAronszajnLine D) :
    ClubMany fun ε ↦
      (∀ γ < ε, ∀ x x' : D, Sim ιD γ x' x → ∃ z, Sim ιD γ z x ∧ z ≤ x' ∧ ιD z < ε) ∧
      (∀ γ < ε, ∀ x x' : D, Sim ιD γ x' x → ∃ z, Sim ιD γ z x ∧ x' ≤ z ∧ ιD z < ε) := by
  -- for each class, countable coinitial and cofinal subsets
  have hlo : ∀ (γ : Omega1.{u}) (K : Quotient (simSetoid ιD γ)), ∃ T ⊆ {y | ⟦y⟧ = K},
      T.Countable ∧ ∀ s ∈ {y | ⟦y⟧ = K}, ∃ t ∈ T, t ≤ s := fun γ K ↦
    exists_countable_coinitial' hD _
  have hhi : ∀ (γ : Omega1.{u}) (K : Quotient (simSetoid ιD γ)), ∃ T ⊆ {y | ⟦y⟧ = K},
      T.Countable ∧ ∀ s ∈ {y | ⟦y⟧ = K}, ∃ t ∈ T, s ≤ t := fun γ K ↦
    exists_countable_cofinal' hD _
  choose Lo hLoK hLoc hLo using hlo
  choose Hi hHiK hHic hHi using hhi
  let Φ : Omega1.{u} → Set Omega1.{u} := fun γ ↦ ιD '' ⋃ K, (Lo γ K ∪ Hi γ K)
  have hΦ : ∀ γ, (Φ γ).Countable := fun γ ↦ by
    have := countable_quotient_sim hD ιD γ
    exact (countable_iUnion fun K ↦ (hLoc γ K).union (hHic γ K)).image _
  refine (clubMany_closed₁ Φ hΦ).mono fun ε hε ↦ ⟨fun γ hγ x x' hx' ↦ ?_, fun γ hγ x x' hx' ↦ ?_⟩
  · obtain ⟨t, ht, htx'⟩ := hLo γ ⟦x⟧ x' (Quotient.sound hx')
    refine ⟨t, Quotient.exact (hLoK γ ⟦x⟧ ht), htx', hε.2 γ hγ ?_⟩
    exact mem_image_of_mem ιD (mem_iUnion.mpr ⟨⟦x⟧, Or.inl ht⟩)
  · obtain ⟨t, ht, htx'⟩ := hHi γ ⟦x⟧ x' (Quotient.sound hx')
    refine ⟨t, Quotient.exact (hHiK γ ⟦x⟧ ht), htx', hε.2 γ hγ ?_⟩
    exact mem_image_of_mem ιD (mem_iUnion.mpr ⟨⟦x⟧, Or.inr ht⟩)

/-- (W-iv) on a club: for `‖z‖ < ε`, the points of index `< ε` are coinitial in `(z, +∞)`. -/
theorem clubMany_succ_lo (hD : Order.IsAronszajnLine D) :
    ClubMany fun ε ↦ ∀ z : D, ιD z < ε → ∀ x, z < x → ∃ w, z < w ∧ w ≤ x ∧ ιD w < ε := by
  have hR : ∀ z : D, ∃ T ⊆ Ioi z, T.Countable ∧ ∀ s ∈ Ioi z, ∃ t ∈ T, t ≤ s := fun z ↦
    exists_countable_coinitial' hD _
  choose R hRz hRc hR using hR
  refine (clubMany_closed₁ (fun ζ ↦ ιD '' R (ιD.symm ζ)) fun ζ ↦ (hRc _).image _).mono
    fun ε hε z hz x hzx ↦ ?_
  obtain ⟨t, ht, htx⟩ := hR z x hzx
  refine ⟨t, hRz z ht, htx, hε.2 (ιD z) hz ?_⟩
  rw [Equiv.symm_apply_apply]
  exact mem_image_of_mem ιD ht

/-- (W-vii) on a club: the witnesses `χ(μ̂, ζ̂, β)` of G2 §3.3. -/
theorem clubMany_chi (hDd : IsAleph1Dense D) :
    ClubMany fun ε ↦
      (∀ μ ζ : D, μ < ζ → ιD μ < ε → ιD ζ < ε → ∀ β < ε,
        ∃ w, μ < w ∧ w < ζ ∧ β ≤ ιD w ∧ ιD w < ε) ∧
      (∀ ζ : D, ιD ζ < ε → ∀ β < ε, ∃ w, w < ζ ∧ β ≤ ιD w ∧ ιD w < ε) ∧
      (∀ μ : D, ιD μ < ε → ∀ β < ε, ∃ w, μ < w ∧ β ≤ ιD w ∧ ιD w < ε) := by
  classical
  let Φ₁ : D → D → Omega1.{u} → Omega1.{u} := fun μ ζ β ↦
    if h : ∃ w, μ < w ∧ w < ζ ∧ β ≤ ιD w then ιD h.choose else ⊥
  let Φ₂ : D → Omega1.{u} → Omega1.{u} := fun ζ β ↦
    if h : ∃ w, w < ζ ∧ β ≤ ιD w then ιD h.choose else ⊥
  let Φ₃ : D → Omega1.{u} → Omega1.{u} := fun μ β ↦
    if h : ∃ w, μ < w ∧ β ≤ ιD w then ιD h.choose else ⊥
  refine ((clubMany_closed₃ fun a b β ↦ Φ₁ (ιD.symm a) (ιD.symm b) β).and
    ((clubMany_closed₃ fun a _ β ↦ Φ₂ (ιD.symm a) β).and
    (clubMany_closed₃ fun a _ β ↦ Φ₃ (ιD.symm a) β))).mono
    fun ε ⟨h1, h2, h3⟩ ↦ ⟨fun μ ζ hμζ hμ hζ β hβ ↦ ?_, fun ζ hζ β hβ ↦ ?_, fun μ hμ β hβ ↦ ?_⟩
  · have hex : ∃ w, μ < w ∧ w < ζ ∧ β ≤ ιD w := exists_mem_Ioo_ind_ge hDd ιD hμζ β
    have hval := h1 (ιD μ) hμ (ιD ζ) hζ β hβ
    simp only [Equiv.symm_apply_apply, Φ₁, dite_eq_left hex] at hval
    obtain ⟨hw1, hw2, hw3⟩ := hex.choose_spec
    exact ⟨hex.choose, hw1, hw2, hw3, hval⟩
  · have hex : ∃ w, w < ζ ∧ β ≤ ιD w := exists_lt_ind_ge hDd ιD ζ β
    have hval := h2 (ιD ζ) hζ (ιD ζ) hζ β hβ
    simp only [Equiv.symm_apply_apply, Φ₂, dite_eq_left hex] at hval
    obtain ⟨hw1, hw2⟩ := hex.choose_spec
    exact ⟨hex.choose, hw1, hw2, hval⟩
  · have hex : ∃ w, μ < w ∧ β ≤ ιD w := exists_gt_ind_ge hDd ιD μ β
    have hval := h3 (ιD μ) hμ (ιD μ) hμ β hβ
    simp only [Equiv.symm_apply_apply, Φ₃, dite_eq_left hex] at hval
    obtain ⟨hw1, hw2⟩ := hex.choose_spec
    exact ⟨hex.choose, hw1, hw2, hval⟩

/-- **The admissible promises form a club** (G2 §3.3 "W is a club", GF6 §3.6.1 `W′ ⊆ W`): club
many `ε` satisfy (W-i)–(W-vii). -/
theorem clubMany_isGood (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hDd : IsAleph1Dense D) (hfc : ∀ ξ, (Dfil ξ).Countable) (hfm : Monotone Dfil)
    (hfl : ∀ l, IsSuccLimit l → Dfil l = ⋃ ξ < l, Dfil ξ) (hfu : ⋃ ξ, Dfil ξ = univ) :
    ClubMany (IsGood ιA ιD Dfil) := by
  refine ((((((clubMany_not_isMin.and (clubMany_deltaA_lt hA ιA)).and
    (clubMany_deltaA_lt hD ιD)).and (clubMany_mem_fil ιD Dfil hfc hfm hfl hfu)).and
    (clubMany_class ιD hD)).and (clubMany_succ_lo ιD hD)).and (clubMany_chi ιD hDd)).mono
    fun ε h ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7, h8, h9⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Good

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
