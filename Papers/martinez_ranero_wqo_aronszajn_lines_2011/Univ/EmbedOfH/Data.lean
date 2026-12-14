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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Classes

/-!
# G2 E5a: the fixed choice data (G2 §3.3)

`Data A D` bundles the objects that G2 §3.3 fixes in `V` using choice, together with exactly the
properties the proof uses:

* the enumerations `ιA : A ≃ ω₁`, `ιD : D ≃ ω₁`;
* a non-stationarity filtration `N` of `D` (G2 §1.2, with `D_ξ` renamed `N ξ`), and
  `f1` with `ιD⁻¹ ξ ∈ N (f1 ξ)`;
* bounds `hA`, `hD` for Fact 2.2 (L4): `Δ(ι⁻¹ ξ, y) < h ξ`;
* class indices `clA γ`, `clD γ` for `~_γ` (L2), i.e. the enumerations `m ↦ K^L_γ(m)`;
* countable sets `lo γ m` (coinitial) and `hi γ m` (cofinal) in the class `K^D_γ(m)`;
* countable `rr z ⊆ (z, +∞)` coinitial in `(z, +∞)` (G2's `R(z)`);
* countable `loD` coinitial and `hiD` cofinal in `D` (G2's `Lo_D`, `Hi_D`).

`Data.exists_data` builds such data from: `A`, `D` Aronszajn and `D` non-stationary.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set

/-- The choice data of G2 §3.3, fixed in `V`, with the properties used by the proof. -/
structure Data (A D : Type u) [LinearOrder A] [LinearOrder D] where
  /-- The enumeration `ι_A : A ≃ ω₁`. -/
  ιA : A ≃ Omega1.{u}
  /-- The enumeration `ι_D : D ≃ ω₁`. -/
  ιD : D ≃ Omega1.{u}
  /-- A non-stationarity filtration of `D` (G2 §1.2). -/
  N : Omega1.{u} → Set D
  N_countable : ∀ ξ, (N ξ).Countable
  N_mono : Monotone N
  N_limit : ∀ l, IsSuccLimit l → N l = ⋃ ξ < l, N ξ
  N_noLeast : ∀ ξ x, x ∉ N ξ → ¬ ∃ m, IsLeast (ordConnectedComponent (N ξ)ᶜ x) m
  N_noGreatest : ∀ ξ x, x ∉ N ξ → ¬ ∃ m, IsGreatest (ordConnectedComponent (N ξ)ᶜ x) m
  /-- `f1 ξ`: a stage of the filtration containing `ι_D⁻¹ ξ`. -/
  f1 : Omega1.{u} → Omega1.{u}
  f1_spec : ∀ ξ, ιD.symm ξ ∈ N (f1 ξ)
  /-- `h_A`: a bound for the `Δ_A`-values at `ι_A⁻¹ ξ` (Fact 2.2). -/
  hA : Omega1.{u} → Omega1.{u}
  hA_spec : ∀ ξ y, y ≠ ιA.symm ξ → deltaA ιA (ιA.symm ξ) y < hA ξ
  /-- `h_D`: a bound for the `Δ_D`-values at `ι_D⁻¹ ξ` (Fact 2.2). -/
  hD : Omega1.{u} → Omega1.{u}
  hD_spec : ∀ ξ y, y ≠ ιD.symm ξ → deltaA ιD (ιD.symm ξ) y < hD ξ
  /-- Class index for `~_γ` on `A` (`x ∈ K^A_γ(m)` iff `clA γ x = m`). -/
  clA : Omega1.{u} → A → ℕ
  clA_eq_iff : ∀ γ x y, clA γ x = clA γ y ↔ Sim ιA γ x y
  /-- Class index for `~_γ` on `D`. -/
  clD : Omega1.{u} → D → ℕ
  clD_eq_iff : ∀ γ x y, clD γ x = clD γ y ↔ Sim ιD γ x y
  /-- `Lo(γ,m)`: countable and coinitial in `K^D_γ(m)`. -/
  lo : Omega1.{u} → ℕ → Set D
  lo_countable : ∀ γ m, (lo γ m).Countable
  lo_sub : ∀ γ m z, z ∈ lo γ m → clD γ z = m
  lo_coinitial : ∀ γ x, ∃ z ∈ lo γ (clD γ x), z ≤ x
  /-- `Hi(γ,m)`: countable and cofinal in `K^D_γ(m)`. -/
  hi : Omega1.{u} → ℕ → Set D
  hi_countable : ∀ γ m, (hi γ m).Countable
  hi_sub : ∀ γ m z, z ∈ hi γ m → clD γ z = m
  hi_cofinal : ∀ γ x, ∃ z ∈ hi γ (clD γ x), x ≤ z
  /-- `R(z)`: countable, contained in `(z, +∞)` and coinitial in it. -/
  rr : D → Set D
  rr_countable : ∀ z, (rr z).Countable
  rr_sub : ∀ z w, w ∈ rr z → z < w
  rr_coinitial : ∀ z x, z < x → ∃ w ∈ rr z, w ≤ x
  /-- `Lo_D`: countable and coinitial in `D`. -/
  loD : Set D
  loD_countable : loD.Countable
  loD_coinitial : ∀ x, ∃ z ∈ loD, z ≤ x
  /-- `Hi_D`: countable and cofinal in `D`. -/
  hiD : Set D
  hiD_countable : hiD.Countable
  hiD_cofinal : ∀ x, ∃ z ∈ hiD, x ≤ z

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- An Aronszajn line is in bijection with `ω₁` (G2 §1.1; `IsAronszajnLine.mk_eq_aleph_one`). -/
theorem nonempty_equiv_omega1 {L : Type u} [LinearOrder L] (hL : Order.IsAronszajnLine L) :
    Nonempty (L ≃ Omega1.{u}) := by
  rw [← Cardinal.eq, IsAronszajnLine.mk_eq_aleph_one hL]
  simp [Omega1]

/-- The data of G2 §3.3 exist (choice in `V`): `A`, `D` Aronszajn and `D` non-stationary. -/
theorem Data.exists_data (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hNS : IsNonStationary D) : Nonempty (Data A D) := by
  obtain ⟨ιA⟩ := nonempty_equiv_omega1 hA
  obtain ⟨ιD⟩ := nonempty_equiv_omega1 hD
  obtain ⟨N, hNc, hNm, hNl, hNu, hNe⟩ := hNS
  have hf1 : ∀ ξ, ∃ ζ, ιD.symm ξ ∈ N ζ := fun ξ ↦ by
    have : ιD.symm ξ ∈ ⋃ ζ, N ζ := hNu ▸ mem_univ _
    simpa using this
  choose f1 hf1 using hf1
  have h1A := isEmpty_omega1_of_isAronszajnLine hA
  have h1D := isEmpty_omega1_of_isAronszajnLine hD
  have h2D := isEmpty_omega1_dual_of_isAronszajnLine hD
  choose hAb hAb_spec using fun ξ ↦ exists_hBound (ι := ιA) h1A (ιA.symm ξ)
  choose hDb hDb_spec using fun ξ ↦ exists_hBound (ι := ιD) h1D (ιD.symm ξ)
  let clD := classIdx hD ιD
  choose lo hlo_sub hlo_c hlo_coi using
    fun γ m ↦ exists_countable_coinitial' h2D {x | clD γ x = m}
  choose hi hhi_sub hhi_c hhi_cof using
    fun γ m ↦ exists_countable_cofinal' h1D {x | clD γ x = m}
  choose rr hrr_sub hrr_c hrr_coi using fun z : D ↦ exists_countable_coinitial' h2D (Ioi z)
  obtain ⟨loD, -, hloD_c, hloD_coi⟩ := exists_countable_coinitial' h2D univ
  obtain ⟨hiD, -, hiD_c, hiD_cof⟩ := exists_countable_cofinal' h1D univ
  exact ⟨{
    ιA := ιA
    ιD := ιD
    N := N
    N_countable := hNc
    N_mono := hNm
    N_limit := hNl
    N_noLeast := fun ξ x hx ↦ (hNe ξ x hx).1
    N_noGreatest := fun ξ x hx ↦ (hNe ξ x hx).2
    f1 := f1
    f1_spec := hf1
    hA := hAb
    hA_spec := hAb_spec
    hD := hDb
    hD_spec := hDb_spec
    clA := classIdx hA ιA
    clA_eq_iff := classIdx_eq_iff hA ιA
    clD := clD
    clD_eq_iff := classIdx_eq_iff hD ιD
    lo := lo
    lo_countable := hlo_c
    lo_sub := fun γ m _ hz ↦ hlo_sub γ m hz
    lo_coinitial := fun γ x ↦ hlo_coi γ (clD γ x) x rfl
    hi := hi
    hi_countable := hhi_c
    hi_sub := fun γ m _ hz ↦ hhi_sub γ m hz
    hi_cofinal := fun γ x ↦ hhi_cof γ (clD γ x) x rfl
    rr := rr
    rr_countable := hrr_c
    rr_sub := fun z _ hw ↦ hrr_sub z hw
    rr_coinitial := fun z x hx ↦ hrr_coi z x hx
    loD := loD
    loD_countable := hloD_c
    loD_coinitial := fun x ↦ hloD_coi x (mem_univ x)
    hiD := hiD
    hiD_countable := hiD_c
    hiD_cofinal := fun x ↦ hiD_cof x (mem_univ x) }⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
