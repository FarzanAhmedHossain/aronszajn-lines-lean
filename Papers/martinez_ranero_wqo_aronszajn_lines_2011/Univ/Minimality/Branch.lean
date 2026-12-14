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
import Mathlib.Order.Filter.Cocardinal

/-!
# No cofinal branches and the Baumgartner-type lemma (G2 L6, L7)

* `no_cofinal_branch` (G2 L6): an Aronszajn line has no "cofinal branch" `b : ω₁ → Prop`.
* `exists_pair_deltaA_lt` (G2 L7, used in GF6 §3.6.2 C6 with `e(ν) = ν`): for finitely many
  injections `ω₁ → A` and `ω₁ → D` (Aronszajn lines) and an uncountable `S ⊆ ω₁`, there are
  `ν ≠ ν′` in `S` such that all the `Δ`-values between the `ν`-th and `ν′`-th points are
  `< min ν ν′`. The proof uses an ultrafilter extending the cocountable filter on `S`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set Filter

theorem uf_inter_mem {α : Type*} {𝒰 : Ultrafilter α} {s t : Set α} (hs : s ∈ 𝒰) (ht : t ∈ 𝒰) :
    s ∩ t ∈ 𝒰 :=
  Filter.inter_mem (f := (𝒰 : Filter α)) hs ht

theorem uf_mem_of_superset {α : Type*} {𝒰 : Ultrafilter α} {s t : Set α} (hs : s ∈ 𝒰)
    (h : s ⊆ t) : t ∈ 𝒰 :=
  Filter.mem_of_superset (f := (𝒰 : Filter α)) hs h

section L6

variable {L : Type u} [LinearOrder L]

/-- **G2 L6** (no cofinal branches): there is no `b : ω₁ → Prop` such that for every `γ` some
`x` with `‖x‖ ≥ γ` satisfies `ι⁻¹ ζ < x ↔ b ζ` for all `ζ < γ`. -/
theorem no_cofinal_branch (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (b : Omega1.{u} → Prop) :
    ¬ ∀ γ : Omega1.{u}, ∃ x : L, γ ≤ ι x ∧ ∀ ζ < γ, (ι.symm ζ < x ↔ b ζ) := by
  intro hb
  obtain ⟨CL, hCL, hCLc, hCLcof⟩ := exists_countable_cofinal' hL {z | b (ι z)}
  obtain ⟨CR, hCR, hCRc, hCRcoi⟩ := exists_countable_coinitial' hL {z | ¬ b (ι z)}
  obtain ⟨γ0, hγ0⟩ := Omega1.exists_gt_of_countable ((hCLc.union hCRc).image ι)
  -- a witness for `γ ≥ γ0` is the least element of `{z | ¬ b ‖z‖}`
  have hmin : ∀ γ, γ0 ≤ γ → ∀ x, (∀ ζ < γ, (ι.symm ζ < x ↔ b ζ)) →
      ¬ b (ι x) ∧ ∀ r, ¬ b (ι r) → x ≤ r := by
    intro γ hγ x hxb
    have hc : ∀ c ∈ CL, c < x := fun c hc ↦ by
      have hcγ : ι c < γ := (hγ0 _ (mem_image_of_mem ι (Or.inl hc))).trans_le hγ
      have := (hxb (ι c) hcγ).mpr (hCL hc)
      rwa [Equiv.symm_apply_apply] at this
    have hc' : ∀ c ∈ CR, x ≤ c := fun c hc ↦ by
      have hcγ : ι c < γ := (hγ0 _ (mem_image_of_mem ι (Or.inr hc))).trans_le hγ
      by_contra h
      exact hCR hc ((hxb (ι c) hcγ).mp (by rw [Equiv.symm_apply_apply]; exact not_le.mp h))
    refine ⟨fun hxL ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨c, hcC, hxc⟩ := hCLcof x hxL
      exact absurd (hc c hcC) (not_lt.mpr hxc)
    · obtain ⟨c, hcC, hcr⟩ := hCRcoi r hr
      exact (hc' c hcC).trans hcr
  obtain ⟨x1, -, hx1b⟩ := hb γ0
  obtain ⟨h1R, h1min⟩ := hmin γ0 le_rfl x1 hx1b
  obtain ⟨x2, hx2, hx2b⟩ := hb (max γ0 (succ (ι x1)))
  obtain ⟨h2R, h2min⟩ := hmin _ (le_max_left _ _) x2 hx2b
  have heq : x1 = x2 := le_antisymm (h1min x2 h2R) (h2min x1 h1R)
  have hlt : ι x1 < ι x2 := (lt_succ (ι x1)).trans_le ((le_max_right _ _).trans hx2)
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- The per-line claim of **G2 L7**: for an ultrafilter `𝒰` on `ω₁` containing no countable set
and an injection `z : ω₁ → L`, some level `γ` has no `𝒰`-large `~_γ`-class. -/
theorem exists_level_not_large (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (𝒰 : Ultrafilter Omega1.{u}) (h𝒰 : ∀ s : Set Omega1.{u}, s.Countable → s ∉ 𝒰)
    {z : Omega1.{u} → L} (hz : Function.Injective z) :
    ∃ γ : Omega1.{u}, ∀ x : L, {ν | Sim ι γ (z ν) x} ∉ 𝒰 := by
  by_contra hc
  push Not at hc
  choose X hX using hc
  refine no_cofinal_branch hL ι (fun ζ ↦ ι.symm ζ < X (succ ζ)) fun γ ↦ ?_
  have hsmall : {ν | ι (z ν) < γ} ∉ 𝒰 :=
    h𝒰 _ ((Omega1.countable_Iio γ).preimage (ι.injective.comp hz))
  have hbig : {ν | γ ≤ ι (z ν)} ∈ 𝒰 :=
    uf_mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hsmall) fun ν hν ↦
      show γ ≤ ι (z ν) from not_lt.mp (show ¬ ι (z ν) < γ from hν)
  obtain ⟨ν0, hν0K, hν0γ⟩ := Ultrafilter.nonempty_of_mem (uf_inter_mem (hX γ) hbig)
  refine ⟨z ν0, hν0γ, fun ζ hζ ↦ ?_⟩
  obtain ⟨ν1, hν1K, hν1K'⟩ :=
    Ultrafilter.nonempty_of_mem (uf_inter_mem (hX γ) (hX (succ ζ)))
  have h01 : Sim ι γ (z ν0) (z ν1) := (hν0K : Sim ι γ (z ν0) (X γ)).trans
    (hν1K : Sim ι γ (z ν1) (X γ)).symm
  have h0 : Sim ι (succ ζ) (z ν0) (X (succ ζ)) :=
    (h01.mono (succ_le_of_lt hζ)).trans hν1K'
  have hw : ι (ι.symm ζ) < succ ζ := by rw [Equiv.apply_symm_apply]; exact lt_succ ζ
  exact h0.lt_iff_lt hw

end L6

section L7

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- The ultrafilter of G2 L7: it contains `S` and every cocountable set. -/
theorem exists_ultrafilter_of_not_countable {S : Set Omega1.{u}} (hS : ¬ S.Countable) :
    ∃ 𝒰 : Ultrafilter Omega1.{u}, S ∈ 𝒰 ∧ ∀ s : Set Omega1.{u}, s.Countable → s ∉ 𝒰 := by
  have hne : NeBot (cocountable ⊓ 𝓟 S) := by
    refine inf_principal_neBot_iff.mpr fun U hU ↦ ?_
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hS ((mem_cocountable.mp hU).mono fun x hx ↦ ?_)
    exact fun hxU ↦ (eq_empty_iff_forall_notMem.mp h) x ⟨hxU, hx⟩
  refine ⟨Ultrafilter.of (cocountable ⊓ 𝓟 S), Ultrafilter.of_le _ (mem_inf_of_right
    (mem_principal_self S)), fun s hs hs𝒰 ↦ ?_⟩
  have hc : sᶜ ∈ Ultrafilter.of (cocountable ⊓ 𝓟 S) :=
    Ultrafilter.of_le _ (mem_inf_of_left (mem_cocountable.mpr (by rwa [compl_compl])))
  exact Ultrafilter.compl_mem_iff_notMem.mp hc hs𝒰

/-- **G2 L7** (Baumgartner-type lemma) with `e(ν) = ν` (GF6 §3.6.2 C6): for `n` injections
`ω₁ → A` and `n` injections `ω₁ → D` and an uncountable `S ⊆ ω₁`, there are `ν ≠ ν′` in `S` with
`Δ_A(zA j ν, zA j ν′) < min ν ν′` and `Δ_D(zD j ν, zD j ν′) < min ν ν′` for all `j`. -/
theorem exists_pair_deltaA_lt (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) {S : Set Omega1.{u}} (hS : ¬ S.Countable) {n : ℕ}
    (zA : Fin n → Omega1.{u} → A) (zD : Fin n → Omega1.{u} → D)
    (hzA : ∀ j, Function.Injective (zA j)) (hzD : ∀ j, Function.Injective (zD j)) :
    ∃ ν ∈ S, ∃ ν' ∈ S, ν ≠ ν' ∧ ∀ j, deltaA ιA (zA j ν) (zA j ν') < min ν ν' ∧
      deltaA ιD (zD j ν) (zD j ν') < min ν ν' := by
  obtain ⟨𝒰, hS𝒰, h𝒰⟩ := exists_ultrafilter_of_not_countable hS
  choose γA hγA using fun j ↦ exists_level_not_large hA ιA 𝒰 h𝒰 (hzA j)
  choose γD hγD using fun j ↦ exists_level_not_large hD ιD 𝒰 h𝒰 (hzD j)
  set γ : Omega1.{u} := Finset.univ.sup fun j ↦ max (γA j) (γD j) with hγ
  have hγA' : ∀ j, γA j ≤ γ := fun j ↦
    (le_max_left _ _).trans (Finset.le_sup (f := fun j ↦ max (γA j) (γD j)) (Finset.mem_univ j))
  have hγD' : ∀ j, γD j ≤ γ := fun j ↦
    (le_max_right _ _).trans (Finset.le_sup (f := fun j ↦ max (γA j) (γD j)) (Finset.mem_univ j))
  -- no `~_γ`-class is large
  have hnA : ∀ j x, {ν | ¬ Sim ιA γ (zA j ν) x} ∈ 𝒰 := fun j x ↦ by
    have : {ν | Sim ιA γ (zA j ν) x} ∉ 𝒰 := fun h ↦
      hγA j x (uf_mem_of_superset h fun ν hν ↦ Sim.mono hν (hγA' j))
    exact uf_mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr this) fun _ hν ↦ hν
  have hnD : ∀ j x, {ν | ¬ Sim ιD γ (zD j ν) x} ∈ 𝒰 := fun j x ↦ by
    have : {ν | Sim ιD γ (zD j ν) x} ∉ 𝒰 := fun h ↦
      hγD j x (uf_mem_of_superset h fun ν hν ↦ Sim.mono hν (hγD' j))
    exact uf_mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr this) fun _ hν ↦ hν
  have hbig : {ν | γ < ν} ∈ 𝒰 := by
    have : Iic γ ∉ 𝒰 := h𝒰 _ (Omega1.countable_Iic γ)
    exact uf_mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr this) fun ν hν ↦
      show γ < ν from not_le.mp (show ¬ ν ≤ γ from hν)
  obtain ⟨ν, hνS, hγν⟩ := Ultrafilter.nonempty_of_mem (uf_inter_mem hS𝒰 hbig)
  have hU : S ∩ {ν' | γ < ν'} ∩ {ν}ᶜ ∩
      ⋂ j, ({ν' | ¬ Sim ιA γ (zA j ν') (zA j ν)} ∩ {ν' | ¬ Sim ιD γ (zD j ν') (zD j ν)}) ∈ 𝒰 := by
    refine uf_inter_mem (uf_inter_mem (uf_inter_mem hS𝒰 hbig) ?_) ?_
    · exact Ultrafilter.compl_mem_iff_notMem.mpr (h𝒰 _ (countable_singleton ν))
    · exact (Filter.iInter_mem (f := (𝒰 : Filter Omega1.{u}))).mpr fun j ↦
        uf_inter_mem (hnA j _) (hnD j _)
  obtain ⟨ν', ⟨⟨⟨hν'S, hγν'⟩, hνν'⟩, hν'⟩⟩ := Ultrafilter.nonempty_of_mem hU
  have hne : ν ≠ ν' := fun h ↦ hνν' h.symm
  refine ⟨ν, hνS, ν', hν'S, hne, fun j ↦ ?_⟩
  have hj := mem_iInter.mp hν' j
  have hmin : γ < min ν ν' := lt_min hγν hγν'
  constructor
  · have h1 : zA j ν' ≠ zA j ν := fun h ↦ hne ((hzA j) h).symm
    have := (deltaA_lt_iff_not_sim h1).mpr hj.1
    rw [deltaA_symm] at this
    exact this.trans hmin
  · have h1 : zD j ν' ≠ zD j ν := fun h ↦ hne ((hzD j) h).symm
    have := (deltaA_lt_iff_not_sim h1).mpr hj.2
    rw [deltaA_symm] at this
    exact this.trans hmin

end L7

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
