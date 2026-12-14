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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Delta

/-!
# G2 E3: L6 and L7 (G2 §3.1)

* `not_coherent_branch` is **L6**, phrased with a `~γ`-coherent family of points instead of a
  branch `b : ω₁ → 2` (the branch is `b(ζ) = 1 ↔ ι⁻¹ζ < x_{ζ+1}`, and `Lb` below is the same set).
* `exists_level_no_large_class` is the per-line claim in the proof of **L7**.
* `exists_pair_deltaA_lt` is **L7** for `k` coordinates in `A` and `k` in `D` (G2 uses `2k`
  coordinates in the Clique Lemma), with the ultrafilter extending the "co-countable on `S`"
  filter (`Filter.comk`).
* `exists_injOn_of_countable_fibers(_finset)`: countable-to-one maps are injective on an
  uncountable subset. This replaces the thinning step 1 of the Clique Lemma (G2 §3.6.2).
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Set

section L6

variable {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}}

/-- Points of index `< γ` lie on the same side of two `~γ`-equivalent points. -/
theorem Sim.lt_iff_of_index_lt {γ : Omega1.{u}} {x x' z : L} (h : Sim ι γ x x')
    (hz : ι z < γ) : z < x ↔ z < x' := by
  constructor
  · intro hzx
    by_contra hzx'
    push Not at hzx'
    exact absurd (h z ((min_le_right x x').trans hzx') (hzx.trans_le (le_max_left x x')))
      (not_le.mpr hz)
  · intro hzx'
    by_contra hzx
    push Not at hzx
    exact absurd (h z ((min_le_left x x').trans hzx) (hzx'.trans_le (le_max_right x x')))
      (not_le.mpr hz)

/-- `¬ x ~_γ y` means `x ≠ y` and `Δ(x, y) < γ`. -/
theorem deltaA_lt_of_not_sim {γ : Omega1.{u}} {x y : L} (h : ¬ Sim ι γ x y) :
    x ≠ y ∧ deltaA ι x y < γ := by
  have hxy : x ≠ y := by
    rintro rfl
    exact h (sim_refl γ x)
  exact ⟨hxy, not_le.mp fun h' ↦ h ((sim_iff hxy).mpr h')⟩

/-- **L6** (G2 §3.1): an Aronszajn line has no `~γ`-coherent family `(x_γ)_{γ < ω₁}` whose
`~γ`-class contains a point of index `≥ γ` for every `γ`. (The branch of G2 is
`b(ζ) = 1 ↔ ι⁻¹(ζ) < x_{ζ+1}`.) -/
theorem not_coherent_branch (hL : Order.IsAronszajnLine L) (x : Omega1.{u} → L)
    (hcoh : ∀ γ γ', γ ≤ γ' → Sim ι γ (x γ) (x γ'))
    (hwit : ∀ γ, ∃ w, Sim ι γ (x γ) w ∧ γ ≤ ι w) : False := by
  set Lb : Set L := {z | ∃ γ, ι z < γ ∧ z < x γ} with hLb
  have key : ∀ z γ, ι z < γ → (z ∈ Lb ↔ z < x γ) := by
    intro z γ hz
    refine ⟨fun ⟨γ', hz', h⟩ ↦ ?_, fun h ↦ ⟨γ, hz, h⟩⟩
    have hm : ι z < min γ γ' := lt_min hz hz'
    exact ((hcoh _ γ (min_le_left _ _)).lt_iff_of_index_lt hm).mp
      (((hcoh _ γ' (min_le_right _ _)).lt_iff_of_index_lt hm).mpr h)
  obtain ⟨CL, hCLsub, hCLc, hCL⟩ :=
    exists_countable_cofinal' (isEmpty_omega1_of_isAronszajnLine hL) Lb
  obtain ⟨CR, hCRsub, hCRc, hCR⟩ :=
    exists_countable_coinitial' (isEmpty_omega1_dual_of_isAronszajnLine hL) Lbᶜ
  obtain ⟨γ0, hγ0⟩ := Omega1.exists_gt_of_countable ((hCLc.union hCRc).image ι)
  -- every witness at a level `γ ≥ γ₀` is the least element of `Lbᶜ`
  have hmin : ∀ γ, γ0 ≤ γ → ∀ w, Sim ι γ (x γ) w → w ∉ Lb ∧ ∀ z ∉ Lb, w ≤ z := by
    intro γ hγ w hw
    have hidx : ∀ c ∈ CL ∪ CR, ι c < γ := fun c hc ↦
      (hγ0 _ (mem_image_of_mem ι hc)).trans_le hγ
    have habove : ∀ z ∈ Lb, z < w := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := hCL z hz
      have hcγ := hidx c (Or.inl hc)
      exact hzc.trans_lt ((hw.lt_iff_of_index_lt hcγ).mp ((key c γ hcγ).mp (hCLsub hc)))
    refine ⟨fun h ↦ lt_irrefl w (habove w h), fun z hz ↦ ?_⟩
    obtain ⟨c, hc, hcz⟩ := hCR z hz
    have hcγ := hidx c (Or.inr hc)
    have hcw : ¬ c < w := fun h ↦
      hCRsub hc ((key c γ hcγ).mpr ((hw.lt_iff_of_index_lt hcγ).mpr h))
    exact (not_lt.mp hcw).trans hcz
  obtain ⟨w0, hw0, -⟩ := hwit γ0
  obtain ⟨hw0L, hw0min⟩ := hmin γ0 le_rfl w0 hw0
  obtain ⟨γ1, hγ1⟩ := Omega1.exists_gt (max γ0 (ι w0))
  obtain ⟨w1, hw1, hw1γ⟩ := hwit γ1
  obtain ⟨hw1L, hw1min⟩ := hmin γ1 ((le_max_left _ _).trans hγ1.le) w1 hw1
  have heq : w0 = w1 := le_antisymm (hw0min w1 hw1L) (hw1min w0 hw0L)
  rw [← heq] at hw1γ
  exact absurd ((le_max_right _ _).trans_lt (hγ1.trans_le hw1γ)) (lt_irrefl _)

end L6

section L7

variable {L : Type u} [LinearOrder L] {ι : L ≃ Omega1.{u}}

/-- The claim in the proof of **L7** (G2 §3.1): if every member of the ultrafilter `𝒰` meets `S`
in an uncountable set and `z` is injective on `S`, then at some level `γ` no `~γ`-class of `L` is
`𝒰`-large. -/
theorem exists_level_no_large_class (hL : Order.IsAronszajnLine L) {Γ : Type v} {S : Set Γ}
    (𝒰 : Ultrafilter Γ) (h𝒰 : ∀ t ∈ 𝒰, ¬ (t ∩ S).Countable) {z : Γ → L} (hz : InjOn z S) :
    ∃ γ, ∀ y : L, {ξ | Sim ι γ y (z ξ)} ∉ 𝒰 := by
  by_contra h
  push Not at h
  choose x hx using h
  refine not_coherent_branch (ι := ι) hL x (fun γ γ' hγγ' ↦ ?_) (fun γ ↦ ?_)
  · -- two large sets meet
    obtain ⟨ξ, h1, h2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (hx γ) (hx γ'))
    exact h1.trans (h2.mono hγγ').symm
  · -- a large class has uncountably many points, so one of index `≥ γ`
    by_contra hw
    push Not at hw
    have hsub : {ξ | Sim ι γ (x γ) (z ξ)} ∩ S ⊆ S ∩ z ⁻¹' {w | ι w < γ} := fun ξ hξ ↦
      ⟨hξ.2, hw _ hξ.1⟩
    have hc : (S ∩ z ⁻¹' {w | ι w < γ}).Countable :=
      MapsTo.countable_of_injOn (f := z) (t := {w | ι w < γ}) (fun _ hξ ↦ hξ.2)
        (hz.mono inter_subset_left)
        (countable_index_lt ι γ)
    exact h𝒰 _ (hx γ) (hc.mono hsub)

end L7

/-- **L7** (G2 §3.1), Baumgartner-type lemma, for `k` coordinates in an Aronszajn line `A` and `k`
coordinates in an Aronszajn line `D`: if `S` is uncountable, the coordinates are injective on `S`
and `e` has countable sublevel sets on `S`, then two distinct `ξ, η ∈ S` have all `2k` values of
`Δ` below `e ξ` and below `e η`. -/
theorem exists_pair_deltaA_lt {A D : Type u} [LinearOrder A] [LinearOrder D]
    {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}}
    (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D) {Γ : Type v} {S : Set Γ}
    (hS : ¬ S.Countable) {k : ℕ} (xs : Fin k → Γ → A) (ys : Fin k → Γ → D)
    (hxs : ∀ j, InjOn (xs j) S) (hys : ∀ j, InjOn (ys j) S) (e : Γ → Omega1.{u})
    (he : ∀ γ, {ξ | ξ ∈ S ∧ e ξ ≤ γ}.Countable) :
    ∃ ξ ∈ S, ∃ η ∈ S, ξ ≠ η ∧ ∀ j,
      (deltaA ιA (xs j ξ) (xs j η) < e ξ ∧ deltaA ιA (xs j ξ) (xs j η) < e η) ∧
      (deltaA ιD (ys j ξ) (ys j η) < e ξ ∧ deltaA ιD (ys j ξ) (ys j η) < e η) := by
  classical
  -- the filter of sets whose complement meets `S` in a countable set
  let F : Filter Γ := Filter.comk (fun s ↦ (s ∩ S).Countable) (by simp)
    (fun t ht s hst ↦ ht.mono (inter_subset_inter_left S hst))
    (fun s hs t ht ↦ by rw [union_inter_distrib_right]; exact hs.union ht)
  have hF : F.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have h0 : (∅ : Set Γ) ∈ F := h ▸ Filter.mem_bot
    rw [Filter.mem_comk, compl_empty, univ_inter] at h0
    exact hS h0
  let 𝒰 : Ultrafilter Γ := Ultrafilter.of F
  have h𝒰F : (𝒰 : Filter Γ) ≤ F := Ultrafilter.of_le F
  have h𝒰 : ∀ t ∈ 𝒰, ¬ (t ∩ S).Countable := by
    intro t ht hc
    have htc : tᶜ ∈ 𝒰 := h𝒰F (by rw [Filter.mem_comk, compl_compl]; exact hc)
    exact (Ultrafilter.compl_mem_iff_notMem.mp htc) ht
  have hγA : ∀ j, ∃ γ, ∀ y : A, {ξ | Sim ιA γ y (xs j ξ)} ∉ 𝒰 := fun j ↦
    exists_level_no_large_class hA 𝒰 h𝒰 (hxs j)
  have hγD : ∀ j, ∃ γ, ∀ y : D, {ξ | Sim ιD γ y (ys j ξ)} ∉ 𝒰 := fun j ↦
    exists_level_no_large_class hD 𝒰 h𝒰 (hys j)
  choose γA hγA using hγA
  choose γD hγD using hγD
  set γp : Omega1.{u} := Finset.univ.sup fun j ↦ max (γA j) (γD j) with hγp
  have hle : ∀ j, max (γA j) (γD j) ≤ γp := fun j ↦
    Finset.le_sup (f := fun j ↦ max (γA j) (γD j)) (Finset.mem_univ j)
  -- no `~γ⁺`-class is large
  have hA' : ∀ j (y : A), {ξ | Sim ιA γp y (xs j ξ)} ∉ 𝒰 := fun j y h ↦
    hγA j y (Filter.mem_of_superset h fun _ hξ ↦ Sim.mono hξ ((le_max_left _ _).trans (hle j)))
  have hD' : ∀ j (y : D), {ξ | Sim ιD γp y (ys j ξ)} ∉ 𝒰 := fun j y h ↦
    hγD j y (Filter.mem_of_superset h fun _ hξ ↦ Sim.mono hξ ((le_max_right _ _).trans (hle j)))
  have hξset : {ξ | ξ ∈ S ∧ γp < e ξ} ∈ 𝒰 := h𝒰F (by
    rw [Filter.mem_comk]
    refine (he γp).mono ?_
    rintro ξ ⟨hξ1, hξ2⟩
    exact ⟨hξ2, not_lt.mp fun h ↦ hξ1 ⟨hξ2, h⟩⟩)
  obtain ⟨ξ, hξS, hξe⟩ := Ultrafilter.nonempty_of_mem hξset
  set U := {η | η ∈ S ∧ γp < e η} ∩ ((⋂ j, {η | Sim ιA γp (xs j ξ) (xs j η)}ᶜ) ∩
    (⋂ j, {η | Sim ιD γp (ys j ξ) (ys j η)}ᶜ)) with hUdef
  have hU : U ∈ 𝒰 := Filter.inter_mem hξset (Filter.inter_mem
    (Filter.iInter_mem.mpr fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hA' j _))
    (Filter.iInter_mem.mpr fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hD' j _)))
  obtain ⟨η, ⟨hηU, hηS⟩, hηξ⟩ : ((U ∩ S) \ {ξ}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact h𝒰 U hU ((countable_singleton ξ).mono h)
  obtain ⟨⟨-, hηe⟩, hηA, hηD⟩ := hηU
  rw [mem_iInter] at hηA hηD
  refine ⟨ξ, hξS, η, hηS, fun h ↦ hηξ h.symm, fun j ↦ ⟨?_, ?_⟩⟩
  · have h := (deltaA_lt_of_not_sim (hηA j)).2
    exact ⟨h.trans hξe, h.trans hηe⟩
  · have h := (deltaA_lt_of_not_sim (hηD j)).2
    exact ⟨h.trans hξe, h.trans hηe⟩

section Fibers

variable {Γ : Type v} {β : Type*} {S : Set Γ}

/-- A countable-to-one map on an uncountable set is injective on an uncountable subset (take a
section over the image). -/
theorem exists_injOn_of_countable_fibers (hS : ¬ S.Countable) (f : Γ → β)
    (hf : ∀ b, {ξ | ξ ∈ S ∧ f ξ = b}.Countable) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ InjOn f S' := by
  have hsec : ∀ b ∈ f '' S, ∃ ξ ∈ S, f ξ = b := fun _ hb ↦ hb
  choose g hgS hgf using hsec
  have himg : ¬ (f '' S).Countable := by
    intro hc
    apply hS
    have hsub : S ⊆ ⋃ b ∈ f '' S, {ξ | ξ ∈ S ∧ f ξ = b} := fun ξ hξ ↦
      mem_iUnion₂.mpr ⟨f ξ, mem_image_of_mem f hξ, hξ, rfl⟩
    exact (hc.biUnion fun b _ ↦ hf b).mono hsub
  refine ⟨range fun b : f '' S ↦ g b.1 b.2, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hgS b.1 b.2
  · intro hc
    apply himg
    exact (hc.image f).mono (by
      intro b hb
      exact ⟨g b hb, ⟨⟨b, hb⟩, rfl⟩, hgf b hb⟩)
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
    have hbb : b = b' := Subtype.ext (by rw [← hgf b.1 b.2, ← hgf b'.1 b'.2]; exact h)
    subst hbb
    rfl

/-- Finitely many countable-to-one maps are simultaneously injective on an uncountable subset. -/
theorem exists_injOn_of_countable_fibers_finset {κ : Type*} (hS : ¬ S.Countable)
    (f : κ → Γ → β) (hf : ∀ j b, {ξ | ξ ∈ S ∧ f j ξ = b}.Countable) (J : Finset κ) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ j ∈ J, InjOn (f j) S' := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S, subset_rfl, hS, by simp⟩
  | insert j J _ ih =>
    obtain ⟨S1, hS1, hS1c, hinj⟩ := ih
    have hf1 : ∀ b, {ξ | ξ ∈ S1 ∧ f j ξ = b}.Countable := fun b ↦
      (hf j b).mono (by
        rintro ξ ⟨h1, h2⟩
        exact ⟨hS1 h1, h2⟩)
    obtain ⟨S2, hS2, hS2c, hinj2⟩ := exists_injOn_of_countable_fibers hS1c (f j) hf1
    refine ⟨S2, hS2.trans hS1, hS2c, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hinj2
    · exact (hinj i hi).mono hS2

end Fibers

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
