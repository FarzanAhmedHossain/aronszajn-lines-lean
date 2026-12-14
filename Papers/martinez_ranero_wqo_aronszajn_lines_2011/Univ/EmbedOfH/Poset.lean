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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Data

/-!
# G2 E5b/E6: the set `W` of admissible promises and the poset `P` (G2 §3.3, §3.4)

* `Data.frak 𝔡 v` is `𝔣(v)` of G2 §3.3 for a finite `v ⊆ ω₁`: a countable set of ordinals, monotone
  in `v` (`Data.countable_frak`, `Data.frak_mono`). It is the union of `ι_D[Lo_D ∪ Hi_D]` and of
  `Data.frak3 𝔡 ξ γ β` over triples from `v`.
* `Data.W 𝔡 = {ε : ε is a limit and 𝔣(v) ⊆ ε for every finite v ⊆ ε}`.
* **Lemma W** (G2 §3.3): `Data.isHClosedA`, `Data.isHClosedD` (W-i), `Data.N_eq` (W-ii),
  `Data.lo_lt`, `Data.hi_lt` (W-iii), `Data.rr_lt` (W-iv), `Data.loD_lt`, `Data.hiD_lt` (W-v),
  `Data.pick_lower_lt`, `Data.pick_upper_lt` (W-vi), `Data.pick_Ioo_lt`, `Data.pick_Iio_lt`,
  `Data.pick_Ioi_lt` (W-vii), and the derived `Data.noLeast`, `Data.noGreatest` (classes at
  levels of `W` have no endpoints, (W-ii) with L5).
* `IsCond ιA ιD W c q` is "`(c, q) ∈ P`" (G2 §3.4); `Cond 𝔡` is the poset `P`, ordered by `⊆` in
  both coordinates (`Cond.le_iff`). `Cond.ords`, `Data.code`, `Data.denseSet` are `ords(p)`,
  `code(ζ)` and `D_a` of G2 §3.4, §3.6.3.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

namespace Data

variable (𝔡 : Data A D)

/-- The part of the class `[ζ]_γ` strictly below `ζ` (G2 §3.3, `w⁻`). -/
def lowerPart (γ : Omega1.{u}) (ζ : D) : Set D :=
  {w | Sim 𝔡.ιD γ ζ w ∧ w < ζ}

/-- The part of the class `[ζ]_γ` strictly above `ζ` (G2 §3.3, `w⁺`). -/
def upperPart (γ : Omega1.{u}) (ζ : D) : Set D :=
  {w | Sim 𝔡.ιD γ ζ w ∧ ζ < w}

/-- The part of `𝔣(v)` contributed by a triple `(ξ, γ, β)` of elements of `v` (G2 §3.3). -/
noncomputable def frak3 (ξ γ β : Omega1.{u}) : Set Omega1.{u} :=
  {𝔡.hA ξ, 𝔡.hD ξ, 𝔡.f1 ξ} ∪ 𝔡.ιD '' 𝔡.N ξ ∪ (⋃ m, 𝔡.ιD '' (𝔡.lo ξ m ∪ 𝔡.hi ξ m)) ∪
    𝔡.ιD '' 𝔡.rr (𝔡.ιD.symm ξ) ∪
    {𝔡.ιD (pick 𝔡.ιD (𝔡.lowerPart γ (𝔡.ιD.symm ξ)) β),
      𝔡.ιD (pick 𝔡.ιD (𝔡.upperPart γ (𝔡.ιD.symm ξ)) β),
      𝔡.ιD (pick 𝔡.ιD (Ioo (𝔡.ιD.symm ξ) (𝔡.ιD.symm γ)) β),
      𝔡.ιD (pick 𝔡.ιD (Iio (𝔡.ιD.symm ξ)) β),
      𝔡.ιD (pick 𝔡.ιD (Ioi (𝔡.ιD.symm ξ)) β)}

/-- `𝔣(v)` (G2 §3.3), for a finite set `v` of countable ordinals. -/
noncomputable def frak (v : Finset Omega1.{u}) : Set Omega1.{u} :=
  𝔡.ιD '' (𝔡.loD ∪ 𝔡.hiD) ∪ ⋃ ξ ∈ v, ⋃ γ ∈ v, ⋃ β ∈ v, 𝔡.frak3 ξ γ β

theorem countable_frak3 (ξ γ β : Omega1.{u}) : (𝔡.frak3 ξ γ β).Countable := by
  unfold frak3
  refine ((((Set.toFinite _).countable.union ((𝔡.N_countable ξ).image _)).union
    (countable_iUnion fun m ↦ (((𝔡.lo_countable ξ m).union (𝔡.hi_countable ξ m)).image _))).union
    ((𝔡.rr_countable _).image _)).union (Set.toFinite _).countable

/-- `𝔣(v)` is countable. -/
theorem countable_frak (v : Finset Omega1.{u}) : (𝔡.frak v).Countable :=
  ((𝔡.loD_countable.union 𝔡.hiD_countable).image _).union
    (v.countable_toSet.biUnion fun ξ _ ↦ v.countable_toSet.biUnion fun γ _ ↦
      v.countable_toSet.biUnion fun β _ ↦ 𝔡.countable_frak3 ξ γ β)

/-- `𝔣` is monotone. -/
theorem frak_mono {v v' : Finset Omega1.{u}} (h : v ⊆ v') : 𝔡.frak v ⊆ 𝔡.frak v' := by
  refine union_subset_union_right _ ?_
  exact biUnion_subset_biUnion_left (Finset.coe_subset.mpr h) |>.trans <| iUnion₂_mono
    fun ξ _ ↦ (biUnion_subset_biUnion_left (Finset.coe_subset.mpr h)).trans <| iUnion₂_mono
      fun γ _ ↦ biUnion_subset_biUnion_left (Finset.coe_subset.mpr h)

theorem frak3_subset_frak {v : Finset Omega1.{u}} {ξ γ β : Omega1.{u}} (hξ : ξ ∈ v) (hγ : γ ∈ v)
    (hβ : β ∈ v) : 𝔡.frak3 ξ γ β ⊆ 𝔡.frak v :=
  subset_union_of_subset_right (subset_biUnion_of_mem (u := fun ξ ↦ ⋃ γ ∈ v, ⋃ β ∈ v,
    𝔡.frak3 ξ γ β) hξ |>.trans' (subset_biUnion_of_mem (u := fun γ ↦ ⋃ β ∈ v, 𝔡.frak3 ξ γ β) hγ
      |>.trans' (subset_biUnion_of_mem (u := fun β ↦ 𝔡.frak3 ξ γ β) hβ))) _

/-- **`W`** (G2 §3.3): the nonzero limits `ε` with `𝔣(v) ⊆ ε` for every finite `v ⊆ ε`. -/
def W : Set Omega1.{u} :=
  {ε | IsSuccLimit ε ∧ ∀ v : Finset Omega1.{u}, (∀ ξ ∈ v, ξ < ε) → ∀ ζ ∈ 𝔡.frak v, ζ < ε}

variable {𝔡}

theorem mem_W {ε : Omega1.{u}} :
    ε ∈ 𝔡.W ↔ IsSuccLimit ε ∧ ∀ v : Finset Omega1.{u}, (∀ ξ ∈ v, ξ < ε) → ∀ ζ ∈ 𝔡.frak v, ζ < ε :=
  Iff.rfl

theorem isSuccLimit_of_mem_W {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) : IsSuccLimit ε := hε.1

/-- `ε ∈ W` is closed under `𝔣` restricted to triples below `ε`. -/
theorem frak3_lt {ε ξ γ β : Omega1.{u}} (hε : ε ∈ 𝔡.W) (hξ : ξ < ε) (hγ : γ < ε) (hβ : β < ε)
    {ζ : Omega1.{u}} (hζ : ζ ∈ 𝔡.frak3 ξ γ β) : ζ < ε := by
  refine hε.2 {ξ, γ, β} (fun x hx ↦ ?_) ζ (𝔡.frak3_subset_frak (by simp) (by simp) (by simp) hζ)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-! ### Lemma W (G2 §3.3) -/

/-- **(W-i)**, `A` side: every `ε ∈ W` is `h_A`-closed. -/
theorem isHClosedA {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) : IsHClosed 𝔡.ιA ε := by
  intro x y hxy hx
  have h := 𝔡.hA_spec (𝔡.ιA x) y (by simpa using hxy.symm)
  rw [Equiv.symm_apply_apply] at h
  exact h.trans (frak3_lt hε hx hx hx (by simp [frak3]))

/-- **(W-i)**, `D` side: every `ε ∈ W` is `h_D`-closed. -/
theorem isHClosedD {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) : IsHClosed 𝔡.ιD ε := by
  intro x y hxy hx
  have h := 𝔡.hD_spec (𝔡.ιD x) y (by simpa using hxy.symm)
  rw [Equiv.symm_apply_apply] at h
  exact h.trans (frak3_lt hε hx hx hx (by simp [frak3]))

/-- **(W-ii)**: for `ε ∈ W`, `N ε = D_{<ε}`. -/
theorem N_eq {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) : 𝔡.N ε = {x | 𝔡.ιD x < ε} := by
  ext x
  constructor
  · intro hx
    rw [𝔡.N_limit ε hε.1] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨ξ, hξ, hxξ⟩ := hx
    exact frak3_lt hε hξ hξ hξ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ hxξ)))))
  · intro hx
    have h1 := 𝔡.f1_spec (𝔡.ιD x)
    rw [Equiv.symm_apply_apply] at h1
    have h2 : 𝔡.f1 (𝔡.ιD x) < ε := frak3_lt hε hx hx hx (by simp [frak3])
    exact 𝔡.N_mono h2.le h1

/-- **(W-iii)**, `Lo`: `Lo(γ,m) ⊆ D_{<ε}` for `γ < ε ∈ W`. -/
theorem lo_lt {ε γ : Omega1.{u}} (hε : ε ∈ 𝔡.W) (hγ : γ < ε) (m : ℕ) {z : D}
    (hz : z ∈ 𝔡.lo γ m) : 𝔡.ιD z < ε :=
  frak3_lt hε hγ hγ hγ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_iUnion.mpr ⟨m, mem_image_of_mem _ (Or.inl hz)⟩))))

/-- **(W-iii)**, `Hi`: `Hi(γ,m) ⊆ D_{<ε}` for `γ < ε ∈ W`. -/
theorem hi_lt {ε γ : Omega1.{u}} (hε : ε ∈ 𝔡.W) (hγ : γ < ε) (m : ℕ) {z : D}
    (hz : z ∈ 𝔡.hi γ m) : 𝔡.ιD z < ε :=
  frak3_lt hε hγ hγ hγ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_iUnion.mpr ⟨m, mem_image_of_mem _ (Or.inr hz)⟩))))

/-- **(W-iv)**: `R(z) ⊆ D_{<ε}` for `z ∈ D_{<ε}`, `ε ∈ W`. -/
theorem rr_lt {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) {z w : D} (hz : 𝔡.ιD z < ε) (hw : w ∈ 𝔡.rr z) :
    𝔡.ιD w < ε :=
  frak3_lt hε hz hz hz (mem_union_left _ (mem_union_right _ (by
    rw [Equiv.symm_apply_apply]
    exact mem_image_of_mem _ hw)))

/-- **(W-v)**, `Lo_D`: `Lo_D ⊆ D_{<ε}` for `ε ∈ W`. -/
theorem loD_lt {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) {z : D} (hz : z ∈ 𝔡.loD) : 𝔡.ιD z < ε :=
  hε.2 ∅ (by simp) _ (Or.inl (mem_image_of_mem _ (Or.inl hz)))

/-- **(W-v)**, `Hi_D`: `Hi_D ⊆ D_{<ε}` for `ε ∈ W`. -/
theorem hiD_lt {ε : Omega1.{u}} (hε : ε ∈ 𝔡.W) {z : D} (hz : z ∈ 𝔡.hiD) : 𝔡.ιD z < ε :=
  hε.2 ∅ (by simp) _ (Or.inl (mem_image_of_mem _ (Or.inr hz)))

/-- **(W-vi)**, `w⁻`: `‖w⁻(γ,ζ,β)‖ < ε` for `γ, β < ε`, `ζ ∈ D_{<ε}`. -/
theorem pick_lower_lt {ε γ β : Omega1.{u}} (hε : ε ∈ 𝔡.W) (hγ : γ < ε) (hβ : β < ε) {ζ : D}
    (hζ : 𝔡.ιD ζ < ε) : 𝔡.ιD (pick 𝔡.ιD (𝔡.lowerPart γ ζ) β) < ε :=
  frak3_lt hε hζ hγ hβ (by simp [frak3])

/-- **(W-vi)**, `w⁺`: `‖w⁺(γ,ζ,β)‖ < ε` for `γ, β < ε`, `ζ ∈ D_{<ε}`. -/
theorem pick_upper_lt {ε γ β : Omega1.{u}} (hε : ε ∈ 𝔡.W) (hγ : γ < ε) (hβ : β < ε) {ζ : D}
    (hζ : 𝔡.ιD ζ < ε) : 𝔡.ιD (pick 𝔡.ιD (𝔡.upperPart γ ζ) β) < ε :=
  frak3_lt hε hζ hγ hβ (by simp [frak3])

/-- **(W-vii)**, `χ(μ̂, ζ̂, β)` with `μ̂, ζ̂ ∈ D`. -/
theorem pick_Ioo_lt {ε β : Omega1.{u}} (hε : ε ∈ 𝔡.W) {a b : D} (ha : 𝔡.ιD a < ε)
    (hb : 𝔡.ιD b < ε) (hβ : β < ε) : 𝔡.ιD (pick 𝔡.ιD (Ioo a b) β) < ε :=
  frak3_lt hε ha hb hβ (by simp [frak3])

/-- **(W-vii)**, `χ(−∞, ζ̂, β)`. -/
theorem pick_Iio_lt {ε β : Omega1.{u}} (hε : ε ∈ 𝔡.W) {b : D} (hb : 𝔡.ιD b < ε) (hβ : β < ε) :
    𝔡.ιD (pick 𝔡.ιD (Iio b) β) < ε :=
  frak3_lt hε hb hb hβ (by simp [frak3])

/-- **(W-vii)**, `χ(μ̂, +∞, β)`. -/
theorem pick_Ioi_lt {ε β : Omega1.{u}} (hε : ε ∈ 𝔡.W) {a : D} (ha : 𝔡.ιD a < ε) (hβ : β < ε) :
    𝔡.ιD (pick 𝔡.ιD (Ioi a) β) < ε :=
  frak3_lt hε ha ha hβ (by simp [frak3])

/-- **(W-ii) with L5**: at a level `l ∈ W`, the class of a point `x` with `‖x‖ ≥ l` has no least
element. -/
theorem noLeast {l : Omega1.{u}} (hl : l ∈ 𝔡.W) {x : D} (hx : l ≤ 𝔡.ιD x) {w : D}
    (hw : Sim 𝔡.ιD l x w) : ∃ w' : D, Sim 𝔡.ιD l x w' ∧ w' < w := by
  have hxN : x ∉ 𝔡.N l := by
    rw [N_eq hl]
    exact not_lt.mpr hx
  have hcomp : ∀ y, Sim 𝔡.ιD l x y ↔ y ∈ ordConnectedComponent (𝔡.N l)ᶜ x := fun y ↦ by
    rw [N_eq hl]
    exact (isHClosedD hl).sim_iff_mem_component hx
  by_contra hc
  push Not at hc
  refine 𝔡.N_noLeast l x hxN ⟨w, (hcomp w).mp hw, fun y hy ↦ ?_⟩
  exact hc y ((hcomp y).mpr hy)

/-- **(W-ii) with L5**: at a level `l ∈ W`, the class of a point `x` with `‖x‖ ≥ l` has no greatest
element. -/
theorem noGreatest {l : Omega1.{u}} (hl : l ∈ 𝔡.W) {x : D} (hx : l ≤ 𝔡.ιD x) {w : D}
    (hw : Sim 𝔡.ιD l x w) : ∃ w' : D, Sim 𝔡.ιD l x w' ∧ w < w' := by
  have hxN : x ∉ 𝔡.N l := by
    rw [N_eq hl]
    exact not_lt.mpr hx
  have hcomp : ∀ y, Sim 𝔡.ιD l x y ↔ y ∈ ordConnectedComponent (𝔡.N l)ᶜ x := fun y ↦ by
    rw [N_eq hl]
    exact (isHClosedD hl).sim_iff_mem_component hx
  by_contra hc
  push Not at hc
  refine 𝔡.N_noGreatest l x hxN ⟨w, (hcomp w).mp hw, fun y hy ↦ ?_⟩
  exact hc y ((hcomp y).mpr hy)

end Data

/-! ### The poset `P` (G2 §3.4) -/

/-- `(c, q) ∈ P` (G2 §3.4): `c ⊆ W` finite, `q ⊆ A × D` finite and order-preserving in the strong
sense `x < x' ↔ y < y'`, and `q` respects every `ε ∈ c` (Moore Def. 3.2). -/
structure IsCond (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (W : Set Omega1.{u})
    (c : Finset Omega1.{u}) (q : Finset (A × D)) : Prop where
  c_sub : ∀ ε ∈ c, ε ∈ W
  iso : ∀ p ∈ q, ∀ p' ∈ q, (p.1 < p'.1 ↔ p.2 < p'.2)
  resp : ∀ ε ∈ c, Respects ιA ιD q ε

section IsCond

variable {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {W : Set Omega1.{u}}
  {c c' : Finset Omega1.{u}} {q q' : Finset (A × D)}

theorem isCond_empty : IsCond ιA ιD W ∅ ∅ :=
  ⟨by simp, by simp, by simp⟩

/-- `Respects` is inherited by subsets of `q`. -/
theorem Respects.mono {ε : Omega1.{u}} (h : Respects ιA ιD q ε) (hq : q' ⊆ q) :
    Respects ιA ιD q' ε :=
  ⟨fun p hp ↦ h.1 p (hq hp), fun p hp p' hp' hne ↦ h.2 p (hq hp) p' (hq hp') hne⟩

/-- **Restriction remark** (G2 §3.4): if `(c, q) ∈ P`, `c' ⊆ c` and `q' ⊆ q`, then
`(c', q') ∈ P`. -/
theorem IsCond.mono (h : IsCond ιA ιD W c q) (hc : c' ⊆ c) (hq : q' ⊆ q) :
    IsCond ιA ιD W c' q' :=
  ⟨fun ε hε ↦ h.c_sub ε (hc hε), fun p hp p' hp' ↦ h.iso p (hq hp) p' (hq hp'),
    fun ε hε ↦ Respects.mono (h.resp ε (hc hε)) hq⟩

/-- A condition's `q` is the graph of a function. -/
theorem IsCond.eq_of_fst_eq (h : IsCond ιA ιD W c q) {p p' : A × D} (hp : p ∈ q) (hp' : p' ∈ q)
    (h1 : p.1 = p'.1) : p = p' := by
  refine Prod.ext h1 (le_antisymm ?_ ?_)
  · exact not_lt.mp fun h2 ↦ absurd ((h.iso p' hp' p hp).mpr h2) (by rw [h1]; exact lt_irrefl _)
  · exact not_lt.mp fun h2 ↦ absurd ((h.iso p hp p' hp').mpr h2) (by rw [h1]; exact lt_irrefl _)

/-- A condition's `q` is injective. -/
theorem IsCond.eq_of_snd_eq (h : IsCond ιA ιD W c q) {p p' : A × D} (hp : p ∈ q) (hp' : p' ∈ q)
    (h2 : p.2 = p'.2) : p = p' := by
  refine Prod.ext (le_antisymm ?_ ?_) h2
  · exact not_lt.mp fun h1 ↦ absurd ((h.iso p' hp' p hp).mp h1) (by rw [h2]; exact lt_irrefl _)
  · exact not_lt.mp fun h1 ↦ absurd ((h.iso p hp p' hp').mp h1) (by rw [h2]; exact lt_irrefl _)

/-- The order condition, in `≤` form. -/
theorem IsCond.le_iff (h : IsCond ιA ιD W c q) {p p' : A × D} (hp : p ∈ q) (hp' : p' ∈ q) :
    p.1 ≤ p'.1 ↔ p.2 ≤ p'.2 := by
  rw [← not_lt, ← not_lt, h.iso p' hp' p hp]

end IsCond

/-- **The poset `P`** (G2 §3.4): promise conditions `(c, q)`, ordered by `⊆` in both coordinates
(`p' ≤ p` iff `c_p ⊆ c_{p'}` and `q_p ⊆ q_{p'}`). -/
@[ext]
structure Cond (𝔡 : Data A D) : Type u where
  /-- The finite set of promises `c ⊆ W`. -/
  c : Finset Omega1.{u}
  /-- The finite partial map `q ⊆ A × D`. -/
  q : Finset (A × D)
  isCond : IsCond 𝔡.ιA 𝔡.ιD 𝔡.W c q

namespace Cond

variable {𝔡 : Data A D}

instance : PartialOrder (Cond 𝔡) where
  le p p' := p'.c ⊆ p.c ∧ p'.q ⊆ p.q
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
  le_antisymm _ _ h h' := Cond.ext (h'.1.antisymm h.1) (h'.2.antisymm h.2)

theorem le_iff {p p' : Cond 𝔡} : p ≤ p' ↔ p'.c ⊆ p.c ∧ p'.q ⊆ p.q :=
  Iff.rfl

/-- `(∅, ∅) ∈ P`, so `P` is nonempty (G2 §3.4). -/
instance : Nonempty (Cond 𝔡) :=
  ⟨⟨∅, ∅, isCond_empty⟩⟩

/-- `ords(p) = c_p ∪ ‖dom q_p‖ ∪ ‖ran q_p‖` (G2 §3.4). -/
noncomputable def ords (p : Cond 𝔡) : Finset Omega1.{u} :=
  p.c ∪ p.q.image (fun x ↦ 𝔡.ιA x.1) ∪ p.q.image (fun x ↦ 𝔡.ιD x.2)

theorem mem_ords {p : Cond 𝔡} {ζ : Omega1.{u}} :
    ζ ∈ p.ords ↔ ζ ∈ p.c ∨ (∃ x ∈ p.q, 𝔡.ιA x.1 = ζ) ∨ ∃ x ∈ p.q, 𝔡.ιD x.2 = ζ := by
  simp [ords]

theorem c_subset_ords (p : Cond 𝔡) : p.c ⊆ p.ords := fun _ h ↦ mem_ords.mpr (Or.inl h)

theorem fst_mem_ords {p : Cond 𝔡} {x : A × D} (hx : x ∈ p.q) : 𝔡.ιA x.1 ∈ p.ords :=
  mem_ords.mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))

theorem snd_mem_ords {p : Cond 𝔡} {x : A × D} (hx : x ∈ p.q) : 𝔡.ιD x.2 ∈ p.ords :=
  mem_ords.mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩))

end Cond

namespace Data

variable (𝔡 : Data A D)

/-- `code(ζ) = (∅, {(ι_A⁻¹ ζ, ι_D⁻¹ ζ)})` (G2 §3.6.3); `ords(code ζ) = {ζ}`. -/
def code (ζ : Omega1.{u}) : Cond 𝔡 :=
  ⟨∅, {(𝔡.ιA.symm ζ, 𝔡.ιD.symm ζ)}, ⟨by simp, by simp, by simp⟩⟩

theorem ords_code (ζ : Omega1.{u}) : (𝔡.code ζ).ords = {ζ} := by
  simp [Cond.ords, code]

/-- The dense set `D_a = {p : a ∈ dom q_p}` (G2 §3.4). -/
def denseSet (a : A) : Set (Cond 𝔡) :=
  {p | ∃ d, (a, d) ∈ p.q}

theorem denseSet_isLowerSet (a : A) : IsLowerSet (𝔡.denseSet a) := by
  rintro p p' hle ⟨d, hd⟩
  exact ⟨d, hle.2 hd⟩

end Data

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
