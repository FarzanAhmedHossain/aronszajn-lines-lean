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
# G2 E7: Lemma 3.5, density (G2 §3.5; finite-promise version of Moore's Lemma 3.10)

Levels are handled without the numbering `ε₁ < … < εₙ` of G2 §1.4:
* `SameLvl c s t` is `cl_c s = cl_c t`, i.e. `∀ ε ∈ c, s < ε ↔ t < ε` (G2 §1.4: (R1c)/(R2c));
* `prv c s` is `ε_{cl_c s}`: the largest element of `c` that is `≤ s`, or `0`.

The proof follows G2 §3.5:
* **Step 1** (`isCond_insert_of`): reduction to the neighbours `α₀`, `α₁` (L1(b)).
* **Step 2** (`(F1)`–`(F3)`): inside `exists_insert`.
* **Step 3**, cases I–IV: `exists_caseII1`, `exists_caseII2`, `exists_caseIII1`, `exists_caseIII2`,
  `exists_caseIV1`, `exists_caseIV2` (case I is inline).
* **Lemma 3.5** `exists_insert` and `isDense_denseSet`.

ℵ₁-density of `D` (with the `±∞` clauses) is used for the witnesses `w±`, `χ`; non-stationarity
only in cases II.1 and III.1, through `Data.noLeast` / `Data.noGreatest`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set

/-! ### Levels (G2 §1.4) -/

section Levels

variable (c : Finset Omega1.{u})

/-- `cl_c(s) = cl_c(t)` (G2 §1.4): `s` and `t` lie on the same side of every `ε ∈ c`. -/
def SameLvl (s t : Omega1.{u}) : Prop :=
  ∀ ε ∈ c, (s < ε ↔ t < ε)

/-- `ε_{cl_c(s)}` (G2 §1.4): the largest element of `c` that is `≤ s`, or `0` if there is none. -/
noncomputable def prv (s : Omega1.{u}) : Omega1.{u} :=
  (c.filter (· ≤ s)).sup id

variable {c}

theorem SameLvl.symm {s t : Omega1.{u}} (h : SameLvl c s t) : SameLvl c t s :=
  fun ε hε ↦ (h ε hε).symm

theorem SameLvl.trans {s t r : Omega1.{u}} (h : SameLvl c s t) (h' : SameLvl c t r) :
    SameLvl c s r :=
  fun ε hε ↦ (h ε hε).trans (h' ε hε)

theorem prv_le (s : Omega1.{u}) : prv c s ≤ s :=
  Finset.sup_le fun _ hε ↦ (Finset.mem_filter.mp hε).2

theorem le_prv {ε s : Omega1.{u}} (hε : ε ∈ c) (h : ε ≤ s) : ε ≤ prv c s :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hε, h⟩)

theorem prv_mem {s : Omega1.{u}} (h : ∃ ε ∈ c, ε ≤ s) : prv c s ∈ c := by
  obtain ⟨ε, hε, hεs⟩ := h
  obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup (c.filter (· ≤ s))
    ⟨ε, Finset.mem_filter.mpr ⟨hε, hεs⟩⟩ id
  rw [prv, hieq]
  exact (Finset.mem_filter.mp hi).1

/-- A criterion for `cl_c(s) = cl_c(t)`: `t` is above every `ε ∈ c` below `s`, and below every
`ε ∈ c` above `s`. -/
theorem sameLvl_of_bounds {s t : Omega1.{u}} (hlo : ∀ ε ∈ c, ε ≤ s → ε ≤ t)
    (hhi : ∀ ε ∈ c, s < ε → t < ε) : SameLvl c s t := fun ε hε ↦
  ⟨hhi ε hε, fun ht ↦ not_le.mp fun hs ↦ absurd (hlo ε hε hs) (not_le.mpr ht)⟩

/-- `cl_c(t) = cl_c(s)` as soon as `ε_{cl_c(s)} ≤ t` and `t` is below every `ε ∈ c` above `s`. -/
theorem sameLvl_of_prv_le {s t : Omega1.{u}} (h1 : prv c s ≤ t)
    (h2 : ∀ ε ∈ c, s < ε → t < ε) : SameLvl c s t :=
  sameLvl_of_bounds (fun _ hε h ↦ (le_prv hε h).trans h1) h2

theorem sameLvl_prv (s : Omega1.{u}) : SameLvl c s (prv c s) :=
  sameLvl_of_prv_le le_rfl fun _ _ h ↦ (prv_le s).trans_lt h

end Levels

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-! ### Step 1: reduction to the neighbours (G2 §3.5) -/

section Step1

variable {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {W : Set Omega1.{u}}
  {c : Finset Omega1.{u}} {q : Finset (A × D)}

/-- **Step 1** of Lemma 3.5 (G2 §3.5). Let `a ∉ dom q`. If `d` has the level of `a` (ii) and is
placed correctly, with the right `Δ`-levels, with respect to the images of the two neighbours of `a`
in `dom q` ((i), (iii), (iv)), then `(c, q ∪ {(a, d)}) ∈ P`. The neighbours are the largest point of
`dom q` below `a` (`hlo`) and the least one above `a` (`hhi`); a missing neighbour makes the
corresponding hypothesis vacuous. -/
theorem isCond_insert_of (hp : IsCond ιA ιD W c q) {a : A} (ha : ∀ x ∈ q, x.1 ≠ a) {d : D}
    (hii : SameLvl c (ιA a) (ιD d))
    (hlo : ∀ x ∈ q, x.1 < a → (∀ y ∈ q, y.1 < a → y.1 ≤ x.1) →
      x.2 < d ∧ SameLvl c (deltaA ιA x.1 a) (deltaA ιD x.2 d))
    (hhi : ∀ x ∈ q, a < x.1 → (∀ y ∈ q, a < y.1 → x.1 ≤ y.1) →
      d < x.2 ∧ SameLvl c (deltaA ιA a x.1) (deltaA ιD d x.2)) :
    IsCond ιA ιD W c (insert (a, d) q) := by
  -- every point of `dom q` below `a`: (i) and (iii), via L1(b)
  have hlow : ∀ x ∈ q, x.1 < a →
      x.2 < d ∧ SameLvl c (deltaA ιA x.1 a) (deltaA ιD x.2 d) := by
    intro x hx hxa
    obtain ⟨x0, hx0, hx0max⟩ := (q.filter (·.1 < a)).exists_max_image (·.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
    rw [Finset.mem_filter] at hx0
    have hx0max' : ∀ y ∈ q, y.1 < a → y.1 ≤ x0.1 := fun y hy hya ↦
      hx0max y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    obtain ⟨he0d, h0⟩ := hlo x0 hx0.1 hx0.2 hx0max'
    rcases (hx0max' x hx hxa).lt_or_eq with hlt | heq
    · have h2 : x.2 < x0.2 := (hp.iso x hx x0 hx0.1).mp hlt
      refine ⟨h2.trans he0d, fun ε hε ↦ ?_⟩
      rw [deltaA_trans_eq hlt hx0.2, deltaA_trans_eq h2 he0d, min_lt_iff, min_lt_iff,
        (hp.resp ε hε).2 x hx x0 hx0.1 hlt.ne, h0 ε hε]
    · rw [hp.eq_of_fst_eq hx hx0.1 heq]
      exact ⟨he0d, h0⟩
  -- every point of `dom q` above `a`: (i) and (iv), via L1(b)
  have hupp : ∀ x ∈ q, a < x.1 →
      d < x.2 ∧ SameLvl c (deltaA ιA x.1 a) (deltaA ιD x.2 d) := by
    intro x hx hax
    obtain ⟨x1, hx1, hx1min⟩ := (q.filter (a < ·.1)).exists_min_image (·.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩⟩
    rw [Finset.mem_filter] at hx1
    have hx1min' : ∀ y ∈ q, a < y.1 → x1.1 ≤ y.1 := fun y hy hya ↦
      hx1min y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    obtain ⟨hde1, h1⟩ := hhi x1 hx1.1 hx1.2 hx1min'
    rw [deltaA_comm ιA, deltaA_comm ιD]
    rcases (hx1min' x hx hax).lt_or_eq with hlt | heq
    · have h2 : x1.2 < x.2 := (hp.iso x1 hx1.1 x hx).mp hlt
      refine ⟨hde1.trans h2, fun ε hε ↦ ?_⟩
      rw [deltaA_trans_eq hx1.2 hlt, deltaA_trans_eq hde1 h2, min_lt_iff, min_lt_iff,
        (hp.resp ε hε).2 x1 hx1.1 x hx hlt.ne, h1 ε hε]
    · rw [← hp.eq_of_fst_eq hx1.1 hx heq]
      exact ⟨hde1, h1⟩
  have hlowupp : ∀ x ∈ q, SameLvl c (deltaA ιA x.1 a) (deltaA ιD x.2 d) := fun x hx ↦
    (lt_or_gt_of_ne (ha x hx)).elim (fun h ↦ (hlow x hx h).2) (fun h ↦ (hupp x hx h).2)
  refine ⟨hp.c_sub, ?_, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · intro p hp' p' hp''
    rw [Finset.mem_insert] at hp' hp''
    rcases hp' with rfl | hp' <;> rcases hp'' with rfl | hp''
    · simp
    · refine ⟨fun h ↦ (hupp p' hp'' h).1, fun h ↦ not_le.mp fun h' ↦ ?_⟩
      have hlt : p'.1 < a := lt_of_le_of_ne h' (ha p' hp'')
      exact absurd (hlow p' hp'' hlt).1 (not_lt.mpr h.le)
    · refine ⟨fun h ↦ (hlow p hp' h).1, fun h ↦ not_le.mp fun h' ↦ ?_⟩
      have hlt : a < p.1 := lt_of_le_of_ne h' (ha p hp').symm
      exact absurd (hupp p hp' hlt).1 (not_lt.mpr h.le)
    · exact hp.iso p hp' p' hp''
  · intro p hp'
    rw [Finset.mem_insert] at hp'
    rcases hp' with rfl | hp'
    · exact hii ε hε
    · exact (hp.resp ε hε).1 p hp'
  · intro p hp' p' hp'' hne
    rw [Finset.mem_insert] at hp' hp''
    rcases hp' with rfl | hp' <;> rcases hp'' with rfl | hp''
    · exact absurd rfl hne
    · rw [deltaA_comm ιA, deltaA_comm ιD]
      exact hlowupp p' hp'' ε hε
    · exact hlowupp p hp' ε hε
    · exact (hp.resp ε hε).2 p hp' p' hp'' hne

/-- The largest point of `dom q` below `a` is unique: a property of it holds of every point
`x` with `x.1 < a` that is largest below `a`. -/
theorem forall_lower_of_max (hp : IsCond ιA ιD W c q) {a : A} {x0 : A × D} (hx0 : x0 ∈ q)
    (hx0a : x0.1 < a) (hx0max : ∀ y ∈ q, y.1 < a → y.1 ≤ x0.1) {P : A × D → Prop} (hP : P x0) :
    ∀ x ∈ q, x.1 < a → (∀ y ∈ q, y.1 < a → y.1 ≤ x.1) → P x := by
  intro x hx hxa hxmax
  rw [hp.eq_of_fst_eq hx hx0 (le_antisymm (hx0max x hx hxa) (hxmax x0 hx0 hx0a))]
  exact hP

/-- The least point of `dom q` above `a` is unique (mirror of `forall_lower_of_max`). -/
theorem forall_upper_of_min (hp : IsCond ιA ιD W c q) {a : A} {x1 : A × D} (hx1 : x1 ∈ q)
    (hx1a : a < x1.1) (hx1min : ∀ y ∈ q, a < y.1 → x1.1 ≤ y.1) {P : A × D → Prop} (hP : P x1) :
    ∀ x ∈ q, a < x.1 → (∀ y ∈ q, a < y.1 → x.1 ≤ y.1) → P x := by
  intro x hx hax hxmin
  rw [hp.eq_of_fst_eq hx hx1 (le_antisymm (hxmin x1 hx1 hx1a) (hx1min x hx hax))]
  exact hP

end Step1

/-! ### Step 3: the cases (G2 §3.5) -/

section Cases

variable (𝔡 : Data A D) (hAD : IsAleph1Dense D) {c : Finset Omega1.{u}} (hc : ∀ ε ∈ c, ε ∈ 𝔡.W)

include hAD hc in
/-- **Case II.1** (G2 §3.5): an upper neighbour `α₁` with image `e₁` exists and `k₁ ≥ 1`. With
`λ = ε_{k₁}`, the class `K = [e₁]_λ` has no least element; `d = w⁻(λ, ζ, ε_{ka})` for a point
`ζ ∈ Lo(λ, m)` below `e₁`. Here `ua = ‖a‖`, `u1 = Δ_A(a, α₁)`; `hF2a`, `hF2e` are (F2). -/
theorem exists_caseII1 {ua u1 : Omega1.{u}} {e1 : D}
    (hF2a : ∀ ε ∈ c, ua < ε → u1 < ε) (hF2e : ∀ ε ∈ c, 𝔡.ιD e1 < ε → u1 < ε)
    (hk1 : ∃ ε ∈ c, ε ≤ u1) :
    ∃ d, d < e1 ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u1 (deltaA 𝔡.ιD d e1) ∧
      prv c u1 ≤ deltaA 𝔡.ιD d e1 := by
  have hl : prv c u1 ∈ c := prv_mem hk1
  have hlW := hc _ hl
  have hlu1 : prv c u1 ≤ u1 := prv_le u1
  have hle1 : prv c u1 ≤ 𝔡.ιD e1 := not_lt.mp fun h ↦ absurd (hF2e _ hl h) (not_lt.mpr hlu1)
  obtain ⟨z, hz, hze1⟩ := Data.noLeast hlW hle1 (sim_refl _ e1)
  obtain ⟨ζ, hζlo, hζz⟩ := 𝔡.lo_coinitial (prv c u1) z
  have hζK : Sim 𝔡.ιD (prv c u1) e1 ζ := by
    have h1 := 𝔡.lo_sub _ _ ζ hζlo
    have h2 := (𝔡.clD_eq_iff (prv c u1) e1 z).mpr hz
    exact (𝔡.clD_eq_iff _ e1 ζ).mp (h2.trans h1.symm)
  have hζe1 : ζ < e1 := hζz.trans_lt hze1
  have hζlt : ∀ ε ∈ c, u1 < ε → 𝔡.ιD ζ < ε := fun ε hε h ↦
    Data.lo_lt (hc ε hε) (hlu1.trans_lt h) _ hζlo
  obtain ⟨z', hz', hz'ζ⟩ := Data.noLeast hlW hle1 hζK
  have hsub : Ioo z' ζ ⊆ 𝔡.lowerPart (prv c u1) ζ := by
    intro w hw
    have hz'ζ' : Sim 𝔡.ιD (prv c u1) z' ζ := hz'.symm.trans hζK
    exact ⟨(hz'ζ'.of_between hw.1.le hw.2.le).2.symm, hw.2⟩
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.1 z' ζ hz'ζ) (prv c ua)
  obtain ⟨⟨hdζ, hdlt⟩, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hsub hw, hwi⟩
  set d := pick 𝔡.ιD (𝔡.lowerPart (prv c u1) ζ) (prv c ua) with hd_def
  have hd_lt : ∀ ε ∈ c, ua < ε → 𝔡.ιD d < ε := fun ε hε h ↦
    Data.pick_lower_lt (hc ε hε) (hlu1.trans_lt (hF2a ε hε h)) ((prv_le ua).trans_lt h)
      (hζlt ε hε (hF2a ε hε h))
  have hde1 : d < e1 := hdlt.trans hζe1
  have hsim : Sim 𝔡.ιD (prv c u1) d e1 := (hζK.trans hdζ).symm
  have hlΔ : prv c u1 ≤ deltaA 𝔡.ιD d e1 := le_deltaA_of_sim hde1.ne hsim
  have hΔζ : deltaA 𝔡.ιD d e1 ≤ 𝔡.ιD ζ := deltaA_le_index hdlt.le hζe1
  exact ⟨d, hde1, sameLvl_of_prv_le hdi hd_lt,
    sameLvl_of_bounds (fun ε hε h ↦ (le_prv hε h).trans hlΔ)
      (fun ε hε h ↦ hΔζ.trans_lt (hζlt ε hε h)), hlΔ⟩

include hAD hc in
/-- **Case II.2** (G2 §3.5): an upper neighbour exists and `k₁ = 0` (so `α₀` is missing).
`d = χ(−∞, u, ε_{ka})` for a point `u ∈ Lo_D` below `e₁`. -/
theorem exists_caseII2 {ua u1 : Omega1.{u}} {e1 : D} (hk1 : ∀ ε ∈ c, u1 < ε) :
    ∃ d, d < e1 ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u1 (deltaA 𝔡.ιD d e1) := by
  have : NoMinOrder D := hAD.noMinOrder
  obtain ⟨z, hz⟩ := exists_lt e1
  obtain ⟨v, hv, hvz⟩ := 𝔡.loD_coinitial z
  have hve1 : v < e1 := hvz.trans_lt hz
  have hvlt : ∀ ε ∈ c, 𝔡.ιD v < ε := fun ε hε ↦ Data.loD_lt (hc ε hε) hv
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.2.1 v) (prv c ua)
  obtain ⟨hdv, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hw, hwi⟩
  set d := pick 𝔡.ιD (Iio v) (prv c ua) with hd_def
  have hd_lt : ∀ ε ∈ c, ua < ε → 𝔡.ιD d < ε := fun ε hε h ↦
    Data.pick_Iio_lt (hc ε hε) (hvlt ε hε) ((prv_le ua).trans_lt h)
  have hΔ : deltaA 𝔡.ιD d e1 ≤ 𝔡.ιD v := deltaA_le_index (le_of_lt hdv) hve1
  exact ⟨d, lt_trans hdv hve1, sameLvl_of_prv_le hdi hd_lt,
    sameLvl_of_bounds (fun ε hε h ↦ absurd (hk1 ε hε) (not_lt.mpr h))
      (fun ε hε _ ↦ hΔ.trans_lt (hvlt ε hε))⟩

include hAD hc in
/-- **Case III.1** (G2 §3.5), the mirror of II.1: a lower neighbour `α₀` with image `e₀` exists and
`k₀ ≥ 1`. `d = w⁺(λ, ζ, ε_{ka})` for `ζ ∈ Hi(λ, m)` above `e₀` (strictly above `ζ`, since `Δ`
uses half-open intervals). Here `u0 = Δ_A(α₀, a)`; `hF1a`, `hF1e` are (F1). -/
theorem exists_caseIII1 {ua u0 : Omega1.{u}} {e0 : D}
    (hF1a : ∀ ε ∈ c, ua < ε → u0 < ε) (hF1e : ∀ ε ∈ c, 𝔡.ιD e0 < ε → u0 < ε)
    (hk0 : ∃ ε ∈ c, ε ≤ u0) :
    ∃ d, e0 < d ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u0 (deltaA 𝔡.ιD e0 d) ∧
      prv c u0 ≤ deltaA 𝔡.ιD e0 d := by
  have hl : prv c u0 ∈ c := prv_mem hk0
  have hlW := hc _ hl
  have hlu0 : prv c u0 ≤ u0 := prv_le u0
  have hle0 : prv c u0 ≤ 𝔡.ιD e0 := not_lt.mp fun h ↦ absurd (hF1e _ hl h) (not_lt.mpr hlu0)
  obtain ⟨z, hz, he0z⟩ := Data.noGreatest hlW hle0 (sim_refl _ e0)
  obtain ⟨ζ, hζhi, hzζ⟩ := 𝔡.hi_cofinal (prv c u0) z
  have hζK : Sim 𝔡.ιD (prv c u0) e0 ζ := by
    have h1 := 𝔡.hi_sub _ _ ζ hζhi
    have h2 := (𝔡.clD_eq_iff (prv c u0) e0 z).mpr hz
    exact (𝔡.clD_eq_iff _ e0 ζ).mp (h2.trans h1.symm)
  have he0ζ : e0 < ζ := he0z.trans_le hzζ
  have hζlt : ∀ ε ∈ c, u0 < ε → 𝔡.ιD ζ < ε := fun ε hε h ↦
    Data.hi_lt (hc ε hε) (hlu0.trans_lt h) _ hζhi
  obtain ⟨z', hz', hζz'⟩ := Data.noGreatest hlW hle0 hζK
  have hsub : Ioo ζ z' ⊆ 𝔡.upperPart (prv c u0) ζ := by
    intro w hw
    have hζz'' : Sim 𝔡.ιD (prv c u0) ζ z' := hζK.symm.trans hz'
    exact ⟨(hζz''.of_between hw.1.le hw.2.le).1, hw.1⟩
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.1 ζ z' hζz') (prv c ua)
  obtain ⟨⟨hdζ, hdgt⟩, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hsub hw, hwi⟩
  set d := pick 𝔡.ιD (𝔡.upperPart (prv c u0) ζ) (prv c ua) with hd_def
  have hd_lt : ∀ ε ∈ c, ua < ε → 𝔡.ιD d < ε := fun ε hε h ↦
    Data.pick_upper_lt (hc ε hε) (hlu0.trans_lt (hF1a ε hε h)) ((prv_le ua).trans_lt h)
      (hζlt ε hε (hF1a ε hε h))
  have he0d : e0 < d := he0ζ.trans hdgt
  have hsim : Sim 𝔡.ιD (prv c u0) e0 d := hζK.trans hdζ
  have hlΔ : prv c u0 ≤ deltaA 𝔡.ιD e0 d := le_deltaA_of_sim he0d.ne hsim
  have hΔζ : deltaA 𝔡.ιD e0 d ≤ 𝔡.ιD ζ := deltaA_le_index he0ζ.le hdgt
  exact ⟨d, he0d, sameLvl_of_prv_le hdi hd_lt,
    sameLvl_of_bounds (fun ε hε h ↦ (le_prv hε h).trans hlΔ)
      (fun ε hε h ↦ hΔζ.trans_lt (hζlt ε hε h)), hlΔ⟩

include hAD hc in
/-- **Case III.2** (G2 §3.5): a lower neighbour exists and `k₀ = 0` (so `α₁` is missing).
`d = χ(v, +∞, ε_{ka})` for a point `v ∈ Hi_D` above `e₀`. -/
theorem exists_caseIII2 {ua u0 : Omega1.{u}} {e0 : D} (hk0 : ∀ ε ∈ c, u0 < ε) :
    ∃ d, e0 < d ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u0 (deltaA 𝔡.ιD e0 d) := by
  have : NoMaxOrder D := hAD.noMaxOrder
  obtain ⟨z, hz⟩ := exists_gt e0
  obtain ⟨v, hv, hzv⟩ := 𝔡.hiD_cofinal z
  have he0v : e0 < v := hz.trans_le hzv
  have hvlt : ∀ ε ∈ c, 𝔡.ιD v < ε := fun ε hε ↦ Data.hiD_lt (hc ε hε) hv
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.2.2 v) (prv c ua)
  obtain ⟨hvd, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hw, hwi⟩
  set d := pick 𝔡.ιD (Ioi v) (prv c ua) with hd_def
  have hd_lt : ∀ ε ∈ c, ua < ε → 𝔡.ιD d < ε := fun ε hε h ↦
    Data.pick_Ioi_lt (hc ε hε) (hvlt ε hε) ((prv_le ua).trans_lt h)
  have hΔ : deltaA 𝔡.ιD e0 d ≤ 𝔡.ιD v := deltaA_le_index he0v.le hvd
  exact ⟨d, lt_trans he0v hvd, sameLvl_of_prv_le hdi hd_lt,
    sameLvl_of_bounds (fun ε hε h ↦ absurd (hk0 ε hε) (not_lt.mpr h))
      (fun ε hε _ ↦ hΔ.trans_lt (hvlt ε hε))⟩

include hAD in
/-- **Case IV.1** (G2 §3.5): both neighbours exist, `k₀ = k₁ = k` and `k = n` (every `ε ∈ c` is
`≤ u0`). Any `d ∈ (e₀, e₁)` of index `≥ ε_{ka}` works (ℵ₁-density only). Here `μ = Δ_D(e₀,e₁)`. -/
theorem exists_caseIV1 {ua u0 u1 : Omega1.{u}} {e0 e1 : D} (he : e0 < e1)
    (hμ : SameLvl c (deltaA 𝔡.ιD e0 e1) u0) (h01 : SameLvl c u0 u1)
    (hF1a : ∀ ε ∈ c, ua < ε → u0 < ε) (hn : ∀ ε ∈ c, ε ≤ u0) :
    ∃ d, e0 < d ∧ d < e1 ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u0 (deltaA 𝔡.ιD e0 d) ∧
      SameLvl c u1 (deltaA 𝔡.ιD d e1) := by
  have hμc : ∀ ε ∈ c, ε ≤ deltaA 𝔡.ιD e0 e1 := fun ε hε ↦
    not_lt.mp fun h ↦ absurd (hn ε hε) (not_le.mpr ((hμ ε hε).mp h))
  have hac : ∀ ε ∈ c, ε ≤ ua := fun ε hε ↦
    not_lt.mp fun h ↦ absurd (hn ε hε) (not_le.mpr (hF1a ε hε h))
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.1 e0 e1 he) (prv c ua)
  obtain ⟨⟨he0d, hde1⟩, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hw, hwi⟩
  set d := pick 𝔡.ιD (Ioo e0 e1) (prv c ua) with hd_def
  have h1 : deltaA 𝔡.ιD e0 e1 ≤ deltaA 𝔡.ιD e0 d := deltaA_anti le_rfl he0d hde1.le
  have h2 : deltaA 𝔡.ιD e0 e1 ≤ deltaA 𝔡.ιD d e1 := deltaA_anti he0d.le hde1 le_rfl
  refine ⟨d, he0d, hde1, sameLvl_of_prv_le hdi fun ε hε h ↦ absurd (hac ε hε) (not_le.mpr h),
    sameLvl_of_bounds (fun ε hε _ ↦ (hμc ε hε).trans h1)
      (fun ε hε h ↦ absurd (hn ε hε) (not_le.mpr h)),
    sameLvl_of_bounds (fun ε hε _ ↦ (hμc ε hε).trans h2)
      (fun ε hε h ↦ absurd (hn ε hε) (not_le.mpr ((h01 ε hε).mpr h)))⟩

include hAD hc in
/-- **Case IV.2** (G2 §3.5): both neighbours exist, `k₀ = k₁ = k < n`. With `μ̇ ∈ [e₀, e₁)` of index
`μ = Δ_D(e₀,e₁)`, take `ζ ∈ R(μ̇)` below `e₁` and `d = χ(μ̇, ζ, ε_{ka})` (ℵ₁-density only). -/
theorem exists_caseIV2 {ua u0 u1 : Omega1.{u}} {e0 e1 : D} (he : e0 < e1)
    (hμ : SameLvl c (deltaA 𝔡.ιD e0 e1) u0) (h01 : SameLvl c u0 u1)
    (hF1a : ∀ ε ∈ c, ua < ε → u0 < ε) :
    ∃ d, e0 < d ∧ d < e1 ∧ SameLvl c ua (𝔡.ιD d) ∧ SameLvl c u0 (deltaA 𝔡.ιD e0 d) ∧
      SameLvl c u1 (deltaA 𝔡.ιD d e1) := by
  have : DenselyOrdered D := hAD.denselyOrdered
  obtain ⟨m, hm, hmeq⟩ := deltaA_mem 𝔡.ιD he.ne
  rw [min_eq_left he.le, max_eq_right he.le] at hm
  obtain ⟨z, hmz, hze1⟩ := exists_between hm.2
  obtain ⟨ζ, hζrr, hζz⟩ := 𝔡.rr_coinitial m z hmz
  have hmζ : m < ζ := 𝔡.rr_sub m ζ hζrr
  have hζe1 : ζ < e1 := hζz.trans_lt hze1
  have hζlt : ∀ ε ∈ c, u0 < ε → 𝔡.ιD ζ < ε := fun ε hε h ↦
    Data.rr_lt (hc ε hε) (by rw [hmeq]; exact (hμ ε hε).mpr h) hζrr
  obtain ⟨w, hw, hwi⟩ := exists_index_ge 𝔡.ιD (hAD.2.1 m ζ hmζ) (prv c ua)
  obtain ⟨⟨hmd, hdζ⟩, hdi⟩ := pick_spec (ι := 𝔡.ιD) ⟨w, hw, hwi⟩
  set d := pick 𝔡.ιD (Ioo m ζ) (prv c ua) with hd_def
  have hd_lt : ∀ ε ∈ c, ua < ε → 𝔡.ιD d < ε := fun ε hε h ↦
    Data.pick_Ioo_lt (hc ε hε) (by rw [hmeq]; exact (hμ ε hε).mpr (hF1a ε hε h))
      (hζlt ε hε (hF1a ε hε h)) ((prv_le ua).trans_lt h)
  have he0d : e0 < d := hm.1.trans_lt hmd
  have hde1 : d < e1 := hdζ.trans hζe1
  have hΔ0 : deltaA 𝔡.ιD e0 d = deltaA 𝔡.ιD e0 e1 :=
    le_antisymm (hmeq ▸ deltaA_le_index hm.1 hmd) (deltaA_anti le_rfl he0d hde1.le)
  have hΔ1lo : deltaA 𝔡.ιD e0 e1 ≤ deltaA 𝔡.ιD d e1 := deltaA_anti he0d.le hde1 le_rfl
  have hΔ1hi : deltaA 𝔡.ιD d e1 ≤ 𝔡.ιD ζ := deltaA_le_index hdζ.le hζe1
  refine ⟨d, he0d, hde1, sameLvl_of_prv_le hdi hd_lt, by rw [hΔ0]; exact hμ.symm, ?_⟩
  refine sameLvl_of_bounds (fun ε hε h ↦ ?_) (fun ε hε h ↦
    hΔ1hi.trans_lt (hζlt ε hε ((h01 ε hε).mpr h)))
  have h0 : ¬ u0 < ε := fun h' ↦ absurd ((h01 ε hε).mp h') (not_lt.mpr h)
  have hμε : ε ≤ deltaA 𝔡.ιD e0 e1 := not_lt.mp fun h' ↦ h0 ((hμ ε hε).mp h')
  exact hμε.trans hΔ1lo

end Cases

/-! ### Lemma 3.5 (G2 §3.5) -/

section Lemma35

variable {𝔡 : Data A D}

/-- **Lemma 3.5** (G2 §3.5): for `(c, q) ∈ P` and `a ∉ dom q` there is `d ∈ D` with
`(c, q ∪ {(a, d)}) ∈ P`. Uses that `D` is ℵ₁-dense (with the `±∞` clauses) and, through the data
`𝔡`, non-stationary. -/
theorem exists_insert (hAD : IsAleph1Dense D) (p : Cond 𝔡) (a : A) (ha : ∀ x ∈ p.q, x.1 ≠ a) :
    ∃ d : D, IsCond 𝔡.ιA 𝔡.ιD 𝔡.W p.c (insert (a, d) p.q) := by
  have hp := p.isCond
  set c := p.c
  set q := p.q
  have hc : ∀ ε ∈ c, ε ∈ 𝔡.W := hp.c_sub
  -- (F1): a lower neighbour `x₀ = (α₀, e₀)`, `u₀ = Δ_A(α₀, a)`
  have hF1a : ∀ x0 ∈ q, x0.1 < a → ∀ ε ∈ c, 𝔡.ιA a < ε → deltaA 𝔡.ιA x0.1 a < ε :=
    fun x0 _ hx0a ε hε h ↦ by
      rw [deltaA_comm 𝔡.ιA]
      exact Data.isHClosedA (hc ε hε) a x0.1 hx0a.ne' h
  have hF1e : ∀ x0 ∈ q, x0.1 < a → ∀ ε ∈ c, 𝔡.ιD x0.2 < ε → deltaA 𝔡.ιA x0.1 a < ε :=
    fun x0 hx0 hx0a ε hε h ↦ (deltaA_le_left hx0a).trans_lt (((hp.resp ε hε).1 x0 hx0).mpr h)
  -- (F2): an upper neighbour `x₁ = (α₁, e₁)`, `u₁ = Δ_A(a, α₁)`
  have hF2a : ∀ x1 ∈ q, a < x1.1 → ∀ ε ∈ c, 𝔡.ιA a < ε → deltaA 𝔡.ιA a x1.1 < ε :=
    fun _ _ hax1 _ _ h ↦ (deltaA_le_left hax1).trans_lt h
  have hF2e : ∀ x1 ∈ q, a < x1.1 → ∀ ε ∈ c, 𝔡.ιD x1.2 < ε → deltaA 𝔡.ιA a x1.1 < ε :=
    fun x1 hx1 hax1 ε hε h ↦ by
      rw [deltaA_comm 𝔡.ιA]
      exact Data.isHClosedA (hc ε hε) x1.1 a hax1.ne' (((hp.resp ε hε).1 x1 hx1).mpr h)
  by_cases hL : ∃ x ∈ q, x.1 < a <;> by_cases hU : ∃ x ∈ q, a < x.1
  · -- both neighbours exist
    obtain ⟨x, hx, hxa⟩ := hL
    obtain ⟨x0, hx0, hx0max⟩ := (q.filter (·.1 < a)).exists_max_image (·.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
    rw [Finset.mem_filter] at hx0
    have hx0max' : ∀ y ∈ q, y.1 < a → y.1 ≤ x0.1 := fun y hy hya ↦
      hx0max y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    obtain ⟨y, hy, hay⟩ := hU
    obtain ⟨x1, hx1, hx1min⟩ := (q.filter (a < ·.1)).exists_min_image (·.1)
      ⟨y, Finset.mem_filter.mpr ⟨hy, hay⟩⟩
    rw [Finset.mem_filter] at hx1
    have hx1min' : ∀ y ∈ q, a < y.1 → x1.1 ≤ y.1 := fun y hy hya ↦
      hx1min y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    have he : x0.2 < x1.2 := (hp.iso x0 hx0.1 x1 hx1.1).mp (hx0.2.trans hx1.2)
    -- (F3): `cl(Δ_D(e₀, e₁)) = cl(min(u₀, u₁))`, by L1(b)
    have hF3 : SameLvl c (min (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιA a x1.1))
        (deltaA 𝔡.ιD x0.2 x1.2) := by
      intro ε hε
      rw [← deltaA_trans_eq hx0.2 hx1.2]
      exact (hp.resp ε hε).2 x0 hx0.1 x1 hx1.1 (hx0.2.trans hx1.2).ne
    suffices h : ∃ d, x0.2 < d ∧ d < x1.2 ∧ SameLvl c (𝔡.ιA a) (𝔡.ιD d) ∧
        SameLvl c (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιD x0.2 d) ∧
        SameLvl c (deltaA 𝔡.ιA a x1.1) (deltaA 𝔡.ιD d x1.2) by
      obtain ⟨d, hd0, hd1, hda, hd0', hd1'⟩ := h
      exact ⟨d, isCond_insert_of hp ha hda
        (forall_lower_of_max hp hx0.1 hx0.2 hx0max'
          (P := fun x ↦ x.2 < d ∧ SameLvl c (deltaA 𝔡.ιA x.1 a) (deltaA 𝔡.ιD x.2 d))
          ⟨hd0, hd0'⟩)
        (forall_upper_of_min hp hx1.1 hx1.2 hx1min'
          (P := fun x ↦ d < x.2 ∧ SameLvl c (deltaA 𝔡.ιA a x.1) (deltaA 𝔡.ιD d x.2))
          ⟨hd1, hd1'⟩)⟩
    by_cases h01 : ∃ ε ∈ c, deltaA 𝔡.ιA x0.1 a < ε ∧ ε ≤ deltaA 𝔡.ιA a x1.1
    · -- Case II.1 (`k₀ < k₁`); the lower neighbour is handled by L1(e)
      obtain ⟨ε, hε, hu0ε, hεu1⟩ := h01
      obtain ⟨d, hde1, hda, hdu1, hlam⟩ := exists_caseII1 𝔡 hAD hc (hF2a x1 hx1.1 hx1.2)
        (hF2e x1 hx1.1 hx1.2) ⟨ε, hε, hεu1⟩
      have hmin : min (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιA a x1.1) = deltaA 𝔡.ιA x0.1 a :=
        min_eq_left (hu0ε.le.trans hεu1)
      have hmulam : deltaA 𝔡.ιD x0.2 x1.2 < prv c (deltaA 𝔡.ιA a x1.1) :=
        (hF3 _ (prv_mem ⟨ε, hε, hεu1⟩)).mp (by rw [hmin]; exact hu0ε.trans_le (le_prv hε hεu1))
      have hlt : deltaA 𝔡.ιD x0.2 x1.2 < deltaA 𝔡.ιD d x1.2 := hmulam.trans_le hlam
      have key := deltaA_eq_and_lt_iff_of_lt (ι := 𝔡.ιD) he.ne' (x' := d) (by
        rw [deltaA_comm 𝔡.ιD x1.2 x0.2, deltaA_comm 𝔡.ιD x1.2 d]
        exact hlt)
      have hd0 : x0.2 < d := by
        refine lt_of_le_of_ne (not_lt.mp fun h ↦ absurd (key.2.mpr h) (not_lt.mpr he.le)) ?_
        rintro rfl
        exact lt_irrefl _ hlt
      have hΔ : deltaA 𝔡.ιD x0.2 d = deltaA 𝔡.ιD x0.2 x1.2 := by
        rw [deltaA_comm 𝔡.ιD x0.2 d, key.1, deltaA_comm 𝔡.ιD]
      refine ⟨d, hd0, hde1, hda, ?_, hdu1⟩
      rw [hΔ]
      intro ε' hε'
      rw [← hF3 ε' hε', hmin]
    by_cases h10 : ∃ ε ∈ c, deltaA 𝔡.ιA a x1.1 < ε ∧ ε ≤ deltaA 𝔡.ιA x0.1 a
    · -- Case III.1 (`k₁ < k₀`); the upper neighbour is handled by L1(e)
      obtain ⟨ε, hε, hu1ε, hεu0⟩ := h10
      obtain ⟨d, he0d, hda, hdu0, hlam⟩ := exists_caseIII1 𝔡 hAD hc (hF1a x0 hx0.1 hx0.2)
        (hF1e x0 hx0.1 hx0.2) ⟨ε, hε, hεu0⟩
      have hmin : min (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιA a x1.1) = deltaA 𝔡.ιA a x1.1 :=
        min_eq_right (hu1ε.le.trans hεu0)
      have hmulam : deltaA 𝔡.ιD x0.2 x1.2 < prv c (deltaA 𝔡.ιA x0.1 a) :=
        (hF3 _ (prv_mem ⟨ε, hε, hεu0⟩)).mp (by rw [hmin]; exact hu1ε.trans_le (le_prv hε hεu0))
      have hlt : deltaA 𝔡.ιD x0.2 x1.2 < deltaA 𝔡.ιD x0.2 d := hmulam.trans_le hlam
      have key := deltaA_eq_and_lt_iff_of_lt he.ne hlt
      refine ⟨d, he0d, key.2.mp he, hda, hdu0, ?_⟩
      rw [key.1]
      intro ε' hε'
      rw [← hF3 ε' hε', hmin]
    -- Case IV (`k₀ = k₁`)
    push Not at h01 h10
    have hsame : SameLvl c (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιA a x1.1) := fun ε hε ↦
      ⟨h01 ε hε, h10 ε hε⟩
    have hμ : SameLvl c (deltaA 𝔡.ιD x0.2 x1.2) (deltaA 𝔡.ιA x0.1 a) := by
      refine hF3.symm.trans ?_
      rcases min_choice (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιA a x1.1) with h | h <;> rw [h]
      · exact fun _ _ ↦ Iff.rfl
      · exact hsame.symm
    by_cases hn : ∀ ε ∈ c, ε ≤ deltaA 𝔡.ιA x0.1 a
    · exact exists_caseIV1 𝔡 hAD he hμ hsame (hF1a x0 hx0.1 hx0.2) hn
    · exact exists_caseIV2 𝔡 hAD hc he hμ hsame (hF1a x0 hx0.1 hx0.2)
  · -- only a lower neighbour: cases III.1 and III.2
    push Not at hU
    obtain ⟨x, hx, hxa⟩ := hL
    obtain ⟨x0, hx0, hx0max⟩ := (q.filter (·.1 < a)).exists_max_image (·.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
    rw [Finset.mem_filter] at hx0
    have hx0max' : ∀ y ∈ q, y.1 < a → y.1 ≤ x0.1 := fun y hy hya ↦
      hx0max y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    suffices h : ∃ d, x0.2 < d ∧ SameLvl c (𝔡.ιA a) (𝔡.ιD d) ∧
        SameLvl c (deltaA 𝔡.ιA x0.1 a) (deltaA 𝔡.ιD x0.2 d) by
      obtain ⟨d, hd0, hda, hd0'⟩ := h
      exact ⟨d, isCond_insert_of hp ha hda
        (forall_lower_of_max hp hx0.1 hx0.2 hx0max'
          (P := fun x ↦ x.2 < d ∧ SameLvl c (deltaA 𝔡.ιA x.1 a) (deltaA 𝔡.ιD x.2 d))
          ⟨hd0, hd0'⟩)
        (fun x hx hax _ ↦ absurd hax (not_lt.mpr (hU x hx)))⟩
    by_cases hk0 : ∃ ε ∈ c, ε ≤ deltaA 𝔡.ιA x0.1 a
    · obtain ⟨d, h1, h2, h3, -⟩ := exists_caseIII1 𝔡 hAD hc (hF1a x0 hx0.1 hx0.2)
        (hF1e x0 hx0.1 hx0.2) hk0
      exact ⟨d, h1, h2, h3⟩
    · push Not at hk0
      exact exists_caseIII2 𝔡 hAD hc hk0
  · -- only an upper neighbour: cases II.1 and II.2
    push Not at hL
    obtain ⟨y, hy, hay⟩ := hU
    obtain ⟨x1, hx1, hx1min⟩ := (q.filter (a < ·.1)).exists_min_image (·.1)
      ⟨y, Finset.mem_filter.mpr ⟨hy, hay⟩⟩
    rw [Finset.mem_filter] at hx1
    have hx1min' : ∀ y ∈ q, a < y.1 → x1.1 ≤ y.1 := fun y hy hya ↦
      hx1min y (Finset.mem_filter.mpr ⟨hy, hya⟩)
    suffices h : ∃ d, d < x1.2 ∧ SameLvl c (𝔡.ιA a) (𝔡.ιD d) ∧
        SameLvl c (deltaA 𝔡.ιA a x1.1) (deltaA 𝔡.ιD d x1.2) by
      obtain ⟨d, hd1, hda, hd1'⟩ := h
      exact ⟨d, isCond_insert_of hp ha hda
        (fun x hx hxa _ ↦ absurd hxa (not_lt.mpr (hL x hx)))
        (forall_upper_of_min hp hx1.1 hx1.2 hx1min'
          (P := fun x ↦ d < x.2 ∧ SameLvl c (deltaA 𝔡.ιA a x.1) (deltaA 𝔡.ιD d x.2))
          ⟨hd1, hd1'⟩)⟩
    by_cases hk1 : ∃ ε ∈ c, ε ≤ deltaA 𝔡.ιA a x1.1
    · obtain ⟨d, h1, h2, h3, -⟩ := exists_caseII1 𝔡 hAD hc (hF2a x1 hx1.1 hx1.2)
        (hF2e x1 hx1.1 hx1.2) hk1
      exact ⟨d, h1, h2, h3⟩
    · push Not at hk1
      exact exists_caseII2 𝔡 hAD hc hk1
  · -- Case I: no neighbours, so `q = ∅`
    push Not at hL hU
    have hq : ∀ x ∈ q, False := fun x hx ↦
      (lt_or_gt_of_ne (ha x hx)).elim (fun h ↦ absurd h (not_lt.mpr (hL x hx)))
        (fun h ↦ absurd h (not_lt.mpr (hU x hx)))
    refine ⟨𝔡.ιD.symm (prv c (𝔡.ιA a)), isCond_insert_of hp ha ?_
      (fun x hx ↦ (hq x hx).elim) (fun x hx ↦ (hq x hx).elim)⟩
    rw [Equiv.apply_symm_apply]
    exact sameLvl_prv _

/-- **Lemma 3.5** (G2 §3.5): for every `a ∈ A`, the set `D_a = {p ∈ P : a ∈ dom q_p}` is dense. -/
theorem isDense_denseSet (hAD : IsAleph1Dense D) (a : A) : Forcing.IsDense (𝔡.denseSet a) := by
  refine Forcing.isDense_iff.mpr fun p ↦ ?_
  by_cases h : ∃ x ∈ p.q, x.1 = a
  · obtain ⟨⟨a', d⟩, hx, rfl⟩ := h
    exact ⟨p, le_rfl, d, hx⟩
  · push Not at h
    obtain ⟨d, hd⟩ := exists_insert hAD p a h
    exact ⟨⟨p.c, insert (a, d) p.q, hd⟩, Cond.le_iff.mpr ⟨subset_rfl, Finset.subset_insert _ _⟩,
      d, Finset.mem_insert_self _ _⟩

end Lemma35

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
