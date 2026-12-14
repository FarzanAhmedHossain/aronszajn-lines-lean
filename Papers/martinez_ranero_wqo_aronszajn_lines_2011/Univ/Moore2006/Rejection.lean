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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.IdealP

/-!
# G1b Step 8 (appendix): Lemmas A, M, L, rejection, [M06] Props 5.15–5.17

G1b Step 8, with a comparison of the two definitions of rejection.

* `lemma_A`: `I ∈ I_P(T) ↔ I ∩ δ ∈ I_P(T)`; `idealP_congr`: membership only depends on `I ∩ δ`.
* `lemma_M`: if `P′ ⊆ P` have the same `δ`, then `I_{P′}(T) ⊆ I_P(T)` (used in [M06] Lemma 5.29,
  where the printed "`I_P(T) ⊆ I_P(T)`" lost a subscript).
* `lemma_L`: under (C0), (C1), (C7), `Δ(Z,t) = Δ(Z ∩ T_{<δ}, t)` for `Z ∈ P`, `ht t = δ`. This is
  the unstated step in the printed proof of [M06] Lemma 5.21.
* `kSet K X` = `K(X)` ([M06] Def 5.13), `Rejects M K X` ([M06] Def 5.14),
  `restrictSet X γ` = `X ↾ γ`.
* `prop_5_15_restrict`, `prop_5_15_subset` ([M06] Prop 5.15), `prop_5_16_restrict`,
  `prop_5_16_outside` ([M06] Prop 5.16; `X \ P` is `{t ∈ X | δ ≤ ht t}` by (C1)), `prop_5_17`
  ([M06] Prop 5.17, T-model form: finite `X ⊆ T_{<δ}` is not rejected).
* Comparison with [KLMV]: `kSetKLMV` ([KLMV] Def 1.2, which only takes `γ` below all heights),
  `RejectsKLMV` ([KLMV] Def 1.3) and `rejectsKLMV_iff`: the two notions of rejection agree for
  finite `X`. The proof needs Lemma A as well as 5.16.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}

/-! ### Lemmas A and M -/

/-- **Lemma A** (G1b Step 8): `I ∈ I_P(T) ↔ I ∩ δ ∈ I_P(T)`, because `Δ(Z,t) ⊆ δ` ((T6)). -/
theorem lemma_A (M : TModel T c) {I : Set Omega1.{u}} :
    I ∈ IdealP M ↔ I ∩ Iio M.δ ∈ IdealP M := by
  refine ⟨fun hI ↦ prop_5_10_subset M hI inter_subset_left, fun hI ↦ ?_⟩
  obtain ⟨Z, hZ, hZT, hunc, t, htT, ht, htZ, hdisj⟩ := hI
  refine ⟨Z, hZ, hZT, hunc, t, htT, ht, htZ, ?_⟩
  rw [Set.disjoint_left] at hdisj ⊢
  intro α hα hαI
  have hαδ : α < M.δ := ht ▸ deltaSet_subset_Iio Z t hα
  exact hdisj hα ⟨hαI, hαδ⟩

/-- Membership in `I_P(T)` only depends on `I ∩ δ` (Lemma A). -/
theorem idealP_congr (M : TModel T c) {I J : Set Omega1.{u}}
    (h : I ∩ Iio M.δ = J ∩ Iio M.δ) : I ∈ IdealP M ↔ J ∈ IdealP M := by
  rw [lemma_A M, lemma_A M (I := J), h]

/-- **Lemma M** (monotonicity; G1b Step 8): if `P′ ⊆ P` are T-models with `δ_{P′} = δ_P`, then
`I_{P′}(T) ⊆ I_P(T)`. This is [M06] Lemma 5.29's "`I_{P_ν}(T) ⊆ I_P(T)`" (printed with a lost
subscript). The two models may be T-models for different maps `c`. -/
theorem lemma_M {c' : Node.{u} Bool → ℕ} {M' : TModel T c'} {M : TModel T c} (hδ : M'.δ = M.δ)
    (hsets : M'.sets ⊆ M.sets) : IdealP M' ⊆ IdealP M := by
  rintro I ⟨Z, hZ, hZT, hunc, t, htT, ht, htZ, hdisj⟩
  exact ⟨Z, hsets hZ, hZT, hunc, t, htT, ht.trans hδ, htZ, hdisj⟩

/-! ### Lemma L -/

/-- **Lemma L** (localization; G1b Step 8): under (C0), (C1), (C7), if `Z ⊆ T` lies in `P` and `t`
has height `δ`, then `Δ(Z,t) = Δ(Z ∩ P, t) = Δ(Z ∩ T_{<δ}, t)`. With (C1) built into `TModel`,
`Z ∩ P = {s ∈ Z | ht s < δ}`. For `s ∈ Z`, `s ⊥ t`, the node `s ↾ (Δ(s,t)+1)` has height `< δ`
because `δ` is a limit, and (C7) gives `s′ ∈ Z ∩ T_{<δ}` above it with `Δ(s′,t) = Δ(s,t)`. -/
theorem lemma_L (hT : IsLowerSet T) (M : TModel T c) {Z : Set (Node.{u} Bool)}
    {t : Node.{u} Bool} (hZ : Z ∈ M.sets) (hZT : Z ⊆ T) (ht : t.len = M.δ) :
    deltaSet Z t = deltaSet {s ∈ Z | s.len < M.δ} t := by
  refine Subset.antisymm ?_ (deltaSet_mono (sep_subset Z _) t)
  rintro _ ⟨s, hs, hst, rfl⟩
  have hαs : Node.delta s t < s.len := Node.delta_lt_len_left hst
  have hαt : Node.delta s t < t.len := Node.delta_lt_len_right hst
  have hsucc_le : Order.succ (Node.delta s t) ≤ s.len := Order.succ_le_of_lt hαs
  have hsuccδ : Order.succ (Node.delta s t) < M.δ := M.isSuccLimit_δ.succ_lt (ht ▸ hαt)
  have huT : s.trunc (Order.succ (Node.delta s t)) ∈ T := hT (Univ.Node.trunc_le _ _) (hZT hs)
  have hulen : (s.trunc (Order.succ (Node.delta s t))).len = Order.succ (Node.delta s t) :=
    Univ.Node.len_trunc_of_le hsucc_le
  obtain ⟨s', hs', hs'δ, hus'⟩ := M.above Z hZ hZT _ huT (by rw [hulen]; exact hsuccδ)
    ⟨s, hs, Univ.Node.trunc_le _ _⟩
  have heq := Node.diff_inter_Iio_eq_of_le (Univ.Node.trunc_le s _) hus' t
  rw [hulen] at heq
  have hαs' : Node.delta s t ∈ Node.diff s' t := by
    have : Node.delta s t ∈ Node.diff s t ∩ Iio (Order.succ (Node.delta s t)) :=
      ⟨Univ.Node.delta_mem_diff hst, mem_Iio.mpr (Order.lt_succ _)⟩
    rw [heq] at this
    exact this.1
  have hmin : Node.diff s' t ∩ Iio (Node.delta s t) = ∅ := by
    refine eq_empty_of_forall_notMem fun ξ ⟨hξ, hξα⟩ ↦ ?_
    have h1 : ξ ∈ Node.diff s' t ∩ Iio (Order.succ (Node.delta s t)) :=
      ⟨hξ, mem_Iio.mpr ((mem_Iio.mp hξα).trans (Order.lt_succ _))⟩
    rw [← heq] at h1
    have h2 : ξ ∈ Node.diff s t ∩ Iio (Node.delta s t) := ⟨h1.1, hξα⟩
    rw [Node.diff_inter_Iio_delta] at h2
    exact h2
  exact ⟨s', ⟨hs', hs'δ⟩, Node.isTreeIncompatible_of_mem_diff hαs',
    Node.delta_eq_of_mem_diff hαs' hmin⟩

/-! ### Rejection ([M06] Defs 5.13, 5.14) -/

/-- **[M06] Def 5.13** (G1b Step 8; G3 §1.1): `K(X) = {γ < ω₁ : ∀ t ∈ X, γ < ht t → t ↾ γ ∈ K}`.
In [M06], `K ⊆ T` is fixed and `X ⊆ T` is finite; the definition makes sense for all `K`, `X`. -/
def kSet (K X : Set (Node.{u} Bool)) : Set Omega1.{u} :=
  {γ | ∀ t ∈ X, γ < t.len → t.trunc γ ∈ K}

theorem mem_kSet {K X : Set (Node.{u} Bool)} {γ : Omega1.{u}} :
    γ ∈ kSet K X ↔ ∀ t ∈ X, γ < t.len → t.trunc γ ∈ K :=
  Iff.rfl

/-- **[M06] Def 5.14**: `P` rejects `X` iff `K(X) ∈ I_P(T)`. -/
def Rejects (M : TModel T c) (K X : Set (Node.{u} Bool)) : Prop :=
  kSet K X ∈ IdealP M

/-- `X ↾ γ = {t ↾ γ : t ∈ X}` (G3 §1.1; `t ↾ γ = t` if `ht t ≤ γ`). -/
noncomputable def restrictSet (X : Set (Node.{u} Bool)) (γ : Omega1.{u}) : Set (Node.{u} Bool) :=
  (fun t ↦ t.trunc γ) '' X

@[simp] theorem kSet_empty (K : Set (Node.{u} Bool)) : kSet K ∅ = univ :=
  eq_univ_of_forall fun _ _ h ↦ h.elim

/-- `K(X)` is antitone in `X`. -/
theorem kSet_anti {K X X' : Set (Node.{u} Bool)} (h : X' ⊆ X) : kSet K X ⊆ kSet K X' :=
  fun _ hγ t ht hlt ↦ hγ t (h ht) hlt

/-- `K(X) ⊆ K(X ↾ γ)` (proof of [M06] Prop 5.15). -/
theorem kSet_subset_kSet_restrictSet (K X : Set (Node.{u} Bool)) (γ : Omega1.{u}) :
    kSet K X ⊆ kSet K (restrictSet X γ) := by
  rintro γ' hγ' _ ⟨t, ht, rfl⟩ hlt
  rw [Univ.Node.len_trunc, lt_min_iff] at hlt
  rw [Univ.Node.trunc_trunc, min_eq_right hlt.1.le]
  exact hγ' t ht hlt.2

/-- `K(X) ∩ γ = K(X ↾ γ) ∩ γ` (proof of [M06] Prop 5.16 (i)). -/
theorem kSet_restrictSet_inter_Iio (K X : Set (Node.{u} Bool)) (γ : Omega1.{u}) :
    kSet K (restrictSet X γ) ∩ Iio γ = kSet K X ∩ Iio γ := by
  ext γ'
  refine ⟨fun ⟨hγ', hγ'γ⟩ ↦ ⟨fun t ht hlt ↦ ?_, hγ'γ⟩,
    fun ⟨hγ', hγ'γ⟩ ↦ ⟨kSet_subset_kSet_restrictSet K X γ hγ', hγ'γ⟩⟩
  have hlt' : γ' < (t.trunc γ).len := by
    rw [Univ.Node.len_trunc]
    exact lt_min hγ'γ hlt
  have := hγ' (t.trunc γ) ⟨t, ht, rfl⟩ hlt'
  rwa [Univ.Node.trunc_trunc, min_eq_right (le_of_lt hγ'γ)] at this

/-! ### [M06] Props 5.15–5.17 -/

/-- **[M06] Prop 5.15**, restrictions: if `P` does not reject `X`, it does not reject `X ↾ γ`. -/
theorem prop_5_15_restrict (M : TModel T c) {K X : Set (Node.{u} Bool)} (γ : Omega1.{u})
    (h : ¬ Rejects M K X) : ¬ Rejects M K (restrictSet X γ) :=
  fun hr ↦ h (prop_5_10_subset M hr (kSet_subset_kSet_restrictSet K X γ))

/-- **[M06] Prop 5.15**, subsets: if `P` does not reject `X`, it does not reject any `X′ ⊆ X`. -/
theorem prop_5_15_subset (M : TModel T c) {K X X' : Set (Node.{u} Bool)} (hX' : X' ⊆ X)
    (h : ¬ Rejects M K X) : ¬ Rejects M K X' :=
  fun hr ↦ h (prop_5_10_subset M hr (kSet_anti hX'))

/-- **[M06] Prop 5.16 (i)**: `P` rejects `X` iff it rejects `X ↾ δ`. -/
theorem prop_5_16_restrict (M : TModel T c) {K X : Set (Node.{u} Bool)} :
    Rejects M K X ↔ Rejects M K (restrictSet X M.δ) :=
  idealP_congr M (kSet_restrictSet_inter_Iio K X M.δ).symm

/-- The heights of the nodes of a finite `X` below `δ` are bounded below `δ`. -/
theorem exists_len_bound {X : Set (Node.{u} Bool)} (hX : X.Finite) {δ : Omega1.{u}}
    (hδ : ⊥ < δ) : ∃ β < δ, ∀ t ∈ X, t.len < δ → t.len ≤ β := by
  rcases eq_empty_or_nonempty {t ∈ X | t.len < δ} with h | h
  · refine ⟨⊥, hδ, fun t ht htδ ↦ ?_⟩
    have : t ∈ {t ∈ X | t.len < δ} := ⟨ht, htδ⟩
    rw [h] at this
    exact this.elim
  · obtain ⟨t₀, ht₀, hmax⟩ := Set.exists_max_image {t ∈ X | t.len < δ}
      (fun t : Node.{u} Bool ↦ t.len) (hX.subset (sep_subset X _)) h
    exact ⟨t₀.len, ht₀.2, fun t ht htδ ↦ hmax t ⟨ht, htδ⟩⟩

/-- **[M06] Prop 5.16 (ii)**: for finite `X`, `P` rejects `X` iff it rejects `X \ P`, which is
`{t ∈ X | δ ≤ ht t}` by (C1). With `β` a bound below `δ` for the heights in `X ∩ P`,
`K(X) ⊆ K(X \ P) ⊆ K(X) ∪ β`; then 5.10(a)–(c). -/
theorem prop_5_16_outside (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {K X : Set (Node.{u} Bool)} (hX : X.Finite) :
    Rejects M K X ↔ Rejects M K {t ∈ X | M.δ ≤ t.len} := by
  obtain ⟨β, hβδ, hβ⟩ := exists_len_bound hX M.bot_lt_δ
  constructor
  · intro hr
    have hβI : Iio β ∈ IdealP M := prop_5_10_bounded hT.aTree M hβδ fun α hα _ ↦ hα
    refine prop_5_10_subset M (prop_5_10_union hT hc M hr hβI) fun γ hγ ↦ ?_
    by_cases hγβ : γ < β
    · exact Or.inr hγβ
    · refine Or.inl fun t ht hlt ↦ ?_
      by_cases htδ : M.δ ≤ t.len
      · exact hγ t ⟨ht, htδ⟩ hlt
      · exact absurd ((hβ t ht (not_le.mp htδ)).trans (not_lt.mp hγβ)) (not_le.mpr hlt)
  · intro hr
    exact prop_5_10_subset M hr (kSet_anti fun t ht ↦ ht.1)

/-- **[M06] Prop 5.17** (T-model form, G1b Step 8): a finite `X ⊆ T_{<δ}` is not rejected. ([M06]:
"if `X ∈ P`, then `P` does not reject `X`"; a finite `X ∈ P` is a subset of `P`, so of `T_{<δ}`
by (C1).) -/
theorem prop_5_17 (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {K X : Set (Node.{u} Bool)} (hX : X.Finite) (hXδ : ∀ t ∈ X, t.len < M.δ) :
    ¬ Rejects M K X := by
  rw [prop_5_16_outside hT hc M hX]
  have hempty : {t ∈ X | M.δ ≤ t.len} = ∅ :=
    eq_empty_of_forall_notMem fun t (h : t ∈ {t ∈ X | M.δ ≤ t.len}) ↦
      absurd (hXδ t h.1) (not_lt.mpr h.2)
  rw [Rejects, hempty, kSet_empty]
  exact prop_5_10_proper M

/-! ### [KLMV] rejection agrees with [M06] rejection -/

/-- **[KLMV] Def 1.2**: `K_KLMV(X)` is the set of `γ` below the heights of *all* elements of `X`
with `t ↾ γ ∈ K` for all `t ∈ X`. So `K_KLMV(X) = K(X) ∩ min ht(X)`. -/
def kSetKLMV (K X : Set (Node.{u} Bool)) : Set Omega1.{u} :=
  {γ | ∀ t ∈ X, γ < t.len ∧ t.trunc γ ∈ K}

/-- **[KLMV] Def 1.3**, read for a T-model: `P` rejects `X` iff `K_KLMV(X \ P) ∈ I_P(T)`, where
`X \ P = {t ∈ X | δ ≤ ht t}` by (C1). -/
def RejectsKLMV (M : TModel T c) (K X : Set (Node.{u} Bool)) : Prop :=
  kSetKLMV K {t ∈ X | M.δ ≤ t.len} ∈ IdealP M

/-- **[KLMV] and [M06] rejection agree** (G1b Step 8): for finite `X`, [KLMV] rejection (Def 1.3,
with [KLMV]'s `K(X)` of Def 1.2) agrees with [M06] rejection (Def 5.14). Every node of `X \ P` has
height `≥ δ`, so `K_KLMV(X \ P) ∩ δ = K(X \ P) ∩ δ`; then Lemma A and Prop 5.16. -/
theorem rejectsKLMV_iff (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {K X : Set (Node.{u} Bool)} (hX : X.Finite) : RejectsKLMV M K X ↔ Rejects M K X := by
  rw [prop_5_16_outside hT hc M hX, RejectsKLMV, Rejects]
  refine idealP_congr M ?_
  ext γ
  refine ⟨fun ⟨hγ, hγδ⟩ ↦ ⟨fun t ht _ ↦ (hγ t ht).2, hγδ⟩, fun ⟨hγ, hγδ⟩ ↦ ⟨fun t ht ↦ ?_, hγδ⟩⟩
  have hlt : γ < t.len := (mem_Iio.mp hγδ).trans_le ht.2
  exact ⟨hlt, hγ t ht hlt⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
