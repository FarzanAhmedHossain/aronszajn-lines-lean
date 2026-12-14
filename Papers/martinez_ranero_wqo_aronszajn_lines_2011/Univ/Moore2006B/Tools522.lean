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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.LemmaU

/-!
# R2, R3 and the combinatorial core of Theorem 5.22′ (G3 §3.0, §3.4)

* `isTreeIncompatible_trunc_trunc`: if `s ⊥ t` and `Δ(s,t) < γ, γ′`, then `s ↾ γ ⊥ t ↾ γ′` with
  the same `Δ` and the same meet (used in G3 22.1 and 22.6).
* `rejects_iff_of_transfer`, `passes_iff_of_transfer`: **R2** (transfer lemma).
* `kSet_union_of_forall_le`, `rej_union_iff`, `passes_union_iff`: **R3** (adding restrictions of
  elements does not change `K(X)`, so neither rejection nor passing).
* `lemmaB_core`: **Lemma B** (G3 22.6, pair lemma), in its tree form.
* `exists_le_le_of_le_embed`, `not_meets_subset_of_forall_not_le`: **CF** (G3 22.7).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier
open scoped ZFSet

/-! ### Meets of restrictions -/

section Meets

variable {β : Type}

/-- If `s ⊥ t` and `Δ(s,t) < γ, γ′`, then `s ↾ γ ⊥ t ↾ γ′`, `Δ(s ↾ γ, t ↾ γ′) = Δ(s,t)` and
`(s ↾ γ) ∧ (t ↾ γ′) = s ∧ t` (G3 22.1, 22.6). -/
theorem isTreeIncompatible_trunc_trunc {s t : Node.{u} β} (h : IsTreeIncompatible s t)
    {γ γ' : Omega1.{u}} (hγ : Node.delta s t < γ) (hγ' : Node.delta s t < γ') :
    IsTreeIncompatible (s.trunc γ) (t.trunc γ') ∧
      Node.delta (s.trunc γ) (t.trunc γ') = Node.delta s t ∧
      Node.meet (s.trunc γ) (t.trunc γ') = Node.meet s t := by
  have hlens : Node.delta s t < (s.trunc γ).len := by
    rw [Univ.Node.len_trunc]
    exact lt_min hγ (Node.delta_lt_len_left h)
  have hlent : Node.delta s t < (t.trunc γ').len := by
    rw [Univ.Node.len_trunc]
    exact lt_min hγ' (Node.delta_lt_len_right h)
  have hiff : ∀ α, α ≤ Node.delta s t →
      (α ∈ Node.diff (s.trunc γ) (t.trunc γ') ↔ α ∈ Node.diff s t) := fun α hα ↦
    mem_diff_iff_of_le (Univ.Node.trunc_le s γ) (Univ.Node.trunc_le t γ')
      (hα.trans_lt hlens) (hα.trans_lt hlent)
  have hmem : Node.delta s t ∈ Node.diff (s.trunc γ) (t.trunc γ') :=
    (hiff _ le_rfl).mpr (Univ.Node.delta_mem_diff h)
  have hmin : Node.diff (s.trunc γ) (t.trunc γ') ∩ Iio (Node.delta s t) = ∅ := by
    refine eq_empty_of_forall_notMem fun α ⟨hα, hαΔ⟩ ↦ ?_
    exact absurd (Univ.Node.delta_le ((hiff α hαΔ.le).mp hα)) (not_le.mpr hαΔ)
  have hinc := Node.isTreeIncompatible_of_mem_diff hmem
  have hΔ := Node.delta_eq_of_mem_diff hmem hmin
  refine ⟨hinc, hΔ, ?_⟩
  rw [Univ.Node.meet_eq_trunc_delta hinc, Univ.Node.meet_eq_trunc_delta h, hΔ,
    Univ.Node.trunc_trunc, min_eq_right hγ.le]

/-- If `s ↾ ζ ≠ t ↾ ζ` (with `ζ ≤ len s, len t`), then `s ⊥ t` and `s ∧ t = (s ↾ ζ) ∧ (t ↾ ζ)`. -/
theorem meet_eq_meet_trunc_of_trunc_ne {s t : Node.{u} β} {ζ : Omega1.{u}} (hs : ζ ≤ s.len)
    (ht : ζ ≤ t.len) (hne : s.trunc ζ ≠ t.trunc ζ) :
    IsTreeIncompatible s t ∧ Node.meet s t = Node.meet (s.trunc ζ) (t.trunc ζ) := by
  obtain ⟨hinc, hΔζ⟩ := Node.isTreeIncompatible_of_trunc_ne hs ht hne
  exact ⟨hinc, (isTreeIncompatible_trunc_trunc hinc hΔζ hΔζ).2.2.symm⟩

end Meets

/-! ### R2: the transfer lemma -/

section R2

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {K : Set (Node.{u} Bool)}
  {X X' : Set (Node.{u} Bool)}

/-- **G3 R2** for T-models: if `(X \ P) ↾ δ_P = (X′ \ P) ↾ δ_P` or `X ↾ δ_P = X′ ↾ δ_P`, then `P`
rejects `X` iff it rejects `X′` ([M06] 5.16 twice). Here `X \ P = {t ∈ X : δ_P ≤ ht t}` (C1). -/
theorem rejects_iff_of_transfer (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (M : TModel T c) (hX : X.Finite) (hX' : X'.Finite)
    (h : restrictSet {t ∈ X | M.δ ≤ t.len} M.δ = restrictSet {t ∈ X' | M.δ ≤ t.len} M.δ ∨
      restrictSet X M.δ = restrictSet X' M.δ) :
    Rejects M K X ↔ Rejects M K X' := by
  rcases h with h | h
  · calc Rejects M K X ↔ Rejects M K (restrictSet {t ∈ X | M.δ ≤ t.len} M.δ) :=
          (prop_5_16_outside hT hc M hX).trans (prop_5_16_restrict M)
      _ ↔ Rejects M K (restrictSet {t ∈ X' | M.δ ≤ t.len} M.δ) := by rw [h]
      _ ↔ Rejects M K X' := ((prop_5_16_outside hT hc M hX').trans (prop_5_16_restrict M)).symm
  · calc Rejects M K X ↔ Rejects M K (restrictSet X M.δ) := prop_5_16_restrict M
      _ ↔ Rejects M K (restrictSet X' M.δ) := by rw [h]
      _ ↔ Rejects M K X' := (prop_5_16_restrict M).symm

variable {tw : Tower.{u}}

/-- **G3 R2 (transfer lemma)**. Let `N ∈ SM`, let `X, X′` be finite and let `a ∈ H(ℵ₂) ∩ N` (G3: a
finite `a ⊆ T_{<δ_N}`). Suppose that every `P ∈ E0 ∩ N` with `a ∈ P` has
`(X \ P) ↾ δ_P = (X′ \ P) ↾ δ_P` or `X ↾ δ_P = X′ ↾ δ_P`. Then `X` passes at `N` iff `X′` does:
a witness `E` for one gives the witness `E ∩ E_a` for the other. -/
theorem passes_iff_of_transfer (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (hW : tWit T c ≤ tw.L₀.h) (hX : X.Finite) (hX' : X'.Finite) {N a : ZFSet.{u}}
    (hN : N ∈ tw.SM) (ha : a ∈ H_ (aleph 2)) (haN : a ∈ N)
    (h : ∀ P (hP : P ∈ tw.E0), P ∈ N → a ∈ P →
      restrictSet {t ∈ X | delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) ≤ t.len}
          (delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP)) =
        restrictSet {t ∈ X' | delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP) ≤ t.len}
          (delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP)) ∨
      restrictSet X (delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP)) =
        restrictSet X' (delta1 (P : Set ZFSet.{u}) (countable_of_mem_E0 hP))) :
    Passes tw T c K X N ↔ Passes tw T c K X' N := by
  have hrej : ∀ P ∈ clubAbove tw.E0 a, P ∈ N → (Rej T c K X P ↔ Rej T c K X' P) := by
    intro P hP hPN
    obtain ⟨hPE0, haP⟩ := mem_clubAbove.mp hP
    have hPT := tClosed_of_mem_E0 hW hPE0
    rw [rej_iff hT.aTree hPT (countable_of_mem_E0 hPE0),
      rej_iff hT.aTree hPT (countable_of_mem_E0 hPE0)]
    refine rejects_iff_of_transfer hT hc _ hX hX' ?_
    rw [TClosed.toTModel_δ]
    exact h P hPE0 hPN haP
  have hEa : tw.IsClubE (clubAbove tw.E0 a) := tw.isClubE_clubAbove ha
  have hEaN : clubAbove tw.E0 a ∈ N := tw.clubAbove_mem_of_mem_SM hN ha haN
  have key : ∀ Y Y' : Set (Node.{u} Bool),
      (∀ P ∈ clubAbove tw.E0 a, P ∈ N → (Rej T c K Y P ↔ Rej T c K Y' P)) →
      Passes tw T c K Y N → Passes tw T c K Y' N := by
    rintro Y Y' hYY' ⟨E, hE, hEN, hnot⟩
    refine ⟨E ∩ clubAbove tw.E0 a, hE.inter hEa,
      (tw.isBasic_of_mem_SM hN).inter_mem _ hEN _ hEaN, fun P hP hPN hr ↦ ?_⟩
    obtain ⟨hPE, hPa⟩ := ZFSet.mem_inter.mp hP
    exact hnot P hPE hPN ((hYY' P hPa hPN).mpr hr)
  exact ⟨key X X' hrej, key X' X fun P hP hPN ↦ (hrej P hP hPN).symm⟩

end R2

/-! ### R3: closing under restrictions -/

section R3

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {K : Set (Node.{u} Bool)}
  {X X' : Set (Node.{u} Bool)}

/-- **G3 R3**: if every element of `X′` is a restriction of an element of `X`, then
`K(X ∪ X′) = K(X)`: the constraint imposed by `u = t ↾ γ` is already imposed by `t`. -/
theorem kSet_union_of_forall_le (h : ∀ s ∈ X', ∃ t ∈ X, s ≤ t) :
    kSet K (X ∪ X') = kSet K X := by
  refine (kSet_anti subset_union_left).antisymm fun γ hγ s hs hγs ↦ ?_
  rcases hs with hs | hs
  · exact hγ s hs hγs
  · obtain ⟨t, ht, hst⟩ := h s hs
    rw [Univ.Node.trunc_eq_trunc_of_le hst hγs.le]
    exact hγ t ht (hγs.trans_le (Univ.Node.len_le_of_le hst))

/-- **G3 R3**: adding restrictions does not change rejection. -/
theorem rej_union_iff (h : ∀ s ∈ X', ∃ t ∈ X, s ≤ t) {P : ZFSet.{u}} :
    Rej T c K (X ∪ X') P ↔ Rej T c K X P := by
  constructor
  · rintro ⟨hT, hP, hPc, hr⟩
    refine ⟨hT, hP, hPc, ?_⟩
    rwa [Rejects, kSet_union_of_forall_le h] at hr
  · rintro ⟨hT, hP, hPc, hr⟩
    refine ⟨hT, hP, hPc, ?_⟩
    rwa [Rejects, kSet_union_of_forall_le h]

variable {tw : Tower.{u}}

/-- **G3 R3**: adding restrictions does not change passing. -/
theorem passes_union_iff (h : ∀ s ∈ X', ∃ t ∈ X, s ≤ t) {N : ZFSet.{u}} :
    Passes tw T c K (X ∪ X') N ↔ Passes tw T c K X N := by
  unfold Passes
  simp only [rej_union_iff h]

end R3

/-! ### Lemma B (G3 22.6) -/

/-- **G3 22.6, Lemma B (pair lemma)**, tree form. Let `e`, `e′ : Fin n → T` enumerate sets on the
levels `δ < δ′` (G3: `Y_q`, `Y_{q′}` with `δ = δ_{N(q)}`, `δ′ = δ_{N(q′)}`), with
`e j ↾ ζ = e′ j ↾ ζ = w j` for an injective `w` and `ζ ≤ δ` (clause (5) and 22.3), with `e j`,
`e′ j` in an antichain `A j` (clause (7)), and with `w j₁ ∧ w j₂ ∈ K` for `j₁ ≠ j₂` (22.1:
`∧(Y_r) ⊆ K`). If `x ⊥ y`, `x ∧ y ∉ K`, `x ↾ δ = e j₁` and `y ↾ δ′ = e′ j₂`, then some `j` has
`e j ⊥ e′ j` and `e j ∧ e′ j ∉ K`. -/
theorem lemmaB_core {K : Set (Node.{u} Bool)} {n : ℕ} {ζ δ δ' : Omega1.{u}}
    {e e' w : Fin n → Node.{u} Bool} {A : Fin n → Set (Node.{u} Bool)}
    (hA : ∀ j, IsAntichain (· ≤ ·) (A j)) (heA : ∀ j, e j ∈ A j) (he'A : ∀ j, e' j ∈ A j)
    (helen : ∀ j, (e j).len = δ) (he'len : ∀ j, (e' j).len = δ') (hζδ : ζ ≤ δ) (hδδ' : δ < δ')
    (hew : ∀ j, (e j).trunc ζ = w j) (he'w : ∀ j, (e' j).trunc ζ = w j)
    (hw : Function.Injective w) (hwK : ∀ j₁ j₂, j₁ ≠ j₂ → Node.meet (w j₁) (w j₂) ∈ K)
    {x y : Node.{u} Bool} (hxy : IsTreeIncompatible x y) (hK : Node.meet x y ∉ K)
    (hδx : δ ≤ x.len) (hδy : δ' ≤ y.len) {j₁ j₂ : Fin n}
    (hu : x.trunc δ = e j₁) (hv : y.trunc δ' = e' j₂) :
    ∃ j, IsTreeIncompatible (e j) (e' j) ∧ Node.meet (e j) (e' j) ∉ K := by
  by_cases hΔ : Node.delta x y < δ
  · -- `u = x ↾ δ ⊥ v = y ↾ δ′` and `u ∧ v = x ∧ y`
    obtain ⟨huv, -, hmeet⟩ := isTreeIncompatible_trunc_trunc hxy hΔ (hΔ.trans hδδ')
    rw [hu, hv] at huv hmeet
    by_cases hj : j₁ = j₂
    · subst hj
      refine ⟨j₁, huv, ?_⟩
      rw [hmeet]
      exact hK
    · exfalso
      -- `e j₁ ↾ ζ = w j₁ ≠ w j₂ = e′ j₂ ↾ ζ`, so `u ∧ v = w j₁ ∧ w j₂ ∈ K`
      have hne : (e j₁).trunc ζ ≠ (e' j₂).trunc ζ := by
        rw [hew, he'w]
        exact fun h ↦ hj (hw h)
      have hζ1 : ζ ≤ (e j₁).len := by rw [helen]; exact hζδ
      have hζ2 : ζ ≤ (e' j₂).len := by rw [he'len]; exact hζδ.trans hδδ'.le
      obtain ⟨-, hmeet'⟩ := meet_eq_meet_trunc_of_trunc_ne hζ1 hζ2 hne
      rw [hew, he'w] at hmeet'
      apply hK
      rw [← hmeet, hmeet']
      exact hwK j₁ j₂ hj
  · exfalso
    -- `x ↾ δ = y ↾ δ`, so `u ≤ v`
    have hxyδ : x.trunc δ = y.trunc δ := by
      refine (Node.trunc_eq_trunc_iff hδx (hδδ'.le.trans hδy)).mpr
        (eq_empty_of_forall_notMem fun α ⟨hα, hαδ⟩ ↦ ?_)
      exact hΔ ((Univ.Node.delta_le hα).trans_lt hαδ)
    have huv : e j₁ ≤ e' j₂ := by
      rw [← hu, ← hv, hxyδ]
      exact Univ.Node.trunc_mono y hδδ'.le
    by_cases hj : j₁ = j₂
    · subst hj
      have hne : e j₁ ≠ e' j₁ := fun h ↦ by
        have hlen := congrArg (fun s : Node.{u} Bool ↦ s.len) h
        simp only [helen, he'len] at hlen
        exact hδδ'.ne hlen
      exact hA j₁ (heA j₁) (he'A j₁) hne huv
    · have hζ1 : ζ ≤ (e j₁).len := by rw [helen]; exact hζδ
      have h := Univ.Node.trunc_eq_trunc_of_le huv hζ1
      rw [hew, he'w] at h
      exact hj (hw h)

/-! ### CF (G3 22.7) -/

section CF

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-- **G3 22.7 (CF)**: if `q, q′ ∈ ∂H(K)` have a common extension `s` in `∂(K)` and
`X_q ∪ X_{q′} ∈ H(K)`, then `(X_q ∪ X_{q′}, N_s) ∈ ∂H(K)` (R1) extends both. -/
theorem exists_le_le_of_le_embed {q q' : PHK tw T c K} {s : PK tw T c K}
    (hs : s ≤ embedPHK tw T c K q) (hs' : s ≤ embedPHK tw T c K q')
    (hH : meets (q.X ∪ q'.X) ⊆ K) : ∃ r : PHK tw T c K, r ≤ q ∧ r ≤ q' := by
  have hsX : q.X ⊆ s.X := hs.1
  have hsX' : q'.X ⊆ s.X := hs'.1
  have hsN : q.Ns ⊆ s.Ns := hs.2
  have hsN' : q'.Ns ⊆ s.Ns := hs'.2
  exact ⟨⟨q.X ∪ q'.X, s.Ns, q.finite_X.union q'.finite_X, s.finite_Ns,
    ⟨union_subset q.adm_X.1 q'.adm_X.1, hH⟩, s.mem_SM, s.isEpsChain,
    fun N hN ↦ (s.passes_X N hN).mono (union_subset hsX hsX')⟩,
    ⟨subset_union_left, hsN⟩, ⟨subset_union_right, hsN'⟩⟩

/-- **G3 22.7 (CF)**, contrapositive: if `q ⊥ q′` in `∂H(K)` but they are compatible in `∂(K)`,
then `X_q ∪ X_{q′} ∉ H(K)`. -/
theorem not_meets_subset_of_forall_not_le {q q' : PHK tw T c K} {s : PK tw T c K}
    (hs : s ≤ embedPHK tw T c K q) (hs' : s ≤ embedPHK tw T c K q')
    (hinc : ∀ r : PHK tw T c K, ¬ (r ≤ q ∧ r ≤ q')) : ¬ meets (q.X ∪ q'.X) ⊆ K := fun hH ↦
  let ⟨r, hr⟩ := exists_le_le_of_le_embed hs hs' hH
  hinc r hr

end CF

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
