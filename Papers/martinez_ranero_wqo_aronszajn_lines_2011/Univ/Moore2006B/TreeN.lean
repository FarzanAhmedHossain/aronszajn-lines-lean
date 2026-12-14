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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma521
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsProps

/-!
# `T^[n]`, `R_Z`, `R′_n` and the K5 witnesses (G3 §1.2, §2, U.0)

* `col σ j`: the `j`-th column of `σ ∈ (2^n)^{<ω₁}`; `ofCols δ f`: the node with columns `f j`.
* `TN T n` (`T^[n]`): the nodes of `(2^n)^{<ω₁}` whose columns lie in `T`. This is G3 U.0(a)'s
  transposed form of `T^[n]`, **without** the lexicographic condition: all same-height `n`-tuples
  are allowed (repetitions and any order). `isATree_TN`: it is an A-tree for `n ≥ 1` (U.0(a)).
  K5 holds for every A-tree, so applying it to this tree is legitimate; nothing in G3 uses the lex
  condition (G3 §1.4: "no property of the enumeration is used").
* `RZ T K n Z` (`R_Z`, [KLMV] Def 2.5) and `RN' T K n` (`R′_n`, U.0(b)), with
  `isSubtree_of_mem_RN'`.
* `rejects_of_trunc_mem_RZ` and `exists_trunc_mem_RZ_of_rejects`: the two directions of [KLMV]
  Lemma 2.6, as re-proved in G3 U.4 and U.5, for T-models.
* `KWit T K m`: a K5 witness `W = (U, V, E)` for `T^[m+1]` and `R′_{m+1}` (G3 §1.2), and
  `KWit.ofPhiPFA`, which extracts one from `PhiPFA` under PFA (G3 U.0(d)).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Moore2006

/-! ### Columns -/

section Cols

variable {n : ℕ}

/-- The `j`-th column `⟨σ(ξ)(j) : ξ < len σ⟩` of `σ ∈ (2^n)^{<ω₁}` (G3 U.0(a): the transposition
`τ ↦ σ_τ`, read backwards). -/
def col (σ : Node.{u} (Fin n → Bool)) (j : Fin n) : Node.{u} Bool :=
  ⟨σ.len, fun i ↦ σ.val i j⟩

@[simp] theorem len_col (σ : Node.{u} (Fin n → Bool)) (j : Fin n) : (col σ j).len = σ.len :=
  rfl

/-- The node of `(2^n)^{<ω₁}` of length `δ` with columns `f j` (meaningful when every `f j` has
length `δ`, `col_ofCols`). -/
noncomputable def ofCols (δ : Omega1.{u}) (f : Fin n → Node.{u} Bool) :
    Node.{u} (Fin n → Bool) :=
  ⟨δ, fun i j ↦ if h : i.1 < (f j).len then (f j).val ⟨i.1, h⟩ else false⟩

@[simp] theorem len_ofCols (δ : Omega1.{u}) (f : Fin n → Node.{u} Bool) :
    (ofCols δ f).len = δ :=
  rfl

theorem col_ofCols {δ : Omega1.{u}} {f : Fin n → Node.{u} Bool} (hf : ∀ j, (f j).len = δ)
    (j : Fin n) : col (ofCols δ f) j = f j := by
  refine EndExtensionTree.ext (hf j).symm fun i hi ↦ ?_
  have hi' : i < (f j).len := by rw [hf j]; exact hi
  simp only [col, ofCols, hi', ↓reduceDIte]

theorem col_le_col {σ τ : Node.{u} (Fin n → Bool)} (h : σ ≤ τ) (j : Fin n) :
    col σ j ≤ col τ j := by
  have hl : σ.len ≤ τ.len := EndExtensionTree.len_le_of_le h
  exact EndExtensionTree.le_iff.mpr ⟨hl, fun i hi ↦
    congrFun (EndExtensionTree.val_eq_of_le h hi) j⟩

/-- A node of `(2^n)^{<ω₁}` is determined by its length and its columns. -/
theorem ext_col {σ τ : Node.{u} (Fin n → Bool)} (hlen : σ.len = τ.len)
    (h : ∀ j, col σ j = col τ j) : σ = τ := by
  refine EndExtensionTree.ext hlen fun i hi ↦ funext fun j ↦ ?_
  obtain ⟨_, hval⟩ := EndExtensionTree.ext_iff.mp (h j)
  exact hval i hi

/-- Restriction commutes with taking columns. -/
theorem col_trunc (σ : Node.{u} (Fin n → Bool)) (ν : Omega1.{u}) (j : Fin n) :
    col (σ.trunc ν) j = (col σ j).trunc ν := by
  by_cases h : ν ≤ σ.len
  · rw [Node.trunc_of_le h, Node.trunc_of_le (show ν ≤ (col σ j).len from h)]
    rfl
  · rw [Node.trunc_of_len_le (not_le.mp h).le,
      Node.trunc_of_len_le (show (col σ j).len ≤ ν from (not_le.mp h).le)]

/-- The columns of `σ ↾ ν` are the restrictions of the columns of `σ`. -/
theorem range_col_trunc (σ : Node.{u} (Fin n → Bool)) (ν : Omega1.{u}) :
    range (col (σ.trunc ν)) = restrictSet (range (col σ)) ν := by
  ext t
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨col σ j, mem_range_self j, (col_trunc σ ν j).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, col_trunc σ ν j⟩

end Cols

/-! ### `T^[n]` -/

section TN

variable {T : Set (Node.{u} Bool)} {n : ℕ}

/-- **`T^[n]`** (G3 U.0(a), transposed form; [KLMV] Def 2.3 without the lexicographic condition):
the nodes of `(2^n)^{<ω₁}` all of whose columns lie in `T`. -/
def TN (T : Set (Node.{u} Bool)) (n : ℕ) : Set (Node.{u} (Fin n → Bool)) :=
  {σ | ∀ j, col σ j ∈ T}

theorem mem_TN {σ : Node.{u} (Fin n → Bool)} : σ ∈ TN T n ↔ ∀ j, col σ j ∈ T :=
  Iff.rfl

theorem isLowerSet_TN (hT : IsLowerSet T) : IsLowerSet (TN T n) :=
  fun _ _ hτσ hσ j ↦ hT (col_le_col hτσ j) (hσ j)

theorem trunc_mem_TN (hT : IsLowerSet T) {σ : Node.{u} (Fin n → Bool)} (hσ : σ ∈ TN T n)
    (ν : Omega1.{u}) : σ.trunc ν ∈ TN T n :=
  isLowerSet_TN hT (Node.trunc_le σ ν) hσ

theorem ofCols_mem_TN {δ : Omega1.{u}} {f : Fin n → Node.{u} Bool} (hf : ∀ j, (f j).len = δ)
    (hfT : ∀ j, f j ∈ T) : ofCols δ f ∈ TN T n := fun j ↦ by
  rw [col_ofCols hf]
  exact hfT j

/-- **G3 U.0(a)**: for an A-tree `T` and `n ≥ 1`, `T^[n]` is an A-tree. -/
theorem isATree_TN (hT : IsATree T) (m : ℕ) : IsATree (TN T (m + 1)) where
  isLowerSet := isLowerSet_TN hT.isLowerSet
  not_countable := by
    intro hc
    refine hT.not_countable ((hc.image fun σ ↦ col σ 0).mono fun t ht ↦ ?_)
    have hf : ∀ _ : Fin (m + 1), t.len = t.len := fun _ ↦ rfl
    exact ⟨ofCols t.len fun _ ↦ t, ofCols_mem_TN hf fun _ ↦ ht, col_ofCols hf 0⟩
  countable_level α := by
    have hW : {f : Fin (m + 1) → Node.{u} Bool | ∀ j, f j ∈ level T α}.Countable :=
      countable_pi fun _ ↦ hT.countable_level α
    refine MapsTo.countable_of_injOn (s := level (TN T (m + 1)) α)
      (t := {f : Fin (m + 1) → Node.{u} Bool | ∀ j, f j ∈ level T α})
      (f := fun σ j ↦ col σ j) (fun σ hσ ↦ fun j ↦ ⟨hσ.1 j, hσ.2⟩) ?_ hW
    intro σ hσ τ hτ h
    exact ext_col (hσ.2.trans hτ.2.symm) fun j ↦ congrFun h j
  countable_of_isChain C hCT hC := by
    have himg : ((fun σ ↦ col σ 0) '' C).Countable := by
      refine hT.countable_of_isChain _ ?_ ?_
      · rintro _ ⟨σ, hσ, rfl⟩
        exact hCT hσ 0
      · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ hne
        have hne' : σ ≠ τ := fun h ↦ hne (h ▸ rfl)
        rcases hC hσ hτ hne' with h | h
        · exact Or.inl (col_le_col h 0)
        · exact Or.inr (col_le_col h 0)
    refine MapsTo.countable_of_injOn (mapsTo_image _ _) ?_ himg
    intro σ hσ τ hτ h
    have hlen : σ.len = τ.len := congrArg (fun s : Node.{u} Bool ↦ s.len) h
    by_contra hne
    rcases hC hσ hτ hne with hle | hle
    · exact hne (Node.eq_of_le_of_len_eq hle le_rfl hlen)
    · exact hne (Node.eq_of_le_of_len_eq le_rfl hle hlen)

end TN

/-! ### `R_Z` and `R′_n` -/

section RZ

variable {T K : Set (Node.{u} Bool)} {n : ℕ}

/-- **`R_Z`** ([KLMV] Def 2.5; G3 §2 K5 row): the downward closure in `T^[n]` of the
`σ′ ∈ T^[n]` for which some `t ∈ ↓Z` of height `len σ′` has `Δ(Z,t) ∩ K(σ′) = ∅`. Here `K(σ′)` is
`K` of the set of columns of `σ′` ([M06] Def 5.13). -/
def RZ (T K : Set (Node.{u} Bool)) (n : ℕ) (Z : Set (Node.{u} Bool)) :
    Set (Node.{u} (Fin n → Bool)) :=
  {σ ∈ TN T n | ∃ σ' ∈ TN T n, σ ≤ σ' ∧ ∃ t ∈ lowerClosure Z, t.len = σ'.len ∧
    Disjoint (deltaSet Z t) (kSet K (range (col σ')))}

/-- **`R′_n`** (G3 §1.2, U.0(b)): the uncountable `R_Z` with `Z ⊆ T` uncountable. -/
def RN' (T K : Set (Node.{u} Bool)) (n : ℕ) : Set (Set (Node.{u} (Fin n → Bool))) :=
  {R | ∃ Z ⊆ T, ¬ Z.Countable ∧ R = RZ T K n Z ∧ ¬ R.Countable}

theorem RZ_subset_TN (Z : Set (Node.{u} Bool)) : RZ T K n Z ⊆ TN T n :=
  fun _ hσ ↦ hσ.1

/-- **G3 U.0(b)**: every member of `R′_n` is a subtree of `T^[n]`. -/
theorem isSubtree_of_mem_RN' (hT : IsLowerSet T) {R : Set (Node.{u} (Fin n → Bool))}
    (hR : R ∈ RN' T K n) : IsSubtree (TN T n) R := by
  obtain ⟨Z, -, -, rfl, hunc⟩ := hR
  refine ⟨RZ_subset_TN Z, fun σ τ hτσ hσ ↦ ?_, hunc⟩
  obtain ⟨-, σ', hσ', hσσ', rest⟩ := hσ
  exact ⟨isLowerSet_TN hT hτσ (isLowerSet_TN hT hσσ' hσ'), σ', hσ', hτσ.trans hσσ', rest⟩

variable {c : Node.{u} Bool → ℕ}

/-- **[KLMV] Lemma 2.6 (⇐)**, as re-proved in G3 U.4: let `P` be a T-model, `Z ⊆ T` uncountable
with `Z ∈ P`, and `σ` of height `≥ δ_P` with `σ ↾ δ_P ∈ R_Z`. Then `P` rejects the set of columns
of `σ`. -/
theorem rejects_of_trunc_mem_RZ (hT : IsATree T) (M : TModel T c) {Z : Set (Node.{u} Bool)}
    (hZM : Z ∈ M.sets) (hZT : Z ⊆ T) (hZunc : ¬ Z.Countable) {σ : Node.{u} (Fin n → Bool)}
    (hσ : M.δ ≤ σ.len) (hR : σ.trunc M.δ ∈ RZ T K n Z) : Rejects M K (range (col σ)) := by
  obtain ⟨-, σ', -, hle, t', ht'Z, ht'len, hdisj⟩ := hR
  have hlenσ' : M.δ ≤ σ'.len := by
    have h := Node.len_le_of_le hle
    rwa [Node.len_trunc_of_le hσ] at h
  have ht'T : t' ∈ T := by
    obtain ⟨s, hs, ht's⟩ := mem_lowerClosure.mp ht'Z
    exact hT.isLowerSet ht's (hZT hs)
  have hδt' : M.δ ≤ t'.len := ht'len ▸ hlenσ'
  refine (mem_IdealP_iff M).mpr ⟨Z, hZM, hZT, hZunc, t'.trunc M.δ, hT.trunc_mem ht'T _,
    Node.len_trunc_of_le hδt', (lowerClosure Z).lower (Node.trunc_le t' _) ht'Z, ?_⟩
  rw [Set.disjoint_left]
  rintro γ ⟨s, hsZ, hst, rfl⟩ hγK
  have htlen : (t'.trunc M.δ).len = M.δ := Node.len_trunc_of_le hδt'
  have hγδ : Node.delta s (t'.trunc M.δ) < M.δ :=
    lt_of_lt_of_eq (Node.delta_lt_len_right hst) htlen
  have hγs : Node.delta s (t'.trunc M.δ) < s.len := Node.delta_lt_len_left hst
  -- `Δ(s, t′ ↾ δ_P) = Δ(s, t′)`
  have hiff : ∀ α < M.δ, α < s.len →
      (α ∈ Node.diff s (t'.trunc M.δ) ↔ α ∈ Node.diff s t') := fun α hα hαs ↦
    mem_diff_iff_of_le le_rfl (Node.trunc_le t' _) hαs (by rw [htlen]; exact hα)
  have hmem : Node.delta s (t'.trunc M.δ) ∈ Node.diff s t' :=
    (hiff _ hγδ hγs).mp (Univ.Node.delta_mem_diff hst)
  have hmin : Node.diff s t' ∩ Iio (Node.delta s (t'.trunc M.δ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun α ⟨hα, hαγ⟩ ↦ ?_
    have h1 := (hiff α (hαγ.trans hγδ) (hαγ.trans hγs)).mpr hα
    exact absurd (Univ.Node.delta_le h1) (not_le.mpr hαγ)
  have hΔ : Node.delta s t' = Node.delta s (t'.trunc M.δ) := Node.delta_eq_of_mem_diff hmem hmin
  refine Set.disjoint_left.mp hdisj
    ⟨s, hsZ, Node.isTreeIncompatible_of_mem_diff hmem, hΔ⟩ ?_
  -- `K(σ) ∩ δ_P ⊆ K(σ′)`
  rintro _ ⟨j, rfl⟩ hγj
  have hcol : col (σ.trunc M.δ) j ≤ col σ' j := col_le_col hle j
  rw [col_trunc] at hcol
  have hlenc : ((col σ j).trunc M.δ).len = M.δ := Node.len_trunc_of_le hσ
  have heq : (col σ' j).trunc (Node.delta s (t'.trunc M.δ)) =
      (col σ j).trunc (Node.delta s (t'.trunc M.δ)) := by
    rw [← Node.trunc_eq_trunc_of_le hcol (by rw [hlenc]; exact hγδ.le), Node.trunc_trunc,
      min_eq_right hγδ.le]
  rw [heq]
  exact mem_kSet.mp hγK (col σ j) (mem_range_self j) (hγδ.trans_le hσ)

/-- **[KLMV] Lemma 2.6 (⇒)**, as re-proved in G3 U.5: if a T-model `P` rejects the set of columns
of `σ ∈ T^[n]` with `len σ ≥ δ_P`, then `σ ↾ δ_P ∈ R_Z` for some uncountable `Z ⊆ T` in `P`. -/
theorem exists_trunc_mem_RZ_of_rejects (hT : IsATree T) (M : TModel T c)
    {σ : Node.{u} (Fin n → Bool)} (hσT : σ ∈ TN T n) (hσ : M.δ ≤ σ.len)
    (hrej : Rejects M K (range (col σ))) :
    ∃ Z ∈ M.sets, Z ⊆ T ∧ ¬ Z.Countable ∧ σ.trunc M.δ ∈ RZ T K n Z := by
  obtain ⟨Z, hZM, hZT, hZunc, t, -, htlen, htZ, hdisj⟩ := (mem_IdealP_iff M).mp hrej
  have hτT : σ.trunc M.δ ∈ TN T n := trunc_mem_TN hT.isLowerSet hσT _
  refine ⟨Z, hZM, hZT, hZunc, hτT, σ.trunc M.δ, hτT, le_rfl, t, htZ, ?_, ?_⟩
  · rw [htlen, Node.len_trunc_of_le hσ]
  · rw [Set.disjoint_left]
    intro γ hγΔ hγK
    have hγδ : γ < M.δ := htlen ▸ deltaSet_subset_Iio Z t hγΔ
    refine Set.disjoint_left.mp hdisj hγΔ ?_
    have h : γ ∈ kSet K (restrictSet (range (col σ)) M.δ) ∩ Iio M.δ := by
      rw [← range_col_trunc]
      exact ⟨hγK, hγδ⟩
    rw [kSet_restrictSet_inter_Iio] at h
    exact h.1

end RZ

/-! ### K5 witnesses (G3 §1.2, U.0(d)) -/

/-- **A K5 witness** `W = (U, V, E)` for the tree `T^[m+1]` and the family `R′_{m+1}` (G3 §1.2,
§2 K5 row; `PhiProp`): `U ξ ∈ R′ ∪ {∅}`, `V ξ ∈ (R′)^⊥ ∪ {∅}`, `E` a club, and every `t ∈ T^[m+1]`
with height in `E` lies in some `V ξ` with `ξ < ht t` (Case 2 of U.3) or has its restrictions to the
points of `E` in a final segment of `ht t` in members `U ξ` with `ξ` below the point (Case 1). -/
structure KWit (T K : Set (Node.{u} Bool)) (m : ℕ) where
  /-- `U ξ ∈ R′_{m+1}` or `U ξ = ∅`. -/
  U : Omega1.{u} → Set (Node.{u} (Fin (m + 1) → Bool))
  /-- `V ξ ∈ (R′_{m+1})^⊥` or `V ξ = ∅`. -/
  V : Omega1.{u} → Set (Node.{u} (Fin (m + 1) → Bool))
  /-- The club `E`. -/
  E : Set Omega1.{u}
  isClub_E : IsClub E
  U_mem : ∀ ξ, U ξ ∈ RN' T K (m + 1) ∨ U ξ = ∅
  V_mem : ∀ ξ, V ξ ∈ perp (TN T (m + 1)) (RN' T K (m + 1)) ∨ V ξ = ∅
  dich : ∀ t ∈ TN T (m + 1), t.len ∈ E → (∃ ξ < t.len, t ∈ V ξ) ∨
    ∃ δt < t.len, ∀ ν ∈ E, δt < ν → ν < t.len → ∃ ξ < ν, t.trunc ν ∈ U ξ

namespace KWit

variable {T K : Set (Node.{u} Bool)}

/-- A K5 witness from `PhiProp` (G3 U.0(d): "a witness `W^n = (U^n, V^n, E^n)` exists"). -/
noncomputable def ofPhi {m : ℕ} (h : PhiProp (TN T (m + 1)) (RN' T K (m + 1))) : KWit T K m :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.choose_spec.2.2.2⟩

/-- **G3 U.0(d)**: under PFA, K5 (`PhiPFA`) gives a K5 witness `W^{m+1}` for every `m`, using
U.0(a) (`isATree_TN`) and U.0(b) (`isSubtree_of_mem_RN'`). -/
noncomputable def ofPhiPFA (hK : PhiPFA.{u}) (hpfa : Forcing.ProperForcingAxiom.{u})
    (hT : IsATree T) (m : ℕ) : KWit T K m :=
  ofPhi (hK hpfa (Fin (m + 1) → Bool) (TN T (m + 1)) (isATree_TN hT m) (RN' T K (m + 1))
    fun _ hR ↦ isSubtree_of_mem_RN' hT.isLowerSet hR)

end KWit

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
