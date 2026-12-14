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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.Rejection

/-!
# Lemma 5.21 (ZFC; G3 §3.2)

[M06] Lemma 5.21 and its proof, as verified and completed in G3 §3.2.

**Statement (G3 §1.4).** Let `E ∈ 𝓔` and `n < ω`. Let `⟨X_ξ : ξ < ω₁⟩` be pairwise disjoint
`n`-element subsets of `T`, none rejected by any element of `E`, with *arbitrary* enumerations
`X_ξ = {X_ξ(j) : j < n}`. Then there are `ξ ≠ η` with `X_ξ(j) ⊥ X_η(j)` and
`X_ξ(j) ∧ X_η(j) ∈ K` for all `j < n`.

**T-model form.** As everywhere in the Moore 2006 layer (G1b §1.4), the elements `P ∈ E` are read
through their T-models (`Moore2006.TModel`). The only property of `E` the proof uses is that the
set `Z = {X_ξ(0) ↾ ξ : ξ ∈ Ξ}` of Step 3 lies in some `P ∈ E`; so `lemma_5_21` takes a family `Ps`
of T-models such that every uncountable `Z ⊆ T` lies in some member of `Ps`. For a club `E ⊆ E₀`
the T-models of its elements form such a family (`Z ∈ H(ℵ₂)`, and `{P : Z ∈ P}` is a club).

The tuples are functions `X : ω₁ → Fin n → Node Bool`. Injectivity of `X ξ` ("`n`-element") is
not used, so it is not assumed.

**Deviation from G3 §3.2 (simplification).** Step 5 (reflection inside `P`, witness `w_refl`,
ledger EL-5) is replaced by property (C7) of T-models (`TModel.above`; G1b appendix, Lemma L):
`Z ∈ P` meets the cone above `s ↾ (γ+1)`, so it meets it below `δ_P`. This yields the required
`ξ ∈ Ξ` with `ξ < δ_P` and `X_ξ(0) ↾ (γ+1) = s ↾ (γ+1)` directly.

## Main results

* `countable_setOf_exists_len_lt`, `exists_isClub_le_len`: Step 1.
* `exists_stationary_uniform`: Step 2 (Fodor and countable pigeonhole).
* `lemma_5_21`: [M06] Lemma 5.21 (Steps 3–6).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Moore2006

/-! ### Tree helpers -/

section TreeHelpers

variable {β : Type}

/-- Differences transfer along end-extensions: below the lengths of `s` and `t`, the nodes `s ≤ s'`
and `t ≤ t'` have the same differences (G3 §3.2 Step 6). -/
theorem mem_diff_iff_of_le {s s' t t' : Node.{u} β} (hs : s ≤ s') (ht : t ≤ t')
    {α : Omega1.{u}} (hαs : α < s.len) (hαt : α < t.len) :
    α ∈ Node.diff s t ↔ α ∈ Node.diff s' t' := by
  have e₁ := EndExtensionTree.val_eq_of_le hs hαs
  have e₂ := EndExtensionTree.val_eq_of_le ht hαt
  constructor
  · rintro ⟨_, _, hne⟩
    exact ⟨hαs.trans_le (Node.len_le_of_le hs), hαt.trans_le (Node.len_le_of_le ht),
      by rwa [← e₁, ← e₂]⟩
  · rintro ⟨_, _, hne⟩
    exact ⟨hαs, hαt, by rwa [e₁, e₂]⟩

/-- Coordinatewise transfer of differences: if `a, a₀` agree at `α` and `b, b₀` agree at `α`, then
`α ∈ diff(a,b) ↔ α ∈ diff(a₀,b₀)` (G3 §3.2 Step 6). -/
theorem mem_diff_iff_of_notMem_diff {a a₀ b b₀ : Node.{u} β} {α : Omega1.{u}}
    (ha : α < a.len) (ha₀ : α < a₀.len) (hb : α < b.len) (hb₀ : α < b₀.len)
    (h₁ : α ∉ Node.diff a a₀) (h₂ : α ∉ Node.diff b b₀) :
    α ∈ Node.diff a b ↔ α ∈ Node.diff a₀ b₀ := by
  have e₁ : a.val ⟨α, ha⟩ = a₀.val ⟨α, ha₀⟩ := by
    by_contra hne
    exact h₁ ⟨ha, ha₀, hne⟩
  have e₂ : b.val ⟨α, hb⟩ = b₀.val ⟨α, hb₀⟩ := by
    by_contra hne
    exact h₂ ⟨hb, hb₀, hne⟩
  constructor
  · rintro ⟨_, _, hne⟩
    exact ⟨ha₀, hb₀, by rwa [← e₁, ← e₂]⟩
  · rintro ⟨_, _, hne⟩
    exact ⟨ha, hb, by rwa [e₁, e₂]⟩

end TreeHelpers

/-- A finite subset of a nonzero limit `ξ < ω₁` is bounded below `ξ`. -/
theorem exists_lt_of_finite_subset_Iio {F : Set Omega1.{u}} (hF : F.Finite) {ξ : Omega1.{u}}
    (hξ : IsSuccLimit ξ) (hFξ : F ⊆ Iio ξ) : ∃ ζ < ξ, F ⊆ Iio ζ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, hξ.bot_lt, empty_subset _⟩
  · refine ⟨succ (sSup F), hξ.succ_lt (hFξ (hne.csSup_mem hF)), fun a ha ↦ ?_⟩
    exact lt_succ_iff.mpr (le_csSup hF.bddAbove ha)

/-! ### Steps 1 and 2 -/

section Steps

variable {T : Set (Node.{u} Bool)}

/-- **G3 §3.2 Step 1** (countability): for pairwise disjoint tuples of nodes of an A-tree, only
countably many tuples have a coordinate of height `< γ`. -/
theorem countable_setOf_exists_len_lt (hT : IsATree T) {n : ℕ}
    {X : Omega1.{u} → Fin n → Node.{u} Bool} (hXT : ∀ ξ j, X ξ j ∈ T)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (range (X ξ)) (range (X η))) (γ : Omega1.{u}) :
    {ξ | ∃ j, (X ξ j).len < γ}.Countable := by
  have hS := countable_setOf_len_lt hT.countable_level γ
  have hj : ∀ j, {ξ | (X ξ j).len < γ}.Countable := fun j ↦ by
    refine MapsTo.countable_of_injOn (s := {ξ | (X ξ j).len < γ}) (t := {t ∈ T | t.len < γ})
      (f := fun ξ ↦ X ξ j) (fun ξ hξ ↦ ⟨hXT ξ j, hξ⟩) ?_ hS
    intro ξ _ η _ heq
    by_contra hne
    exact (hdisj hne).ne_of_mem (mem_range_self j) (mem_range_self j) heq
  refine (countable_iUnion hj).mono fun ξ hξ ↦ ?_
  obtain ⟨j, hj⟩ := hξ
  exact mem_iUnion.mpr ⟨j, hj⟩

/-- **G3 §3.2 Step 1** (the club `C`): there is a club of nonzero limits `ξ` on which every
coordinate of `X ξ` has height `≥ ξ`. `C` is the set of closure points of `g` and `succ`, where
`g(γ)` bounds `{ξ : h(ξ) < γ}` strictly. -/
theorem exists_isClub_le_len (hT : IsATree T) {n : ℕ}
    {X : Omega1.{u} → Fin n → Node.{u} Bool} (hXT : ∀ ξ j, X ξ j ∈ T)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (range (X ξ)) (range (X η))) :
    ∃ C : Set Omega1.{u}, IsClub C ∧ ∀ ξ ∈ C, IsSuccLimit ξ ∧ ∀ j, ξ ≤ (X ξ j).len := by
  choose g hg using fun γ ↦
    Omega1.exists_gt_of_countable (countable_setOf_exists_len_lt hT hXT hdisj γ)
  have hℋ : ({g, Order.succ} : Set (Omega1.{u} → Omega1.{u})).Countable :=
    (countable_singleton _).insert _
  refine ⟨closurePoints {g, Order.succ}, isClub_closurePoints hℋ, fun ξ hξ ↦ ?_⟩
  have hlim : IsSuccLimit ξ := isSuccLimit_of_mem_closurePoints (mem_insert_of_mem _ rfl) hξ
  refine ⟨hlim, fun j ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hγ : succ (X ξ j).len < ξ := hlim.succ_lt hlt
  have h1 : ξ < g (succ (X ξ j).len) := hg _ ξ ⟨j, lt_succ _⟩
  exact absurd (hξ.2 g (mem_insert _ _) _ hγ) (not_lt.mpr h1.le)

/-- **G3 §3.2 Step 2** (Fodor bookkeeping): for pairwise disjoint `(n+1)`-tuples of nodes of a
coherent A-tree there are a stationary `Ξ`, an ordinal `ζ` and a tuple `w` such that for `ξ ∈ Ξ`:
`ζ < ξ`; (1) every coordinate has height `≥ ξ`; (2) `X_ξ(j) ↾ ζ = w(j)`; (3) below `ξ`, the
coordinates differ from coordinate `0` only below `ζ` (`diff(X_ξ ↾ ξ) ⊆ ζ`). -/
theorem exists_stationary_uniform (hT : IsStandingTree T) {n : ℕ}
    {X : Omega1.{u} → Fin (n + 1) → Node.{u} Bool} (hXT : ∀ ξ j, X ξ j ∈ T)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (range (X ξ)) (range (X η))) :
    ∃ (Ξ : Set Omega1.{u}) (ζ : Omega1.{u}) (w : Fin (n + 1) → Node.{u} Bool), IsStationary Ξ ∧
      ∀ ξ ∈ Ξ, ζ < ξ ∧ (∀ j, ξ ≤ (X ξ j).len) ∧ (∀ j, (X ξ j).trunc ζ = w j) ∧
        ∀ j, Node.diff (X ξ j) (X ξ 0) ∩ Iio ξ ⊆ Iio ζ := by
  obtain ⟨C, hC, hCX⟩ := exists_isClub_le_len hT.aTree hXT hdisj
  -- the regressive function `ξ ↦ ζ_ξ` on `C`
  have hex : ∀ ξ, ∃ ζ : Omega1.{u}, ξ ∈ C →
      ζ < ξ ∧ ∀ j, Node.diff (X ξ j) (X ξ 0) ∩ Iio ξ ⊆ Iio ζ := by
    intro ξ
    by_cases hξ : ξ ∈ C
    · have hfin : (⋃ j, Node.diff (X ξ j) (X ξ 0) ∩ Iio ξ).Finite :=
        finite_iUnion fun j ↦ (hT.coherent (hXT ξ j) (hXT ξ 0)).inter_of_left _
      obtain ⟨ζ, hζ, hsub⟩ := exists_lt_of_finite_subset_Iio hfin (hCX ξ hξ).1
        (iUnion_subset fun _ ↦ inter_subset_right)
      exact ⟨ζ, fun _ ↦ ⟨hζ, fun j ↦
        (subset_iUnion (fun j ↦ Node.diff (X ξ j) (X ξ 0) ∩ Iio ξ) j).trans hsub⟩⟩
    · exact ⟨⊥, fun h ↦ absurd h hξ⟩
  choose zeta hzeta using hex
  obtain ⟨ζ, hζ⟩ := exists_isStationary_preimage_singleton Omega1.cof_ne_aleph0
    (hC.isStationary Omega1.cof_ne_aleph0) fun ξ hξ ↦ (hzeta ξ hξ).1
  -- pigeonhole on the countably many tuples of nodes of height `ζ`
  let S : Set Omega1.{u} := C ∩ zeta ⁻¹' {ζ}
  let tup : Omega1.{u} → Fin (n + 1) → Node.{u} Bool := fun ξ j ↦ (X ξ j).trunc ζ
  let W : Set (Fin (n + 1) → Node.{u} Bool) := {w | ∀ j, w j ∈ level T ζ}
  have hW : W.Countable := countable_pi fun _ ↦ hT.aTree.countable_level ζ
  have hcover : S ⊆ ⋃ w : W, S ∩ tup ⁻¹' {w.1} := by
    intro ξ hξ
    have hz : zeta ξ = ζ := hξ.2
    have hζξ : ζ < ξ := hz ▸ (hzeta ξ hξ.1).1
    refine mem_iUnion.mpr ⟨⟨tup ξ, fun j ↦ ⟨hT.aTree.trunc_mem (hXT ξ j) ζ,
      Node.len_trunc_of_le (hζξ.le.trans ((hCX ξ hξ.1).2 j))⟩⟩, hξ, rfl⟩
  have : Countable W := hW.to_subtype
  obtain ⟨w, hw⟩ :=
    (isStationary_iUnion_iff_of_countable Omega1.cof_ne_aleph0).mp (hζ.mono hcover)
  refine ⟨S ∩ tup ⁻¹' {w.1}, ζ, w.1, hw, fun ξ hξ ↦ ?_⟩
  obtain ⟨⟨hξC, hξζ⟩, hξw⟩ := hξ
  have hz : zeta ξ = ζ := hξζ
  obtain ⟨hlt, hdiff⟩ := hzeta ξ hξC
  rw [hz] at hlt hdiff
  exact ⟨hlt, (hCX ξ hξC).2, fun j ↦ congrFun hξw j, hdiff⟩

end Steps

/-! ### Lemma 5.21 -/

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}

/-- **[M06] Lemma 5.21** (ZFC; G3 §1.4, proof G3 §3.2), T-model form. Let `T` satisfy (H1)–(H4),
let `X : ω₁ → Fin n → T` be pairwise disjoint tuples (arbitrary enumerations), and let `Ps` be a
family of T-models such that every uncountable `Z ⊆ T` lies in a member of `Ps` (for instance the
T-models of the elements of a club `E ∈ 𝓔`). If no `M ∈ Ps` rejects any `X_ξ`, then there are
`ξ ≠ η` such that `X_ξ(j) ⊥ X_η(j)` and `X_ξ(j) ∧ X_η(j) ∈ K` for every `j`.

Step 5 of G3 §3.2 (reflection, `w_refl`) is replaced by (C7), `TModel.above`. -/
theorem lemma_5_21 (hT : IsStandingTree T) {K : Set (Node.{u} Bool)} {n : ℕ}
    (X : Omega1.{u} → Fin n → Node.{u} Bool) (hXT : ∀ ξ j, X ξ j ∈ T)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (range (X ξ)) (range (X η)))
    (Ps : Set (TModel T c)) (hPs : ∀ Z ⊆ T, ¬ Z.Countable → ∃ M ∈ Ps, Z ∈ M.sets)
    (hrej : ∀ ξ, ∀ M ∈ Ps, ¬ Rejects M K (range (X ξ))) :
    ∃ ξ η, ξ ≠ η ∧
      ∀ j, IsTreeIncompatible (X ξ j) (X η j) ∧ Node.meet (X ξ j) (X η j) ∈ K := by
  cases n with
  | zero =>
    obtain ⟨η, hη⟩ := Omega1.exists_gt (⊥ : Omega1.{u})
    exact ⟨⊥, η, hη.ne, fun j ↦ j.elim0⟩
  | succ m =>
  -- Steps 1–2
  obtain ⟨Ξ, ζ, w, hΞ, hΞX⟩ := exists_stationary_uniform hT hXT hdisj
  -- Step 3: `Z = {X_ξ(0) ↾ ξ : ξ ∈ Ξ}`, a model `M ∋ Z`, `η ∈ Ξ` above `δ_M`, `t = X_η(0) ↾ δ_M`
  let Z : Set (Node.{u} Bool) := (fun ξ ↦ (X ξ 0).trunc ξ) '' Ξ
  have hZT : Z ⊆ T := by
    rintro _ ⟨ξ, -, rfl⟩
    exact hT.aTree.trunc_mem (hXT ξ 0) ξ
  have hlenZ : ∀ ξ ∈ Ξ, ((X ξ 0).trunc ξ).len = ξ := fun ξ hξ ↦
    Node.len_trunc_of_le ((hΞX ξ hξ).2.1 0)
  have hZunc : ¬ Z.Countable := by
    intro hZc
    have hΞc : Ξ.Countable := by
      refine (hZc.image fun s : Node.{u} Bool ↦ s.len).mono fun ξ hξ ↦ ?_
      exact ⟨_, ⟨ξ, hξ, rfl⟩, hlenZ ξ hξ⟩
    obtain ⟨x, hx⟩ := Omega1.exists_gt_of_countable hΞc
    obtain ⟨y, hy, hxy⟩ := hΞ.isCofinal x
    exact absurd (hx y hy) (not_lt.mpr hxy)
  obtain ⟨M, hMPs, hZM⟩ := hPs Z hZT hZunc
  obtain ⟨η, hηΞ, hδη⟩ := hΞ.isCofinal M.δ
  obtain ⟨hζη, hηlen, hηw, hηdiff⟩ := hΞX η hηΞ
  let t : Node.{u} Bool := (X η 0).trunc M.δ
  have htT : t ∈ T := hT.aTree.trunc_mem (hXT η 0) M.δ
  have htlen : t.len = M.δ := Node.len_trunc_of_le (hδη.trans (hηlen 0))
  have htZ : t ∈ lowerClosure Z :=
    mem_lowerClosure.mpr ⟨(X η 0).trunc η, ⟨η, hηΞ, rfl⟩, Node.trunc_mono _ hδη⟩
  -- Step 4: `M` does not reject `X_η`, so `Δ(Z,t) ∩ K(X_η) ≠ ∅`
  have hnd : ¬ Disjoint (deltaSet Z t) (kSet K (range (X η))) := fun hd ↦
    hrej η M hMPs ((mem_IdealP_iff M).mpr ⟨Z, hZM, hZT, hZunc, t, htT, htlen, htZ, hd⟩)
  obtain ⟨γ, ⟨s, hsZ, hst, hγ⟩, hγK⟩ := not_disjoint_iff.mp hnd
  -- Step 5 (via (C7)): some `ξ ∈ Ξ` with `ξ < δ_M` has `X_ξ(0) ↾ (γ+1) = s ↾ (γ+1)`
  have hγs : γ < s.len := hγ ▸ Node.delta_lt_len_left hst
  have hγδ : γ < M.δ := htlen ▸ hγ ▸ Node.delta_lt_len_right hst
  have hvlen : (s.trunc (succ γ)).len = succ γ := Node.len_trunc_of_le (succ_le_of_lt hγs)
  have hvT : s.trunc (succ γ) ∈ T := hT.aTree.trunc_mem (hZT hsZ) _
  have hvδ : (s.trunc (succ γ)).len < M.δ := by
    rw [hvlen]
    exact M.isSuccLimit_δ.succ_lt hγδ
  obtain ⟨s', hs'Z, hs'δ, hvs'⟩ :=
    M.above Z hZM hZT _ hvT hvδ ⟨s, hsZ, Node.trunc_le s _⟩
  obtain ⟨ξ, hξΞ, rfl⟩ := hs'Z
  have hξδ : ξ < M.δ := hlenZ ξ hξΞ ▸ hs'δ
  have hξη : ξ < η := hξδ.trans_le hδη
  obtain ⟨hζξ, hξlen, hξw, hξdiff⟩ := hΞX ξ hξΞ
  -- `diff(X_ξ(0) ↾ ξ, t)` has least element `γ`
  have hagree := Node.diff_inter_Iio_eq_of_le (Node.trunc_le s (succ γ)) hvs' t
  rw [hvlen] at hagree
  have hγmem : γ ∈ Node.diff ((X ξ 0).trunc ξ) t := by
    have h : γ ∈ Node.diff s t ∩ Iio (succ γ) := ⟨hγ ▸ Node.delta_mem_diff hst, lt_succ γ⟩
    rw [hagree] at h
    exact h.1
  have hγmin : ∀ α < γ, α ∉ Node.diff ((X ξ 0).trunc ξ) t := by
    intro α hαγ hα
    have h : α ∈ Node.diff s t ∩ Iio (succ γ) := by
      rw [hagree]
      exact ⟨hα, hαγ.trans (lt_succ γ)⟩
    have h2 : α ∈ Node.diff s t ∩ Iio (Node.delta s t) := ⟨h.1, hγ ▸ hαγ⟩
    rw [Node.diff_inter_Iio_delta] at h2
    exact h2
  have hγξ : γ < ξ := by
    have h := Node.diff_subset_Iio_left _ _ hγmem
    rwa [hlenZ ξ hξΞ] at h
  -- Step 6: coordinatewise, `diff(X_ξ(j), X_η(j))` agrees below `ξ` with `diff(X_ξ(0) ↾ ξ, t)`
  refine ⟨ξ, η, hξη.ne, fun j ↦ ?_⟩
  have hbelow : ∀ k, Node.diff (X ξ k) (X η k) ∩ Iio ζ = ∅ := fun k ↦
    (Node.trunc_eq_trunc_iff (hζξ.le.trans (hξlen k)) (hζη.le.trans (hηlen k))).mp
      ((hξw k).trans (hηw k).symm)
  have key : ∀ α < ξ,
      α ∈ Node.diff (X ξ j) (X η j) ↔ α ∈ Node.diff ((X ξ 0).trunc ξ) t := by
    intro α hαξ
    rw [mem_diff_iff_of_le (Node.trunc_le _ _) (Node.trunc_le _ _)
      (by rw [hlenZ ξ hξΞ]; exact hαξ) (by rw [htlen]; exact hαξ.trans hξδ)]
    rcases lt_or_ge α ζ with hαζ | hζα
    · have h1 : α ∉ Node.diff (X ξ j) (X η j) := fun h ↦ by
        have h' : α ∈ Node.diff (X ξ j) (X η j) ∩ Iio ζ := ⟨h, hαζ⟩
        rw [hbelow j] at h'
        exact h'
      have h0 : α ∉ Node.diff (X ξ 0) (X η 0) := fun h ↦ by
        have h' : α ∈ Node.diff (X ξ 0) (X η 0) ∩ Iio ζ := ⟨h, hαζ⟩
        rw [hbelow 0] at h'
        exact h'
      exact iff_of_false h1 h0
    · refine mem_diff_iff_of_notMem_diff (hαξ.trans_le (hξlen j)) (hαξ.trans_le (hξlen 0))
        ((hαξ.trans hξη).trans_le (hηlen j)) ((hαξ.trans hξη).trans_le (hηlen 0)) ?_ ?_
      · intro h
        exact absurd (hξdiff j ⟨h, hαξ⟩) (not_lt.mpr hζα)
      · intro h
        exact absurd (hηdiff j ⟨h, hαξ.trans hξη⟩) (not_lt.mpr hζα)
  have hγj : γ ∈ Node.diff (X ξ j) (X η j) := (key γ hγξ).mpr hγmem
  have hminj : Node.diff (X ξ j) (X η j) ∩ Iio γ = ∅ :=
    eq_empty_of_forall_notMem fun α ⟨hα, hαγ⟩ ↦
      hγmin α hαγ ((key α (hαγ.trans hγξ)).mp hα)
  have hinc : IsTreeIncompatible (X ξ j) (X η j) := Node.isTreeIncompatible_of_mem_diff hγj
  have hΔ : Node.delta (X ξ j) (X η j) = γ := Node.delta_eq_of_mem_diff hγj hminj
  refine ⟨hinc, ?_⟩
  rw [Node.meet_eq_trunc_delta hinc, Node.trunc_delta_eq_trunc_delta hinc, hΔ]
  exact mem_kSet.mp hγK (X η j) (mem_range_self j) ((hγξ.trans hξη).trans_le (hηlen j))

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
