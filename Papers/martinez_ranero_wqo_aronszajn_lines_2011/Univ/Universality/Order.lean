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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Recursion

/-!
# Theorem U5.2: `Φ` preserves the lexicographic order (GF6 §3.12)

Let `s <_lex t` in `T`.

* The split level `D` (`exists_split`): the first difference of `s` and `t` if they are
  incomparable, and `len s` if `s ⊊ t`. Then `s ↾ D = t ↾ D`, `D ≤ len s`, `D < len t`, and
  (`KEY`) every `s′ ≤ s`, `t′ ≤ t` with `D < len t′` and (`D < len s′` or `s′ = s`) satisfy
  `s′ <_lex t′`.
* While both recursions agree and stay `≤ D`, the coordinates agree (`coord_eq_of_agree`).
* At the last such stage `i*` (`coord_lt_of_agree`), every exit `ν′` of `s` or `t` is `> D`: an exit
  `ν′ ≤ D` makes both recursions take the same (S4) step to `ν′ ≤ D` — **neither stops at (S3)**,
  because `ν′ ≤ D ≤ len s` and `ν′ ≤ D < len t` — contradicting the maximality of `i*`. Hence
  `a_{i*}(t)` has length `> D`, and `a_{i*}(s)` has length `> D` or equals `s`, so
  `a_{i*}(s) <_lex a_{i*}(t)` by `KEY`, and `f` is increasing on `Ŵ_{i*}`.

This is exactly where the strict stop rule matters (GF6 §3.12, "Why the stop rule must be strict").
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Universality

namespace Universality

variable {β : Type}

/-- If `s ↾ D = t ↾ D` and `ν ≤ D`, then `s ↾ ν = t ↾ ν`. -/
theorem trunc_eq_of_trunc_eq {s t : Node.{u} β} {D ν : Omega1.{u}} (h : s.trunc D = t.trunc D)
    (hν : ν ≤ D) : s.trunc ν = t.trunc ν := by
  rw [← min_eq_right hν, ← Node.trunc_trunc, h, Node.trunc_trunc]

/-- **The split level** of U5.2 (GF6 §3.12): for `s <_lex t` there is `D` with `s ↾ D = t ↾ D`,
`D ≤ len s`, `D < len t`, such that `s′ <_lex t′` whenever `s′ ≤ s`, `t′ ≤ t`, `D < len t′` and
(`D < len s′` or `s′ = s`). -/
theorem exists_split [LinearOrder β] {s t : Node.{u} β}
    (hst : toEndExtensionLex s < toEndExtensionLex t) :
    ∃ D : Omega1.{u}, s.trunc D = t.trunc D ∧ D ≤ s.len ∧ D < t.len ∧
      ∀ s' t' : Node.{u} β, s' ≤ s → t' ≤ t → D < t'.len → (D < s'.len ∨ s' = s) →
        toEndExtensionLex s' < toEndExtensionLex t' := by
  have hst' : s < t ∨ EndExtensionLex.FirstDiffLt s t := hst
  rcases hst' with hlt | ⟨γ, hγs, hγt, hag, hval⟩
  · -- `s ⊊ t`: `D = len s`
    refine ⟨s.len, ?_, le_rfl, Node.len_lt_of_lt hlt, ?_⟩
    · rw [Node.trunc_len, Node.eq_trunc_of_le hlt.le]
    · rintro s' t' hs' ht' hDt' hDs'
      have hs's : s' = s := hDs'.resolve_left fun h ↦ absurd (Node.len_le_of_le hs') (not_le.mpr h)
      rw [hs's]
      have hle : s ≤ t' := by
        refine Node.le_iff_eq_trunc.mpr ⟨hDt'.le, ?_⟩
        rw [Node.trunc_eq_trunc_of_le ht' hDt'.le, Node.eq_trunc_of_le hlt.le]
      have hne : s ≠ t' := fun h ↦ by
        rw [h] at hDt'
        exact lt_irrefl _ hDt'
      exact Or.inl (lt_of_le_of_ne hle hne)
  · -- a first difference at `γ`: `D = γ`
    refine ⟨γ, ?_, hγs.le, hγt, ?_⟩
    · rw [Node.trunc_of_le hγs.le, Node.trunc_of_le hγt.le]
      exact EndExtensionTree.ext rfl fun i hi ↦ hag i hi
    · rintro s' t' hs' ht' hDt' hDs'
      have hγs' : γ < s'.len := by
        rcases hDs' with h | rfl
        · exact h
        · exact hγs
      have hfd : EndExtensionLex.FirstDiffLt s' t' := by
        refine ⟨γ, hγs', hDt', fun i hi ↦ ?_, ?_⟩
        · rw [EndExtensionTree.val_eq_of_le hs' (hi.trans hγs'),
            EndExtensionTree.val_eq_of_le ht' (hi.trans hDt')]
          exact hag i hi
        · rw [EndExtensionTree.val_eq_of_le hs' hγs', EndExtensionTree.val_eq_of_le ht' hDt']
          exact hval
      exact Or.inr hfd

end Universality

namespace SignedCover

variable {β : Type} [LinearOrder β] {T : Set (Node.{u} β)} {C : Type u} [LinearOrder C]
  {S : SignedCover T C}

/-- **Case X of U5.2** (GF6 §3.12): if `x` exits `W_p` with `ν′ = next(γ_{W_p}(x)) ≤ D`,
`x ↾ D = y ↾ D`, `D ≤ len x` and `D ≤ len y`, then `x` and `y` take the same (S4) step (neither
stops at (S3)). -/
theorem step_eq_of_exit {x y : Node.{u} β} (hx : x ∈ T) {p : Omega1.{u} × Bool}
    (hinv : x.trunc p.1 ∈ S.W p.2 p.1) (hxW : x ∉ S.W p.2 p.1) {D : Omega1.{u}}
    (hxy : x.trunc D = y.trunc D) (hle : S.nxt x p ≤ D) (hDx : D ≤ x.len) (hDy : D ≤ y.len) :
    S.step x p = some (S.nxt x p, S.nextSign x p) ∧ S.step y p = S.step x p := by
  have hex := S.exists_succ_eq hx hinv hxW
  have hsucc := S.succ_exitLevel_le_nxt x p
  have hz : x.trunc (succ (exitLevel (S.W p.2 p.1) x)) =
      y.trunc (succ (exitLevel (S.W p.2 p.1) x)) := trunc_eq_of_trunc_eq hxy (hsucc.trans hle)
  have hzW := trunc_succ_exitLevel_notMem hex hxW
  have hyW : y ∉ S.W p.2 p.1 := fun h ↦ hzW (hz ▸ S.isLowerSet_W _ _ (Node.trunc_le y _) h)
  have hexit : exitLevel (S.W p.2 p.1) y = exitLevel (S.W p.2 p.1) x := by
    rw [← exitLevel_eq_of_le (S.isLowerSet_W _ _) (Node.trunc_le y _) (hz ▸ hzW), ← hz,
      exitLevel_eq_of_le (S.isLowerSet_W _ _) (Node.trunc_le x _) hzW]
  have hnxt : S.nxt y p = S.nxt x p := by
    unfold SignedCover.nxt
    rw [hexit]
  have hsx : S.step x p = some (S.nxt x p, S.nextSign x p) :=
    step_eq_some_iff.mpr ⟨hxW, hle.trans hDx, rfl⟩
  have hsy : S.step y p = some (S.nxt y p, S.nextSign y p) :=
    step_eq_some_iff.mpr ⟨hyW, hnxt ▸ hle.trans hDy, rfl⟩
  refine ⟨hsx, ?_⟩
  rw [hsx, hsy, hnxt]
  have hsign : S.nextSign y p = S.nextSign x p := by
    unfold SignedCover.nextSign
    rw [hnxt, trunc_eq_of_trunc_eq hxy.symm hle]
  rw [hsign]

/-- **U5.2, coordinates below `i*`** (GF6 §3.12): if both recursions are in the same state `p` at
stage `j` and in the same state `q` with `ν_{j+1} ≤ D` at stage `j + 1`, then `a_j(s) = s ↾ ν_{j+1}`
and `a_j(t) = t ↾ ν_{j+1}` coincide, so `Φ(s)(j) = Φ(t)(j)`. -/
theorem coord_eq_of_agree {s t : Node.{u} β} {D : Omega1.{u}} (hD : s.trunc D = t.trunc D)
    {j : ℕ} {p q : Omega1.{u} × Bool} (hps : S.stage s j = some p) (hpt : S.stage t j = some p)
    (hqs : S.stage s (j + 1) = some q) (hqt : S.stage t (j + 1) = some q) (hqD : q.1 ≤ D) :
    S.coord s j = S.coord t j := by
  rw [coord_of_stage hps, coord_of_stage hpt]
  rw [stage_succ_of_stage hps] at hqs
  rw [stage_succ_of_stage hpt] at hqt
  obtain ⟨hs1, -, hqs'⟩ := step_eq_some_iff.mp hqs
  obtain ⟨ht1, -, hqt'⟩ := step_eq_some_iff.mp hqt
  have hs2 : S.nxt s p = q.1 := by rw [hqs']
  have ht2 : S.nxt t p = q.1 := by rw [hqt']
  rw [val_of_notMem hs1, val_of_notMem ht1, hs2, ht2, trunc_eq_of_trunc_eq hD hqD]

/-- **U5.2, the coordinate `i*`** (GF6 §3.12): if both recursions are in the same state `p` with
`ν ≤ D` at stage `j`, but not in a common state `≤ D` at stage `j + 1`, then
`Φ(s)(j) < Φ(t)(j)`. -/
theorem coord_lt_of_agree {s t : Node.{u} β} (hs : s ∈ T) (ht : t ∈ T) {D : Omega1.{u}}
    (hD : s.trunc D = t.trunc D) (hDs : D ≤ s.len) (hDt : D < t.len)
    (hkey : ∀ s' t' : Node.{u} β, s' ≤ s → t' ≤ t → D < t'.len → (D < s'.len ∨ s' = s) →
      toEndExtensionLex s' < toEndExtensionLex t')
    {j : ℕ} {p : Omega1.{u} × Bool} (hps : S.stage s j = some p) (hpt : S.stage t j = some p)
    (hnot : ¬ ∃ q : Omega1.{u} × Bool, S.stage s (j + 1) = some q ∧ S.stage t (j + 1) = some q ∧
      q.1 ≤ D) :
    S.coord s j < S.coord t j := by
  rw [coord_of_stage hps, coord_of_stage hpt]
  have hinvs := S.stage_inv hs hps
  have hinvt := S.stage_inv ht hpt
  -- every exit is above `D`
  have hgs : s ∉ S.W p.2 p.1 → D < S.nxt s p := by
    intro hsW
    by_contra hle
    push Not at hle
    obtain ⟨h1, h2⟩ := step_eq_of_exit hs hinvs.2 hsW hD hle hDs hDt.le
    exact hnot ⟨_, (stage_succ_of_stage hps).trans h1,
      (stage_succ_of_stage hpt).trans (h2.trans h1), hle⟩
  have hgt : t ∉ S.W p.2 p.1 → D < S.nxt t p := by
    intro htW
    by_contra hle
    push Not at hle
    obtain ⟨h1, h2⟩ := step_eq_of_exit ht hinvt.2 htW hD.symm hle hDt.le hDs
    exact hnot ⟨_, (stage_succ_of_stage hps).trans (h2.trans h1),
      (stage_succ_of_stage hpt).trans h1, hle⟩
  -- `a(s) <_lex a(t)` by `KEY`
  have hlex : toEndExtensionLex (S.val s p) < toEndExtensionLex (S.val t p) := by
    refine hkey _ _ (val_le s p) (val_le t p) ?_ ?_
    · by_cases htW : t ∈ S.W p.2 p.1
      · rw [val_of_mem htW]
        exact hDt
      · rw [val_of_notMem htW, Node.len_trunc]
        exact lt_min (hgt htW) hDt
    · by_cases hsW : s ∈ S.W p.2 p.1
      · exact Or.inr (val_of_mem hsW)
      · rw [val_of_notMem hsW]
        rcases hDs.lt_or_eq with hlt | heq
        · rw [Node.len_trunc]
          exact Or.inl (lt_min (hgs hsW) hlt)
        · refine Or.inr (Node.trunc_of_len_le ?_)
          rw [← heq]
          exact (hgs hsW).le
  exact S.strictMono p.2 p.1 ⟨_, hinvs.2⟩ _ (val_mem_hatW hs hinvs.2) _
    (val_mem_hatW ht hinvt.2) hlex

/-- **U5.2** (GF6 §3.12): if `s <_lex t` in `T`, then `Φ(s)` and `Φ(t)` agree below some `i` and
`Φ(s)(i) < Φ(t)(i)`. The index `i = i*` is the last stage at which both recursions are in a common
state with `ν ≤ D`; it exists since the recursion of `s` stops (U5.1). -/
theorem exists_coord_lt {s t : Node.{u} β} (hs : s ∈ T) (ht : t ∈ T)
    (hst : toEndExtensionLex s < toEndExtensionLex t) :
    ∃ i, (∀ j < i, S.coord s j = S.coord t j) ∧ S.coord s i < S.coord t i := by
  obtain ⟨D, hD, hDs, hDt, hkey⟩ := exists_split hst
  obtain ⟨N, hN⟩ := S.exists_stage_eq_none hs
  suffices h : ∀ m j, j + m = N →
      (∃ p : Omega1.{u} × Bool, S.stage s j = some p ∧ S.stage t j = some p ∧ p.1 ≤ D) →
      (∀ j' < j, S.coord s j' = S.coord t j') →
      ∃ i, (∀ j < i, S.coord s j = S.coord t j) ∧ S.coord s i < S.coord t i from
    h N 0 (zero_add N) ⟨(⊥, S.sign₀), rfl, rfl, bot_le⟩ fun j' hj' ↦
      absurd hj' (Nat.not_lt_zero _)
  intro m
  induction m with
  | zero =>
    rintro j hj ⟨p, hps, -, -⟩ -
    obtain rfl : j = N := hj
    rw [hN] at hps
    exact absurd hps (by simp)
  | succ m ih =>
    rintro j hj ⟨p, hps, hpt, -⟩ hagree
    by_cases hQ : ∃ q : Omega1.{u} × Bool, S.stage s (j + 1) = some q ∧
        S.stage t (j + 1) = some q ∧ q.1 ≤ D
    · obtain ⟨q, hqs, hqt, hqD⟩ := hQ
      refine ih (j + 1) (by omega) ⟨q, hqs, hqt, hqD⟩ fun j' hj' ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
      · exact hagree j' hlt
      · exact coord_eq_of_agree hD hps hpt hqs hqt hqD
    · exact ⟨j, hagree, coord_lt_of_agree hs ht hD hDs hDt hkey hps hpt hQ⟩

variable (S) in
/-- **Theorem U5** (GF6 §1.3, §3.12, §5.1): `Φ : (T, <_lex) → η_C` is strictly increasing. -/
theorem phiMap_strictMono : StrictMono S.phiMap := fun x y hxy ↦
  MooreEta.lt_iff.mpr (exists_coord_lt x.node_mem y.node_mem hxy)

variable (S) in
/-- **Theorem U5** as an order embedding `(T, <_lex) ↪o η_C`. -/
noncomputable def phiMapEmb : toLexSet T ↪o MooreEta C :=
  OrderEmbedding.ofStrictMono S.phiMap S.phiMap_strictMono

end SignedCover

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
