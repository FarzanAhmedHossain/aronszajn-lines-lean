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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Closure

/-!
# The signed cover (U4) and the recursion of U5 with the strict stop rule (GF6 §3.12)

`SignedCover T C` packages the output of Construction U4: a club `E`, closed lower sets
`W σ δ = W^σ_δ` (`σ : Bool`, `true` is `+` and `false` is `−`) with the strict cover property
(COV) and (COV0), and maps `f σ δ` that are lex-increasing on `Ŵ^σ_δ = hatW T E (W σ δ)` into
`ζ_C = MooreZeta C`. From such data alone (ZFC) we define, for each node `t`, the stages
`(ν_i, σ_i)` of U5 (`SignedCover.stage`), the values `a_i(t)` (`SignedCover.val`) and the
coordinates `Φ(t)(i)` (`SignedCover.coord`).

* (S1)–(S4) (`SignedCover.step`): stop if `t ∈ W_i` or if `len t < ν′ = next(γ_{W_i}(t))` (the
  **strict** stop rule (S3)); otherwise move to `ν′` and flip the sign iff `t ↾ ν′ ∈ W^{−σ_i}_{ν′}`.
* The invariant `ν_i ≤ len t`, `t ↾ ν_i ∈ W_i` (`SignedCover.stage_inv`), the monotonicity of the
  `ν_i` and **U5.1 termination** (`SignedCover.exists_stage_eq_none`): this is where the strict form
  `ξ < len t` of (COV) is used.
* `a_i(t) ∈ Ŵ_i` (`SignedCover.val_mem_hatW`).
* `Φ : (T, <_lex) → η_C` (`SignedCover.phiMap`). Order preservation (U5.2) is in
  `Univ/Universality/Order.lean`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Universality

/-- **The signed cover** (GF6 §3.12, Construction U4; §5.1 `SignedCover`), the data that U5 needs.
`W σ δ` is `W^σ_δ` (`σ = true` is `+`, `σ = false` is `−`), and `f σ δ` is `ι_σ ∘ f^σ_δ`.

* `cover` is (COV) in the strict form given by K6: a node `t` of length in `E` lies in `W^σ_δ` for
  one sign `σ` and all `δ ≥ ξ`, for some `ξ < len t` (in U4, `t ∈ U_ξ ⊆ W^{σ_ξ}_δ`).
* `cover₀` is (COV0): the root lies in `W^{σ_0}_0`.
* `strictMono`: `f σ δ` is lex-increasing on `Ŵ^σ_δ` whenever `W^σ_δ ≠ ∅`. -/
structure SignedCover {β : Type} [LinearOrder β] (T : Set (Node.{u} β)) (C : Type u)
    [LinearOrder C] where
  /-- `T` is downward closed (it is an A-tree in U4). -/
  isLowerSet_tree : IsLowerSet T
  /-- The club `E` of K6. -/
  E : Set Omega1.{u}
  /-- `E` is a club. -/
  isClub : IsClub E
  /-- `W σ δ = W^σ_δ`. -/
  W : Bool → Omega1.{u} → Set (Node.{u} β)
  /-- Each `W^σ_δ` is downward closed. -/
  isLowerSet_W : ∀ σ δ, IsLowerSet (W σ δ)
  /-- Each `W^σ_δ` is closed (`cl (W^σ_δ) = W^σ_δ`, GF6 §3.12 U4 via §3.10 (ii)). -/
  cl_W_subset : ∀ σ δ, cl T (W σ δ) ⊆ W σ δ
  /-- (COV), strict form: a node `t` of length in `E` lies in `W^σ_δ` for one sign `σ` and all
  `δ ≥ ξ`, for some `ξ < len t`. -/
  cover : ∀ t ∈ T, t.len ∈ E → ∃ ξ < t.len, ∃ σ, ∀ δ, ξ ≤ δ → t ∈ W σ δ
  /-- The sign `σ_0` of `U_0`. -/
  sign₀ : Bool
  /-- (COV0): the root lies in `W^{σ_0}_0`. -/
  cover₀ : ∀ t ∈ T, t.len = ⊥ → t ∈ W sign₀ ⊥
  /-- `f σ δ = ι_σ ∘ f^σ_δ`. -/
  f : Bool → Omega1.{u} → Node.{u} β → MooreZeta C
  /-- `f σ δ` is lex-increasing on `Ŵ^σ_δ` when `W^σ_δ ≠ ∅` (GF6 §3.12 U4, via §3.10 (iii)). -/
  strictMono : ∀ σ δ, (W σ δ).Nonempty → ∀ s ∈ hatW T E (W σ δ), ∀ t ∈ hatW T E (W σ δ),
    toEndExtensionLex s < toEndExtensionLex t → f σ δ s < f σ δ t

namespace SignedCover

variable {β : Type} [LinearOrder β] {T : Set (Node.{u} β)} {C : Type u} [LinearOrder C]
  (S : SignedCover T C)

/-! ### The recursion (S1)–(S4) -/

/-- `ν′ = next(γ_{W_p}(t))` at the state `p = (ν, σ)` (GF6 §3.12 (S2)). -/
noncomputable def nxt (t : Node.{u} β) (p : Omega1.{u} × Bool) : Omega1.{u} :=
  nextE S.E (exitLevel (S.W p.2 p.1) t)

open Classical in
/-- The sign rule of (S4): `σ_{i+1} = −σ_i` iff `t ↾ ν′ ∈ W^{−σ_i}_{ν′}`. -/
noncomputable def nextSign (t : Node.{u} β) (p : Omega1.{u} × Bool) : Bool :=
  if t.trunc (S.nxt t p) ∈ S.W (!p.2) (S.nxt t p) then !p.2 else p.2

open Classical in
/-- One step of U5 (GF6 §3.12): stop (`none`) under (S1) `t ∈ W_p` or under the **strict** stop
rule (S3) `len t < ν′`; otherwise (S4) move to `(ν′, σ′)`. -/
noncomputable def step (t : Node.{u} β) (p : Omega1.{u} × Bool) : Option (Omega1.{u} × Bool) :=
  if t ∈ S.W p.2 p.1 ∨ t.len < S.nxt t p then none else some (S.nxt t p, S.nextSign t p)

/-- The stages `(ν_i, σ_i)` of U5 (GF6 §3.12), `none` after the recursion has stopped. Stage `0`
is `(0, σ_0)`. -/
noncomputable def stage (t : Node.{u} β) : ℕ → Option (Omega1.{u} × Bool)
  | 0 => some (⊥, S.sign₀)
  | n + 1 => (stage t n).bind (S.step t)

open Classical in
/-- The value `a_i(t)` at the state `p` (GF6 §3.12): `t` under (S1), and `t ↾ ν′` otherwise (under
(S3) this is `t` again, since `len t < ν′`). -/
noncomputable def val (t : Node.{u} β) (p : Omega1.{u} × Bool) : Node.{u} β :=
  if t ∈ S.W p.2 p.1 then t else t.trunc (S.nxt t p)

/-- The coordinates `Φ(t)(i) = ι_{σ_i}(f^{σ_i}_{ν_i}(a_i(t)))` for `i < k`, and `0` for `i ≥ k`
(GF6 §3.12, "Values"). -/
noncomputable def coord (t : Node.{u} β) (n : ℕ) : MooreZeta C :=
  (S.stage t n).elim (MooreZeta.zero C) fun p ↦ S.f p.2 p.1 (S.val t p)

variable {S}

theorem step_eq_some_iff {t : Node.{u} β} {p q : Omega1.{u} × Bool} :
    S.step t p = some q ↔
      t ∉ S.W p.2 p.1 ∧ S.nxt t p ≤ t.len ∧ q = (S.nxt t p, S.nextSign t p) := by
  unfold step
  by_cases h : t ∈ S.W p.2 p.1 ∨ t.len < S.nxt t p
  · rw [ite_eq_left h]
    constructor
    · intro h'
      simp at h'
    · rintro ⟨h1, h2, -⟩
      rcases h with h | h
      · exact absurd h h1
      · exact absurd h (not_lt.mpr h2)
  · rw [ite_eq_right h]
    push Not at h
    constructor
    · intro h'
      exact ⟨h.1, h.2, (Option.some.inj h').symm⟩
    · rintro ⟨-, -, rfl⟩
      rfl

theorem stage_zero (t : Node.{u} β) : S.stage t 0 = some (⊥, S.sign₀) :=
  rfl

theorem stage_succ (t : Node.{u} β) (n : ℕ) : S.stage t (n + 1) = (S.stage t n).bind (S.step t) :=
  rfl

theorem stage_succ_of_stage {t : Node.{u} β} {n : ℕ} {p : Omega1.{u} × Bool}
    (h : S.stage t n = some p) : S.stage t (n + 1) = S.step t p := by
  rw [stage_succ, h, Option.bind_some]

/-- Once the recursion has stopped it stays stopped. -/
theorem stage_eq_none_of_le {t : Node.{u} β} {n m : ℕ} (h : S.stage t n = none) (hnm : n ≤ m) :
    S.stage t m = none := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [stage_succ, ih, Option.bind_none]

theorem coord_of_stage {t : Node.{u} β} {n : ℕ} {p : Omega1.{u} × Bool}
    (h : S.stage t n = some p) : S.coord t n = S.f p.2 p.1 (S.val t p) := by
  unfold coord
  rw [h]
  rfl

theorem coord_of_stage_eq_none {t : Node.{u} β} {n : ℕ} (h : S.stage t n = none) :
    S.coord t n = MooreZeta.zero C := by
  unfold coord
  rw [h]
  rfl

theorem val_of_mem {t : Node.{u} β} {p : Omega1.{u} × Bool} (h : t ∈ S.W p.2 p.1) :
    S.val t p = t := by
  unfold val
  rw [ite_eq_left h]

theorem val_of_notMem {t : Node.{u} β} {p : Omega1.{u} × Bool} (h : t ∉ S.W p.2 p.1) :
    S.val t p = t.trunc (S.nxt t p) := by
  unfold val
  rw [ite_eq_right h]

theorem val_le (t : Node.{u} β) (p : Omega1.{u} × Bool) : S.val t p ≤ t := by
  by_cases h : t ∈ S.W p.2 p.1
  · rw [val_of_mem h]
  · rw [val_of_notMem h]
    exact Node.trunc_le t _

/-! ### Exits, the invariant and monotonicity -/

/-- The exit level `γ_{W_p}(t)` exists (GF6 §3.10) when `t ↾ ν ∈ W_p` and `t ∉ W_p`. -/
theorem exists_succ_eq {t : Node.{u} β} (ht : t ∈ T) {p : Omega1.{u} × Bool}
    (hinv : t.trunc p.1 ∈ S.W p.2 p.1) (hW : t ∉ S.W p.2 p.1) :
    ∃ γ, succ γ = exitStart (S.W p.2 p.1) t :=
  exists_succ_eq_exitStart S.isLowerSet_tree ht (S.cl_W_subset _ _)
    (S.isLowerSet_W _ _ (Node.trunc_mono t bot_le) hinv) hW

/-- `γ_i + 1 ≤ ν′`. -/
theorem succ_exitLevel_le_nxt (t : Node.{u} β) (p : Omega1.{u} × Bool) :
    succ (exitLevel (S.W p.2 p.1) t) ≤ S.nxt t p :=
  succ_le_of_lt (lt_nextE S.isClub.isCofinal _)

/-- `t ↾ ν′ ∉ W_p` (GF6 §3.12, "`a_i(t) ∈ Ŵ_i`", case (S4)). -/
theorem trunc_nxt_notMem {t : Node.{u} β} (ht : t ∈ T) {p : Omega1.{u} × Bool}
    (hinv : t.trunc p.1 ∈ S.W p.2 p.1) (hW : t ∉ S.W p.2 p.1) :
    t.trunc (S.nxt t p) ∉ S.W p.2 p.1 := fun h ↦
  trunc_succ_exitLevel_notMem (S.exists_succ_eq ht hinv hW) hW
    (S.isLowerSet_W _ _ (Node.trunc_mono t (S.succ_exitLevel_le_nxt t p)) h)

/-- `ν_i ≤ γ_i < ν′`: the `ν_i` are strictly increasing (GF6 §3.12 U5.1). -/
theorem lt_nxt {t : Node.{u} β} (ht : t ∈ T) {p : Omega1.{u} × Bool}
    (hinv : t.trunc p.1 ∈ S.W p.2 p.1) (hW : t ∉ S.W p.2 p.1) : p.1 < S.nxt t p :=
  (le_exitLevel_of_trunc_mem (S.isLowerSet_W _ _) (S.exists_succ_eq ht hinv hW) hW hinv).trans_lt
    (lt_nextE S.isClub.isCofinal _)

/-- The invariant after a step of type (S4), from (COV): `t ↾ ν′ ∈ W^{σ′}_{ν′}`. -/
theorem trunc_nxt_mem {t : Node.{u} β} (ht : t ∈ T) {p : Omega1.{u} × Bool}
    (hle : S.nxt t p ≤ t.len) : t.trunc (S.nxt t p) ∈ S.W (S.nextSign t p) (S.nxt t p) := by
  obtain ⟨ξ, hξ, σ, hσ⟩ := S.cover (t.trunc (S.nxt t p))
    (S.isLowerSet_tree (Node.trunc_le _ _) ht)
    (by rw [Node.len_trunc_of_le hle]; exact nextE_mem S.isClub.isCofinal _)
  rw [Node.len_trunc_of_le hle] at hξ
  have hmem := hσ _ hξ.le
  unfold nextSign
  split_ifs with h
  · exact h
  · by_cases hσp : σ = p.2
    · rw [← hσp]
      exact hmem
    · rw [Bool.eq_not_iff.mpr hσp] at hmem
      exact absurd hmem h

/-- **The invariant of U5** (GF6 §3.12): at every stage, `ν_i ≤ len t` and `t ↾ ν_i ∈ W_i`. -/
theorem stage_inv {t : Node.{u} β} (ht : t ∈ T) :
    ∀ {n : ℕ} {p : Omega1.{u} × Bool}, S.stage t n = some p →
      p.1 ≤ t.len ∧ t.trunc p.1 ∈ S.W p.2 p.1
  | 0, p, h => by
    obtain rfl : (⊥, S.sign₀) = p := Option.some.inj h
    exact ⟨bot_le, S.cover₀ _ (S.isLowerSet_tree (Node.trunc_le t ⊥) ht)
      (Node.len_trunc_of_le bot_le)⟩
  | n + 1, q, h => by
    obtain ⟨p, -, hq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, hle, rfl⟩ := step_eq_some_iff.mp hq
    exact ⟨hle, S.trunc_nxt_mem ht hle⟩

/-- `a_i(t) ∈ Ŵ_i` (GF6 §3.12): under (S1) `a_i(t) = t ∈ W_i`; otherwise `a_i(t) = t ↾ ν′ ∉ W_i`,
`γ_{W_i}(t ↾ ν′) = γ_i` and `len (t ↾ ν′) ≤ ν′ = next(γ_i)`. -/
theorem val_mem_hatW {t : Node.{u} β} (ht : t ∈ T) {p : Omega1.{u} × Bool}
    (hinv : t.trunc p.1 ∈ S.W p.2 p.1) : S.val t p ∈ hatW T S.E (S.W p.2 p.1) := by
  by_cases hW : t ∈ S.W p.2 p.1
  · rw [val_of_mem hW]
    exact subset_hatW _ _ _ hW
  · rw [val_of_notMem hW]
    have hnot := S.trunc_nxt_notMem ht hinv hW
    refine Or.inr ⟨S.isLowerSet_tree (Node.trunc_le _ _) ht, hnot, ?_⟩
    rw [exitLevel_eq_of_le (S.isLowerSet_W _ _) (Node.trunc_le t _) hnot]
    exact Node.len_trunc_le _ _

/-! ### U5.1: termination -/

/-- **U5.1** (GF6 §3.12): for `t ∈ T` the recursion stops. If the stages never stopped, then
`ν_ω = sup ν_i ∈ E` and `ν_ω ≤ len t`, so by (COV) in its strict form `t ↾ ν_ω` lies in `W^{σ′}_δ`
for all `δ ≥ ξ′`, where `ξ′ < ν_ω`. Past `ξ′`, `σ_m = σ′` contradicts the exit at stage `m`, and
`σ_m ≠ σ′` forces `σ_{m+1} = σ′` by the sign rule. -/
theorem exists_stage_eq_none {t : Node.{u} β} (ht : t ∈ T) : ∃ n, S.stage t n = none := by
  by_contra hcon
  push Not at hcon
  choose p hp using fun n ↦ Option.ne_none_iff_exists'.mp (hcon n)
  have hspec : ∀ n, t ∉ S.W (p n).2 (p n).1 ∧ S.nxt t (p n) ≤ t.len ∧
      p (n + 1) = (S.nxt t (p n), S.nextSign t (p n)) := fun n ↦
    step_eq_some_iff.mp ((stage_succ_of_stage (hp n)).symm.trans (hp (n + 1)))
  have hinv := fun n ↦ S.stage_inv ht (hp n)
  have hlt : ∀ n, (p n).1 < (p (n + 1)).1 := fun n ↦ by
    rw [(hspec n).2.2]
    exact S.lt_nxt ht (hinv n).2 (hspec n).1
  have hE : ∀ n, (p (n + 1)).1 ∈ S.E := fun n ↦ by
    rw [(hspec n).2.2]
    exact nextE_mem S.isClub.isCofinal _
  -- `ν_ω`
  let a : ℕ → Omega1.{u} := fun n ↦ (p (n + 1)).1
  have hνE : (⨆ n, a n) ∈ S.E :=
    S.isClub.dirSupClosed (range_subset_iff.mpr hE) (range_nonempty a)
      (DirectedOn.of_linearOrder _) (isLUB_ciSup (Omega1.bddAbove_range_nat a))
  have hνle : (⨆ n, a n) ≤ t.len := ciSup_le fun n ↦ (hinv (n + 1)).1
  obtain ⟨ξ', hξ', σ', hcov⟩ := S.cover (t.trunc (⨆ n, a n))
    (S.isLowerSet_tree (Node.trunc_le _ _) ht) (by rw [Node.len_trunc_of_le hνle]; exact hνE)
  rw [Node.len_trunc_of_le hνle] at hξ'
  obtain ⟨j, hj⟩ := Omega1.exists_lt_of_lt_iSup hξ'
  have hmemω : ∀ m δ, ξ' ≤ δ → t.trunc (p (m + 1)).1 ∈ S.W σ' δ := fun m δ hδ ↦
    S.isLowerSet_W σ' δ (Node.trunc_mono t (Omega1.le_iSup a m)) (hcov δ hδ)
  -- past `ξ′`, the sign is never `σ′` ...
  have hA : ∀ m, ξ' ≤ (p m).1 → (p m).2 ≠ σ' := by
    intro m hm heq
    have h1 := hmemω m (p m).1 hm
    rw [← heq] at h1
    refine S.trunc_nxt_notMem ht (hinv m).2 (hspec m).1 ?_
    rw [(hspec m).2.2] at h1
    exact h1
  -- ... but the sign rule switches to `σ′`
  have hB : ∀ m, ξ' ≤ (p m).1 → (p (m + 1)).2 = σ' := by
    intro m hm
    have h1 := hmemω m (p (m + 1)).1 (hm.trans (hlt m).le)
    have hσ' : σ' = !(p m).2 := Bool.eq_not_iff.mpr (Ne.symm (hA m hm))
    rw [(hspec m).2.2] at h1 ⊢
    dsimp only at h1 ⊢
    unfold nextSign
    rw [← hσ', ite_eq_left h1]
  exact hA (j + 2) (hj.le.trans (hlt (j + 1)).le) (hB (j + 1) hj.le)

/-- `Φ(t)` is eventually `0` (GF6 §3.12, "So `Φ(t) ∈ MooreEta C`"). -/
theorem exists_coord_eq_zero {t : Node.{u} β} (ht : t ∈ T) :
    ∃ N, ∀ n, N ≤ n → S.coord t n = MooreZeta.zero C := by
  obtain ⟨N, hN⟩ := S.exists_stage_eq_none ht
  exact ⟨N, fun n hn ↦ coord_of_stage_eq_none (stage_eq_none_of_le hN hn)⟩

variable (S) in
/-- **The map `Φ : (T, <_lex) → η_C`** of U5 (GF6 §3.12, §5.1 `phiMap`). -/
noncomputable def phiMap (x : toLexSet T) : MooreEta C :=
  ⟨toLex (S.coord x.node), S.exists_coord_eq_zero x.node_mem⟩

end SignedCover

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
