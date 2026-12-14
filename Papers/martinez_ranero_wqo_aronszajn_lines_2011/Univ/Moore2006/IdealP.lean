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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.TreeOps

/-!
# G1b Steps 2–6: T-models, the ideal `I_P(T)` and [M06] Props 5.8–5.11

Here [M06] is Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. 163
(2006), §5.

* `TModel T c`: the **T-model** of G1b §1.4 (Lean form §5.2). It is what [M06] 5.8–5.17 use of a
  countable `P ≺ H(ℵ₂)` with `T ∈ P`: `δ = P ∩ ω₁`, `sets` = the sets of nodes lying in `P`, and the
  axioms (C0), (C2)–(C7). Axiom (C1), "the nodes of `P` are exactly the nodes of `T` of height
  `< δ`", is built in: every node-level statement is phrased with `len < δ`. G1b Lemma 0 (every
  such `P` is a T-model) is `THull.toTModel` (`Univ/Moore2006/Hull.lean`) modulo the elementarity
  facts (E1)–(E3), which are provided by the carrier (`Univ/Carrier/`).
* `IdealP M`: `I_P(T)` ([M06] Def 5.7), read for a T-model; `mem_IdealP_iff'`: by 5.11 the
  uncountability clause of Def 5.7 is automatic.
* `prop_5_11` (Step 2), `prop_5_8` (Step 3), `key_meet_spec` (Step 4, the **Key Lemma**),
  `prop_5_9` (Step 5), `prop_5_10_subset`, `prop_5_10_bounded`, `prop_5_10_union`,
  `prop_5_10_proper` (Step 6, (a)–(d)), `prop_5_10` (all clauses), `prop_5_10_biUnion` (finite
  unions), and the packaging `idealP : Order.Ideal (Set Omega1)` with `IsProper`.

The specializing map `c` ((H5)) enters only through (C4) and the Key Lemma, hence only in 5.9 and
5.10(c) (G1b §1.4 table).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set

/-! ### The cone and the meet-specialization sets -/

/-- `cone(v) = {s ∈ T : v ≤ s}` (G1b §1.1). -/
def cone (T : Set (Node.{u} Bool)) (v : Node.{u} Bool) : Set (Node.{u} Bool) :=
  {s ∈ T | v ≤ s}

theorem mem_cone {T : Set (Node.{u} Bool)} {v s : Node.{u} Bool} : s ∈ cone T v ↔ s ∈ T ∧ v ≤ s :=
  Iff.rfl

/-- `M_c(Z₀,Z₁,n) = {s ∈ Z₀ : ∃ b ∈ Z₁, c(s ⊓ b) = n}` (G1b §1.2). -/
def meetSpec (c : Node.{u} Bool → ℕ) (Z₀ Z₁ : Set (Node.{u} Bool)) (n : ℕ) :
    Set (Node.{u} Bool) :=
  {s ∈ Z₀ | ∃ b ∈ Z₁, c (Node.meet s b) = n}

theorem mem_meetSpec {c : Node.{u} Bool → ℕ} {Z₀ Z₁ : Set (Node.{u} Bool)} {n : ℕ}
    {s : Node.{u} Bool} : s ∈ meetSpec c Z₀ Z₁ n ↔ s ∈ Z₀ ∧ ∃ b ∈ Z₁, c (Node.meet s b) = n :=
  Iff.rfl

/-! ### T-models -/

/-- A **T-model for `c`** (G1b §1.4, Lean form §5.2): a countable `P` with `δ = P ∩ ω₁`, given by
`δ` and by `sets`, the sets of nodes lying in `P`. Axiom (C1), `P ∩ T = T_{<δ}`, is built in: the
nodes of `P` are the nodes of `T` of length `< δ`, so the node conditions below are phrased with
`len < δ`. G1b Lemma 0 derives these axioms for every countable `P ≺ H(ℵ₂)` with `T, c ∈ P`
(`THull.toTModel`, modulo elementarity). The map `c` enters only through (C4). -/
structure TModel (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ) : Type u where
  /-- `δ = P ∩ ω₁`. -/
  δ : Omega1.{u}
  /-- The sets of nodes lying in `P` (G1b §1.4: "`Z ∈ P`"). -/
  sets : Set (Set (Node.{u} Bool))
  /-- (C0): `δ` is a nonzero limit ordinal. -/
  isSuccLimit_δ : Order.IsSuccLimit δ
  /-- (C2): `cone(v) ∈ P` for `v ∈ T_{<δ}`. -/
  cone_mem : ∀ v ∈ T, v.len < δ → cone T v ∈ sets
  /-- (C3): `σ_ξ[Z] ∈ P` for `Z ∈ P`, `Z ⊆ T` and `ξ < δ`. -/
  flip_mem : ∀ Z ∈ sets, Z ⊆ T → ∀ ξ < δ, Node.flip ξ '' Z ∈ sets
  /-- (C4): `M_c(Z₀,Z₁,n) ∈ P` for `Z₀, Z₁ ∈ P` subsets of `T`. -/
  meetSpec_mem : ∀ Z₀ ∈ sets, ∀ Z₁ ∈ sets, Z₀ ⊆ T → Z₁ ⊆ T → ∀ n : ℕ, meetSpec c Z₀ Z₁ n ∈ sets
  /-- (C5): an uncountable `Z ⊆ T` in `P` has two distinct nodes of the same height `< δ` in
  `↓Z`. -/
  split : ∀ Z ∈ sets, Z ⊆ T → ¬ Z.Countable →
    ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len ∧ v.len < δ
  /-- (C6): the heights of a countable `Z ⊆ T` in `P` are bounded below `δ`. -/
  bound : ∀ Z ∈ sets, Z ⊆ T → Z.Countable → ∃ γ < δ, ∀ s ∈ Z, s.len < γ
  /-- (C7) (appendix, Lemma L): if `Z ∈ P` meets `cone(v)` with `v ∈ T_{<δ}`, then it meets it
  inside `T_{<δ}`. -/
  above : ∀ Z ∈ sets, Z ⊆ T → ∀ v ∈ T, v.len < δ → (∃ s ∈ Z, v ≤ s) →
    ∃ s ∈ Z, s.len < δ ∧ v ≤ s

namespace TModel

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}

theorem bot_lt_δ (M : TModel T c) : ⊥ < M.δ :=
  M.isSuccLimit_δ.bot_lt

end TModel

/-- `I_P(T)` ([M06] Def 5.7, read for a T-model; G1b §1.4, §5.2): the `I ⊆ ω₁` for which some
uncountable `Z ⊆ T` in `P` and some `t ∈ ↓Z` of height `δ` have `Δ(Z,t) ∩ I = ∅`. Such a pair
`(Z,t)` is a *witness* for `I`. -/
def IdealP {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} (M : TModel T c) :
    Set (Set Omega1.{u}) :=
  {I | ∃ Z ∈ M.sets, Z ⊆ T ∧ ¬ Z.Countable ∧
    ∃ t ∈ T, t.len = M.δ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I}

section Props

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}

/-! ### Step 2: Prop 5.11 -/

/-- **[M06] Prop 5.11** (G1b Step 2): if `Z ⊆ T` lies in `P` and some `t` of height `δ` lies in
`↓Z`, then `Z` is uncountable. Uses (C6) only. -/
theorem prop_5_11 (M : TModel T c) {Z : Set (Node.{u} Bool)} {t : Node.{u} Bool}
    (hZ : Z ∈ M.sets) (hZT : Z ⊆ T) (ht : t.len = M.δ) (htZ : t ∈ lowerClosure Z) :
    ¬ Z.Countable := by
  intro hcount
  obtain ⟨γ, hγ, hbound⟩ := M.bound Z hZ hZT hcount
  obtain ⟨s, hs, hts⟩ := htZ
  have hδs : M.δ ≤ s.len := ht ▸ Univ.Node.len_le_of_le hts
  exact absurd ((hγ.trans_le hδs).trans (hbound s hs)) (lt_irrefl _)

/-- The definition of `I_P(T)` ([M06] Def 5.7), unfolded. -/
theorem mem_IdealP_iff (M : TModel T c) {I : Set Omega1.{u}} :
    I ∈ IdealP M ↔ ∃ Z ∈ M.sets, Z ⊆ T ∧ ¬ Z.Countable ∧
      ∃ t ∈ T, t.len = M.δ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I :=
  Iff.rfl

/-- By Prop 5.11 the uncountability clause of [M06] Def 5.7 is automatic (G1b §1.3): `I ∈ I_P(T)`
iff some `Z ⊆ T` in `P` and some `t ∈ ↓Z` of height `δ` have `Δ(Z,t) ∩ I = ∅`. -/
theorem mem_IdealP_iff' (M : TModel T c) {I : Set Omega1.{u}} :
    I ∈ IdealP M ↔ ∃ Z ∈ M.sets, Z ⊆ T ∧
      ∃ t ∈ T, t.len = M.δ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I :=
  ⟨fun ⟨Z, hZ, hZT, _, t, htT, ht, htZ, hdisj⟩ ↦ ⟨Z, hZ, hZT, t, htT, ht, htZ, hdisj⟩,
    fun ⟨Z, hZ, hZT, t, htT, ht, htZ, hdisj⟩ ↦
      ⟨Z, hZ, hZT, prop_5_11 M hZ hZT ht htZ, t, htT, ht, htZ, hdisj⟩⟩

/-! ### Step 3: Prop 5.8 -/

/-- The induction behind **[M06] Prop 5.8** (G1b Step 3): flipping the finitely many coordinates of
`F = diff(t₁,t)` one at a time ((C3), (H4)) moves a witness at `t₁` to one at `t`, with the same
`Δ`-set. This realises `σ_F` without a separate finite-flip operator (G1b §5.6). -/
theorem exists_flip_transfer (hT : IsStandingTree T) (M : TModel T c) {t : Node.{u} Bool}
    (ht : t.len = M.δ) (F : Set Omega1.{u}) (hF : F.Finite) :
    ∀ (t₁ : Node.{u} Bool) (Z₁ : Set (Node.{u} Bool)), Z₁ ∈ M.sets → Z₁ ⊆ T →
      t₁ ∈ lowerClosure Z₁ → t₁.len = M.δ → Node.diff t₁ t = F →
      ∃ Z ∈ M.sets, Z ⊆ T ∧ t ∈ lowerClosure Z ∧ deltaSet Z t = deltaSet Z₁ t₁ := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro t₁ Z₁ hZ₁ hZ₁T ht₁Z hlen hdiff
    obtain rfl : t₁ = t := Node.eq_of_diff_eq_empty (hlen.trans ht.symm) hdiff
    exact ⟨Z₁, hZ₁, hZ₁T, ht₁Z, rfl⟩
  | @insert a F haF hF ih =>
    intro t₁ Z₁ hZ₁ hZ₁T ht₁Z hlen hdiff
    have ha : a ∈ Node.diff t₁ t := hdiff ▸ mem_insert a F
    have haδ : a < M.δ := hlen ▸ ha.1
    have hdiff' : Node.diff (Node.flip a t₁) t = F := by
      rw [Node.diff_flip_left_of_mem ha, hdiff]
      exact insert_sdiff_self_of_notMem haF
    obtain ⟨Z, hZ, hZT, htZ, hΔ⟩ := ih (Node.flip a t₁) (Node.flip a '' Z₁)
      (M.flip_mem Z₁ hZ₁ hZ₁T a haδ) (Node.image_flip_subset hT.flip_mem hZ₁T a)
      (Node.flip_mem_lowerClosure ht₁Z) hlen hdiff'
    exact ⟨Z, hZ, hZT, htZ, hΔ.trans (deltaSet_image_flip a Z₁ t₁)⟩

/-- **[M06] Prop 5.8** (G1b Step 3): if `I ∈ I_P(T)` and `t ∈ T` has height `δ`, then some `Z ⊆ T`
in `P` has `t ∈ ↓Z` and `Δ(Z,t) ∩ I = ∅`. Uses (H1), (H3), (H4) and (C3); `Z` is uncountable by
`prop_5_11`. -/
theorem prop_5_8 (hT : IsStandingTree T) (M : TModel T c) {I : Set Omega1.{u}}
    {t : Node.{u} Bool} (hI : I ∈ IdealP M) (htT : t ∈ T) (ht : t.len = M.δ) :
    ∃ Z ∈ M.sets, Z ⊆ T ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I := by
  obtain ⟨Z₁, hZ₁, hZ₁T, -, t₁, ht₁T, ht₁, ht₁Z, hdisj⟩ := hI
  obtain ⟨Z, hZ, hZT, htZ, hΔ⟩ := exists_flip_transfer hT M ht _ (hT.coherent ht₁T htT) t₁ Z₁
    hZ₁ hZ₁T ht₁Z ht₁ rfl
  exact ⟨Z, hZ, hZT, htZ, hΔ ▸ hdisj⟩

/-! ### Step 4: the Key Lemma -/

/-- **Key Lemma** (G1b Step 4; a localized Lipschitz property, no model involved): let `c` be a
specializing map for the lower set `T`, let `s, w ∈ T`, `t ≤ w` and `s ⊥ t`. If
`c(s ⊓ b) = c(w)`, then `b ⊥ t` and `Δ(b,t) = Δ(s,t)`. -/
theorem key_meet_spec (hT : IsLowerSet T) (hc : IsSpecializing T c) {s b t w : Node.{u} Bool}
    (hs : s ∈ T) (hw : w ∈ T) (htw : t ≤ w) (hst : IsTreeIncompatible s t)
    (hcw : c (Node.meet s b) = c w) :
    IsTreeIncompatible b t ∧ Node.delta b t = Node.delta s t := by
  have hmT : Node.meet s b ∈ T := Node.meet_mem hT hs b
  have hms : Node.meet s b ≤ s := Univ.Node.meet_le_left s b
  have hmb : Node.meet s b ≤ b := Univ.Node.meet_le_right s b
  by_cases hlen : (Node.meet s b).len ≤ Node.delta s t
  · -- Case `ht m ≤ α`: then `m < t ≤ w`, contradicting `c m = c w`.
    exfalso
    have hmt : Node.meet s b ≤ t :=
      calc Node.meet s b = s.trunc (Node.meet s b).len := (Univ.Node.eq_trunc_of_le hms).symm
        _ ≤ s.trunc (Node.delta s t) := Univ.Node.trunc_mono s hlen
        _ = t.trunc (Node.delta s t) := Node.trunc_delta_eq_trunc_delta hst
        _ ≤ t := Univ.Node.trunc_le t _
    have hne : Node.meet s b ≠ t := by
      intro h
      have := hlen.trans_lt (Node.delta_lt_len_right hst)
      rw [h] at this
      exact lt_irrefl _ this
    exact hc hmT hw ((lt_of_le_of_ne hmt hne).trans_le htw) hcw
  · -- Case `α < ht m`: `b` agrees with `s` up to and including `α`.
    rw [not_le] at hlen
    have heq := Node.diff_inter_Iio_eq_of_le hms hmb t
    have hαb : Node.delta s t ∈ Node.diff b t := by
      have : Node.delta s t ∈ Node.diff s t ∩ Iio (Node.meet s b).len :=
        ⟨Univ.Node.delta_mem_diff hst, hlen⟩
      rw [heq] at this
      exact this.1
    have hmin : Node.diff b t ∩ Iio (Node.delta s t) = ∅ := by
      refine eq_empty_of_forall_notMem fun ξ ⟨hξ, hξα⟩ ↦ ?_
      have h1 : ξ ∈ Node.diff b t ∩ Iio (Node.meet s b).len := ⟨hξ, hξα.trans hlen⟩
      rw [← heq] at h1
      have h2 : ξ ∈ Node.diff s t ∩ Iio (Node.delta s t) := ⟨h1.1, hξα⟩
      rw [Node.diff_inter_Iio_delta] at h2
      exact h2
    exact ⟨Node.isTreeIncompatible_of_mem_diff hαb, Node.delta_eq_of_mem_diff hαb hmin⟩

/-! ### Step 5: Prop 5.9 -/

/-- **[M06] Prop 5.9** (G1b Step 5): if `I ∈ I_P(T)`, `Z₀ ⊆ T` lies in `P` and `t ∈ ↓Z₀` has height
`δ`, then some `Z ⊆ Z₀` in `P` has `t ∈ ↓Z` and `Δ(Z,t) ∩ I = ∅`. The set is
`Z = M_c(Z₀, Z₁, c(s₀ ⊓ s₁))`, where `Z₁` comes from Prop 5.8; the Key Lemma gives
`Δ(Z,t) ⊆ Δ(Z₁,t)`. Uses (H1), (H3)–(H5), (C3) and (C4). -/
theorem prop_5_9 (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {I : Set Omega1.{u}} {Z₀ : Set (Node.{u} Bool)} {t : Node.{u} Bool} (hI : I ∈ IdealP M)
    (hZ₀ : Z₀ ∈ M.sets) (hZ₀T : Z₀ ⊆ T) (htT : t ∈ T) (ht : t.len = M.δ)
    (htZ₀ : t ∈ lowerClosure Z₀) :
    ∃ Z ∈ M.sets, Z ⊆ Z₀ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I := by
  obtain ⟨Z₁, hZ₁, hZ₁T, htZ₁, hdisj⟩ := prop_5_8 hT M hI htT ht
  obtain ⟨s₀, hs₀, hts₀⟩ := htZ₀
  obtain ⟨s₁, hs₁, hts₁⟩ := htZ₁
  have hwT : Node.meet s₀ s₁ ∈ T := Node.meet_mem hT.aTree.isLowerSet (hZ₀T hs₀) s₁
  have htw : t ≤ Node.meet s₀ s₁ := Node.le_meet hts₀ hts₁
  refine ⟨meetSpec c Z₀ Z₁ (c (Node.meet s₀ s₁)),
    M.meetSpec_mem Z₀ hZ₀ Z₁ hZ₁ hZ₀T hZ₁T _, fun s hs ↦ hs.1,
    ⟨s₀, ⟨hs₀, s₁, hs₁, rfl⟩, hts₀⟩, ?_⟩
  refine Disjoint.mono_left ?_ hdisj
  rintro _ ⟨s, ⟨hsZ₀, b, hb, hcb⟩, hst, rfl⟩
  obtain ⟨hbt, hΔ⟩ := key_meet_spec hT.aTree.isLowerSet hc (hZ₀T hsZ₀) hwT htw hst hcb
  exact ⟨b, hb, hbt, hΔ⟩

/-! ### Step 6: Prop 5.10 -/

/-- **[M06] Prop 5.10(a)** (G1b Step 6): `I_P(T)` is closed under subsets. -/
theorem prop_5_10_subset (M : TModel T c) {I J : Set Omega1.{u}} (hI : I ∈ IdealP M)
    (hJ : J ⊆ I) : J ∈ IdealP M := by
  obtain ⟨Z, hZ, hZT, hunc, t, htT, ht, htZ, hdisj⟩ := hI
  exact ⟨Z, hZ, hZT, hunc, t, htT, ht, htZ, hdisj.mono_right hJ⟩

/-- **[M06] Prop 5.10(b)** (G1b Step 6): if `I ∩ δ ⊆ β` for some `β < δ`, then `I ∈ I_P(T)`. The
witness is `(cone(t ↾ β), t)` for any `t ∈ T_δ`, so `Δ(Z,t) ⊆ [β,δ)`. Uses (H1), (H2), (C2) and
(C6). -/
theorem prop_5_10_bounded (hT : IsATree T) (M : TModel T c) {I : Set Omega1.{u}}
    {β : Omega1.{u}} (hβ : β < M.δ) (hIβ : ∀ α ∈ I, α < M.δ → α < β) : I ∈ IdealP M := by
  obtain ⟨t, htT, ht⟩ := hT.nonempty_level M.δ
  have hβt : β ≤ t.len := ht ▸ hβ.le
  have hvT : t.trunc β ∈ T := hT.trunc_mem htT β
  have hvlen : (t.trunc β).len = β := Univ.Node.len_trunc_of_le hβt
  have hZ : cone T (t.trunc β) ∈ M.sets := M.cone_mem _ hvT (by rw [hvlen]; exact hβ)
  have hZT : cone T (t.trunc β) ⊆ T := fun s hs ↦ hs.1
  have htZ : t ∈ lowerClosure (cone T (t.trunc β)) :=
    ⟨t, ⟨htT, Univ.Node.trunc_le t β⟩, le_rfl⟩
  refine ⟨cone T (t.trunc β), hZ, hZT, prop_5_11 M hZ hZT ht htZ, t, htT, ht, htZ, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s, ⟨-, hvs⟩, hst, rfl⟩ hI
  have h0 := Node.diff_inter_Iio_eq_empty_of_le hvs (Univ.Node.trunc_le t β)
  rw [hvlen] at h0
  have hge : β ≤ Node.delta s t := by
    by_contra hlt
    have hmem : Node.delta s t ∈ Node.diff s t ∩ Iio β :=
      ⟨Univ.Node.delta_mem_diff hst, not_le.mp hlt⟩
    rw [h0] at hmem
    exact hmem
  have hlt : Node.delta s t < M.δ := ht ▸ Node.delta_lt_len_right hst
  exact absurd (hIβ _ hI hlt) (not_lt.mpr hge)

/-- `∅ ∈ I_P(T)` (G1b Step 6(b) with `β = 0`). -/
theorem empty_mem_idealP (hT : IsATree T) (M : TModel T c) : (∅ : Set Omega1.{u}) ∈ IdealP M :=
  prop_5_10_bounded hT M M.bot_lt_δ fun _ h ↦ h.elim

/-- **[M06] Prop 5.10(c)** (G1b Step 6): `I_P(T)` is closed under finite (binary) unions. This is
the clause [KLMV] calls non-trivial; it reduces to Prop 5.9 with `Z₀ := Z₁`, `t := t₁`. -/
theorem prop_5_10_union (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {I J : Set Omega1.{u}} (hI : I ∈ IdealP M) (hJ : J ∈ IdealP M) : I ∪ J ∈ IdealP M := by
  obtain ⟨Z₁, hZ₁, hZ₁T, -, t₁, ht₁T, ht₁, ht₁Z, hdisj⟩ := hI
  obtain ⟨Z, hZ, hZZ₁, ht₁Z', hdisjJ⟩ := prop_5_9 hT hc M hJ hZ₁ hZ₁T ht₁T ht₁ ht₁Z
  have hZT : Z ⊆ T := hZZ₁.trans hZ₁T
  refine ⟨Z, hZ, hZT, prop_5_11 M hZ hZT ht₁ ht₁Z', t₁, ht₁T, ht₁, ht₁Z', ?_⟩
  exact Set.disjoint_union_right.mpr ⟨hdisj.mono_left (deltaSet_mono hZZ₁ t₁), hdisjJ⟩

/-- **[M06] Prop 5.10(d)** (G1b Step 6): `ω₁ ∉ I_P(T)`. Uses (H1) and (C5). -/
theorem prop_5_10_proper (M : TModel T c) : (univ : Set Omega1.{u}) ∉ IdealP M := by
  rintro ⟨Z, hZ, hZT, hunc, t, -, ht, -, hdisj⟩
  obtain ⟨v, ⟨sv, hsv, hvs⟩, w, ⟨sw, hsw, hws⟩, hvw, hlen, hlt⟩ := M.split Z hZ hZT hunc
  have key : ∀ x s, s ∈ Z → x ≤ s → x.len = v.len → x ≠ t.trunc v.len → False := by
    intro x s hs hxs hxlen hne
    have hβs : v.len ≤ s.len := hxlen ▸ Univ.Node.len_le_of_le hxs
    have hβt : v.len ≤ t.len := ht ▸ hlt.le
    have hstr : s.trunc v.len = x := hxlen ▸ Univ.Node.eq_trunc_of_le hxs
    obtain ⟨hst, -⟩ := Node.isTreeIncompatible_of_trunc_ne hβs hβt (hstr ▸ hne)
    exact Set.disjoint_left.mp hdisj ⟨s, hs, hst, rfl⟩ (mem_univ _)
  by_cases hv : v = t.trunc v.len
  · exact key w sw hsw hws hlen.symm fun h ↦ hvw (hv.trans h.symm)
  · exact key v sv hsv hvs rfl hv

/-- **[M06] Prop 5.10(c)**, all finite unions ("closure under all finite unions follows by
induction", G1b Step 6(c)). -/
theorem prop_5_10_biUnion (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c)
    {ι : Type*} (s : Finset ι) (f : ι → Set Omega1.{u}) (hf : ∀ i ∈ s, f i ∈ IdealP M) :
    (⋃ i ∈ s, f i) ∈ IdealP M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using empty_mem_idealP hT.aTree M
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact prop_5_10_union hT hc M (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `I_P(T)` is an order ideal of `(Set ω₁, ⊆)`: nonempty, a lower set and directed
(5.10(a)–(c)). -/
theorem isIdeal_idealP (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c) :
    Order.IsIdeal (IdealP M) where
  IsLowerSet := fun _ _ hJI hI ↦ prop_5_10_subset M hI hJI
  Nonempty := ⟨∅, empty_mem_idealP hT.aTree M⟩
  Directed := fun I hI J hJ ↦
    ⟨I ∪ J, prop_5_10_union hT hc M hI hJ, subset_union_left, subset_union_right⟩

/-- **[M06] Prop 5.10** (G1b Step 6, all clauses): `I_P(T)` is a proper ideal on `ω₁` which contains
every `I` with `I ∩ P` bounded in `ω₁ ∩ P = δ`. -/
theorem prop_5_10 (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c) :
    Order.IsIdeal (IdealP M) ∧ (univ : Set Omega1.{u}) ∉ IdealP M ∧
      ∀ I : Set Omega1.{u}, (∃ β < M.δ, I ∩ Iio M.δ ⊆ Iio β) → I ∈ IdealP M :=
  ⟨isIdeal_idealP hT hc M, prop_5_10_proper M, fun _ ⟨_, hβ, hIβ⟩ ↦
    prop_5_10_bounded hT.aTree M hβ fun _ hα hαδ ↦ hIβ ⟨hα, hαδ⟩⟩

/-- `I_P(T)` packaged as a Mathlib order ideal of `(Set ω₁, ⊆)` (G1b §5.4). -/
def idealP (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c) :
    Order.Ideal (Set Omega1.{u}) :=
  (isIdeal_idealP hT hc M).toIdeal

theorem mem_idealP {hT : IsStandingTree T} {hc : IsSpecializing T c} {M : TModel T c}
    {I : Set Omega1.{u}} : I ∈ idealP hT hc M ↔ I ∈ IdealP M :=
  Iff.rfl

/-- `I_P(T)` is a proper ideal (5.10(d)). -/
instance isProper_idealP (hT : IsStandingTree T) (hc : IsSpecializing T c) (M : TModel T c) :
    (idealP hT hc M).IsProper :=
  Order.Ideal.isProper_of_notMem (p := (univ : Set Omega1.{u})) (prop_5_10_proper M)

end Props

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
