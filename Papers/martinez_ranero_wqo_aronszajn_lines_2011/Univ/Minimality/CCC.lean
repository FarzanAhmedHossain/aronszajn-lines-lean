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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.RespPoset
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.ChainClub
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Branch
import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Prop CCC (GF6 §3.6.2): the poset `Q` is ccc

Under the standing hypotheses `CCCHyp` (the club `E` lies inside `E_f` from M0 and inside every
`E_{K_m}` from M1, for chains `K_m` covering `A × A`), every forcing antichain of
`Q = RespCond ιA ιD E` is countable (`hasCCC`).

The steps of GF6 §3.6.2:
* C1–C3 (`exists_deltaSystem`): an injective `ω₁`-sequence `q_ν` in an uncountable `𝒜`, forming a
  Δ-system (on `dom ⊔ ran`) with a common root part `T` and new parts of common size `n`. Here the
  root part is taken to be the set of pairs of `q_ν` meeting the root; that it takes countably many
  values is (R1E). The new parts are enumerated by an arbitrary bijection with `Fin n` (the order
  of the enumeration is never used).
* C4: Fodor (`exists_isStationary_preimage_singleton`), giving `γ = γ₀ + 1` and (C4*).
* C5: pigeonhole on the chain indices and the `~_γ`-classes (L2).
* C6: G2 L7 (`exists_pair_deltaA_lt`) with `e(ν) = ν`.
* C7 (`diag_ok`): diagonal pairs, by M1 and M0.
* C8 (`cross_of_diag`): off-diagonal pairs, by L1(e); then `RespCond.compatible_of_cross`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set Cardinal

/-! ### Generalities -/

/-- Pigeonhole for uncountable sets. -/
theorem exists_not_countable_fiber {α β : Type*} {S : Set α} (hS : ¬ S.Countable) (g : α → β)
    (hg : (g '' S).Countable) : ∃ b, ¬ {a | a ∈ S ∧ g a = b}.Countable := by
  by_contra h
  push Not at h
  refine hS ((hg.biUnion fun b _ ↦ h b).mono fun a ha ↦ ?_)
  exact mem_biUnion (x := g a) (mem_image_of_mem g ha)
    (show a ∈ {a' | a' ∈ S ∧ g a' = g a} from ⟨ha, rfl⟩)

/-- Finsets inside a countable set form a countable set. -/
theorem countable_setOf_finset_subset {α : Type*} {C : Set α} (hC : C.Countable) :
    {s : Finset α | (s : Set α) ⊆ C}.Countable :=
  ((countable_ofPred_finite_subset hC).preimage Finset.coe_injective).mono
    fun s hs ↦ show (s : Set α).Finite ∧ (s : Set α) ⊆ C from ⟨s.finite_toSet, hs⟩

/-- An uncountable set contains an injective `ω₁`-sequence (GF6 §3.6.2 C3). -/
theorem exists_injective_omega1 {α : Type u} {S : Set α} (hS : ¬ S.Countable) :
    ∃ g : Omega1.{u} → α, Function.Injective g ∧ ∀ ν, g ν ∈ S := by
  have h1 : #Omega1.{u} ≤ #S := by
    rw [mk_toType, card_ord, aleph_one_le_iff, lt_iff_not_ge, le_aleph0_iff_set_countable]
    exact hS
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h1
  exact ⟨fun ν ↦ (e ν).1, fun _ _ h ↦ e.injective (Subtype.ext h), fun ν ↦ (e ν).2⟩

/-- A stationary subset of `ω₁` is uncountable. -/
theorem not_countable_of_isStationary {S : Set Omega1.{u}} (hS : IsStationary S) :
    ¬ S.Countable := by
  intro hc
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable hc
  obtain ⟨x, hxS, hbx⟩ := hS.isCofinal b
  exact absurd (hb x hxS) (not_lt.mpr hbx)

theorem lt_iff_not_gt_of_ne {α : Type*} [LinearOrder α] {x y : α} (h : x ≠ y) :
    x < y ↔ ¬ y < x := by
  rw [not_lt, h.le_iff_lt]

section Pairs

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

theorem OrderCond.fst_ne {q : Finset (A × D)} (hO : OrderCond q) {p p' : A × D} (hp : p ∈ q)
    (hp' : p' ∈ q) (hne : p ≠ p') : p.1 ≠ p'.1 := fun h ↦
  hne (Prod.ext h (hO.eq_of_eq hp hp' h))

theorem OrderCond.snd_ne {q : Finset (A × D)} (hO : OrderCond q) {p p' : A × D} (hp : p ∈ q)
    (hp' : p' ∈ q) (hne : p ≠ p') : p.2 ≠ p'.2 := by
  intro h
  have h1 : ¬ p.1 < p'.1 := fun h' ↦ absurd ((hO p hp p' hp').mp h') (by rw [h]; exact lt_irrefl _)
  have h2 : ¬ p'.1 < p.1 := fun h' ↦ absurd ((hO p' hp' p hp).mp h') (by rw [h]; exact lt_irrefl _)
  exact hO.fst_ne hp hp' hne (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

variable {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {E : Set Omega1.{u}}

/-- **C8** (GF6 §3.6.2), the `Δ`-calculus core: `a, b` are new points of `q_ν` (images `da, db`),
`b′` is the point of `q_ν′` matched with `b` (image `db′`). If the pair `(b,b′)` is good (C7) and
either (I) `Δ(a,b)` lies below `Δ(b,b′)` on both sides, or (II) `Δ(b,b′)` lies below `Δ(a,b)` on
both sides, then the cross pair `(a,b′)` satisfies (O) and (R2E). -/
theorem cross_of_diag {a b b' : A} {da db db' : D} (hab : a ≠ b) (hab' : a ≠ b')
    (hbb' : b ≠ b') (hdab : da ≠ db) (hdab' : da ≠ db') (hdbb' : db ≠ db')
    (hO : a < b ↔ da < db) (hR : SameLevel E (deltaA ιA a b) (deltaA ιD da db))
    (hOd : b < b' ↔ db < db') (hRd : SameLevel E (deltaA ιA b b') (deltaA ιD db db'))
    (hcase : (deltaA ιA a b < deltaA ιA b b' ∧ deltaA ιD da db < deltaA ιD db db') ∨
      (deltaA ιA b b' < deltaA ιA a b ∧ deltaA ιD db db' < deltaA ιD da db)) :
    (a < b' ↔ da < db') ∧ SameLevel E (deltaA ιA a b') (deltaA ιD da db') := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- (I): L1(e) with `x := b`, `y := a`, `x' := b'`
    have h1' : deltaA ιA b a < deltaA ιA b b' := by rwa [deltaA_symm b a]
    have h2' : deltaA ιD db da < deltaA ιD db db' := by rwa [deltaA_symm db da]
    have hposA := lt_iff_of_deltaA_lt hab.symm hbb' h1'
    have hposD := lt_iff_of_deltaA_lt hdab.symm hdbb' h2'
    have heqA := deltaA_eq_of_deltaA_lt hab.symm hbb' h1'
    have heqD := deltaA_eq_of_deltaA_lt hdab.symm hdbb' h2'
    refine ⟨?_, ?_⟩
    · rw [lt_iff_not_gt_of_ne hab', ← hposA, ← lt_iff_not_gt_of_ne hab, hO,
        lt_iff_not_gt_of_ne hdab, hposD, ← lt_iff_not_gt_of_ne hdab']
    · rw [deltaA_symm a b', heqA, deltaA_symm b a, deltaA_symm da db', heqD, deltaA_symm db da]
      exact hR
  · -- (II): L1(e) with `x := b`, `y := b'`, `x' := a`
    have h1' : deltaA ιA b b' < deltaA ιA b a := by rwa [deltaA_symm b a]
    have h2' : deltaA ιD db db' < deltaA ιD db da := by rwa [deltaA_symm db da]
    have hposA := lt_iff_of_deltaA_lt hbb' hab.symm h1'
    have hposD := lt_iff_of_deltaA_lt hdbb' hdab.symm h2'
    have heqA := deltaA_eq_of_deltaA_lt hbb' hab.symm h1'
    have heqD := deltaA_eq_of_deltaA_lt hdbb' hdab.symm h2'
    refine ⟨?_, ?_⟩
    · rw [← hposA, hOd, hposD]
    · rw [heqA, heqD]
      exact hRd

end Pairs

/-! ### The hypotheses and the Δ-system -/

section CCC

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {ιA : A ≃ Omega1.{u}}
  {ιD : D ≃ Omega1.{u}} {E : Set Omega1.{u}}

/-- The standing hypotheses of Prop CCC (GF6 §3.6.1): `A`, `D` are Aronszajn lines, `E` is a club
of nonzero ordinals contained in `E_f` (M0, for `f : D ↪o A`) and in every `E_{K_m}` (M1, for
chains `K_m` covering `A × A`). -/
structure CCCHyp (ιA : A ≃ Omega1.{u}) (ιD : D ≃ Omega1.{u}) (E : Set Omega1.{u}) (f : D ↪o A)
    (K : ℕ → Set (A × A)) : Prop where
  aronszajnA : Order.IsAronszajnLine A
  aronszajnD : Order.IsAronszajnLine D
  club : IsClub E
  not_isMin : ∀ ε ∈ E, ¬ IsMin ε
  cover : ∀ p, ∃ m, p ∈ K m
  chain : ∀ m, IsChain (· ≤ ·) (K m)
  chain_delta : ∀ ε ∈ E, ∀ m, ∀ p ∈ K m, ∀ p' ∈ K m, p.1 ≠ p'.1 → p.2 ≠ p'.2 →
    (deltaA ιA p.1 p'.1 < ε ↔ deltaA ιA p.2 p'.2 < ε)
  coherent : ∀ ε ∈ E, ∀ u v : D, u ≠ v → (deltaA ιD u v < ε ↔ deltaA ιA (f u) (f v) < ε)

/-- **C7** (GF6 §3.6.2): a diagonal pair, whose two points `(x, f y)`, `(x′, f y′)` lie in one
chain `K_m`, satisfies (O) (M1(i)) and (R2E) (M1(ii) and M0). -/
theorem diag_ok {f : D ↪o A} {K : ℕ → Set (A × A)} (hyp : CCCHyp ιA ιD E f K) {m : ℕ}
    {x x' : A} {y y' : D} (h1 : (x, f y) ∈ K m) (h2 : (x', f y') ∈ K m) (hx : x ≠ x')
    (hy : y ≠ y') :
    (x < x' ↔ y < y') ∧ SameLevel E (deltaA ιA x x') (deltaA ιD y y') := by
  have hfy : f y ≠ f y' := fun h ↦ hy (f.injective h)
  refine ⟨⟨fun h ↦ f.lt_iff_lt.mp (chain_snd_lt_of_fst_lt (hyp.chain m) h1 h2 h hfy),
    fun h ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rcases lt_or_gt_of_ne hx with h' | h'
    · exact h'
    · exact absurd (chain_snd_lt_of_fst_lt (hyp.chain m) h2 h1 h' hfy.symm)
        (not_lt.mpr (f.lt_iff_lt.mpr h).le)
  · exact (hyp.chain_delta ε hε m _ h1 _ h2 hx hfy).trans (hyp.coherent ε hε y y' hy).symm

/-- **C1–C3** (GF6 §3.6.2): an uncountable `𝒜 ⊆ Q` contains an injective `ω₁`-sequence `q_ν` with
a common root part `T ⊆ q_ν`, new parts `q_ν ∖ T` of a common size `n`, and new parts of distinct
`ν` having pairwise distinct first and second coordinates. -/
theorem exists_deltaSystem (hE : IsCofinal E) {𝒜 : Set (RespCond ιA ιD E)}
    (h𝒜 : ¬ 𝒜.Countable) :
    ∃ (qf : Omega1.{u} → RespCond ιA ιD E) (T : Finset (A × D)) (n : ℕ),
      Function.Injective qf ∧ (∀ ν, qf ν ∈ 𝒜) ∧ (∀ ν, T ⊆ (qf ν).graph) ∧
      (∀ ν, ((qf ν).graph \ T).card = n) ∧
      ∀ ν ν', ν ≠ ν' → ∀ p ∈ (qf ν).graph \ T, ∀ p' ∈ (qf ν').graph \ T,
        p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
  classical
  -- C2: the Δ-system on `dom q ⊔ ran q`
  let F : RespCond ιA ιD E → Finset (A ⊕ D) := fun q ↦
    q.graph.image (fun p ↦ Sum.inl p.1) ∪ q.graph.image (fun p ↦ Sum.inr p.2)
  obtain ⟨J, hJ𝒜, r, hJ, -, hJpw⟩ := Set.exists_not_countable_pairwise_inter_eq (F := F) h𝒜
  let Tq : RespCond ιA ιD E → Finset (A × D) := fun q ↦
    q.graph.filter (fun p ↦ Sum.inl p.1 ∈ r ∨ Sum.inr p.2 ∈ r)
  let κ : RespCond ιA ιD E → Finset (A × D) × ℕ := fun q ↦ (Tq q, (q.graph \ Tq q).card)
  -- the root parts take countably many values, by (R1E)
  let C : Set (A × D) := {p | (Sum.inl p.1 ∈ r ∧ ιD p.2 < nextE E (ιA p.1)) ∨
    (Sum.inr p.2 ∈ r ∧ ιA p.1 < nextE E (ιD p.2))}
  have hC : C.Countable := by
    have hrA : {x : A | Sum.inl x ∈ r}.Finite :=
      r.finite_toSet.preimage Sum.inl_injective.injOn
    have hrD : {y : D | Sum.inr y ∈ r}.Finite :=
      r.finite_toSet.preimage Sum.inr_injective.injOn
    refine ((hrA.countable.biUnion fun x _ ↦ (countable_singleton x).prod
      ((Omega1.countable_Iio (nextE E (ιA x))).preimage ιD.injective)).union
      (hrD.countable.biUnion fun y _ ↦
      ((Omega1.countable_Iio (nextE E (ιD y))).preimage ιA.injective).prod
        (countable_singleton y))).mono ?_
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact Or.inl (mem_biUnion hx ⟨rfl, hy⟩)
    · exact Or.inr (mem_biUnion hy ⟨hx, rfl⟩)
  have hκ : (κ '' J).Countable := by
    refine ((countable_setOf_finset_subset hC).prod (countable_univ (α := ℕ))).mono ?_
    rintro _ ⟨q, -, rfl⟩
    refine ⟨fun p hp ↦ ?_, mem_univ _⟩
    have hp' := Finset.mem_filter.mp hp
    have hR1 := fun ε hε ↦ (q.respects ε hε).1 p hp'.1
    rcases hp'.2 with h | h
    · exact Or.inl ⟨h, (hR1 _ (nextE_mem hE _)).mp (lt_nextE hE _)⟩
    · exact Or.inr ⟨h, (hR1 _ (nextE_mem hE _)).mpr (lt_nextE hE _)⟩
  obtain ⟨⟨T, n⟩, hfib⟩ := exists_not_countable_fiber hJ κ hκ
  -- C3: re-index by `ω₁`
  obtain ⟨π, hπ, hπmem⟩ := exists_injective_omega1 hfib
  have hT : ∀ ν, Tq (π ν) = T := fun ν ↦ congrArg Prod.fst (hπmem ν).2
  have hn : ∀ ν, ((π ν).graph \ Tq (π ν)).card = n := fun ν ↦ congrArg Prod.snd (hπmem ν).2
  refine ⟨π, T, n, hπ, fun ν ↦ hJ𝒜 (hπmem ν).1, fun ν ↦ ?_, fun ν ↦ ?_, ?_⟩
  · rw [← hT ν]
    exact Finset.filter_subset _ _
  · rw [← hT ν]
    exact hn ν
  · intro ν ν' hνν' p hp p' hp'
    have hint : F (π ν) ∩ F (π ν') = r := hJpw (hπmem ν).1 (hπmem ν').1 (hπ.ne hνν')
    rw [← hT ν] at hp
    rw [← hT ν'] at hp'
    obtain ⟨hpq, hpT⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpq', -⟩ := Finset.mem_sdiff.mp hp'
    have hnot : ¬ (Sum.inl p.1 ∈ r ∨ Sum.inr p.2 ∈ r) := fun h ↦
      hpT (Finset.mem_filter.mpr ⟨hpq, h⟩)
    constructor
    · intro h
      have h1 : Sum.inl p.1 ∈ F (π ν) :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p ↦ Sum.inl p.1) hpq)
      have h2 : Sum.inl p'.1 ∈ F (π ν') :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p ↦ Sum.inl p.1) hpq')
      rw [← h] at h2
      exact hnot (Or.inl (hint ▸ Finset.mem_inter.mpr ⟨h1, h2⟩))
    · intro h
      have h1 : Sum.inr p.2 ∈ F (π ν) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p ↦ Sum.inr p.2) hpq)
      have h2 : Sum.inr p'.2 ∈ F (π ν') :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p ↦ Sum.inr p.2) hpq')
      rw [← h] at h2
      exact hnot (Or.inr (hint ▸ Finset.mem_inter.mpr ⟨h1, h2⟩))

/-! ### Prop CCC -/

/-- **Prop CCC** (GF6 §3.6.2): under `CCCHyp`, the poset `Q` has the countable chain
condition. -/
theorem hasCCC {f : D ↪o A} {K : ℕ → Set (A × A)} (hyp : CCCHyp ιA ιD E f K) :
    HasCountableChainCondition (RespCond ιA ιD E) := by
  refine ⟨fun 𝒜 h𝒜 ↦ ?_⟩
  by_contra hc
  have hpw := isForcingAntichain_iff.mp h𝒜
  obtain ⟨qf, T, n, hqfinj, hqf𝒜, hT, hcard, hDS⟩ := exists_deltaSystem hyp.club.isCofinal hc
  -- enumerate the new parts
  have hpr : ∀ ν, ∃ pr : Fin n → A × D, Function.Injective pr ∧
      (∀ j, pr j ∈ (qf ν).graph \ T) ∧ ∀ p ∈ (qf ν).graph \ T, ∃ j, pr j = p := fun ν ↦
    ⟨fun j ↦ (((qf ν).graph \ T).equivFinOfCardEq (hcard ν)).symm j,
      fun _ _ h ↦ (Equiv.injective _) (Subtype.ext h),
      fun j ↦ (((qf ν).graph \ T).equivFinOfCardEq (hcard ν)).symm j |>.2,
      fun p hp ↦ ⟨((qf ν).graph \ T).equivFinOfCardEq (hcard ν) ⟨p, hp⟩, by simp⟩⟩
  choose pr hprinj hprmem hprsurj using hpr
  have hprq : ∀ ν j, pr ν j ∈ (qf ν).graph := fun ν j ↦ (Finset.mem_sdiff.mp (hprmem ν j)).1
  have hfst : ∀ ν i j, i ≠ j → (pr ν i).1 ≠ (pr ν j).1 := fun ν i j hij ↦
    (qf ν).orderCond.fst_ne (hprq ν i) (hprq ν j) ((hprinj ν).ne hij)
  have hsnd : ∀ ν i j, i ≠ j → (pr ν i).2 ≠ (pr ν j).2 := fun ν i j hij ↦
    (qf ν).orderCond.snd_ne (hprq ν i) (hprq ν j) ((hprinj ν).ne hij)
  have hR2 : ∀ ν, ∀ ε ∈ E, ∀ i j, i ≠ j →
      (deltaA ιA (pr ν i).1 (pr ν j).1 < ε ↔ deltaA ιD (pr ν i).2 (pr ν j).2 < ε) :=
    fun ν ε hε i j hij ↦ ((qf ν).respects ε hε).2 _ (hprq ν i) _ (hprq ν j) (hfst ν i j hij)
  -- C4: pressing down
  let Λ : Omega1.{u} → Set Omega1.{u} := fun ν ↦ {l | ∃ i j, i ≠ j ∧
    (l = deltaA ιA (pr ν i).1 (pr ν j).1 ∨ l = deltaA ιD (pr ν i).2 (pr ν j).2)}
  have hΛfin : ∀ ν, (Λ ν).Finite := fun ν ↦ by
    refine (((Set.finite_univ (α := Fin n × Fin n)).image
      (fun ij ↦ deltaA ιA (pr ν ij.1).1 (pr ν ij.2).1)).union
      ((Set.finite_univ (α := Fin n × Fin n)).image
      (fun ij ↦ deltaA ιD (pr ν ij.1).2 (pr ν ij.2).2))).subset ?_
    rintro _ ⟨i, j, -, rfl | rfl⟩
    · exact Or.inl ⟨(i, j), mem_univ _, rfl⟩
    · exact Or.inr ⟨(i, j), mem_univ _, rfl⟩
  let g : Omega1.{u} → Omega1.{u} := fun ν ↦ sSup (Λ ν ∩ Iio ν)
  have hbdd : ∀ ν, BddAbove (Λ ν ∩ Iio ν) := fun ν ↦ ⟨ν, fun _ h ↦ h.2.le⟩
  have hg : ∀ ν ∈ E, g ν < ν := fun ν hν ↦ by
    by_cases hne : (Λ ν ∩ Iio ν).Nonempty
    · exact (hne.csSup_mem ((hΛfin ν).inter_of_left _)).2
    · rw [not_nonempty_iff_eq_empty] at hne
      change sSup (Λ ν ∩ Iio ν) < ν
      rw [hne, csSup_empty]
      exact bot_lt_iff_ne_bot.mpr fun h ↦ hyp.not_isMin ν hν (h ▸ isMin_bot)
  obtain ⟨γ0, hS0⟩ := exists_isStationary_preimage_singleton Omega1.cof_ne_aleph0
    (hyp.club.isStationary Omega1.cof_ne_aleph0) hg
  set S0 := E ∩ g ⁻¹' {γ0} with hS0def
  set γ : Omega1.{u} := succ γ0 with hγ
  have hC4 : ∀ ν ∈ S0, ∀ i j, i ≠ j →
      (deltaA ιA (pr ν i).1 (pr ν j).1 < γ ∧ deltaA ιD (pr ν i).2 (pr ν j).2 < γ) ∨
      (ν ≤ deltaA ιA (pr ν i).1 (pr ν j).1 ∧ ν ≤ deltaA ιD (pr ν i).2 (pr ν j).2) := by
    intro ν hν i j hij
    have hgν : g ν = γ0 := hν.2
    have hiff := hR2 ν ν hν.1 i j hij
    by_cases h : deltaA ιA (pr ν i).1 (pr ν j).1 < ν
    · left
      have hD := hiff.mp h
      constructor
      · have : deltaA ιA (pr ν i).1 (pr ν j).1 ≤ g ν :=
          le_csSup (hbdd ν) ⟨⟨i, j, hij, Or.inl rfl⟩, h⟩
        rw [hgν] at this
        exact this.trans_lt (lt_succ γ0)
      · have : deltaA ιD (pr ν i).2 (pr ν j).2 ≤ g ν :=
          le_csSup (hbdd ν) ⟨⟨i, j, hij, Or.inr rfl⟩, hD⟩
        rw [hgν] at this
        exact this.trans_lt (lt_succ γ0)
    · right
      exact ⟨not_lt.mp h, not_lt.mp fun h' ↦ h (hiff.mpr h')⟩
  -- C5: pigeonhole on chain indices and classes
  choose mK hmK using hyp.cover
  have := countable_quotient_sim hyp.aronszajnA ιA γ
  have := countable_quotient_sim hyp.aronszajnD ιD γ
  let τ : Omega1.{u} → (Fin n → ℕ × Quotient (simSetoid ιA γ) × Quotient (simSetoid ιD γ)) :=
    fun ν j ↦ (mK ((pr ν j).1, f (pr ν j).2), Quotient.mk _ (pr ν j).1, Quotient.mk _ (pr ν j).2)
  obtain ⟨τ0, hS1⟩ := exists_not_countable_fiber (not_countable_of_isStationary hS0) τ
    (Set.to_countable _)
  -- C6: the Baumgartner-type lemma with `e(ν) = ν`
  have hinjA : ∀ j, Function.Injective fun ν ↦ (pr ν j).1 := fun j ν ν' h ↦ by
    by_contra hne
    exact (hDS ν ν' hne _ (hprmem ν j) _ (hprmem ν' j)).1 h
  have hinjD : ∀ j, Function.Injective fun ν ↦ (pr ν j).2 := fun j ν ν' h ↦ by
    by_contra hne
    exact (hDS ν ν' hne _ (hprmem ν j) _ (hprmem ν' j)).2 h
  obtain ⟨ν, hνS1, ν', hν'S1, hνν', hC6⟩ := exists_pair_deltaA_lt hyp.aronszajnA
    hyp.aronszajnD ιA ιD hS1 (fun j ν ↦ (pr ν j).1) (fun j ν ↦ (pr ν j).2) hinjA hinjD
  have hττ : τ ν = τ ν' := hνS1.2.trans hν'S1.2.symm
  -- C5* and C7 for the diagonal pairs
  have hdiag : ∀ k, ((pr ν k).1 < (pr ν' k).1 ↔ (pr ν k).2 < (pr ν' k).2) ∧
      SameLevel E (deltaA ιA (pr ν k).1 (pr ν' k).1) (deltaA ιD (pr ν k).2 (pr ν' k).2) := by
    intro k
    have hk := congrFun hττ k
    have hm : mK ((pr ν k).1, f (pr ν k).2) = mK ((pr ν' k).1, f (pr ν' k).2) :=
      congrArg Prod.fst hk
    have h2 := hmK ((pr ν' k).1, f (pr ν' k).2)
    rw [← hm] at h2
    obtain ⟨hne1, hne2⟩ := hDS ν ν' hνν' _ (hprmem ν k) _ (hprmem ν' k)
    exact diag_ok hyp (hmK ((pr ν k).1, f (pr ν k).2)) h2 hne1 hne2
  have hC5 : ∀ k, γ ≤ deltaA ιA (pr ν k).1 (pr ν' k).1 ∧ γ ≤ deltaA ιD (pr ν k).2 (pr ν' k).2 := by
    intro k
    have hk := congrFun hττ k
    have hA' : Quotient.mk (simSetoid ιA γ) (pr ν k).1 = Quotient.mk _ (pr ν' k).1 :=
      congrArg (fun t ↦ t.2.1) hk
    have hD' : Quotient.mk (simSetoid ιD γ) (pr ν k).2 = Quotient.mk _ (pr ν' k).2 :=
      congrArg (fun t ↦ t.2.2) hk
    obtain ⟨hne1, hne2⟩ := hDS ν ν' hνν' _ (hprmem ν k) _ (hprmem ν' k)
    exact ⟨(le_deltaA_iff hne1).mpr (Quotient.exact hA'),
      (le_deltaA_iff hne2).mpr (Quotient.exact hD')⟩
  -- C8: amalgamation
  refine incompatible_iff.mp (hpw (hqf𝒜 ν) (hqf𝒜 ν') (hqfinj.ne hνν'))
    (RespCond.compatible_of_cross _ _ fun p hp p' hp' ↦ ?_)
  by_cases hpT : p ∈ T
  · exact Or.inl (hT ν' hpT)
  by_cases hp'T : p' ∈ T
  · exact Or.inr (Or.inl (hT ν hp'T))
  refine Or.inr (Or.inr ?_)
  obtain ⟨i, rfl⟩ := hprsurj ν p (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
  obtain ⟨j, rfl⟩ := hprsurj ν' p' (Finset.mem_sdiff.mpr ⟨hp', hp'T⟩)
  obtain ⟨hne1, hne2⟩ := hDS ν ν' hνν' _ (hprmem ν i) _ (hprmem ν' j)
  refine ⟨hne1, hne2, ?_⟩
  by_cases hij : i = j
  · subst hij
    exact hdiag i
  · obtain ⟨hjj1, hjj2⟩ := hDS ν ν' hνν' _ (hprmem ν j) _ (hprmem ν' j)
    have hRab : SameLevel E (deltaA ιA (pr ν i).1 (pr ν j).1)
        (deltaA ιD (pr ν i).2 (pr ν j).2) := fun ε hε ↦ hR2 ν ε hε i j hij
    have hνν : min ν ν' ≤ ν := min_le_left _ _
    refine cross_of_diag (hfst ν i j hij) hne1 hjj1 (hsnd ν i j hij) hne2 hjj2
      ((qf ν).orderCond _ (hprq ν i) _ (hprq ν j)) hRab (hdiag j).1 (hdiag j).2 ?_
    rcases hC4 ν hνS1.1 i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans_le (hC5 j).1, h2.trans_le (hC5 j).2⟩
    · exact Or.inr ⟨((hC6 j).1.trans_le hνν).trans_le h1, ((hC6 j).2.trans_le hνν).trans_le h2⟩

end CCC

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality
