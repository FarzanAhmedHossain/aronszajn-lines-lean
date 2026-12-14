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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Key

/-!
# The Type-Chain Theorem (GB1b Step 8, Theorem 3; L8)

Let `V` be a countable linear order with a monotone weight `π : V → ω`, and let
`𝓕 ⊆ V^{<ω₁}` be (a) pairwise coherent and (b) finite-to-one through `π`. Then `(𝓕, <_lex)²` is
covered by countably many chains, and `(𝓕, <_lex)` is Countryman if `𝓕` is uncountable
(GB1b Theorem 3).

Following GB1b Step 8, a pair `(s,t)` gets the *type* `(c, N, P)`: `c` compares the heights
`h = ht s`, `k = ht t`; `N` bounds the weights on `diff(s,t)` and the *cut term* (the weight of the
longer sequence at `m = min(h,k)`); `P = {(|F ∩ ξ|, s ξ, t ξ) : ξ ∈ F}` with
`F = {ξ < m : π(s ξ) ≤ N}`. As in `isCountryman_cohLine` (`CountrymanExistence.lean`, whose
`Valid`/`sig`/`rk` are the one-node-per-height special case), `N` need not be canonical: the
pieces are indexed by `(c, N, P)` and a pair lies in every piece whose `N` is valid for it
(`Valid`). The bookkeeping (`rk`, `sig`, `rk_injOn`, `sig_lookup`, `Valid`) is adapted, from one
node per height to arbitrary families, from private helpers of `CountrymanExistence.lean`; being
private, they are re-proved here.

Everything is phrased with keys (`Node.key`, `Univ/CohTree/Key.lean`): values are compared in
`WithBot V`, and `π` is extended by `π ⊥ = 0` (`piB`), which keeps it monotone. With keys the
"initial segment" and "first difference" cases of GB1b's index `i` are uniform.

## Main declarations

* `TypeChain.key_le_of_key_lt`: **Lemma 8.2** (Type-Chain Lemma).
* `TypeChain.isChain_piece`, `TypeChain.exists_mem_piece`: each type class is a chain; every
  pair has a type (Lemma 8.1).
* `exists_chain_cover_of_coherent_finiteToOne`, `isCountryman_of_coherent_finiteToOne`:
  **Theorem 3**.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order

namespace TypeChain

variable {V : Type}

/-- The `Pi.Lex` order on maps `ω₁ → WithBot V`, unfolded. -/
theorem lex_lt_iff [LinearOrder V] {f g : Omega1.{u} → WithBot V} :
    toLex f < toLex g ↔ ∃ i, (∀ j < i, f j = g j) ∧ f i < g i :=
  Iff.rfl

/-- If `f` agrees with `g` below `m` and is `⊥` from `m` on, then `f ≤ g` in `Pi.Lex`. -/
theorem lex_le_of_agree [LinearOrder V] {f g : Omega1.{u} → WithBot V} {m : Omega1.{u}}
    (h1 : ∀ j < m, f j = g j) (h2 : ∀ j, m ≤ j → f j = ⊥) : toLex f ≤ toLex g := by
  by_contra h
  push Not at h
  obtain ⟨i, -, hlt⟩ := lex_lt_iff.mp h
  rcases lt_or_ge i m with him | hmi
  · exact hlt.ne (h1 i him).symm
  · rw [h2 i hmi] at hlt
    exact not_lt_bot hlt

variable (π : V → ℕ)

/-- The weight `π`, extended to `WithBot V` by `π ⊥ = 0`. -/
def piB (x : WithBot V) : ℕ :=
  WithBot.recBotCoe 0 π x

@[simp] theorem piB_bot : piB π ⊥ = 0 :=
  rfl

@[simp] theorem piB_coe (v : V) : piB π ↑v = π v :=
  rfl

/-- `F = {ξ < min(ht s, ht t) : π(s ξ) ≤ N}` (GB1b Step 8). -/
def lowF (N : ℕ) (s t : Node.{u} V) : Set Omega1.{u} :=
  {ξ | ξ < min s.len t.len ∧ piB π (s.key ξ) ≤ N}

/-- The rank `|F ∩ ξ|` (GB1b Step 8; cf. the private `rk` of `CountrymanExistence.lean`). -/
noncomputable def rk (N : ℕ) (s t : Node.{u} V) (ξ : Omega1.{u}) : ℕ :=
  (lowF π N s t ∩ Iio ξ).ncard

/-- The signature `P = {(|F ∩ ξ|, s ξ, t ξ) : ξ ∈ F}` (GB1b Step 8; cf. the private `sig` of
`CountrymanExistence.lean`). -/
noncomputable def sig (N : ℕ) (s t : Node.{u} V) : Set (ℕ × WithBot V × WithBot V) :=
  (fun ξ ↦ (rk π N s t ξ, s.key ξ, t.key ξ)) '' lowF π N s t

/-- `N` is a valid bound for `(s,t)` (GB1b Step 8, definition of `N`): it bounds both weights on
`diff(s,t)` and the weights at the cut `m = min(ht s, ht t)` (one of which is `π ⊥ = 0`). -/
def Valid (N : ℕ) (s t : Node.{u} V) : Prop :=
  (∀ ξ < min s.len t.len, s.key ξ ≠ t.key ξ → piB π (s.key ξ) ≤ N ∧ piB π (t.key ξ) ≤ N) ∧
    piB π (s.key (min s.len t.len)) ≤ N ∧ piB π (t.key (min s.len t.len)) ≤ N

variable {π}

theorem piB_mono [LinearOrder V] (hπ : Monotone π) : Monotone (piB π) := by
  intro x y hxy
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd hxy (WithBot.not_coe_le_bot a)
    | coe b => simpa using hπ (WithBot.coe_le_coe.mp hxy)

/-- `F` is contained in the set of hypothesis (b) for `s`. -/
theorem lowF_subset (N : ℕ) (s t : Node.{u} V) :
    lowF π N s t ⊆ {ξ | ∃ h : ξ < s.len, π (s.val ⟨ξ, h⟩) ≤ N} := by
  rintro ξ ⟨hξ, hle⟩
  have hs : ξ < s.len := hξ.trans_le (min_le_left _ _)
  refine ⟨hs, ?_⟩
  rwa [Node.key_of_lt hs, piB_coe] at hle

theorem rk_lt_rk {N : ℕ} {s t : Node.{u} V} (hfin : (lowF π N s t).Finite) {x y : Omega1.{u}}
    (hx : x ∈ lowF π N s t) (hxy : x < y) : rk π N s t x < rk π N s t y := by
  have hsub : lowF π N s t ∩ Iio x ⊆ lowF π N s t ∩ Iio y :=
    fun z hz ↦ ⟨hz.1, lt_trans (mem_Iio.mp hz.2) hxy⟩
  refine ncard_lt_ncard ((ssubset_iff_of_subset hsub).mpr ⟨x, ⟨hx, hxy⟩, ?_⟩)
    (hfin.subset inter_subset_left)
  exact fun h ↦ lt_irrefl x h.2

/-- (T3) (GB1b Step 8): the rank is injective on `F` (cf. the private `rk_injOn` of
`CountrymanExistence.lean`). -/
theorem rk_injOn {N : ℕ} {s t : Node.{u} V} (hfin : (lowF π N s t).Finite) :
    InjOn (rk π N s t) (lowF π N s t) := by
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (rk_lt_rk hfin hx h).ne hxy
  · exact (rk_lt_rk hfin hy h).ne hxy.symm

/-- (T3): `|P| = |F|`. -/
theorem ncard_sig {N : ℕ} {s t : Node.{u} V} (hfin : (lowF π N s t).Finite) :
    (sig π N s t).ncard = (lowF π N s t).ncard :=
  InjOn.ncard_image fun _ hx _ hy hxy ↦ rk_injOn hfin hx hy (congrArg Prod.fst hxy)

/-- Reading the signature at a common point of equal rank (cf. the private `sig_lookup` of
`CountrymanExistence.lean`). -/
theorem sig_lookup {N : ℕ} {s t s' t' : Node.{u} V} {ξ : Omega1.{u}}
    (hfin' : (lowF π N s' t').Finite) (hS : sig π N s t = sig π N s' t')
    (hξ : ξ ∈ lowF π N s t) (hξ' : ξ ∈ lowF π N s' t') (hr : rk π N s t ξ = rk π N s' t' ξ) :
    s.key ξ = s'.key ξ ∧ t.key ξ = t'.key ξ := by
  have hmem : (rk π N s t ξ, s.key ξ, t.key ξ) ∈ sig π N s' t' := hS ▸ ⟨ξ, hξ, rfl⟩
  obtain ⟨η, hη, heq⟩ := hmem
  simp only [Prod.mk.injEq] at heq
  obtain rfl : η = ξ := rk_injOn hfin' hη hξ' (heq.1.trans hr)
  exact ⟨heq.2.1.symm, heq.2.2.symm⟩

/-- (T2) (GB1b Step 8): outside `F`, `t` agrees with `s`. -/
theorem key_eq_of_not_le {N : ℕ} {s t : Node.{u} V} {ξ : Omega1.{u}} (hv : Valid π N s t)
    (hξ : ξ < min s.len t.len) (hn : ¬ piB π (s.key ξ) ≤ N) : t.key ξ = s.key ξ := by
  by_contra h
  exact hn (hv.1 ξ hξ (Ne.symm h)).1

/-- Fact 1 of GB1b Lemma 8.2: below a common agreement point, the two sets `F` coincide. -/
theorem lowF_inter_Iio_eq {N : ℕ} {s t s' t' : Node.{u} V} {ξ : Omega1.{u}}
    (hm : ξ ≤ min s.len t.len) (hm' : ξ ≤ min s'.len t'.len)
    (h : ∀ j < ξ, s.key j = s'.key j) :
    lowF π N s t ∩ Iio ξ = lowF π N s' t' ∩ Iio ξ := by
  ext j
  constructor
  · rintro ⟨⟨-, hle⟩, hj⟩
    exact ⟨⟨(mem_Iio.mp hj).trans_le hm', by rwa [← h j hj]⟩, hj⟩
  · rintro ⟨⟨-, hle⟩, hj⟩
    exact ⟨⟨(mem_Iio.mp hj).trans_le hm, by rwa [h j hj]⟩, hj⟩

/-- **Lemma 8.2 (Type-Chain Lemma)** (GB1b Step 8): if `(s,t)` and `(s',t')` have the same type
and `s <_lex s'`, then `t ≤_lex t'`. Stated for keys; the comparison data `c` is given by the two
equivalences `hc₁`, `hc₂`. -/
theorem key_le_of_key_lt [LinearOrder V] (hπ : Monotone π) {N : ℕ} {s t s' t' : Node.{u} V}
    (hfin : (lowF π N s t).Finite) (hfin' : (lowF π N s' t').Finite)
    (hc₁ : s.len ≤ t.len ↔ s'.len ≤ t'.len) (hc₂ : t.len ≤ s.len ↔ t'.len ≤ s'.len)
    (hv : Valid π N s t) (hv' : Valid π N s' t') (hS : sig π N s t = sig π N s' t')
    (hlt : toLex s.key < toLex s'.key) : toLex t.key ≤ toLex t'.key := by
  obtain ⟨i, hag, hi⟩ := Node.key_lt_iff.mp hlt
  have hpm := piB_mono hπ
  -- The index `i`: `s↾i = s'↾i`, `i < ht s'` and `i ≤ ht s`.
  have hi' : i < s'.len := Node.key_ne_bot_iff.mp (ne_bot_of_gt hi)
  have his : i ≤ s.len := by
    by_contra h
    push Not at h
    have h1 := hag s.len h
    rw [Node.key_of_le le_rfl] at h1
    exact absurd (hi'.trans_le (Node.key_eq_bot_iff.mp h1.symm)) (not_lt.mpr h.le)
  set m := min s.len t.len with hm
  set m' := min s'.len t'.len with hm'
  -- Fact 1.
  have fact1 : ∀ ξ ≤ i, ξ ≤ m → ξ ≤ m' → lowF π N s t ∩ Iio ξ = lowF π N s' t' ∩ Iio ξ :=
    fun ξ hξi hξm hξm' ↦ lowF_inter_Iio_eq hξm hξm' fun j hj ↦ hag j (hj.trans_le hξi)
  -- Fact 2: `t↾j = t'↾j` for `j = min(i, m, m')`.
  have fact2 : ∀ ξ < i, ξ < m → ξ < m' → t.key ξ = t'.key ξ := by
    intro ξ hξi hξm hξm'
    have hss : s.key ξ = s'.key ξ := hag ξ hξi
    by_cases hN : piB π (s.key ξ) ≤ N
    · have hr : rk π N s t ξ = rk π N s' t' ξ := by
        unfold rk
        rw [fact1 ξ hξi.le hξm.le hξm'.le]
      exact (sig_lookup hfin' hS ⟨hξm, hN⟩ ⟨hξm', hss ▸ hN⟩ hr).2
    · rw [key_eq_of_not_le hv hξm hN, key_eq_of_not_le hv' hξm' (hss ▸ hN), hss]
  -- Fact 3: `|F| = |F'|`.
  have fact3 : (lowF π N s t).ncard = (lowF π N s' t').ncard := by
    rw [← ncard_sig hfin, ← ncard_sig hfin', hS]
  -- Case (C): `m' < m` and `m' ≤ i` is impossible.
  have caseC : m' < m → m' ≤ i → False := by
    intro hm'm hm'i
    have hsub : lowF π N s' t' ⊆ lowF π N s t := by
      have h := fact1 m' hm'i hm'm.le le_rfl
      intro ξ hξ
      have hmem : ξ ∈ lowF π N s' t' ∩ Iio m' := ⟨hξ, hξ.1⟩
      rw [← h] at hmem
      exact hmem.1
    have heq : lowF π N s' t' = lowF π N s t := eq_of_subset_of_ncard_le hsub fact3.le hfin
    by_cases hst : s.len ≤ t.len
    · -- `c ∈ {0, -1}`: then `m' = ht s'`, but `i < ht s'` and `m' ≤ i`.
      have hm's : m' = s'.len := min_eq_left (hc₁.mp hst)
      rw [hm's] at hm'i
      exact absurd (hi'.trans_le hm'i) (lt_irrefl i)
    · -- `c = 1`: `π(s m') > N ≥ π(s' m') ≥ π(s m')`.
      push Not at hst
      have hst' : t'.len < s'.len := not_le.mp fun h ↦ (not_le.mpr hst) (hc₁.mpr h)
      have h1 : ¬ piB π (s.key m') ≤ N := by
        intro hle
        have hmem : m' ∈ lowF π N s t := ⟨hm'm, hle⟩
        rw [← heq] at hmem
        exact lt_irrefl m' hmem.1
      have h2 : piB π (s'.key m') ≤ N := hv'.2.1
      have h3 : s.key m' ≤ s'.key m' := by
        rcases hm'i.lt_or_eq with h | h
        · exact (hag m' h).le
        · rw [h]
          exact hi.le
      exact h1 ((hpm h3).trans h2)
  rcases lt_or_ge i m with him | hmi
  · rcases lt_or_ge i m' with him' | hm'i
    · -- Case (A): `i < m` and `i < m'`.
      have hi_notF' : ¬ piB π (s'.key i) ≤ N := by
        intro hN
        have hN0 : piB π (s.key i) ≤ N := (hpm hi.le).trans hN
        have hr : rk π N s t i = rk π N s' t' i := by
          unfold rk
          rw [fact1 i le_rfl him.le him'.le]
        exact hi.ne (sig_lookup hfin' hS ⟨him, hN0⟩ ⟨him', hN⟩ hr).1
      have ht' : t'.key i = s'.key i := key_eq_of_not_le hv' him' hi_notF'
      have hlt' : t.key i < t'.key i := by
        by_cases hd : s.key i = t.key i
        · rw [← hd, ht']
          exact hi
        · have h1 := (hv.1 i him hd).2
          rw [ht']
          exact hpm.reflect_lt (h1.trans_lt (not_le.mp hi_notF'))
      exact (Node.key_lt_iff.mpr
        ⟨i, fun j hj ↦ fact2 j hj (hj.trans him) (hj.trans him'), hlt'⟩).le
    · exact (caseC (hm'i.trans_lt him) hm'i).elim
  · rcases le_or_gt m m' with hmm' | hm'm
    · -- Case (B): `m ≤ i` and `m ≤ m'`.
      have hsub : lowF π N s t ⊆ lowF π N s' t' := by
        have h := fact1 m hmi le_rfl hmm'
        intro ξ hξ
        have hmem : ξ ∈ lowF π N s t ∩ Iio m := ⟨hξ, hξ.1⟩
        rw [h] at hmem
        exact hmem.1
      have heq : lowF π N s t = lowF π N s' t' :=
        eq_of_subset_of_ncard_le hsub fact3.ge hfin'
      have hagt : ∀ j < m, t.key j = t'.key j :=
        fun j hj ↦ fact2 j (hj.trans_le hmi) hj (hj.trans_le hmm')
      by_cases hts : t.len ≤ s.len
      · -- `c ∈ {0, 1}`: `t` ends at `m`, so `t ≤ t'`.
        have hmt : m = t.len := min_eq_right hts
        exact lex_le_of_agree hagt fun j hj ↦ Node.key_of_le (hmt ▸ hj)
      · -- `c = -1`: `π(t m) ≤ N < π(s' m) = π(t' m)`.
        push Not at hts
        have hts' : s'.len < t'.len := not_le.mp fun h ↦ (not_le.mpr hts) (hc₂.mpr h)
        have hms : m = s.len := min_eq_left hts.le
        have hm's : m' = s'.len := min_eq_left hts'.le
        have him : i = m := le_antisymm (hms ▸ his) hmi
        have hmm'lt : m < m' := by
          rw [← him, hm's]
          exact hi'
        have h1 : ¬ piB π (s'.key m) ≤ N := by
          intro hle
          have hmem : m ∈ lowF π N s' t' := ⟨hmm'lt, hle⟩
          rw [← heq] at hmem
          exact lt_irrefl m hmem.1
        have ht' : t'.key m = s'.key m := key_eq_of_not_le hv' hmm'lt h1
        have h2 : piB π (t.key m) ≤ N := hv.2.2
        have hlt' : t.key m < t'.key m := by
          rw [ht']
          exact hpm.reflect_lt (h2.trans_lt (not_le.mp h1))
        exact (Node.key_lt_iff.mpr ⟨m, hagt, hlt'⟩).le
    · exact (caseC hm'm (hm'm.le.trans hmi)).elim

/-- Every pair has a valid bound `N` (GB1b Step 8; finiteness of `diff(s,t)`, hypothesis (a)). -/
theorem exists_valid (π : V → ℕ) (s t : Node.{u} V) (hD : (Node.diff s t).Finite) :
    ∃ N, Valid π N s t := by
  obtain ⟨M, hM⟩ := (hD.image fun ξ ↦ max (piB π (s.key ξ)) (piB π (t.key ξ))).bddAbove
  refine ⟨max M (max (piB π (s.key (min s.len t.len))) (piB π (t.key (min s.len t.len)))),
    fun ξ hξ hne ↦ ?_, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  have hs : ξ < s.len := hξ.trans_le (min_le_left _ _)
  have ht : ξ < t.len := hξ.trans_le (min_le_right _ _)
  have hmem : ξ ∈ Node.diff s t :=
    ⟨hs, ht, fun h ↦ hne (by rw [Node.key_of_lt hs, Node.key_of_lt ht, h])⟩
  have h := hM ⟨ξ, hmem, rfl⟩
  exact ⟨(le_max_left _ _).trans (h.trans (le_max_left _ _)),
    (le_max_right _ _).trans (h.trans (le_max_left _ _))⟩

variable (π)

/-- The type classes (GB1b Step 8, `K_τ`): pairs with comparison data `(b₁, b₂)`, valid bound `N`
and signature `S`. -/
def piece (𝓕 : Set (Node.{u} V)) (b₁ b₂ : Bool) (N : ℕ)
    (S : Finset (ℕ × WithBot V × WithBot V)) : Set (toLexSet 𝓕 × toLexSet 𝓕) :=
  {p | decide (p.1.node.len ≤ p.2.node.len) = b₁ ∧ decide (p.2.node.len ≤ p.1.node.len) = b₂ ∧
    Valid π N p.1.node p.2.node ∧ sig π N p.1.node p.2.node = ↑S}

variable {π}

/-- **Each type class is a chain** (GB1b, proof of Theorem 3). -/
theorem isChain_piece [LinearOrder V] (hπ : Monotone π) {𝓕 : Set (Node.{u} V)}
    (hfin : ∀ s ∈ 𝓕, ∀ N, {ξ | ∃ h : ξ < s.len, π (s.val ⟨ξ, h⟩) ≤ N}.Finite)
    (b₁ b₂ : Bool) (N : ℕ) (S : Finset (ℕ × WithBot V × WithBot V)) :
    IsChain (· ≤ ·) (piece π 𝓕 b₁ b₂ N S) := by
  have hF : ∀ x y : toLexSet 𝓕, (lowF π N x.node y.node).Finite :=
    fun x y ↦ (hfin _ x.node_mem N).subset (lowF_subset N _ _)
  have dir : ∀ p ∈ piece π 𝓕 b₁ b₂ N S, ∀ q ∈ piece π 𝓕 b₁ b₂ N S, p.1 < q.1 → p.2 ≤ q.2 := by
    rintro p ⟨hp1, hp2, hpv, hps⟩ q ⟨hq1, hq2, hqv, hqs⟩ hlt
    rw [toLexSet.le_iff_key_le]
    rw [toLexSet.lt_iff_key_lt] at hlt
    refine key_le_of_key_lt hπ (hF _ _) (hF _ _) ?_ ?_ hpv hqv (hps.trans hqs.symm) hlt
    · rw [← decide_eq_decide]
      exact hp1.trans hq1.symm
    · rw [← decide_eq_decide]
      exact hp2.trans hq2.symm
  rintro p hp q hq -
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl ⟨h.le, dir p hp q hq h⟩
  · rcases le_total p.2 q.2 with h' | h'
    · exact Or.inl ⟨h.le, h'⟩
    · exact Or.inr ⟨h.ge, h'⟩
  · exact Or.inr ⟨h.le, dir q hq p hp h⟩

/-- **Lemma 8.1**: every pair has a type. -/
theorem exists_mem_piece {𝓕 : Set (Node.{u} V)}
    (hcoh : ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (Node.diff s t).Finite)
    (hfin : ∀ s ∈ 𝓕, ∀ N, {ξ | ∃ h : ξ < s.len, π (s.val ⟨ξ, h⟩) ≤ N}.Finite)
    (p : toLexSet 𝓕 × toLexSet 𝓕) : ∃ b₁ b₂ N S, p ∈ piece π 𝓕 b₁ b₂ N S := by
  obtain ⟨N, hN⟩ := exists_valid π p.1.node p.2.node (hcoh _ p.1.node_mem _ p.2.node_mem)
  have hF : (sig π N p.1.node p.2.node).Finite :=
    ((hfin _ p.1.node_mem N).subset (lowF_subset N _ _)).image _
  exact ⟨_, _, N, hF.toFinset, rfl, rfl, hN, hF.coe_toFinset.symm⟩

end TypeChain

open TypeChain

/-- **Theorem 3 (Type-Chain Theorem)** (GB1b §1.5, Step 8), cover form: for a countable linear
order `V`, a monotone `π : V → ω` and `𝓕 ⊆ V^{<ω₁}` with (a) `diff(s,t)` finite and (b)
`{ξ < ht s : π(s ξ) ≤ N}` finite, `(𝓕, <_lex)²` is covered by countably many chains. -/
theorem exists_chain_cover_of_coherent_finiteToOne {V : Type} [LinearOrder V] [Countable V]
    (π : V → ℕ) (hπ : Monotone π) (𝓕 : Set (Node.{u} V))
    (hcoh : ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (Node.diff s t).Finite)
    (hfin : ∀ s ∈ 𝓕, ∀ N, {ξ | ∃ h : ξ < s.len, π (s.val ⟨ξ, h⟩) ≤ N}.Finite) :
    ∃ K : ℕ → Set (toLexSet 𝓕 × toLexSet 𝓕), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Bool × Bool × ℕ × Finset (ℕ × WithBot V × WithBot V))
  refine ⟨fun k ↦ piece π 𝓕 (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2, fun p ↦ ?_,
    fun k ↦ isChain_piece hπ hfin _ _ _ _⟩
  obtain ⟨b₁, b₂, N, S, hp⟩ := exists_mem_piece hcoh hfin p
  obtain ⟨k, hk⟩ := hf (b₁, b₂, N, S)
  refine ⟨k, ?_⟩
  change p ∈ piece π 𝓕 (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2
  rw [hk]
  exact hp

/-- **Theorem 3 (Type-Chain Theorem)** (GB1b §1.5, Step 8): if moreover `𝓕` is uncountable, then
`(𝓕, <_lex)` is Countryman. -/
theorem isCountryman_of_coherent_finiteToOne {V : Type} [LinearOrder V] [Countable V]
    (π : V → ℕ) (hπ : Monotone π) (𝓕 : Set (Node.{u} V)) (hU : ¬ 𝓕.Countable)
    (hcoh : ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (Node.diff s t).Finite)
    (hfin : ∀ s ∈ 𝓕, ∀ N, {ξ | ∃ h : ξ < s.len, π (s.val ⟨ξ, h⟩) ≤ N}.Finite) :
    IsCountryman (toLexSet 𝓕) :=
  ⟨uncountable_toLexSet hU, exists_chain_cover_of_coherent_finiteToOne π hπ 𝓕 hcoh hfin⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
