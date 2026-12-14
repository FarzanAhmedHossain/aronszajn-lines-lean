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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.Carrier

/-!
# K-gate, part 2: the poset `ReflCond T F τ i` (K1; K §1.5, §3.3 items 1–3, 5)

`ReflCond T F τ i` is PaperLib's `MrpCond` (`MappingReflectionPoset.lean`) with `SigmaR r`
replaced by `Σ^i` (`SigmaK`), the carrier `Ω₃` replaced by `KX β`, and the three `step_grow` fields
deleted (K §1.5). A condition is a countable, `⊆`-monotone (R1), continuous (R2) chain of countable
subsets of `X`, constant above its top (R0), reflecting into `Σ^i` below every limit `≤ top` (R3).
The order is end-extension.

* `ReflCond`, its `Preorder` (`le_def`) and `Nonempty` instances.
* `sing x` (`singletonCond`): top `0`, chain `≡ {x}`; `sing_injective`.
* `ext p Z` (`oneStepExt`, without the growth singletons): top `succ p.top`, chain
  `p.ch` up to `p.top` and `p̂ ∪ Z` above; `ext_le`, `ext_top`, `ext_ch_of_le`, `ext_ch_of_lt`.
* (EXT) `mem_ch_of_le_ext` (K §3.3 item 3; `mem_ext_chain_of_le_oneStep`) and
  `top_lt_of_le_ext`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset

variable {β : Type} (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β)))
  (τ : Omega1.{u} → ℕ → Node.{u} β) (i : ℕ)

/-- **Definition K1** (K §1.5, §5.1): the conditions of `𝒫_i = ReflCond(T, F, τ, i)`. A condition
is a pair `(top, ch)` with `ch : ω₁ → [X]^{≤ω}` such that (R0) `ch` is constant above `top`,
(R1) `ch` is `⊆`-monotone (needed for (EXT), the limit condition and K3 Step 3 item 4; K §4.2
item 1), (R2) `ch` is continuous at limits `≤ top`, and (R3) `ch` reflects into `Σ^i(ch ξ)` on a
final segment below every limit `ξ ≤ top`. -/
structure ReflCond : Type u where
  /-- The top index of the chain. -/
  top : Omega1.{u}
  /-- The chain of countable subsets of the carrier, constant above `top`. -/
  ch : Omega1.{u} → CountableSubset (KX.{u} β)
  /-- (R0) constancy above `top`. -/
  const_above : ∀ ξ, top < ξ → ch ξ = ch top
  /-- (R1) monotonicity (GF6 r2 issue 4(a)). -/
  mono : ∀ ξ η, ξ ≤ η → ch ξ ≤ ch η
  /-- (R2) continuity at every limit `ξ ≤ top`. -/
  cont : ∀ ξ ≤ top, Order.IsSuccLimit ξ →
    (ch ξ : Set (KX.{u} β)) = ⋃ (η : Omega1.{u}) (_ : η < ξ), (ch η : Set (KX.{u} β))
  /-- (R3) reflection into `Σ^i(ch ξ)` on a final segment of every limit `ξ ≤ top`. -/
  refl : ∀ ξ ≤ top, Order.IsSuccLimit ξ →
    ∃ ν₀ < ξ, ∀ ν, ν₀ < ν → ν < ξ → ch ν ∈ SigmaK T F τ i (ch ξ)

namespace ReflCond

variable {T F τ i}

/-- End-extension preorder (K §1.5; copy of `instPreorderMrpCond`): `q ≤ p` iff
`top_p ≤ top_q` and the chains agree on `[0, top_p]`. -/
instance instPreorder : Preorder (ReflCond T F τ i) where
  le q p := p.top ≤ q.top ∧ ∀ ξ ≤ p.top, q.ch ξ = p.ch ξ
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hab hbc :=
    ⟨hbc.1.trans hab.1, fun ξ hξ ↦ (hab.2 ξ (hξ.trans hbc.1)).trans (hbc.2 ξ hξ)⟩

theorem le_def {q p : ReflCond T F τ i} :
    q ≤ p ↔ p.top ≤ q.top ∧ ∀ ξ ≤ p.top, q.ch ξ = p.ch ξ :=
  Iff.rfl

theorem top_le_top {q p : ReflCond T F τ i} (h : q ≤ p) : p.top ≤ q.top :=
  h.1

theorem ch_eq_of_le {q p : ReflCond T F τ i} (h : q ≤ p) {ξ : Omega1.{u}} (hξ : ξ ≤ p.top) :
    q.ch ξ = p.ch ξ :=
  h.2 ξ hξ

/-- The top set `p̂ := ch_p(top_p)` contains every chain point (R1). -/
theorem ch_le_top (p : ReflCond T F τ i) (ξ : Omega1.{u}) : p.ch ξ ≤ p.ch p.top := by
  rcases le_total ξ p.top with h | h
  · exact p.mono ξ p.top h
  · rcases h.lt_or_eq with h | h
    · exact (p.const_above ξ h).le
    · rw [h]

end ReflCond

/-! ### `sing x` (K §1.5, §3.3 item 1) -/

/-- A limit is never `≤ 0`. -/
theorem not_isSuccLimit_of_le_bot {ξ : Omega1.{u}} (hξ : ξ ≤ ⊥) : ¬ Order.IsSuccLimit ξ :=
  fun hlim ↦ hlim.not_isMin (isMin_iff_eq_bot.mpr (le_bot_iff.mp hξ))

/-- `sing(x)`: top `0` and chain `≡ {x}` (K §1.5; `singletonCond`). -/
noncomputable def sing (x : KX.{u} β) : ReflCond T F τ i where
  top := ⊥
  ch _ := CountableSubset.singleton x
  const_above _ _ := rfl
  mono _ _ _ := le_rfl
  cont _ hξ hlim := (not_isSuccLimit_of_le_bot hξ hlim).elim
  refl _ hξ hlim := (not_isSuccLimit_of_le_bot hξ hlim).elim

variable {T F τ i}

@[simp] theorem sing_top (x : KX.{u} β) : (sing T F τ i x).top = ⊥ :=
  rfl

@[simp] theorem sing_ch (x : KX.{u} β) (ξ : Omega1.{u}) :
    (sing T F τ i x).ch ξ = CountableSubset.singleton x :=
  rfl

theorem mem_sing_ch (x : KX.{u} β) (ξ : Omega1.{u}) : x ∈ (sing T F τ i x).ch ξ :=
  CountableSubset.mem_singleton_iff.mpr rfl

/-- `sing` is injective (compare `ch 0`; K §1.6, `sC` injective, as in the template). -/
theorem sing_injective : Function.Injective (sing T F τ i : KX.{u} β → ReflCond T F τ i) := by
  intro x y h
  have hx : x ∈ (sing T F τ i y).ch ⊥ := h ▸ mem_sing_ch x ⊥
  exact CountableSubset.mem_singleton_iff.mp hx

/-- **`Nonempty 𝒫_i`** (K §3.3 item 5): `sing (o 0)`. -/
noncomputable instance ReflCond.instNonempty : Nonempty (ReflCond T F τ i) :=
  ⟨sing T F τ i (Sum.inl ⊥)⟩

/-! ### `ext p Z` (K §1.5, §3.3 items 2–3) -/

/-- `ext(p, Z)`: top `succ(top_p)`; `ch(ξ) := ch_p(ξ)` for `ξ ≤ top_p` and `p̂ ∪ Z` above
(K §1.5; `oneStepExt`, without the growth singletons). -/
noncomputable def ext (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) :
    ReflCond T F τ i where
  top := Order.succ p.top
  ch ξ := if ξ ≤ p.top then p.ch ξ else p.ch p.top ⊔ Z
  const_above ξ hξ := by
    have h1 : ¬ ξ ≤ p.top := not_le.mpr ((Order.lt_succ p.top).trans hξ)
    have h2 : ¬ Order.succ p.top ≤ p.top := not_le.mpr (Order.lt_succ p.top)
    simp only [h1, h2, ↓reduceIte]
  mono ξ η hξη := by
    by_cases hη : η ≤ p.top
    · simp only [hξη.trans hη, hη, ↓reduceIte]
      exact p.mono ξ η hξη
    · by_cases hξ : ξ ≤ p.top
      · simp only [hξ, hη, ↓reduceIte]
        exact (p.mono ξ p.top hξ).trans le_sup_left
      · simp only [hξ, hη, ↓reduceIte, le_rfl]
  cont ξ hξ hlim := by
    have hξle : ξ ≤ p.top := Order.le_of_lt_succ
      (lt_of_le_of_ne hξ fun heq ↦ Order.not_isSuccLimit_succ p.top (heq ▸ hlim))
    simp only [hξle, ↓reduceIte]
    rw [p.cont ξ hξle hlim]
    ext x
    simp only [mem_iUnion]
    refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
    simp only [hη.le.trans hξle, ↓reduceIte]
  refl ξ hξ hlim := by
    have hξle : ξ ≤ p.top := Order.le_of_lt_succ
      (lt_of_le_of_ne hξ fun heq ↦ Order.not_isSuccLimit_succ p.top (heq ▸ hlim))
    simp only [hξle, ↓reduceIte]
    obtain ⟨ν₀, hν₀, hrefl⟩ := p.refl ξ hξle hlim
    refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
    simp only [hν2.le.trans hξle, ↓reduceIte]
    exact hrefl ν hν1 hν2

@[simp] theorem ext_top (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) :
    (ext p Z).top = Order.succ p.top :=
  rfl

theorem ext_ch_of_le (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) {ξ : Omega1.{u}}
    (hξ : ξ ≤ p.top) : (ext p Z).ch ξ = p.ch ξ := by
  change (if ξ ≤ p.top then p.ch ξ else p.ch p.top ⊔ Z) = p.ch ξ
  simp only [hξ, ↓reduceIte]

theorem ext_ch_of_lt (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) {ξ : Omega1.{u}}
    (hξ : p.top < ξ) : (ext p Z).ch ξ = p.ch p.top ⊔ Z := by
  change (if ξ ≤ p.top then p.ch ξ else p.ch p.top ⊔ Z) = p.ch p.top ⊔ Z
  simp only [not_le.mpr hξ, ↓reduceIte]

/-- `ext p Z ≤ p` (K §3.3 item 2; `oneStepExt_le`). -/
theorem ext_le (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) : ext p Z ≤ p :=
  ⟨(Order.lt_succ p.top).le, fun _ hξ ↦ ext_ch_of_le p Z hξ⟩

/-- The top set of `ext p Z` is `p̂ ∪ Z` (`extra_le_oneStepExt_chain`). -/
theorem ext_ch_top (p : ReflCond T F τ i) (Z : CountableSubset (KX.{u} β)) :
    (ext p Z).ch (ext p Z).top = p.ch p.top ⊔ Z :=
  ext_ch_of_lt p Z (Order.lt_succ p.top)

/-- If `q ≤ ext p Z`, then `top_p < top_q` (K §3.3 item 3). -/
theorem top_lt_of_le_ext {p q : ReflCond T F τ i} {Z : CountableSubset (KX.{u} β)}
    (hq : q ≤ ext p Z) : p.top < q.top :=
  (Order.lt_succ p.top).trans_le hq.1

/-- **(EXT)** (K §3.3 item 3; `mem_ext_chain_of_le_oneStep`): if `q ≤ ext(p, Z)`, `x ∈ Z`
and `ξ > top_p`, then `x ∈ ch_q(ξ)`. This is where (R1) is used. -/
theorem mem_ch_of_le_ext {p q : ReflCond T F τ i} {Z : CountableSubset (KX.{u} β)}
    {x : KX.{u} β} {ξ : Omega1.{u}} (hq : q ≤ ext p Z) (hx : x ∈ Z) (hξ : p.top < ξ) :
    x ∈ q.ch ξ := by
  have h1 : x ∈ (ext p Z).ch (Order.succ p.top) := by
    rw [← ext_top p Z, ext_ch_top]
    exact Or.inr hx
  have h2 : (ext p Z).ch (Order.succ p.top) = q.ch (Order.succ p.top) :=
    (hq.2 (Order.succ p.top) le_rfl).symm
  exact q.mono (Order.succ p.top) ξ (Order.succ_le_of_lt hξ) (h2 ▸ h1)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
