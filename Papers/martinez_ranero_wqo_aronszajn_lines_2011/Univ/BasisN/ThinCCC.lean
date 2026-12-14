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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Basic
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Baumgartner
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC
import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma521

/-!
# G1c Part B, Lemma B1: the poset `P_Z` has the ccc

`BinCond E Z` is the poset `P_Z = {p ⊆ Z finite : BIN_E(p)}`, `q ≤ p ↔ p ⊆ q` (G1c Part B,
§5.2). `hasCCC_binCond` is Lemma B1. The proof follows G1c Part B, Steps 1–7:

* Step 1: Δ-system (`Set.exists_not_countable_pairwise_inter_eq`) and re-indexing along `ω₁`.
* Step 2: `exists_isClub_le_len_finset` (tails start high).
* Step 3: `splitSet`, `splitLevel` (`ζ(ξ) = next_E (max (H_ξ ∩ ξ))`) and Fodor's lemma.
* Step 4: pigeonhole on `{x ↾ ζ : x ∈ q′_ξ}` (a finite subset of the countable level `R_ζ`).
  We pigeonhole on this finite set, not on an enumeration; Steps 6–7 only use that the tails
  of `q_ξ`, `q_η` restrict to the same set at `ζ`.
* Step 6: G1a Lemma 2 (`ClubIso.exists_pair_incomparable`) on `{x ↾ ξ : x ∈ q′_ξ}`.
* Step 7: `isBinMeet_union`.

The tail-size bookkeeping of Step 1 (`|q′_ξ| = n ≥ 1`) is not needed in this form.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set Cardinal

variable {β : Type}

/-! ### Helpers on nodes -/

/-- If `x ⊥ y` agree below `γ ≤ len x, len y`, then `γ ≤ Δ(x,y)`. -/
theorem le_delta_of_trunc_eq {x y : Node.{u} β} (h : IsTreeIncompatible x y) {γ : Omega1.{u}}
    (hx : γ ≤ x.len) (hy : γ ≤ y.len) (he : x.trunc γ = y.trunc γ) : γ ≤ Node.delta x y := by
  rw [Moore2006.Node.trunc_eq_trunc_iff hx hy] at he
  by_contra hlt
  rw [not_le] at hlt
  have hmem : Node.delta x y ∈ Node.diff x y ∩ Iio γ := ⟨Node.delta_mem_diff h, hlt⟩
  rw [he] at hmem
  exact hmem

/-- If `θ ≤ Δ(x,y)` and `θ ≤ len x, len y`, then `x ↾ θ = y ↾ θ`. -/
theorem trunc_eq_of_le_delta {x y : Node.{u} β} {θ : Omega1.{u}} (hx : θ ≤ x.len)
    (hy : θ ≤ y.len) (hθ : θ ≤ Node.delta x y) : x.trunc θ = y.trunc θ := by
  rw [Moore2006.Node.trunc_eq_trunc_iff hx hy]
  refine eq_empty_of_forall_notMem fun α ⟨hα, hαθ⟩ ↦ ?_
  exact absurd (hθ.trans (Node.delta_le hα)) (not_le.mpr hαθ)

/-- `(x ↾ θ) ↾ γ = x ↾ γ` for `γ ≤ θ`. -/
theorem trunc_trunc_of_le (x : Node.{u} β) {γ θ : Omega1.{u}} (h : γ ≤ θ) :
    (x.trunc θ).trunc γ = x.trunc γ := by
  rw [Node.trunc_trunc, min_eq_right h]

/-! ### The poset `P_Z` -/

/-- **The poset `P_Z`** (G1c Part B; §5.2): finite `p ⊆ Z` with `BIN_E(p)`, ordered by
`q ≤ p ↔ p ⊆ q`. -/
def BinCond (E : Set Omega1.{u}) (Z : Set (Node.{u} β)) : Type u :=
  {p : Finset (Node.{u} β) // (p : Set (Node.{u} β)) ⊆ Z ∧ IsBinMeet E (p : Set (Node.{u} β))}

instance (E : Set Omega1.{u}) (Z : Set (Node.{u} β)) : Preorder (BinCond E Z) where
  le p q := q.1 ⊆ p.1
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ hpq hqr := Finset.Subset.trans hqr hpq

theorem BinCond.le_def {E : Set Omega1.{u}} {Z : Set (Node.{u} β)} {p q : BinCond E Z} :
    p ≤ q ↔ q.1 ⊆ p.1 :=
  Iff.rfl

/-! ### Step 2: tails start high -/

/-- **Step 2** (G1c B1): for pairwise disjoint finite sets of nodes of an A-tree indexed by `ω₁`,
there is a club `C` such that for `ξ ∈ C` every element of the `ξ`-th set has length `≥ ξ`. -/
theorem exists_isClub_le_len_finset {R : Set (Node.{u} β)} (hR : IsATree R)
    {t : Omega1.{u} → Finset (Node.{u} β)} (htR : ∀ ξ, ∀ x ∈ t ξ, x ∈ R)
    (hdisj : Pairwise fun ξ η ↦ Disjoint (t ξ) (t η)) :
    ∃ C : Set Omega1.{u}, IsClub C ∧ ∀ ξ ∈ C, ∀ x ∈ t ξ, ξ ≤ x.len := by
  have hsub : ∀ x : Node.{u} β, ({ξ | x ∈ t ξ} : Set Omega1.{u}).Subsingleton := by
    intro x ξ hξ η hη
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hξ hη
  have hcount : ∀ γ : Omega1.{u}, {ξ | ∃ x ∈ t ξ, x.len < γ}.Countable := by
    intro γ
    refine ((countable_setOf_len_lt hR.countable_level γ).biUnion fun x _ ↦
      (hsub x).countable).mono fun ξ ⟨x, hx, hlt⟩ ↦ ?_
    exact mem_biUnion (x := x) ⟨htR ξ x hx, hlt⟩ hx
  choose g hg using fun γ ↦ Omega1.exists_gt_of_countable (hcount γ)
  have hℋ : ({g, Order.succ} : Set (Omega1.{u} → Omega1.{u})).Countable :=
    (countable_singleton _).insert _
  refine ⟨closurePoints {g, Order.succ}, isClub_closurePoints hℋ, fun ξ hξ x hx ↦ ?_⟩
  have hlim : IsSuccLimit ξ := isSuccLimit_of_mem_closurePoints (mem_insert_of_mem _ rfl) hξ
  by_contra hlt
  rw [not_le] at hlt
  have hγ : succ x.len < ξ := hlim.succ_lt hlt
  have h1 : ξ < g (succ x.len) := hg _ ξ ⟨x, hx, lt_succ _⟩
  exact absurd (hξ.2 g (mem_insert _ _) _ hγ) (not_lt.mpr h1.le)

/-! ### Step 3: the split level `ζ(ξ)` -/

/-- `H_ξ` (G1c B1 Step 3): the splitting heights `Δ(x,y)` of pairs of `q` together with the heights
of the elements of `r` (pairs `x = y` contribute the junk value `Δ(x,x) = 0`, which is harmless). -/
noncomputable def splitSet (q r : Finset (Node.{u} β)) : Finset Omega1.{u} :=
  ((q ×ˢ q).image fun p ↦ Node.delta p.1 p.2) ∪ r.image fun x ↦ x.len

/-- `ζ(ξ) = min (E ∖ (max (H_ξ ∩ ξ) + 1))` (G1c B1 Step 3), written `next_E (sup (H_ξ ∩ ξ))`. -/
noncomputable def splitLevel (E : Set Omega1.{u}) (H : Finset Omega1.{u}) (ξ : Omega1.{u}) :
    Omega1.{u} :=
  nextE E (sSup ((H : Set Omega1.{u}) ∩ Iio ξ))

theorem splitLevel_mem {E : Set Omega1.{u}} (hE : IsCofinal E) (H : Finset Omega1.{u})
    (ξ : Omega1.{u}) : splitLevel E H ξ ∈ E :=
  nextE_mem hE _

/-- Every element of `H_ξ ∩ ξ` lies below `ζ(ξ)` (G1c B1 Step 3 (a), (b)). -/
theorem lt_splitLevel {E : Set Omega1.{u}} (hE : IsCofinal E) {H : Finset Omega1.{u}}
    {ξ h : Omega1.{u}} (hh : h ∈ H) (hξ : h < ξ) : h < splitLevel E H ξ :=
  (le_csSup ((H.finite_toSet.inter_of_left _).bddAbove) ⟨hh, hξ⟩).trans_lt (lt_nextE hE _)

/-- `ζ(ξ) < ξ` for `ξ ∈ acc E` (G1c B1 Step 3: `ξ` is a limit point of `E`). -/
theorem splitLevel_lt {E : Set Omega1.{u}} {ξ : Omega1.{u}} (hξ : ξ ∈ acc E)
    (H : Finset Omega1.{u}) : splitLevel E H ξ < ξ := by
  obtain ⟨ζ₀, hζ₀, hsub⟩ := Moore2006B.exists_lt_of_finite_subset_Iio
    (H.finite_toSet.inter_of_left _) (isSuccLimit_of_mem_acc hξ) inter_subset_right
  obtain ⟨e, he, hζ₀e, heξ⟩ := hξ.2 ζ₀ hζ₀
  have hs : sSup ((H : Set Omega1.{u}) ∩ Iio ξ) ≤ ζ₀ := csSup_le' fun a ha ↦ (hsub ha).le
  exact (nextE_le he (hs.trans_lt hζ₀e)).trans_lt heξ

/-! ### Step 7: the union satisfies `BIN_E` -/

/-- **Step 7** (G1c B1): `q_ξ ∪ q_η` satisfies `BIN_E`. Hypotheses: `ξ < η`, `ξ, ζ ∈ E`,
`ζ < ξ`; (a) the root `r` has heights `< ζ`; the tails of `q_ξ`, `q_η` have heights `≥ ξ`, `≥ η`
(Step 2); (b) splitting heights in `q_ξ` (`q_η`) are `< ζ` or `≥ ξ` (`≥ η`) (Step 3); the tails of
`q_η` restrict to `ζ` like tails of `q_ξ` (Step 4); and (★★) (Step 6). -/
theorem isBinMeet_union {E : Set Omega1.{u}} {Z : Set (Node.{u} β)}
    (hZa : IsAntichain (· ≤ ·) Z) {qξ qη r : Finset (Node.{u} β)} {ξ η ζ : Omega1.{u}}
    (hqξZ : (qξ : Set (Node.{u} β)) ⊆ Z) (hqηZ : (qη : Set (Node.{u} β)) ⊆ Z)
    (hBξ : IsBinMeet E (qξ : Set (Node.{u} β))) (hBη : IsBinMeet E (qη : Set (Node.{u} β)))
    (hrξ : r ⊆ qξ) (hξη : ξ < η) (hξE : ξ ∈ E) (hζE : ζ ∈ E) (hζξ : ζ < ξ)
    (hr : ∀ x ∈ r, x.len < ζ)
    (hlξ : ∀ x ∈ qξ, x ∉ r → ξ ≤ x.len) (hlη : ∀ x ∈ qη, x ∉ r → η ≤ x.len)
    (hHξ : ∀ x ∈ qξ, ∀ y ∈ qξ, x ≠ y → Node.delta x y < ξ → Node.delta x y < ζ)
    (hHη : ∀ x ∈ qη, ∀ y ∈ qη, x ≠ y → Node.delta x y < η → Node.delta x y < ζ)
    (himg : ∀ x ∈ qη, x ∉ r → ∃ y ∈ qξ, y ∉ r ∧ y.trunc ζ = x.trunc ζ)
    (hinc : ∀ x ∈ qξ, x ∉ r → ∀ y ∈ qη, y ∉ r → ¬ x.trunc ξ ≤ y.trunc η) :
    IsBinMeet E ((qξ : Set (Node.{u} β)) ∪ (qη : Set (Node.{u} β))) := by
  intro γ hγ w hw x₁ hx₁ x₂ hx₂ x₃ hx₃ h₁ h₂ h₃
  simp only [mem_union, Finset.mem_coe] at hx₁ hx₂ hx₃
  set γp := nextE E γ with hγp
  have hwtr : ∀ {x : Node.{u} β}, w < x → x.trunc γ = w := fun {x} hx ↦ by
    have := Node.eq_trunc_of_le hx.le
    rwa [hw] at this
  have hγlt : ∀ {x : Node.{u} β}, w < x → γ < x.len := fun {x} hx ↦ hw ▸ Node.len_lt_of_lt hx
  rcases lt_or_ge γ ζ with hγζ | hζγ
  · -- Case `γ < ζ`: every element of `q_η` above `w` has a partner in `q_ξ`
    have hγpζ : γp ≤ ζ := nextE_le hζE hγζ
    have partner : ∀ x, x ∈ qξ ∨ x ∈ qη → w < x →
        ∃ y ∈ qξ, w < y ∧ y.trunc γp = x.trunc γp := by
      intro x hx hwx
      by_cases hxξ : x ∈ qξ
      · exact ⟨x, hxξ, hwx, rfl⟩
      have hxη : x ∈ qη := hx.resolve_left hxξ
      have hxr : x ∉ r := fun h ↦ hxξ (hrξ h)
      obtain ⟨y, hy, hyr, hyx⟩ := himg x hxη hxr
      have hζy : ζ < y.len := hζξ.trans_le (hlξ y hy hyr)
      refine ⟨y, hy, lt_of_le_of_ne ?_ fun h ↦ ?_, ?_⟩
      · have h1 : y.trunc γ = w := by
          rw [← hwtr hwx, ← trunc_trunc_of_le y hγζ.le, ← trunc_trunc_of_le x hγζ.le, hyx]
        rw [← h1]
        exact Node.trunc_le y γ
      · have hlen : w.len = y.len := by rw [h]
        rw [hw] at hlen
        exact absurd hlen (hγζ.trans hζy).ne
      · rw [← trunc_trunc_of_le y hγpζ, ← trunc_trunc_of_le x hγpζ, hyx]
    obtain ⟨y₁, hy₁, hwy₁, e₁⟩ := partner x₁ hx₁ h₁
    obtain ⟨y₂, hy₂, hwy₂, e₂⟩ := partner x₂ hx₂ h₂
    obtain ⟨y₃, hy₃, hwy₃, e₃⟩ := partner x₃ hx₃ h₃
    rw [← e₁, ← e₂, ← e₃]
    exact hBξ γ hγ w hw y₁ hy₁ y₂ hy₂ y₃ hy₃ hwy₁ hwy₂ hwy₃
  · -- Case `ζ ≤ γ`: the root contributes nothing
    have hnr : ∀ x, w < x → x ∉ r := fun x hwx hxr ↦
      lt_asymm ((hr x hxr).trans_le hζγ) (hγlt hwx)
    have same : ∀ {q : Finset (Node.{u} β)} {θ : Omega1.{u}}, (q : Set (Node.{u} β)) ⊆ Z →
        (∀ x ∈ q, x ∉ r → θ ≤ x.len) →
        (∀ x ∈ q, ∀ y ∈ q, x ≠ y → Node.delta x y < θ → Node.delta x y < ζ) → γp ≤ θ →
        ∀ x ∈ q, ∀ y ∈ q, w < x → w < y → x.trunc γp = y.trunc γp := by
      intro q θ hqZ hl hH hγpθ x hx y hy hwx hwy
      by_cases hxy : x = y
      · rw [hxy]
      have hinc' : IsTreeIncompatible x y :=
        ⟨hZa (hqZ hx) (hqZ hy) hxy, hZa (hqZ hy) (hqZ hx) (Ne.symm hxy)⟩
      have hθx := hl x hx (hnr x hwx)
      have hθy := hl y hy (hnr y hwy)
      have hΔγ : γ ≤ Node.delta x y :=
        le_delta_of_trunc_eq hinc' (hγlt hwx).le (hγlt hwy).le (by rw [hwtr hwx, hwtr hwy])
      have hΔθ : θ ≤ Node.delta x y := by
        by_contra hlt
        exact absurd (hH x hx y hy hxy (not_le.mp hlt)) (not_lt.mpr (hζγ.trans hΔγ))
      rw [← trunc_trunc_of_le x hγpθ, ← trunc_trunc_of_le y hγpθ,
        trunc_eq_of_le_delta hθx hθy hΔθ]
    rcases lt_or_ge γ ξ with hγξ | hξγ
    · -- `ζ ≤ γ < ξ`: two of the three lie in the same tail
      have hγpξ : γp ≤ ξ := nextE_le hξE hγξ
      have Sξ := same hqξZ hlξ hHξ hγpξ
      have Sη := same hqηZ hlη hHη (hγpξ.trans hξη.le)
      rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2 <;> rcases hx₃ with h3 | h3
      · exact Or.inl (Sξ x₁ h1 x₂ h2 h₁ h₂)
      · exact Or.inl (Sξ x₁ h1 x₂ h2 h₁ h₂)
      · exact Or.inr (Or.inr (Sξ x₁ h1 x₃ h3 h₁ h₃))
      · exact Or.inr (Or.inl (Sη x₂ h2 x₃ h3 h₂ h₃))
      · exact Or.inr (Or.inl (Sξ x₂ h2 x₃ h3 h₂ h₃))
      · exact Or.inr (Or.inr (Sη x₁ h1 x₃ h3 h₁ h₃))
      · exact Or.inl (Sη x₁ h1 x₂ h2 h₁ h₂)
      · exact Or.inl (Sη x₁ h1 x₂ h2 h₁ h₂)
    · -- `ξ ≤ γ`: by (★★) only one of `q_ξ`, `q_η` has elements above `w`
      have cross : ∀ x ∈ qξ, ∀ y ∈ qη, w < x → w < y → False := by
        intro x hx y hy hwx hwy
        refine hinc x hx (hnr x hwx) y hy (hnr y hwy) ?_
        have ex : x.trunc ξ = w.trunc ξ := by
          rw [← hwtr hwx, trunc_trunc_of_le x hξγ]
        have ey : y.trunc ξ = w.trunc ξ := by
          rw [← hwtr hwy, trunc_trunc_of_le y hξγ]
        rw [ex, ← ey, ← trunc_trunc_of_le y hξη.le]
        exact Node.trunc_le _ _
      rcases hx₁ with h1 | h1
      · have h2 : x₂ ∈ qξ := hx₂.resolve_right fun h ↦ cross x₁ h1 x₂ h h₁ h₂
        have h3 : x₃ ∈ qξ := hx₃.resolve_right fun h ↦ cross x₁ h1 x₃ h h₁ h₃
        exact hBξ γ hγ w hw x₁ h1 x₂ h2 x₃ h3 h₁ h₂ h₃
      · have h2 : x₂ ∈ qη := hx₂.resolve_left fun h ↦ cross x₂ h x₁ h1 h₂ h₁
        have h3 : x₃ ∈ qη := hx₃.resolve_left fun h ↦ cross x₃ h x₁ h1 h₃ h₁
        exact hBη γ hγ w hw x₁ h1 x₂ h2 x₃ h3 h₁ h₂ h₃

/-! ### Lemma B1 -/

/-- **Lemma B1**, core (G1c Part B, Steps 2–7): among `ω₁` conditions forming a Δ-system with root
`r`, two have a union satisfying `BIN_E`. -/
theorem exists_ne_isBinMeet_union {R : Set (Node.{u} β)} (hR : IsATree R) {E : Set Omega1.{u}}
    (hE : IsClub E) {Z : Set (Node.{u} β)} (hZR : Z ⊆ R) (hZa : IsAntichain (· ≤ ·) Z)
    {q : Omega1.{u} → Finset (Node.{u} β)} (hqZ : ∀ ξ, (q ξ : Set (Node.{u} β)) ⊆ Z)
    (hqB : ∀ ξ, IsBinMeet E (q ξ : Set (Node.{u} β))) {r : Finset (Node.{u} β)}
    (hr : ∀ ξ, r ⊆ q ξ) (hqr : Pairwise fun ξ η ↦ ∀ x ∈ q ξ, x ∈ q η → x ∈ r) :
    ∃ ξ η, ξ ≠ η ∧ IsBinMeet E ((q ξ : Set (Node.{u} β)) ∪ (q η : Set (Node.{u} β))) := by
  classical
  -- the tails `q′_ξ = q_ξ ∖ r`
  set t : Omega1.{u} → Finset (Node.{u} β) := fun ξ ↦ q ξ \ r with ht
  have htR : ∀ ξ, ∀ x ∈ t ξ, x ∈ R := fun ξ x hx ↦ hZR (hqZ ξ (Finset.mem_sdiff.mp hx).1)
  have htdisj : Pairwise fun ξ η ↦ Disjoint (t ξ) (t η) := by
    intro ξ η hne
    refine Finset.disjoint_left.mpr fun x hxξ hxη ↦ ?_
    rw [Finset.mem_sdiff] at hxξ hxη
    exact hxξ.2 (hqr hne x hxξ.1 hxη.1)
  -- Step 2
  obtain ⟨C1, hC1, hC1t⟩ := exists_isClub_le_len_finset hR htR htdisj
  have hlen : ∀ ξ ∈ C1, ∀ x ∈ q ξ, x ∉ r → ξ ≤ x.len := fun ξ hξ x hx hxr ↦
    hC1t ξ hξ x (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
  -- `Ξ₀ = C₁ ∩ acc E ∩ (max len r, ω₁)`
  set ρ : Omega1.{u} := r.sup fun x ↦ x.len with hρ
  set Ξ0 := C1 ∩ acc E ∩ Ioi ρ with hΞ0
  have hΞ0club : IsClub Ξ0 :=
    Omega1.isClub_inter (Omega1.isClub_inter hC1 (isClub_acc hE)) (isClub_Ioi ρ)
  -- Step 3: the split level and Fodor's lemma
  set zf : Omega1.{u} → Omega1.{u} := fun ξ ↦ splitLevel E (splitSet (q ξ) r) ξ with hzf
  obtain ⟨ζ, hζst⟩ := exists_isStationary_preimage_singleton (f := zf) Omega1.cof_ne_aleph0
    (hΞ0club.isStationary Omega1.cof_ne_aleph0) fun ξ hξ ↦ splitLevel_lt hξ.1.2 _
  set Ξ1 := Ξ0 ∩ zf ⁻¹' {ζ} with hΞ1
  have hΞ1unc : ¬ Ξ1.Countable := Minimality.not_countable_of_isStationary hζst
  have hζlt : ∀ ξ ∈ Ξ1, ζ < ξ := fun ξ hξ ↦ by
    have h := splitLevel_lt hξ.1.1.2 (splitSet (q ξ) r)
    have hz : zf ξ = ζ := hξ.2
    rw [← hz]
    exact h
  have hζE : ζ ∈ E := by
    obtain ⟨ξ, hξ⟩ := nonempty_of_not_countable hΞ1unc
    have hz : zf ξ = ζ := hξ.2
    rw [← hz]
    exact splitLevel_mem hE.isCofinal _ _
  have hsplit : ∀ ξ ∈ Ξ1, ∀ x ∈ q ξ, ∀ y ∈ q ξ, x ≠ y → Node.delta x y < ξ →
      Node.delta x y < ζ := by
    intro ξ hξ x hx y hy _ hlt
    have hz : zf ξ = ζ := hξ.2
    rw [← hz]
    refine lt_splitLevel hE.isCofinal (Finset.mem_union_left _ ?_) hlt
    exact Finset.mem_image_of_mem (fun p : Node.{u} β × Node.{u} β ↦ Node.delta p.1 p.2)
      (Finset.mk_mem_product hx hy)
  have hroot : ∀ ξ ∈ Ξ1, ∀ x ∈ r, x.len < ζ := by
    intro ξ hξ x hx
    have hz : zf ξ = ζ := hξ.2
    rw [← hz]
    refine lt_splitLevel hE.isCofinal (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun x : Node.{u} β ↦ x.len) hx)) ?_
    exact (Finset.le_sup (f := fun x : Node.{u} β ↦ x.len) hx).trans_lt hξ.1.2
  -- Step 4: pigeonhole on the restrictions of the tails to `ζ`
  have hmaps : MapsTo (fun ξ ↦ (t ξ).image fun x ↦ x.trunc ζ) Ξ1
      {s : Finset (Node.{u} β) | (s : Set (Node.{u} β)) ⊆ level R ζ} := by
    intro ξ hξ v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨hR.isLowerSet (Node.trunc_le y ζ) (htR ξ y hy), Node.len_trunc_of_le ?_⟩
    exact (hζlt ξ hξ).le.trans (hC1t ξ hξ.1.1.1 y hy)
  obtain ⟨𝒞, -, hΞ2unc⟩ := ClubIso.exists_not_countable_fiber_of_mapsTo hΞ1unc
    (ClubIso.countable_setOf_finset_subset (hR.countable_level ζ)) hmaps
  -- Step 6: G1a Lemma 2 on `x_ξ = {x ↾ ξ : x ∈ q′_ξ}`
  set xf : Omega1.{u} → Finset (Node.{u} β) := fun ξ ↦ (t ξ).image fun x ↦ x.trunc ξ with hxf
  have hxfR : ∀ ξ ∈ {ξ | ξ ∈ Ξ1 ∧ (t ξ).image (fun x ↦ x.trunc ζ) = 𝒞}, ∀ v ∈ xf ξ, v ∈ R := by
    intro ξ _ v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hR.isLowerSet (Node.trunc_le y ξ) (htR ξ y hy)
  have hxflen : ∀ ξ ∈ C1, ∀ v ∈ xf ξ, v.len = ξ := by
    intro ξ hξ v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact Node.len_trunc_of_le (hC1t ξ hξ y hy)
  have hxfdisj : ∀ ξ ∈ {ξ | ξ ∈ Ξ1 ∧ (t ξ).image (fun x ↦ x.trunc ζ) = 𝒞},
      ∀ η ∈ {ξ | ξ ∈ Ξ1 ∧ (t ξ).image (fun x ↦ x.trunc ζ) = 𝒞}, ξ ≠ η →
        Disjoint (xf ξ) (xf η) := by
    intro ξ hξ η hη hne
    refine Finset.disjoint_left.mpr fun v hvξ hvη ↦ hne ?_
    rw [← hxflen ξ hξ.1.1.1.1 v hvξ, hxflen η hη.1.1.1.1 v hvη]
  obtain ⟨ξ, hξ, η, hη, hne, hincomp⟩ :=
    ClubIso.exists_pair_incomparable hR hΞ2unc xf hxfR hxfdisj
  -- Step 7 for an ordered pair
  have main : ∀ ξ ∈ {ξ | ξ ∈ Ξ1 ∧ (t ξ).image (fun x ↦ x.trunc ζ) = 𝒞},
      ∀ η ∈ {ξ | ξ ∈ Ξ1 ∧ (t ξ).image (fun x ↦ x.trunc ζ) = 𝒞}, ξ < η →
      (∀ u ∈ xf ξ, ∀ v ∈ xf η, ¬ u ≤ v ∧ ¬ v ≤ u) →
      IsBinMeet E ((q ξ : Set (Node.{u} β)) ∪ (q η : Set (Node.{u} β))) := by
    intro ξ hξ η hη hξη hinc
    have hξC1 : ξ ∈ C1 := hξ.1.1.1.1
    have hηC1 : η ∈ C1 := hη.1.1.1.1
    refine isBinMeet_union hZa (hqZ ξ) (hqZ η) (hqB ξ) (hqB η) (hr ξ) hξη
      (acc_subset hE.dirSupClosed hξ.1.1.1.2) hζE (hζlt ξ hξ.1) (hroot ξ hξ.1)
      (hlen ξ hξC1) (hlen η hηC1) (hsplit ξ hξ.1) (hsplit η hη.1) ?_ ?_
    · intro x hx hxr
      have hmem : x.trunc ζ ∈ (t ξ).image fun x ↦ x.trunc ζ := by
        rw [hξ.2, ← hη.2]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      exact ⟨y, (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2, hyx⟩
    · intro x hx hxr y hy hyr
      exact (hinc _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)) _
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hy, hyr⟩))).1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨ξ, η, hne, main ξ hξ η hη hlt hincomp⟩
  · refine ⟨η, ξ, hne.symm, main η hη ξ hξ hlt fun u hu v hv ↦ ?_⟩
    exact (hincomp v hv u hu).symm

/-- **Lemma B1** (G1c Part B): for an Aronszajn tree `R`, a club `E` and an antichain `Z ⊆ R`, the
poset `P_Z` has the ccc. -/
theorem hasCCC_binCond {R : Set (Node.{u} β)} (hR : IsATree R) {E : Set Omega1.{u}}
    (hE : IsClub E) {Z : Set (Node.{u} β)} (hZR : Z ⊆ R) (hZa : IsAntichain (· ≤ ·) Z) :
    Forcing.HasCCC (BinCond E Z) := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  by_contra hAunc
  obtain ⟨p, hpinj, hpA⟩ := Minimality.exists_injective_omega1 hAunc
  -- Step 1: Δ-system
  obtain ⟨J, -, r, hJunc, hrJ, hJpw⟩ :=
    exists_not_countable_pairwise_inter_eq (F := fun ν ↦ (p ν).1) Omega1.not_countable_univ
  obtain ⟨g, hginj, hgJ⟩ := Minimality.exists_injective_omega1 hJunc
  obtain ⟨ξ, η, hne, hbin⟩ := exists_ne_isBinMeet_union hR hE hZR hZa
    (q := fun ξ ↦ (p (g ξ)).1) (fun ξ ↦ (p (g ξ)).2.1) (fun ξ ↦ (p (g ξ)).2.2) (r := r)
    (fun ξ ↦ hrJ _ (hgJ ξ)) fun ξ η hne x hxξ hxη ↦ by
      have hx : x ∈ (p (g ξ)).1 ∩ (p (g η)).1 := Finset.mem_inter.mpr ⟨hxξ, hxη⟩
      rwa [hJpw (hgJ ξ) (hgJ η) (hginj.ne hne)] at hx
  have hne' : p (g ξ) ≠ p (g η) := (hpinj.comp hginj).ne hne
  refine hA (hpA (g ξ)) (hpA (g η)) hne' ⟨⟨(p (g ξ)).1 ∪ (p (g η)).1, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact union_subset (p (g ξ)).2.1 (p (g η)).2.1
  · rw [Finset.coe_union]
    exact hbin
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
