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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary
import Mathlib.Data.Rat.Encodable

/-!
# Lemma F4c (GF6 §3.3) and (LX1), (LX2) (GF6 §1.1): lexicographic orders of A-trees

Let `T ⊆ Node β` be an A-tree (`β` linearly ordered).

* (LX1) `lex_lt_iff_of_incomparable`: if `s`, `t` are incomparable and `s ≤ s'`, `t ≤ t'`, then
  `s <_lex t ↔ s' <_lex t'` (with `firstDiffLt_mono`, `lex_lt_iff_firstDiffLt`).
* (LX2) is the definition of `EndExtensionLex.FirstDiffLt` together with
  `lex_lt_iff_firstDiffLt`.
* F4c(a) `isAronszajnLine_of_subset`: for every uncountable `X ⊆ T`, `(X, <_lex)` is an Aronszajn
  line (Steps F4c.1–F4c.3).
* F4c(c) (Step F4c.4): `exists_antichain` (under `MA_ℵ₁`, via PaperLib's Suslin Hypothesis, the
  provider named in blueprint F4c); and `exists_antichain_of_isSpecialTree` (ZFC: special trees).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Function

variable {β : Type}

/-- `τ_γ` preserves end-extension (GF6 F4c.1). -/
theorem trunc_le_trunc_of_le {s t : Node.{u} β} (h : s ≤ t) (γ : Omega1.{u}) :
    s.trunc γ ≤ t.trunc γ := by
  by_cases hγ : γ ≤ s.len
  · exact (Node.trunc_eq_trunc_of_le h hγ).le
  · rw [Node.trunc_of_len_le (not_le.mp hγ).le]
    calc s = t.trunc s.len := (Node.eq_trunc_of_le h).symm
      _ ≤ t.trunc γ := Node.trunc_mono t (not_le.mp hγ).le

/-! ### First differences and (LX1) -/

section FirstDiff

variable [Preorder β]

/-- Nodes with a first difference are incomparable (GF6 §1.1, (LX2)). -/
theorem isTreeIncompatible_of_firstDiffLt {s t : Node.{u} β}
    (h : EndExtensionLex.FirstDiffLt s t) : IsTreeIncompatible s t := by
  obtain ⟨γ, hs, ht, -, hlt⟩ := h
  exact ⟨fun hle ↦ hlt.ne (EndExtensionTree.val_eq_of_le hle hs),
    fun hle ↦ hlt.ne' (EndExtensionTree.val_eq_of_le hle ht)⟩

/-- A first difference persists under end-extension (the reason for (LX1), GF6 §1.1). -/
theorem firstDiffLt_mono {s t s' t' : Node.{u} β} (h : EndExtensionLex.FirstDiffLt s t)
    (hs : s ≤ s') (ht : t ≤ t') : EndExtensionLex.FirstDiffLt s' t' := by
  obtain ⟨γ, hγs, hγt, hag, hlt⟩ := h
  refine ⟨γ, hγs.trans_le hs.1, hγt.trans_le ht.1, fun i hi ↦ ?_, ?_⟩
  · exact (EndExtensionTree.val_eq_of_le hs (hi.trans hγs)).symm.trans
      ((hag i hi).trans (EndExtensionTree.val_eq_of_le ht (hi.trans hγt)))
  · have h1 := EndExtensionTree.val_eq_of_le hs hγs
    have h2 := EndExtensionTree.val_eq_of_le ht hγt
    rw [h1, h2] at hlt
    exact hlt

end FirstDiff

section Lex

variable [LinearOrder β]

/-- For incomparable nodes the lexicographic order is decided at the first difference
(GF6 §1.1, (LX2)). -/
theorem lex_lt_iff_firstDiffLt {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    toEndExtensionLex s < toEndExtensionLex t ↔ EndExtensionLex.FirstDiffLt s t :=
  ⟨fun h' ↦ h'.resolve_left fun hlt ↦ h.1 hlt.le, Or.inr⟩

/-- Two incomparable nodes have a first difference, in one order or the other. -/
theorem firstDiffLt_or_of_incomparable {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    EndExtensionLex.FirstDiffLt s t ∨ EndExtensionLex.FirstDiffLt t s := by
  rcases le_total (toEndExtensionLex s) (toEndExtensionLex t) with h' | h'
  · exact Or.inl (h'.resolve_left h.1)
  · exact Or.inr (h'.resolve_left h.2)

/-- **(LX1)** (GF6 §1.1): if `s`, `t` are incomparable, `s ≤ s'` and `t ≤ t'`, then
`s <_lex t ↔ s' <_lex t'`. -/
theorem lex_lt_iff_of_incomparable {s t s' t' : Node.{u} β} (h : IsTreeIncompatible s t)
    (hs : s ≤ s') (ht : t ≤ t') :
    toEndExtensionLex s < toEndExtensionLex t ↔ toEndExtensionLex s' < toEndExtensionLex t' := by
  constructor
  · intro hlt
    have h' := firstDiffLt_mono ((lex_lt_iff_firstDiffLt h).mp hlt) hs ht
    exact (lex_lt_iff_firstDiffLt (isTreeIncompatible_of_firstDiffLt h')).mpr h'
  · intro hlt
    rcases firstDiffLt_or_of_incomparable h with h1 | h1
    · exact (lex_lt_iff_firstDiffLt h).mpr h1
    · have h2 := firstDiffLt_mono h1 ht hs
      have h3 := (lex_lt_iff_firstDiffLt (isTreeIncompatible_of_firstDiffLt h2)).mpr h2
      exact absurd hlt (not_lt.mpr h3.le)

/-- The order of `toLexSet X` is the lexicographic order of the nodes. -/
theorem toLexSet.lt_iff_lex {X : Set (Node.{u} β)} {x y : toLexSet X} :
    x < y ↔ toEndExtensionLex x.node < toEndExtensionLex y.node :=
  Iff.rfl

/-! ### Step F4c.1: truncation -/

/-- **Step F4c.1** (GF6 §3.3): the truncation `τ_γ` is weakly lex-monotone. -/
theorem lex_trunc_mono {s t : Node.{u} β} (h : s ≤ t ∨ EndExtensionLex.FirstDiffLt s t)
    (γ : Omega1.{u}) :
    s.trunc γ ≤ t.trunc γ ∨ EndExtensionLex.FirstDiffLt (s.trunc γ) (t.trunc γ) := by
  rcases h with h | ⟨ζ, hζs, hζt, hag, hlt⟩
  · exact Or.inl (trunc_le_trunc_of_le h γ)
  by_cases hζγ : ζ < γ
  · right
    have hs' : ζ < (s.trunc γ).len := by rw [Node.len_trunc]; exact lt_min hζγ hζs
    have ht' : ζ < (t.trunc γ).len := by rw [Node.len_trunc]; exact lt_min hζγ hζt
    refine ⟨ζ, hs', ht', fun i hi ↦ ?_, ?_⟩
    · exact (EndExtensionTree.val_eq_of_le (Node.trunc_le s γ) (hi.trans hs')).trans
        ((hag i hi).trans (EndExtensionTree.val_eq_of_le (Node.trunc_le t γ) (hi.trans ht')).symm)
    · have h1 := EndExtensionTree.val_eq_of_le (Node.trunc_le s γ) hs'
      have h2 := EndExtensionTree.val_eq_of_le (Node.trunc_le t γ) ht'
      rw [h1, h2]
      exact hlt
  · left
    have hγζ : γ ≤ ζ := not_lt.mp hζγ
    have hls : (s.trunc γ).len = γ := Node.len_trunc_of_le (hγζ.trans hζs.le)
    have hlt' : (t.trunc γ).len = γ := Node.len_trunc_of_le (hγζ.trans hζt.le)
    refine le_of_eq (EndExtensionTree.ext (hls.trans hlt'.symm) fun i hi ↦ ?_)
    have hiζ : i < ζ := (hi.trans_le hls.le).trans_le hγζ
    exact (EndExtensionTree.val_eq_of_le (Node.trunc_le s γ) hi).trans
      ((hag i hiζ).trans (EndExtensionTree.val_eq_of_le (Node.trunc_le t γ)
        (by rw [hlt']; exact hi.trans_le hls.le)).symm)

/-- `τ_γ` on the lexicographic line. -/
noncomputable def lexTrunc (γ : Omega1.{u}) (v : EndExtensionLex Omega1.{u} β) :
    EndExtensionLex Omega1.{u} β :=
  toEndExtensionLex (Node.trunc (ofEndExtensionLex v) γ)

theorem lexTrunc_monotone (γ : Omega1.{u}) : Monotone (lexTrunc (β := β) γ) :=
  fun _ _ h ↦ lex_trunc_mono h γ

end Lex

/-! ### Step F4c.2: no copy of `ω₁` or `ω₁*` -/

/-- A monotone map on `ω₁` with countable range is eventually constant (GF6 F4c.2). -/
theorem exists_eventually_eq_of_monotone {P : Type*} [PartialOrder P] {g : Omega1.{u} → P}
    (hg : Monotone g) (hr : (range g).Countable) : ∃ v α0, ∀ α, α0 ≤ α → g α = v := by
  obtain ⟨v, -, hv⟩ : ∃ v ∈ range g, ¬ (g ⁻¹' {v}).Countable := by
    by_contra! h
    exact Omega1.not_countable_univ
      ((hr.biUnion h).mono fun α _ ↦ mem_biUnion (mem_range_self α) rfl)
  obtain ⟨α0, hα0⟩ := Minimality.nonempty_of_not_countable_set hv
  refine ⟨v, α0, fun α hα ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨α', hα', hαα'⟩ : ∃ α' ∈ g ⁻¹' {v}, α ≤ α' := by
      by_contra! h'
      exact hv ((Omega1.countable_Iio α).mono fun β hβ ↦ h' β hβ)
    exact (hg hαα').trans_eq (show g α' = v from hα')
  · rw [← show g α0 = v from hα0]
    exact hg hα

/-- An antitone map on `ω₁` with countable range is eventually constant. -/
theorem exists_eventually_eq_of_antitone {P : Type*} [PartialOrder P] {g : Omega1.{u} → P}
    (hg : Antitone g) (hr : (range g).Countable) : ∃ v α0, ∀ α, α0 ≤ α → g α = v := by
  obtain ⟨v, α0, hv⟩ := exists_eventually_eq_of_monotone (P := Pᵒᵈ)
    (g := fun α ↦ OrderDual.toDual (g α)) hg.dual_right
    ((hr.image OrderDual.toDual).mono (by rintro _ ⟨α, rfl⟩; exact ⟨g α, ⟨α, rfl⟩, rfl⟩))
  exact ⟨OrderDual.ofDual v, α0, fun α hα ↦ congrArg OrderDual.ofDual (hv α hα)⟩

/-- The core of Step F4c.2 (GF6 §3.3): an injective `ω₁`-sequence in an A-tree whose truncations
`τ_γ` are all eventually constant does not exist (the eventual values form a cofinal branch, or
the sequence is eventually constant). -/
theorem false_of_eventually_trunc {T : Set (Node.{u} β)} (hT : IsATree T)
    {x : Omega1.{u} → Node.{u} β} (hxT : ∀ α, x α ∈ T) (hinj : Injective x)
    (h : ∀ γ, ∃ b α0, ∀ α, α0 ≤ α → (x α).trunc γ = b) : False := by
  choose b α0 hb using h
  have hcoh : ∀ γ γ', γ ≤ γ' → (b γ').trunc γ = b γ := by
    intro γ γ' hγ
    have h1 := hb γ (max (α0 γ) (α0 γ')) (le_max_left _ _)
    have h2 := hb γ' (max (α0 γ) (α0 γ')) (le_max_right _ _)
    rw [← h1, ← h2, Node.trunc_trunc, min_eq_right hγ]
  have hbT : ∀ γ, b γ ∈ T := by
    intro γ
    rw [← hb γ (α0 γ) le_rfl]
    exact hT.trunc_mem (hxT _) γ
  by_cases hlen : ∀ γ, (b γ).len = γ
  · have hchain : IsChain (· ≤ ·) (range b) := by
      rintro _ ⟨γ, rfl⟩ _ ⟨γ', rfl⟩ -
      rcases le_total γ γ' with h | h
      · left
        rw [← hcoh γ γ' h]
        exact Node.trunc_le _ _
      · right
        rw [← hcoh γ' γ h]
        exact Node.trunc_le _ _
    have hc := hT.countable_of_isChain _ (range_subset_iff.mpr hbT) hchain
    refine Omega1.not_countable_univ ((hc.image fun t ↦ t.len).mono ?_)
    intro γ _
    exact ⟨b γ, mem_range_self γ, hlen γ⟩
  · push Not at hlen
    obtain ⟨γ, hγ⟩ := hlen
    have hle : (b γ).len ≤ γ := by
      rw [← hb γ (α0 γ) le_rfl]
      exact Node.len_trunc_le _ γ
    have hlt : (b γ).len < γ := lt_of_le_of_ne hle hγ
    have key : ∀ α, α0 γ ≤ α → x α = b γ := by
      intro α hα
      have h1 := hb γ α hα
      have hl := Node.len_trunc (x α) γ
      rw [h1] at hl
      rw [hl] at hlt
      have hxlen : (x α).len < γ := (min_lt_iff.mp hlt).resolve_left (lt_irrefl γ)
      rw [← h1, Node.trunc_of_len_le hxlen.le]
    exact (lt_succ (α0 γ)).ne (hinj ((key _ le_rfl).trans (key _ (le_succ _)).symm))

section Lex2

variable [LinearOrder β]

/-- **Step F4c.2** (GF6 §3.3): an A-tree carries no lexicographically monotone or antitone
injective `ω₁`-sequence. -/
theorem false_of_lex_monotone {T : Set (Node.{u} β)} (hT : IsATree T)
    {x : Omega1.{u} → Node.{u} β} (hxT : ∀ α, x α ∈ T) (hinj : Injective x)
    (hx : Monotone (fun α ↦ toEndExtensionLex (x α)) ∨
      Antitone (fun α ↦ toEndExtensionLex (x α))) : False := by
  refine false_of_eventually_trunc hT hxT hinj fun γ ↦ ?_
  have hr : (range fun α ↦ lexTrunc γ (toEndExtensionLex (x α))).Countable := by
    refine ((countable_setOf_len_lt hT.countable_level (succ γ)).image
      toEndExtensionLex).mono ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨(x α).trunc γ, ⟨hT.trunc_mem (hxT α) γ,
      (Node.len_trunc_le _ γ).trans_lt (lt_succ γ)⟩, rfl⟩
  rcases hx with hx | hx
  · obtain ⟨v, α0, hv⟩ := exists_eventually_eq_of_monotone ((lexTrunc_monotone γ).comp hx) hr
    exact ⟨ofEndExtensionLex v, α0, fun α hα ↦ by rw [← hv α hα]; rfl⟩
  · obtain ⟨v, α0, hv⟩ :=
      exists_eventually_eq_of_antitone ((lexTrunc_monotone γ).comp_antitone hx) hr
    exact ⟨ofEndExtensionLex v, α0, fun α hα ↦ by rw [← hv α hα]; rfl⟩

/-! ### Step F4c.3: no uncountable real suborder -/

/-- A countable subset `Q ⊆ S` that is dense in `S` in the sense of GF6 F4c.3, for any `S` with
`S ↪o ℝ`. -/
theorem exists_countable_dense_of_real {L : Type*} [LinearOrder L] {S : Set L} (φ : S ↪o ℝ) :
    ∃ Q ⊆ S, Q.Countable ∧ ∀ s ∈ S, ∀ s' ∈ S, ∀ w ∈ S, s < w → w < s' →
      ∃ q ∈ Q, s < q ∧ q < s' := by
  have hsel : ∀ pr : {pr : ℚ × ℚ // ∃ w : S, (pr.1 : ℝ) < φ w ∧ φ w < pr.2},
      ∃ w : S, (pr.1.1 : ℝ) < φ w ∧ φ w < pr.1.2 := fun pr ↦ pr.2
  choose sel hsel using hsel
  refine ⟨range fun pr ↦ (sel pr).1, ?_, countable_range _, fun s hs s' hs' w hw h1 h2 ↦ ?_⟩
  · rintro _ ⟨pr, rfl⟩
    exact (sel pr).2
  have h1' : φ ⟨s, hs⟩ < φ ⟨w, hw⟩ := φ.strictMono h1
  have h2' : φ ⟨w, hw⟩ < φ ⟨s', hs'⟩ := φ.strictMono h2
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h1'
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h2'
  let pr : {pr : ℚ × ℚ // ∃ w : S, (pr.1 : ℝ) < φ w ∧ φ w < pr.2} :=
    ⟨(p, r), ⟨w, hw⟩, hp2, hr1⟩
  obtain ⟨hq1, hq2⟩ := hsel pr
  refine ⟨(sel pr).1, ⟨pr, rfl⟩, ?_, ?_⟩
  · exact φ.lt_iff_lt.mp (hp1.trans hq1)
  · exact φ.lt_iff_lt.mp (hq2.trans hr2)

/-- In a suborder of `ℝ`, only countably many points have an immediate successor. -/
theorem countable_setOf_immSucc {L : Type*} [LinearOrder L] {S : Set L} (φ : S ↪o ℝ) :
    {s ∈ S | ∃ s' ∈ S, s < s' ∧ ∀ w ∈ S, ¬ (s < w ∧ w < s')}.Countable := by
  set J := {s ∈ S | ∃ s' ∈ S, s < s' ∧ ∀ w ∈ S, ¬ (s < w ∧ w < s')}
  choose nx hnxS hnx hgap using fun s : J ↦ s.2.2
  have hrat : ∀ s : J, ∃ q : ℚ, φ ⟨s.1, s.2.1⟩ < q ∧ (q : ℝ) < φ ⟨nx s, hnxS s⟩ :=
    fun s ↦ exists_rat_btwn (φ.strictMono (hnx s))
  choose r hr1 hr2 using hrat
  have key : ∀ s t : J, s.1 < t.1 → r s < r t := by
    intro s t hst
    have hle : nx s ≤ t.1 := not_lt.mp fun h ↦ hgap s t.1 t.2.1 ⟨hst, h⟩
    have h1 : φ ⟨nx s, hnxS s⟩ ≤ φ ⟨t.1, t.2.1⟩ := φ.le_iff_le.mpr hle
    exact_mod_cast (hr2 s).trans_le (h1.trans (hr1 t).le)
  have hinj : Injective r := by
    intro s t h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e : s.1 = t.1 ↦ hne (Subtype.ext e)) with h' | h'
    · exact (key s t h').ne h
    · exact (key t s h').ne h.symm
  exact countable_coe_iff.mp hinj.countable

/-- **Step F4c.3** (GF6 §3.3): a suborder of `(X, <_lex)` that embeds into `ℝ` is countable, for
`X` inside an A-tree. -/
theorem countable_of_orderEmbedding_real {T X : Set (Node.{u} β)} (hT : IsATree T) (hX : X ⊆ T)
    {S : Set (toLexSet X)} (φ : S ↪o ℝ) : S.Countable := by
  by_contra hS
  obtain ⟨Q, hQS, hQ, hdense⟩ := exists_countable_dense_of_real φ
  have hJ := countable_setOf_immSucc φ
  obtain ⟨γ, hγ⟩ := Omega1.exists_gt_of_countable (hQ.image fun q ↦ q.node.len)
  set G := {y ∈ S | (∀ s' ∈ S, y < s' → ∃ w ∈ S, y < w ∧ w < s') ∧ γ ≤ y.node.len}
  have hshort : {y : toLexSet X | y.node.len < γ}.Countable := by
    refine ((countable_setOf_len_lt hT.countable_level γ).preimage
      (toLexSet.node_injective (X := X))).mono ?_
    intro y hy
    exact ⟨hX y.node_mem, hy⟩
  have hG : ¬ G.Countable := by
    refine fun hc ↦ hS ((hc.union (hJ.union hshort)).mono fun y hy ↦ ?_)
    by_cases h1 : γ ≤ y.node.len
    · by_cases h2 : ∀ s' ∈ S, y < s' → ∃ w ∈ S, y < w ∧ w < s'
      · exact Or.inl ⟨hy, h2, h1⟩
      · push Not at h2
        obtain ⟨s', hs', hys', hgap⟩ := h2
        exact Or.inr (Or.inl ⟨hy, s', hs', hys', fun w hw hw' ↦ (hgap w hw hw'.1).not_gt hw'.2⟩)
    · exact Or.inr (Or.inr (not_le.mp h1))
  have hmaps : MapsTo (fun y : toLexSet X ↦ y.node.trunc γ) G (level T γ) :=
    fun y hy ↦ ⟨hT.trunc_mem (hX y.node_mem) γ, Node.len_trunc_of_le hy.2.2⟩
  have hninj : ¬ InjOn (fun y : toLexSet X ↦ y.node.trunc γ) G :=
    fun hinj ↦ hG (hmaps.countable_of_injOn hinj (hT.countable_level γ))
  simp only [InjOn, not_forall] at hninj
  obtain ⟨y, hy, y', hy', heq, hne⟩ := hninj
  have main : ∀ a ∈ G, ∀ b ∈ G, a < b → a.node.trunc γ = b.node.trunc γ → False := by
    intro a ha b hb hab hr
    obtain ⟨w, hw, haw, hwb⟩ := ha.2.1 b hb.1 hab
    obtain ⟨q, hq, haq, hqb⟩ := hdense a ha.1 b hb.1 w hw haw hwb
    have hqlen : q.node.len < γ := hγ _ ⟨q, hq, rfl⟩
    by_cases hqr : q.node ≤ a.node.trunc γ
    · have hqa : q.node < a.node := lt_of_le_of_ne (hqr.trans (Node.trunc_le _ _))
        fun e ↦ absurd (e ▸ ha.2.2 : γ ≤ q.node.len) (not_le.mpr hqlen)
      exact (toLexSet.lt_of_node_lt hqa).not_gt haq
    · have hrq : ¬ a.node.trunc γ ≤ q.node := fun h ↦ by
        have := Node.len_le_of_le h
        rw [Node.len_trunc_of_le ha.2.2] at this
        exact absurd this (not_le.mpr hqlen)
      have hinc : IsTreeIncompatible q.node (a.node.trunc γ) := ⟨hqr, hrq⟩
      have e1 := lex_lt_iff_of_incomparable hinc le_rfl (Node.trunc_le a.node γ)
      have e2 := lex_lt_iff_of_incomparable hinc le_rfl (hr ▸ Node.trunc_le b.node γ)
      exact (not_lt.mpr haq.le) (toLexSet.lt_iff_lex.mpr (e1.mp (e2.mpr hqb)))
  rcases lt_or_gt_of_ne hne with h | h
  · exact main y hy y' hy' h heq
  · exact main y' hy' y hy h heq.symm

/-- **Lemma F4c(a)** (GF6 §3.3): for an A-tree `T` and an uncountable `X ⊆ T`, `(X, <_lex)` is an
Aronszajn line. -/
theorem isAronszajnLine_of_subset {T X : Set (Node.{u} β)} (hT : IsATree T) (hX : X ⊆ T)
    (hXc : ¬ X.Countable) : Order.IsAronszajnLine (toLexSet X) := by
  refine isAronszajnLine_iff_forall_countable.{u, u}.mpr ⟨⟨fun hc ↦ hXc ?_⟩, ⟨fun f ↦ ?_⟩,
    ⟨fun f ↦ ?_⟩, fun S ⟨φ⟩ ↦ countable_of_orderEmbedding_real hT hX φ⟩
  · refine (countable_range (toLexSet.node : toLexSet X → Node.{u} β)).mono ?_
    intro t ht
    exact ⟨toLexSet.mk t ht, rfl⟩
  · refine false_of_lex_monotone hT (x := fun α ↦ (f α).node) (fun α ↦ hX (f α).node_mem)
      (toLexSet.node_injective.comp f.injective) (Or.inl fun α α' h ↦ ?_)
    exact f.monotone h
  · refine false_of_lex_monotone hT (x := fun α ↦ (f (OrderDual.toDual α)).node)
      (fun α ↦ hX (f _).node_mem)
      (toLexSet.node_injective.comp (f.injective.comp OrderDual.toDual.injective))
      (Or.inr fun α α' h ↦ ?_)
    exact f.monotone (OrderDual.toDual_le_toDual.mpr h)

end Lex2

/-! ### Step F4c.4: uncountable antichains -/

/-- **Step F4c.4** (GF6 §3.3), ZFC part: in a special tree every uncountable set contains an
uncountable antichain. (GF6 gets F4c(c) from this and G1a Theorem B; `exists_antichain` below
uses PaperLib's Suslin Hypothesis instead.) -/
theorem exists_antichain_of_isSpecialTree {T Z : Set (Node.{u} β)} (hT : IsSpecialTree T)
    (hZT : Z ⊆ T) (hZ : ¬ Z.Countable) :
    ∃ Z₀ ⊆ Z, ¬ Z₀.Countable ∧ IsAntichain (· ≤ ·) Z₀ := by
  obtain ⟨g, hg⟩ := hT
  obtain ⟨n, hn⟩ : ∃ n, ¬ (Z ∩ g ⁻¹' {n}).Countable := by
    by_contra! h
    refine hZ ((countable_iUnion h).mono ?_)
    intro t ht
    exact mem_iUnion.mpr ⟨g t, ht, rfl⟩
  refine ⟨Z ∩ g ⁻¹' {n}, inter_subset_left, hn, fun s hs t ht hst hle ↦ ?_⟩
  exact hg s (hZT hs.1) t (hZT ht.1) (lt_of_le_of_ne hle hst)
    ((show g s = n from hs.2).trans (show g t = n from ht.2).symm)

/-- **Lemma F4c(c)** (GF6 §1.3, Step F4c.4; blueprint F4c): under `MA_ℵ₁`, every uncountable
subset `Z` of an A-tree contains an uncountable `≤`-antichain.

The provider is PaperLib's Suslin Hypothesis `Order.suslinHypothesis_of_martinsAxiom_aleph_one`,
as named in blueprint F4c (GF6 §3.9, remark 2 after U2, and §4.4, erratum 7, allow either this
or G1a Theorem B). It applies to `Z` itself with the induced order: `Z` is a set-theoretic tree of
size `≥ ℵ₁` whose chains are countable, so `Z` has an uncountable antichain. -/
theorem exists_antichain (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {T Z : Set (Node.{u} β)} (hT : IsATree T) (hZT : Z ⊆ T) (hZ : ¬ Z.Countable) :
    ∃ Z₀ ⊆ Z, ¬ Z₀.Countable ∧ IsAntichain (· ≤ ·) Z₀ := by
  by_contra! h
  refine suslinHypothesis_of_martinsAxiom_aleph_one hMA Z
    ⟨(isSetTheoreticTree_endExtensionTree _ _).subtype Z, ?_, fun C hC ↦ ?_, fun A hA ↦ ?_⟩
  · exact Cardinal.aleph_one_le_iff.mpr
      (lt_of_not_ge fun h' ↦ hZ (Cardinal.le_aleph0_iff_set_countable.mp h'))
  · have hc : (Subtype.val '' C).Countable := by
      refine hT.countable_of_isChain _ ?_ ((isTreeChain_iff.mp hC).image_of_map_rel
        (· ≤ ·) (· ≤ ·) Subtype.val fun _ _ h ↦ h)
      rintro _ ⟨x, -, rfl⟩
      exact hZT x.2
    exact (hc.preimage Subtype.val_injective).mono (subset_preimage_image _ _)
  · by_contra hAc
    refine h (Subtype.val '' A) ?_ (fun hc ↦ hAc ?_)
      ((isTreeAntichain_iff.mp hA).image _ fun _ _ h ↦ h)
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · exact (hc.preimage Subtype.val_injective).mono (subset_preimage_image _ _)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
