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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsSanity

/-!
# Keys of nodes: the lexicographic order as a `Pi.Lex` order

For a node `s : Node β` its *key* `s.key : ω₁ → WithBot β` is `s ξ` below `len s` and `⊥` from
`len s` on (the device of `cohKey` in `CountrymanExistence.lean`, and of GB1b §5, where `⊥`
marks the end of a sequence). The lexicographic order of §1.2 of GB1b
(PaperLib's `EndExtensionLex`: a proper initial segment is smaller, otherwise compare at the first
difference) is exactly the `Pi.Lex` order of the keys (`lt_or_firstDiffLt_iff_key_lt`). This lets
GB1b Lemma 7.1 and the Type-Chain Lemma 8.2 treat the "initial segment" and the "first difference"
cases uniformly.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order

namespace Node

variable {β : Type}

/-- The key of a node: `s ξ` for `ξ < len s` and `⊥` from `len s` on. -/
noncomputable def key (s : Node.{u} β) (ξ : Omega1.{u}) : WithBot β :=
  if h : ξ < s.len then ↑(s.val ⟨ξ, h⟩) else ⊥

theorem key_of_lt {s : Node.{u} β} {ξ : Omega1.{u}} (h : ξ < s.len) :
    s.key ξ = ↑(s.val ⟨ξ, h⟩) :=
  dite_eq_left h

theorem key_of_le {s : Node.{u} β} {ξ : Omega1.{u}} (h : s.len ≤ ξ) : s.key ξ = ⊥ :=
  dite_eq_right (not_lt.mpr h)

theorem key_eq_bot_iff {s : Node.{u} β} {ξ : Omega1.{u}} : s.key ξ = ⊥ ↔ s.len ≤ ξ := by
  refine ⟨fun h ↦ ?_, key_of_le⟩
  by_contra hlt
  push Not at hlt
  rw [key_of_lt hlt] at h
  exact WithBot.coe_ne_bot h

theorem key_ne_bot_iff {s : Node.{u} β} {ξ : Omega1.{u}} : s.key ξ ≠ ⊥ ↔ ξ < s.len := by
  rw [Ne, key_eq_bot_iff, not_le]

/-- Equal keys below the common length mean equal values. -/
theorem val_eq_of_key_eq {s t : Node.{u} β} {ξ : Omega1.{u}} (hs : ξ < s.len) (ht : ξ < t.len)
    (h : s.key ξ = t.key ξ) : s.val ⟨ξ, hs⟩ = t.val ⟨ξ, ht⟩ := by
  rw [key_of_lt hs, key_of_lt ht] at h
  exact WithBot.coe_injective h

theorem key_injective : Function.Injective (key : Node.{u} β → Omega1.{u} → WithBot β) := by
  intro s t h
  have hlen : s.len = t.len := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      have := congrFun h t.len
      rw [key_of_le le_rfl] at this
      exact absurd (key_eq_bot_iff.mp this) (not_le.mpr hlt)
    · by_contra hlt
      push Not at hlt
      have := congrFun h s.len
      rw [key_of_le le_rfl] at this
      exact absurd (key_eq_bot_iff.mp this.symm) (not_le.mpr hlt)
  exact EndExtensionTree.ext hlen fun i hi ↦ val_eq_of_key_eq hi (hlen ▸ hi) (congrFun h i)

/-- Initial segments have the same key below their length. -/
theorem key_eq_of_le {s t : Node.{u} β} (h : s ≤ t) {ξ : Omega1.{u}} (hξ : ξ < s.len) :
    s.key ξ = t.key ξ := by
  rw [key_of_lt hξ, key_of_lt (hξ.trans_le h.1), EndExtensionTree.val_eq_of_le h hξ]

variable [LinearOrder β]

/-- The `Pi.Lex` order on keys, unfolded. -/
theorem key_lt_iff {s t : Node.{u} β} :
    toLex s.key < toLex t.key ↔ ∃ i, (∀ j < i, s.key j = t.key j) ∧ s.key i < t.key i :=
  Iff.rfl

/-- **The lexicographic order is the order of the keys**: `s <_lex t` (a proper initial segment,
or smaller at the first difference) iff `key s < key t` in `Pi.Lex`. -/
theorem lt_or_firstDiffLt_iff_key_lt {s t : Node.{u} β} :
    (s < t ∨ EndExtensionLex.FirstDiffLt s t) ↔ toLex s.key < toLex t.key := by
  rw [key_lt_iff]
  constructor
  · rintro (hlt | ⟨γ, hs, ht, hag, hlt⟩)
    · obtain ⟨hlen, -⟩ := EndExtensionTree.lt_iff.mp hlt
      refine ⟨s.len, fun j hj ↦ key_eq_of_le hlt.le hj, ?_⟩
      rw [key_of_le le_rfl, key_of_lt hlen]
      exact WithBot.bot_lt_coe _
    · refine ⟨γ, fun j hj ↦ ?_, ?_⟩
      · rw [key_of_lt (hj.trans hs), key_of_lt (hj.trans ht), hag j hj]
      · rw [key_of_lt hs, key_of_lt ht]
        exact WithBot.coe_lt_coe.mpr hlt
  · rintro ⟨i, hag, hlt⟩
    have hit : i < t.len := key_ne_bot_iff.mp (ne_bot_of_gt hlt)
    by_cases his : i < s.len
    · refine Or.inr ⟨i, his, hit, fun j hj ↦ val_eq_of_key_eq _ _ (hag j hj), ?_⟩
      rw [key_of_lt his, key_of_lt hit] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    · push Not at his
      refine Or.inl (EndExtensionTree.lt_iff.mpr ⟨his.trans_lt hit, fun j hj ↦ ?_⟩)
      have hjt : j < t.len := (hj.trans_le his).trans hit
      exact val_eq_of_key_eq hj hjt (hag j (hj.trans_le his))

theorem le_or_firstDiffLt_iff_key_le {s t : Node.{u} β} :
    (s ≤ t ∨ EndExtensionLex.FirstDiffLt s t) ↔ toLex s.key ≤ toLex t.key := by
  constructor
  · rintro (hle | hfd)
    · rcases hle.lt_or_eq with hlt | rfl
      · exact (lt_or_firstDiffLt_iff_key_lt.mp (Or.inl hlt)).le
      · exact le_rfl
    · exact (lt_or_firstDiffLt_iff_key_lt.mp (Or.inr hfd)).le
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · rcases lt_or_firstDiffLt_iff_key_lt.mpr hlt with h' | h'
      · exact Or.inl h'.le
      · exact Or.inr h'
    · exact Or.inl (key_injective (toLex.injective heq)).le

end Node

namespace toLexSet

variable {β : Type} [LinearOrder β] {X : Set (Node.{u} β)}

/-- The lexicographic order of `toLexSet X` is the order of the keys. -/
theorem lt_iff_key_lt {x y : toLexSet X} : x < y ↔ toLex x.node.key < toLex y.node.key := by
  rw [toLexSet.lt_iff]
  exact Node.lt_or_firstDiffLt_iff_key_lt

/-- The lexicographic order of `toLexSet X` is the order of the keys. -/
theorem le_iff_key_le {x y : toLexSet X} : x ≤ y ↔ toLex x.node.key ≤ toLex y.node.key := by
  rw [toLexSet.le_iff]
  exact Node.le_or_firstDiffLt_iff_key_le

end toLexSet

/-- `toLexSet X` is uncountable when `X` is. -/
theorem uncountable_toLexSet {β : Type} {X : Set (Node.{u} β)} (hX : ¬ X.Countable) :
    Uncountable (toLexSet X) := by
  refine ⟨fun h ↦ hX ((countable_range (toLexSet.node : toLexSet X → Node.{u} β)).mono ?_)⟩
  intro s hs
  exact ⟨toLexSet.mk s hs, rfl⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
