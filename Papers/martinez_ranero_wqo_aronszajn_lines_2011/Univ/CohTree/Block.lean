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

public import Mathlib.Order.PiLex
public import Mathlib.Data.Set.Countable

/-!
# The block line `V` and the weight `π` (GB1b Step 6; L6)

`V = V_fin ∪ V_inf` consists of the finite 0/1 strings and the eventually-`0` infinite 0/1
sequences, ordered lexicographically (a proper initial segment is smaller). Following GB1b §5,
with an exact description of the shape of its elements, an element of `V` is a
window function `f : ℕ → WithBot Bool` (`⊥` marks the end of a finite string) of shape
`(∃ k, ∀ n, f n = ⊥ ↔ k ≤ n) ∨ ((∀ n, f n ≠ ⊥) ∧ ∃ N, ∀ n ≥ N, f n = 0)`, and `<_V` is `Pi.Lex`.

## Main declarations

* `CohTree.Block`: `V`, with its `LinearOrder` and `Countable` instances.
* `CohTree.Block.lead`: the weight `π` (the leading-ones count); `Block.monotone_lead` is
  **Lemma 6.1** and `Block.lead_eq` is **Lemma 6.2**.
-/

@[expose] public section

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set

namespace CohTree

/-- The exact shape of an element of `V` (GB1b Step 6): a finite 0/1 string (`⊥` from
its length `k` on) or an infinite, eventually-`0` 0/1 sequence. -/
def IsBlockShape (f : ℕ → WithBot Bool) : Prop :=
  (∃ k, ∀ n, f n = ⊥ ↔ k ≤ n) ∨ ((∀ n, f n ≠ ⊥) ∧ ∃ N, ∀ n ≥ N, f n = ↑false)

/-- **The block line `V`** (GB1b Step 6), as window functions of block shape under `Pi.Lex`. -/
def Block : Type :=
  {f : Lex (ℕ → WithBot Bool) // IsBlockShape (ofLex f)}

noncomputable instance : LinearOrder Block :=
  inferInstanceAs (LinearOrder {f : Lex (ℕ → WithBot Bool) // IsBlockShape (ofLex f)})

/-- The window function with prefix `x.1` of length `N`, followed by `⊥` (if `x.2`) or by `0`. -/
def extendFin (N : ℕ) (x : (Fin N → Bool) × Bool) : ℕ → WithBot Bool :=
  fun n ↦ if h : n < N then ↑(x.1 ⟨n, h⟩) else if x.2 then ⊥ else ↑false

/-- Every block shape is a finite prefix followed by `⊥` or by `0` (GB1b Step 6, `V` is
countable). -/
theorem setOf_isBlockShape_subset : {f | IsBlockShape f} ⊆ ⋃ N, range (extendFin N) := by
  rintro f (⟨k, hk⟩ | ⟨hne, N, hN⟩)
  · have hk' : ∀ i : Fin k, f i ≠ ⊥ := fun i h ↦ absurd ((hk i).mp h) (not_le.mpr i.2)
    refine mem_iUnion.mpr ⟨k, (fun i ↦ (f i).unbot (hk' i), true), funext fun n ↦ ?_⟩
    by_cases h : n < k
    · simp [extendFin, h, WithBot.coe_unbot]
    · simp [extendFin, h, (hk n).mpr (not_lt.mp h)]
  · refine mem_iUnion.mpr ⟨N, (fun i ↦ (f i).unbot (hne i), false), funext fun n ↦ ?_⟩
    by_cases h : n < N
    · simp [extendFin, h, WithBot.coe_unbot]
    · simp [extendFin, h, hN n (not_lt.mp h)]

/-- **`V` is countable** (GB1b Step 6). -/
instance : Countable Block := by
  have : Countable {f : ℕ → WithBot Bool | IsBlockShape f} :=
    ((countable_iUnion fun N ↦ countable_range (extendFin N)).mono
      setOf_isBlockShape_subset).to_subtype
  exact Function.Injective.countable
    (f := fun b : Block ↦ (⟨ofLex b.1, b.2⟩ : {f : ℕ → WithBot Bool | IsBlockShape f}))
    fun a b h ↦ Subtype.ext (ofLex.injective (congrArg Subtype.val h))

theorem le_coe_true (x : WithBot Bool) : x ≤ ↑true := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe b => exact WithBot.coe_le_coe.mpr (Bool.le_true b)

/-- **Lemma 6.1** for window functions (GB1b Step 6): the leading-ones count is monotone for
`Pi.Lex`. The argument does not use the block shape. -/
theorem find_le_find_of_le {f g : ℕ → WithBot Bool} (hf : ∃ n, f n ≠ ↑true)
    (hg : ∃ n, g n ≠ ↑true) (h : toLex f ≤ toLex g) : Nat.find hf ≤ Nat.find hg := by
  by_contra hlt
  push Not at hlt
  have hfp : ∀ n ≤ Nat.find hg, f n = ↑true := fun n hn ↦
    not_not.mp (Nat.find_min hf (hn.trans_lt hlt))
  have hgp : g (Nat.find hg) ≠ ↑true := Nat.find_spec hg
  rcases h.lt_or_eq with hlt' | heq
  · obtain ⟨i, hi, hfi⟩ : ∃ i, (∀ j < i, f j = g j) ∧ f i < g i := hlt'
    rcases lt_trichotomy i (Nat.find hg) with h1 | h1 | h1
    · rw [hfp i h1.le, not_not.mp (Nat.find_min hg h1)] at hfi
      exact lt_irrefl _ hfi
    · rw [h1, hfp _ le_rfl] at hfi
      exact not_lt.mpr (le_coe_true _) hfi
    · exact hgp ((hi _ h1).symm.trans (hfp _ le_rfl))
  · obtain rfl : f = g := toLex.injective heq
    exact lt_irrefl _ hlt

namespace Block

/-- Every element of `V` contains an entry other than `1` (`⊥` or `0`). -/
theorem exists_ne_true (b : Block) : ∃ n, ofLex b.1 n ≠ ↑true := by
  rcases b.2 with ⟨k, hk⟩ | ⟨-, N, hN⟩
  · exact ⟨k, by rw [(hk k).mpr le_rfl]; exact WithBot.bot_ne_coe⟩
  · exact ⟨N, by rw [hN N le_rfl]; simp⟩

/-- **The weight `π : V → ω`** (GB1b Step 6): the leading-ones count, i.e. the first index whose
entry is not `1` (for a finite string `1^m` this is its length `m`). -/
def lead (b : Block) : ℕ :=
  Nat.find b.exists_ne_true

/-- **Lemma 6.1** (GB1b Step 6): `π` is monotone. -/
theorem monotone_lead : Monotone lead :=
  fun a b h ↦ find_le_find_of_le a.exists_ne_true b.exists_ne_true h

/-- **Lemma 6.2** (GB1b Step 6): `π(1^m 0^ω) = m`. -/
theorem lead_eq {b : Block} {m : ℕ} (h : ∀ n, ofLex b.1 n = ↑(decide (n < m))) : lead b = m := by
  rw [lead, Nat.find_eq_iff]
  exact ⟨by simp [h], fun n hn ↦ by simp [h, hn]⟩

/-- The empty string, used as a junk value off the block shapes. -/
def nil : Block :=
  ⟨toLex fun _ ↦ ⊥, Or.inl ⟨0, fun n ↦ by simp⟩⟩

end Block

end CohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
