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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Pos

/-!
# The coherent tree `cohTree` (GB1b Steps 2–4; L3, L4)

* `CohTree.code α`: the code `b_α` of GB1b Step 2, as a total map `ω₁ → 2` with
  `b_α(ι(η,n)) = 1 ↔ n < e α η` (only its values below `ι(α,0)` matter).
* `CohTree.diffSet s f`: the positions below `len s` where `s` differs from `f`; `s =* f↾len s` iff
  this set is finite.
* **`cohTree`** (GB1b Step 3): `{u : ∃ α, ht u ≤ ι(α,0) ∧ u =* b_α↾ht u}`.
* Lemma 2.1 `CohTree.finite_code_ne`, Corollary 2.2 `CohTree.finite_code_ne_of_le`, Lemma 3.1
  `finite_diffSet_of_mem`.
* Theorem 1, Step 4: (H1) `isLowerSet_cohTree`, (H3) `coherent_cohTree`, (H4)
  `finiteChange_cohTree` and `flip_mem_cohTree`, countable levels `countable_level_cohTree`,
  nonempty levels `nonempty_level_cohTree`, `not_countable_cohTree`, both successors
  `snoc_mem_cohTree`, pruned `isPruned_cohTree`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order

namespace CohTree

/-- The code `b_α` (GB1b Step 2), as a total map: `b_α(ι(η,n)) = 1` iff `n < e α η`. Below
`ι(α,0)` it is the gate's `b_α : ι(α,0) → 2`; its values elsewhere are never used. -/
noncomputable def code (α p : Omega1.{u}) : Bool :=
  decide (off p < eSeq α (blk p))

@[simp] theorem code_pos (α η : Omega1.{u}) (n : ℕ) :
    code α (pos η n) = decide (n < eSeq α η) := by
  simp [code]

/-- The positions below `len s` at which the node `s` differs from the total map `f`. -/
def diffSet (s : Node.{u} Bool) (f : Omega1.{u} → Bool) : Set Omega1.{u} :=
  {p | ∃ h : p < s.len, s.val ⟨p, h⟩ ≠ f p}

theorem mem_diffSet {s : Node.{u} Bool} {f : Omega1.{u} → Bool} {p : Omega1.{u}} :
    p ∈ diffSet s f ↔ ∃ h : p < s.len, s.val ⟨p, h⟩ ≠ f p :=
  Iff.rfl

theorem diffSet_subset_Iio (s : Node.{u} Bool) (f : Omega1.{u} → Bool) : diffSet s f ⊆ Iio s.len :=
  fun _ hp ↦ hp.1

/-- Changing the comparison map costs only the positions where the two maps differ. -/
theorem diffSet_subset_union (s : Node.{u} Bool) (f g : Omega1.{u} → Bool) :
    diffSet s g ⊆ diffSet s f ∪ {p | p < s.len ∧ f p ≠ g p} := by
  rintro p ⟨hp, hne⟩
  by_cases h : s.val ⟨p, hp⟩ = f p
  · exact Or.inr ⟨hp, fun h' ↦ hne (h.trans h')⟩
  · exact Or.inl ⟨hp, h⟩

/-- Initial segments have fewer differences. -/
theorem diffSet_mono {s t : Node.{u} Bool} (h : s ≤ t) (f : Omega1.{u} → Bool) :
    diffSet s f ⊆ diffSet t f := by
  rintro p ⟨hp, hne⟩
  exact ⟨hp.trans_le h.1, by rwa [← EndExtensionTree.val_eq_of_le h hp]⟩

/-- `diff(s,t) ⊆ diff(s,f) ∪ diff(t,f)`. -/
theorem diff_subset_diffSet_union (s t : Node.{u} Bool) (f : Omega1.{u} → Bool) :
    Node.diff s t ⊆ diffSet s f ∪ diffSet t f := by
  rintro p ⟨hs, ht, hne⟩
  by_cases h : s.val ⟨p, hs⟩ = f p
  · exact Or.inr ⟨ht, fun h' ↦ hne (h.trans h'.symm)⟩
  · exact Or.inl ⟨hs, h⟩

/-- **Lemma 2.1** (GB1b Step 2): for `β ≤ α`, `b_α↾ι(β,0) =* b_β`. -/
theorem finite_code_ne {β α : Omega1.{u}} (h : β ≤ α) :
    {p | p < pos β 0 ∧ code α p ≠ code β p}.Finite := by
  refine ((eSeq_coh h).biUnion fun η _ ↦
    ((finite_Iio (max (eSeq α η) (eSeq β η))).image (pos η))).subset ?_
  rintro p ⟨hp, hne⟩
  rw [lt_pos_zero_iff] at hp
  refine mem_iUnion₂.mpr ⟨blk p, ⟨hp, fun heq ↦ hne ?_⟩, off p, ?_, pos_blk_off p⟩
  · simp only [code, heq]
  · by_contra hge
    rw [mem_Iio, not_lt, max_le_iff] at hge
    apply hne
    simp [code, not_lt.mpr hge.1, not_lt.mpr hge.2]

/-- **Corollary 2.2** (GB1b Step 2): if `γ ≤ ι(α,0)` and `γ ≤ ι(α',0)`, then
`b_α↾γ =* b_{α'}↾γ`. -/
theorem finite_code_ne_of_le {γ α α' : Omega1.{u}} (h : γ ≤ pos α 0) (h' : γ ≤ pos α' 0) :
    {p | p < γ ∧ code α p ≠ code α' p}.Finite := by
  rcases le_total α α' with hα | hα
  · refine (finite_code_ne hα).subset ?_
    rintro p ⟨hp, hne⟩
    exact ⟨hp.trans_le h, Ne.symm hne⟩
  · refine (finite_code_ne hα).subset ?_
    rintro p ⟨hp, hne⟩
    exact ⟨hp.trans_le h', hne⟩

/-- `b_α↾γ` as a node. -/
noncomputable def codeNode (α γ : Omega1.{u}) : Node.{u} Bool :=
  ⟨γ, fun p ↦ code α p.1⟩

@[simp] theorem len_codeNode (α γ : Omega1.{u}) : (codeNode α γ).len = γ :=
  rfl

theorem diffSet_codeNode (α γ : Omega1.{u}) : diffSet (codeNode α γ) (code α) = ∅ := by
  ext p
  simp [diffSet, codeNode]

/-- Two Boolean values different from a third are equal. -/
theorem bool_eq_of_ne_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  revert ha hb
  cases a <;> cases b <;> cases c <;> decide

end CohTree

open CohTree

/-- **`cohTree`** (GB1b Step 3): the nodes `u ∈ 2^{<ω₁}` with `ht u ≤ ι(α,0)` and
`u =* b_α↾ht u` for some `α`. It is the closure under finite changes of `↓{b_α : α < ω₁}`, a
coherent binary Aronszajn tree whose lexicographic order is Countryman (GB1b Theorems 1, 2). -/
def cohTree : Set (Node.{u} Bool) :=
  {s | ∃ α, s.len ≤ pos α 0 ∧ (diffSet s (code α)).Finite}

/-- **Lemma 3.1** (GB1b Step 3, any large `α` works): if `u ∈ T` and `ht u ≤ ι(α',0)`, then
`u =* b_{α'}↾ht u`. -/
theorem finite_diffSet_of_mem {s : Node.{u} Bool} (hs : s ∈ cohTree) {α' : Omega1.{u}}
    (h : s.len ≤ pos α' 0) : (diffSet s (code α')).Finite := by
  obtain ⟨α, hα, hfin⟩ := hs
  exact (hfin.union (finite_code_ne_of_le hα h)).subset (diffSet_subset_union _ _ _)

theorem mem_cohTree_iff {s : Node.{u} Bool} :
    s ∈ cohTree ↔ ∀ α, s.len ≤ pos α 0 → (diffSet s (code α)).Finite := by
  refine ⟨fun hs _ h ↦ finite_diffSet_of_mem hs h, fun h ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_le_pos s.len
  exact ⟨α, hα, h α hα⟩

/-! ### Theorem 1, Step 4 -/

/-- **(H1)** (GB1b 4.1): `cohTree` is closed under initial segments. -/
theorem isLowerSet_cohTree : IsLowerSet (cohTree.{u}) := by
  rintro t s hst ⟨α, hα, hfin⟩
  exact ⟨α, hst.1.trans hα, hfin.subset (diffSet_mono hst _)⟩

/-- **(H3)** (GB1b 4.2): `cohTree` is coherent. -/
theorem coherent_cohTree {s t : Node.{u} Bool} (hs : s ∈ cohTree) (ht : t ∈ cohTree) :
    (Node.diff s t).Finite := by
  obtain ⟨α, hα⟩ := exists_le_pos (max s.len t.len)
  exact ((finite_diffSet_of_mem hs ((le_max_left _ _).trans hα)).union
    (finite_diffSet_of_mem ht ((le_max_right _ _).trans hα))).subset
      (diff_subset_diffSet_union s t _)

/-- **(H4)** (GB1b 4.3): `cohTree` is closed under finite changes. -/
theorem finiteChange_cohTree {s s' : Node.{u} Bool} (hs : s ∈ cohTree) (hlen : s'.len = s.len)
    (hfin : (Node.diff s s').Finite) : s' ∈ cohTree := by
  obtain ⟨α, hα, hd⟩ := hs
  refine ⟨α, hlen ▸ hα, (hd.union hfin).subset ?_⟩
  rintro p ⟨hp, hne⟩
  have hp' : p < s.len := hlen ▸ hp
  by_cases h : s.val ⟨p, hp'⟩ = s'.val ⟨p, hp⟩
  · exact Or.inl ⟨hp', fun h' ↦ hne (h.symm.trans h')⟩
  · exact Or.inr ⟨hp', hp, h⟩

/-- (H4) for single flips (the form of `IsStandingTree`). -/
theorem flip_mem_cohTree {s : Node.{u} Bool} (hs : s ∈ cohTree) (ξ : Omega1.{u}) :
    Node.flip ξ s ∈ cohTree := by
  refine finiteChange_cohTree hs rfl ((finite_singleton ξ).subset ?_)
  rintro p ⟨h1, h2, hne⟩
  rw [mem_singleton_iff]
  by_contra hp
  apply hne
  simp [Node.flip, hp]

/-- **Countable levels** (GB1b 4.4): `u ↦ diff(u, E_γ)` is injective on `T_γ`, with values finite
subsets of `γ`. -/
theorem countable_level_cohTree (γ : Omega1.{u}) : (level cohTree γ).Countable := by
  obtain ⟨α, hα⟩ := exists_le_pos γ
  refine MapsTo.countable_of_injOn (f := fun s ↦ diffSet s (code α))
    (t := {S | S.Finite ∧ S ⊆ Iio γ}) ?_ ?_
    (countable_ofPred_finite_subset (Omega1.countable_Iio γ))
  · rintro s ⟨hs, rfl⟩
    exact ⟨finite_diffSet_of_mem hs hα, diffSet_subset_Iio s _⟩
  · rintro s ⟨-, hs⟩ t ⟨-, ht⟩ hst
    change diffSet s (code α) = diffSet t (code α) at hst
    refine EndExtensionTree.ext (hs.trans ht.symm) fun i hi ↦ ?_
    have hi' : i < t.len := (hs.trans ht.symm) ▸ hi
    by_contra hne
    by_cases hc : s.val ⟨i, hi⟩ = code α i
    · have hmem : i ∈ diffSet t (code α) := ⟨hi', fun h ↦ hne (hc.trans h.symm)⟩
      rw [← hst] at hmem
      exact hmem.2 hc
    · have hmem : i ∈ diffSet s (code α) := ⟨hi, hc⟩
      rw [hst] at hmem
      exact hne (bool_eq_of_ne_of_ne hc hmem.2)

/-- `b_α↾γ ∈ cohTree` whenever `γ ≤ ι(α,0)`. -/
theorem codeNode_mem {α γ : Omega1.{u}} (h : γ ≤ pos α 0) : codeNode α γ ∈ cohTree :=
  ⟨α, h, by rw [diffSet_codeNode]; exact finite_empty⟩

/-- **Nonempty levels** (GB1b 4.5): `E_γ ∈ T_γ`. -/
theorem nonempty_level_cohTree (γ : Omega1.{u}) : (level cohTree γ).Nonempty := by
  obtain ⟨α, hα⟩ := exists_le_pos γ
  exact ⟨codeNode α γ, codeNode_mem hα, rfl⟩

/-- **`cohTree` is uncountable** (GB1b 4.5): its `ω₁` levels are nonempty. -/
theorem not_countable_cohTree : ¬ (cohTree.{u}).Countable := by
  intro h
  refine Omega1.not_countable_univ ((h.image fun t : Node.{u} Bool ↦ t.len).mono ?_)
  intro γ _
  obtain ⟨s, hs, hlen⟩ := nonempty_level_cohTree γ
  exact ⟨s, hs, hlen⟩

/-- **Both successors** (GB1b 4.6): `u⌢i ∈ T` for `u ∈ T`. -/
theorem snoc_mem_cohTree {s : Node.{u} Bool} (hs : s ∈ cohTree) (b : Bool) :
    s.snoc b ∈ cohTree := by
  obtain ⟨α, hα⟩ := exists_le_pos (succ s.len)
  refine ⟨α, hα, ((finite_diffSet_of_mem hs ((le_succ _).trans hα)).union
    (finite_singleton s.len)).subset ?_⟩
  rintro p ⟨hp, hne⟩
  rcases lt_or_ge p s.len with h | h
  · refine Or.inl ⟨h, fun h' ↦ hne ?_⟩
    exact (EndExtensionTree.snoc_val_lt s b h).trans h'
  · exact Or.inr (le_antisymm (lt_succ_iff.mp hp) h)

/-- **Pruned** (GB1b 4.7): `v := u ∪ b_α↾[γ,γ')` extends `u` with the same differences. -/
theorem isPruned_cohTree : IsPruned (cohTree.{u}) := by
  intro s hs γ hγ
  obtain ⟨α, hα⟩ := exists_le_pos γ
  let t : Node.{u} Bool := ⟨γ, fun p ↦ if h : p.1 < s.len then s.val ⟨p.1, h⟩ else code α p.1⟩
  have hst : s ≤ t := ⟨hγ, fun i hi ↦ by simp [t, hi]⟩
  refine ⟨t, ⟨α, hα, (finite_diffSet_of_mem hs (hγ.trans hα)).subset ?_⟩, hst, rfl⟩
  rintro p ⟨hp, hne⟩
  by_cases h : p < s.len
  · refine ⟨h, fun h' ↦ hne ?_⟩
    simpa [t, h] using h'
  · exact absurd (by simp [t, h]) hne

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
