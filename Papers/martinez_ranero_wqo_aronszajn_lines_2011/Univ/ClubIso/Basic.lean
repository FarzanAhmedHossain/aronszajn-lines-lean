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
# G1a: general facts about sequence trees

Helpers for the G1a proof.

* Pigeonhole and counting: `exists_not_countable_fiber` ((Z3)), `countable_setOf_finset_subset`
  ((Z5)), `countable_setOf_len_le`, `mk_le_aleph_one_of_countable_level` (`#S ≤ ℵ₁`).
* (T1)–(T3) of G1a §1.1 in the forms used below: `Node.le_trunc_of_le`, `Node.trunc_trunc_of_le`,
  `Node.trunc_ne_trunc_of_le`, the cofinal Hausdorff property `Node.eq_of_forall_mem_trunc_eq`, and
  `Node.exists_trunc_injOn` (finitely many nodes of the same limit length are separated below it).
* `IsATree.bot_mem`: the root (the empty sequence) lies in every A-tree.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set Cardinal

/-! ### Pigeonhole and counting -/

/-- (Z3) Pigeonhole: if `S` is uncountable and `g` takes countably many values on `S`, some fibre is
uncountable. -/
theorem exists_not_countable_fiber {α γ : Type*} {S : Set α} (hS : ¬ S.Countable) (g : α → γ)
    (hg : (g '' S).Countable) : ∃ b, ¬ {a | a ∈ S ∧ g a = b}.Countable := by
  by_contra h
  push Not at h
  refine hS ((hg.biUnion fun b _ ↦ h b).mono fun a ha ↦ ?_)
  exact mem_biUnion (x := g a) (mem_image_of_mem g ha)
    (show a ∈ {a' | a' ∈ S ∧ g a' = g a} from ⟨ha, rfl⟩)

/-- (Z3), version with a countable target set. -/
theorem exists_not_countable_fiber_of_mapsTo {α γ : Type*} {S : Set α} (hS : ¬ S.Countable)
    {g : α → γ} {K : Set γ} (hK : K.Countable) (hg : MapsTo g S K) :
    ∃ b ∈ K, ¬ {a | a ∈ S ∧ g a = b}.Countable := by
  obtain ⟨b, hb⟩ := exists_not_countable_fiber hS g (hK.mono (image_subset_iff.mpr hg))
  refine ⟨b, ?_, hb⟩
  obtain ⟨a, ha, rfl⟩ := nonempty_of_not_countable hb
  exact hg ha

/-- (Z5) The finite subsets of a countable set form a countable set. -/
theorem countable_setOf_finset_subset {α : Type*} {C : Set α} (hC : C.Countable) :
    {s : Finset α | (s : Set α) ⊆ C}.Countable :=
  ((countable_ofPred_finite_subset hC).preimage Finset.coe_injective).mono
    fun s hs ↦ show (s : Set α).Finite ∧ (s : Set α) ⊆ C from ⟨s.finite_toSet, hs⟩

/-- An uncountable set has two distinct elements. -/
theorem exists_ne_of_not_countable {α : Type*} {S : Set α} (hS : ¬ S.Countable) (a : α) :
    ∃ b ∈ S, b ≠ a := by
  by_contra h
  push Not at h
  exact hS ((countable_singleton a).mono fun b hb ↦ h b hb)

variable {β : Type}

/-- The nodes of `T` of length `≤ m` form a countable set if every level is countable. -/
theorem countable_setOf_len_le {T : Set (Node.{u} β)} (hT : ∀ α, (level T α).Countable)
    (m : Omega1.{u}) : {t ∈ T | t.len ≤ m}.Countable := by
  refine ((Omega1.countable_Iic m).biUnion fun γ _ ↦ hT γ).mono ?_
  rintro t ⟨htT, hle⟩
  exact mem_biUnion (mem_Iic.mpr hle) ⟨htT, rfl⟩

/-- `#ω₁ = ℵ₁`. -/
theorem mk_omega1 : #Omega1.{u} = ℵ₁ := by
  rw [mk_toType, card_ord]

/-- A set of nodes with countable levels has size `≤ ℵ₁` (G1a §5.3: an
`ω₁`-indexed union of countable levels). -/
theorem mk_le_aleph_one_of_countable_level {T : Set (Node.{u} β)}
    (hT : ∀ α, (level T α).Countable) : #T ≤ ℵ₁ := by
  have hsub : T ⊆ ⋃ α : Omega1.{u}, level T α := fun t ht ↦ mem_iUnion.mpr ⟨t.len, ht, rfl⟩
  calc #T ≤ #(⋃ α : Omega1.{u}, level T α) := mk_le_mk_of_subset hsub
    _ ≤ #Omega1.{u} * ⨆ α, #(level T α) := mk_iUnion_le _
    _ ≤ ℵ₁ * ℵ₀ := mul_le_mul' mk_omega1.le
        (ciSup_le' fun α ↦ le_aleph0_iff_set_countable.mpr (hT α))
    _ = ℵ₁ := mul_aleph0_eq (aleph0_le_aleph 1)

/-! ### Facts about `Node.trunc` -/

namespace Node

/-- If `v ≤ w` and `len v ≤ γ`, then `v ≤ w ↾ γ`. -/
theorem le_trunc_of_le {v w : Node.{u} β} (h : v ≤ w) {γ : Omega1.{u}} (hγ : v.len ≤ γ) :
    v ≤ w.trunc γ := by
  have := Node.trunc_mono w hγ
  rwa [Node.eq_trunc_of_le h] at this

/-- `(t ↾ γ) ↾ ζ = t ↾ ζ` for `ζ ≤ γ`. -/
theorem trunc_trunc_of_le (t : Node.{u} β) {ζ γ : Omega1.{u}} (h : ζ ≤ γ) :
    (t.trunc γ).trunc ζ = t.trunc ζ := by
  rw [Node.trunc_trunc, min_eq_right h]

/-- If two nodes differ below `ζ`, they differ below every `γ ≥ ζ`. -/
theorem trunc_ne_trunc_of_le {s t : Node.{u} β} {ζ γ : Omega1.{u}} (h : ζ ≤ γ)
    (hne : s.trunc ζ ≠ t.trunc ζ) : s.trunc γ ≠ t.trunc γ := fun heq ↦ by
  apply hne
  rw [← trunc_trunc_of_le s h, ← trunc_trunc_of_le t h, heq]

/-- `t ↾ γ < t` iff `γ < len t`. -/
theorem trunc_lt_iff {t : Node.{u} β} {γ : Omega1.{u}} : t.trunc γ < t ↔ γ < t.len := by
  refine ⟨fun h ↦ ?_, Node.trunc_lt⟩
  by_contra hle
  rw [Node.trunc_of_len_le (not_lt.mp hle)] at h
  exact lt_irrefl _ h

/-- If `v < w` and `len v = γ`, then `v = w ↾ γ`. -/
theorem eq_trunc_of_lt_of_len_eq {v w : Node.{u} β} (h : v ≤ w) {γ : Omega1.{u}}
    (hγ : v.len = γ) : v = w.trunc γ := by
  rw [← hγ, Node.eq_trunc_of_le h]

/-- Two comparable nodes of the same length are equal. -/
theorem eq_of_le_of_len_eq' {v w : Node.{u} β} (h : v ≤ w) (hlen : v.len = w.len) : v = w := by
  rw [← Node.eq_trunc_of_le h, hlen, Node.trunc_len]

/-- (T3), cofinal form: two nodes of the same limit length `λ` that agree below cofinally many
`ζ < λ` are equal. -/
theorem eq_of_forall_mem_trunc_eq {s t : Node.{u} β} (hlen : s.len = t.len)
    (hlim : IsSuccLimit s.len) (h : ∀ η < s.len, ∃ ζ, η ≤ ζ ∧ ζ < s.len ∧ s.trunc ζ = t.trunc ζ) :
    s = t := by
  refine Node.eq_of_trunc_eq_of_isSuccLimit hlen hlim fun η hη ↦ ?_
  obtain ⟨ζ, hηζ, -, hζ⟩ := h η hη
  rw [← trunc_trunc_of_le s hηζ, ← trunc_trunc_of_le t hηζ, hζ]

/-- (T3) for two distinct nodes of the same limit length: they already differ below some `ζ`
below that length. -/
theorem exists_trunc_ne {s t : Node.{u} β} (hlen : s.len = t.len) (hlim : IsSuccLimit s.len)
    (hne : s ≠ t) : ∃ ζ < s.len, s.trunc ζ ≠ t.trunc ζ := by
  by_contra h
  push Not at h
  exact hne (Node.eq_of_trunc_eq_of_isSuccLimit hlen hlim h)

/-- (T3), finite form (used in G1a Step 7 (α2)): finitely many nodes, all of the same limit length
`δ`, are separated by their restrictions to every `α ≥ ζ` for some `ζ < δ`. -/
theorem exists_trunc_injOn {δ : Omega1.{u}} (hδ : IsSuccLimit δ) (X : Finset (Node.{u} β))
    (hX : ∀ x ∈ X, x.len = δ) :
    ∃ ζ < δ, ∀ α, ζ ≤ α → ∀ x ∈ X, ∀ x' ∈ X, x.trunc α = x'.trunc α → x = x' := by
  classical
  have hsep : ∀ p : Node.{u} β × Node.{u} β, ∃ ζ < δ,
      p.1 ∈ X → p.2 ∈ X → p.1 ≠ p.2 → p.1.trunc ζ ≠ p.2.trunc ζ := by
    intro p
    by_cases h : p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2
    · obtain ⟨h1, h2, hne⟩ := h
      have hlen : p.1.len = p.2.len := (hX _ h1).trans (hX _ h2).symm
      obtain ⟨ζ, hζ, hne'⟩ := exists_trunc_ne hlen ((hX _ h1).symm ▸ hδ) hne
      exact ⟨ζ, (hX _ h1) ▸ hζ, fun _ _ _ ↦ hne'⟩
    · refine ⟨⊥, bot_lt_iff_ne_bot.mpr fun h0 ↦ hδ.1 (h0 ▸ isMin_bot), fun h1 h2 hne ↦ ?_⟩
      exact absurd ⟨h1, h2, hne⟩ h
  choose f hf hfsep using hsep
  have hδbot : (⊥ : Omega1.{u}) < δ := bot_lt_iff_ne_bot.mpr fun h0 ↦ hδ.1 (h0 ▸ isMin_bot)
  refine ⟨(X ×ˢ X).sup f, (Finset.sup_lt_iff hδbot).mpr fun p _ ↦ hf p, fun α hα x hx x' hx'
    heq ↦ ?_⟩
  by_contra hne
  have hle : f (x, x') ≤ α :=
    (Finset.le_sup (f := f) (Finset.mem_product.mpr ⟨hx, hx'⟩)).trans hα
  exact trunc_ne_trunc_of_le hle (hfsep (x, x') hx hx' hne) heq

end Node

/-- The root (the empty sequence `⊥`) lies in every A-tree. -/
theorem IsATree.bot_mem {T : Set (Node.{u} β)} (hT : IsATree T) : (⊥ : Node.{u} β) ∈ T := by
  obtain ⟨t, ht⟩ := nonempty_of_not_countable hT.not_countable
  exact hT.isLowerSet bot_le ht

@[simp] theorem Node.len_bot : (⊥ : Node.{u} β).len = ⊥ :=
  rfl

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
