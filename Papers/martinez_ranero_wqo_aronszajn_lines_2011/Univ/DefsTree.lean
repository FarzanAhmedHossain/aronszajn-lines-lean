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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsOmega1
public import PaperLib.SetTheory.Cardinal.EndExtensionLex

/-!
# Shared definitions, part 2: sequence trees

Sequence trees `T ⊆ β^{<ω₁}` as in GF6 §1.1, G1a §1.1, G1b §1.1, GB1b §1.1, G1c §1.1, G3 §1.1 and
K §1.1.

## Contents

* `Node β := Order.EndExtensionTree Omega1 β` (blueprint §2, `Seq` renamed `Node`), `Node.trunc`
  (`t ↾ ν`, the identity when `ν ≥ len t`) and the facts (TR)(i)–(iv) of K §1.1 and (T1)–(T4) of
  G1a §1.1.
* `level`, `IsATree` (lower set, uncountable, countable levels, every chain countable) with
  `isATree_iff` (the blueprint's "no cofinal branch" form) and `IsATree.nonempty_level`.
* `IsPruned`, `IsSpecialTree`, `IsSpecializing`, `restrictClub`, `prunedPart` (G1a §5.1, G1b §5.2).
* `IsSubtree` (uncountable; GF6 §1.1, erratum 8), `perp`, `cl` (nonzero limits only; GF6 §1.1).
* `toLexSet` with its `LinearOrder` and basic API (blueprint F4d), `orientedFamily` (blueprint U1).
* `IsLevelEnum` and its existence for A-trees (K0, K §1.3).
* The meet layer of [M06] §5 (G1b §1.2, §5.2; GB1b §1.1; G1c §1.1; G3 §1.1): `Node.diff`,
  `Node.delta`, `Node.meet`, `Node.flip`, `meets` (`∧(X)`), `deltaSet` (`Δ(Z,t)`),
  `IsStandingTree` ((H1)–(H4)).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

/-- `β^{<ω₁}`: transfinite sequences of length `< ω₁` with entries in `β`, ordered by
end-extension (blueprint §2; GF6 §1.1; G1a §1.1). For `β : Type` this lives in `Type u`. -/
abbrev Node (β : Type) : Type u := Order.EndExtensionTree Omega1.{u} β

namespace Node

variable {β : Type}

/-- `t ↾ ν`: the restriction of `t` to `ν` if `ν ≤ len t`, and `t` itself otherwise (blueprint §2;
K §1.1). -/
noncomputable def trunc (t : Node.{u} β) (ν : Omega1.{u}) : Node.{u} β :=
  if h : ν ≤ t.len then t.restrict ν h else t

theorem trunc_of_le {t : Node.{u} β} {ν : Omega1.{u}} (h : ν ≤ t.len) :
    t.trunc ν = t.restrict ν h := by
  simp [trunc, h]

theorem trunc_of_len_le {t : Node.{u} β} {ν : Omega1.{u}} (h : t.len ≤ ν) : t.trunc ν = t := by
  unfold trunc
  split_ifs with h'
  · exact EndExtensionTree.ext (le_antisymm h' h) fun _ _ ↦ rfl
  · rfl

/-- (TR)(iv) in general form: `len (t ↾ ν) = min ν (len t)`. -/
theorem len_trunc (t : Node.{u} β) (ν : Omega1.{u}) : (t.trunc ν).len = min ν t.len := by
  unfold trunc
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (not_le.mp h).le).symm

/-- (TR)(iv) (K §1.1): if `γ ≤ len t`, then `len (t ↾ γ) = γ`. -/
theorem len_trunc_of_le {t : Node.{u} β} {ν : Omega1.{u}} (h : ν ≤ t.len) :
    (t.trunc ν).len = ν := by
  rw [len_trunc, min_eq_left h]

theorem len_trunc_le (t : Node.{u} β) (ν : Omega1.{u}) : (t.trunc ν).len ≤ ν := by
  rw [len_trunc]
  exact min_le_left _ _

/-- (TR)(i) (K §1.1): `s ≤ t → len s ≤ len t`. -/
theorem len_le_of_le {s t : Node.{u} β} (h : s ≤ t) : s.len ≤ t.len :=
  EndExtensionTree.len_le_of_le h

/-- (T4) (G1a §1.1): `s < t → len s < len t`. -/
theorem len_lt_of_lt {s t : Node.{u} β} (h : s < t) : s.len < t.len :=
  EndExtensionTree.len_lt_of_lt h

/-- (TR)(ii), part 1 (K §1.1): `t ↾ ν ≤ t`. -/
theorem trunc_le (t : Node.{u} β) (ν : Omega1.{u}) : t.trunc ν ≤ t := by
  unfold trunc
  split_ifs with h
  · exact EndExtensionTree.restrict_le t ν h
  · exact le_rfl

/-- (TR)(ii), part 2 (K §1.1): `γ' ≤ γ → t ↾ γ' ≤ t ↾ γ`, also when `γ` or `γ'` exceeds `len t`. -/
theorem trunc_mono (t : Node.{u} β) {γ' γ : Omega1.{u}} (h : γ' ≤ γ) :
    t.trunc γ' ≤ t.trunc γ := by
  by_cases hγ : γ ≤ t.len
  · rw [trunc_of_le (h.trans hγ), trunc_of_le hγ]
    exact (EndExtensionTree.restrict_le_restrict_iff t _ _).mpr h
  · rw [trunc_of_len_le (not_le.mp hγ).le]
    exact trunc_le t γ'

/-- (TR)(iii) (K §1.1): if `s ≤ t` and `γ ≤ len s`, then `s ↾ γ = t ↾ γ`. -/
theorem trunc_eq_trunc_of_le {s t : Node.{u} β} (h : s ≤ t) {γ : Omega1.{u}} (hγ : γ ≤ s.len) :
    s.trunc γ = t.trunc γ := by
  rw [trunc_of_le hγ, trunc_of_le (hγ.trans (len_le_of_le h))]
  exact EndExtensionTree.restrict_eq_restrict_of_le h hγ

@[simp] theorem trunc_len (t : Node.{u} β) : t.trunc t.len = t :=
  trunc_of_len_le le_rfl

theorem trunc_lt {t : Node.{u} β} {ν : Omega1.{u}} (h : ν < t.len) : t.trunc ν < t := by
  rw [trunc_of_le h.le]
  exact EndExtensionTree.restrict_lt t h

/-- If `s ≤ t`, then `t ↾ len s = s`. -/
theorem eq_trunc_of_le {s t : Node.{u} β} (h : s ≤ t) : t.trunc s.len = s := by
  rw [trunc_of_le (len_le_of_le h)]
  exact EndExtensionTree.eq_restrict_of_le h

/-- (T1) (G1a §1.1): `s ≤ t ↔ len s ≤ len t ∧ t ↾ len s = s`. -/
theorem le_iff_eq_trunc {s t : Node.{u} β} : s ≤ t ↔ s.len ≤ t.len ∧ t.trunc s.len = s :=
  ⟨fun h ↦ ⟨len_le_of_le h, eq_trunc_of_le h⟩, fun ⟨_, h⟩ ↦ h ▸ trunc_le t s.len⟩

/-- Two initial segments of the same node with the same length are equal. -/
theorem eq_of_le_of_len_eq {s s' t : Node.{u} β} (hs : s ≤ t) (hs' : s' ≤ t)
    (h : s.len = s'.len) : s = s' := by
  rw [← eq_trunc_of_le hs, ← eq_trunc_of_le hs', h]

/-- (T2) (G1a §1.1): the predecessors of a node are linearly ordered. -/
theorem le_total_of_le {s s' t : Node.{u} β} (hs : s ≤ t) (hs' : s' ≤ t) : s ≤ s' ∨ s' ≤ s := by
  rcases le_total s.len s'.len with h | h
  · left
    have := trunc_mono t h
    rwa [eq_trunc_of_le hs, eq_trunc_of_le hs'] at this
  · right
    have := trunc_mono t h
    rwa [eq_trunc_of_le hs, eq_trunc_of_le hs'] at this

theorem trunc_trunc (t : Node.{u} β) (γ δ : Omega1.{u}) :
    (t.trunc γ).trunc δ = t.trunc (min γ δ) := by
  refine eq_of_le_of_len_eq ((trunc_le _ _).trans (trunc_le _ _)) (trunc_le _ _) ?_
  rw [len_trunc, len_trunc, len_trunc]
  rw [min_comm γ δ, min_assoc]

/-- (T3) Hausdorff (G1a §1.1): two nodes of the same limit length that agree on every proper
restriction are equal. -/
theorem eq_of_trunc_eq_of_isSuccLimit {s t : Node.{u} β} (hlen : s.len = t.len)
    (hlim : Order.IsSuccLimit s.len) (h : ∀ ζ < s.len, s.trunc ζ = t.trunc ζ) : s = t := by
  refine EndExtensionTree.ext hlen fun i hi ↦ ?_
  have hsi : Order.succ i < s.len := hlim.succ_lt hi
  have hti : Order.succ i ≤ t.len := hlen ▸ hsi.le
  have h1 := h _ hsi
  rw [trunc_of_le hsi.le, trunc_of_le hti] at h1
  obtain ⟨_, hv⟩ := EndExtensionTree.ext_iff.mp h1
  exact hv i (Order.lt_succ i)

end Node

/-! ### Levels and A-trees -/

variable {β : Type}

/-- The level `T_α = {t ∈ T : len t = α}` (GF6 §1.1; K §1.1). -/
def level (T : Set (Node.{u} β)) (α : Omega1.{u}) : Set (Node.{u} β) :=
  {t ∈ T | t.len = α}

theorem mem_level {T : Set (Node.{u} β)} {α : Omega1.{u}} {t : Node.{u} β} :
    t ∈ level T α ↔ t ∈ T ∧ t.len = α :=
  Iff.rfl

/-- An **Aronszajn tree of sequences** (`IsATree`; GF6 §1.1, K §1.1, G1a §1.1, G1b (H2)): a lower
set `T ⊆ β^{<ω₁}` that is uncountable, has countable levels and has no uncountable chain. The
blueprint's "no cofinal branch" form is equivalent (`isATree_iff`). -/
structure IsATree (T : Set (Node.{u} β)) : Prop where
  /-- `T` is closed under initial segments. -/
  isLowerSet : IsLowerSet T
  /-- `T` is uncountable. -/
  not_countable : ¬ T.Countable
  /-- Every level is countable. -/
  countable_level : ∀ α, (level T α).Countable
  /-- Every chain of `T` is countable. -/
  countable_of_isChain : ∀ c ⊆ T, IsChain (· ≤ ·) c → c.Countable

/-- A cofinal branch of `T`: a chain in `T` that meets every level. -/
def IsCofinalBranch (T b : Set (Node.{u} β)) : Prop :=
  b ⊆ T ∧ IsChain (· ≤ ·) b ∧ ∀ α, ∃ t ∈ b, t.len = α

/-- The nodes of `T` of length `< α` form a countable set if every level is countable. -/
theorem countable_setOf_len_lt {T : Set (Node.{u} β)} (hT : ∀ α, (level T α).Countable)
    (α : Omega1.{u}) : {t ∈ T | t.len < α}.Countable := by
  refine ((Omega1.countable_Iio α).biUnion fun γ _ ↦ hT γ).mono ?_
  rintro t ⟨htT, hlt⟩
  exact mem_biUnion (mem_Iio.mpr hlt) ⟨htT, rfl⟩

/-- In a lower set with countable levels and no cofinal branch, every chain is countable. -/
theorem countable_of_isChain_of_not_cofinalBranch {T : Set (Node.{u} β)} (hlow : IsLowerSet T)
    (hlev : ∀ α, (level T α).Countable) (hb : ¬ ∃ b, IsCofinalBranch T b) {c : Set (Node.{u} β)}
    (hcT : c ⊆ T) (hc : IsChain (· ≤ ·) c) : c.Countable := by
  by_contra hunc
  have hlong : ∀ α : Omega1.{u}, ∃ t ∈ c, α ≤ t.len := by
    intro α
    by_contra h
    push Not at h
    refine hunc ((countable_setOf_len_lt hlev α).mono ?_)
    intro t ht
    exact ⟨hcT ht, h t ht⟩
  refine hb ⟨{s | ∃ t ∈ c, s ≤ t}, ?_, ?_, ?_⟩
  · rintro s ⟨t, htc, hst⟩
    exact hlow hst (hcT htc)
  · rintro s₁ ⟨t₁, ht₁, hs₁⟩ s₂ ⟨t₂, ht₂, hs₂⟩ -
    rcases eq_or_ne t₁ t₂ with rfl | hne
    · exact Node.le_total_of_le hs₁ hs₂
    rcases hc ht₁ ht₂ hne with h | h
    · exact Node.le_total_of_le (hs₁.trans h) hs₂
    · exact Node.le_total_of_le hs₁ (hs₂.trans h)
  · intro α
    obtain ⟨t, htc, hαt⟩ := hlong α
    exact ⟨t.trunc α, ⟨t, htc, Node.trunc_le t α⟩, Node.len_trunc_of_le hαt⟩

/-- An A-tree has no cofinal branch. -/
theorem IsATree.not_exists_isCofinalBranch {T : Set (Node.{u} β)} (hT : IsATree T) :
    ¬ ∃ b, IsCofinalBranch T b := by
  rintro ⟨b, hbT, hb, hcof⟩
  have hcount := hT.countable_of_isChain b hbT hb
  refine Omega1.not_countable_univ ((hcount.image fun t : Node.{u} β ↦ t.len).mono ?_)
  intro α _
  obtain ⟨t, htb, rfl⟩ := hcof α
  exact mem_image_of_mem _ htb

/-- `IsATree` is the blueprint's notion (F4): lower set, uncountable, countable levels and no
cofinal branch. -/
theorem isATree_iff {T : Set (Node.{u} β)} :
    IsATree T ↔ IsLowerSet T ∧ ¬ T.Countable ∧ (∀ α, (level T α).Countable) ∧
      ¬ ∃ b, IsCofinalBranch T b :=
  ⟨fun hT ↦ ⟨hT.isLowerSet, hT.not_countable, hT.countable_level, hT.not_exists_isCofinalBranch⟩,
    fun ⟨hlow, hunc, hlev, hb⟩ ↦
      ⟨hlow, hunc, hlev, fun _ hcT hc ↦
        countable_of_isChain_of_not_cofinalBranch hlow hlev hb hcT hc⟩⟩

namespace IsATree

variable {T : Set (Node.{u} β)}

/-- (TR) in a tree: `T` is closed under `trunc`. -/
theorem trunc_mem (hT : IsATree T) {t : Node.{u} β} (ht : t ∈ T) (ν : Omega1.{u}) :
    t.trunc ν ∈ T :=
  hT.isLowerSet (Node.trunc_le t ν) ht

/-- Every level of an A-tree is nonempty (GF6 §1.1). -/
theorem nonempty_level (hT : IsATree T) (α : Omega1.{u}) : (level T α).Nonempty := by
  by_contra h
  refine hT.not_countable ((countable_setOf_len_lt hT.countable_level α).mono ?_)
  intro t ht
  refine ⟨ht, ?_⟩
  by_contra hle
  exact h ⟨t.trunc α, hT.trunc_mem ht α, Node.len_trunc_of_le (not_lt.mp hle)⟩

end IsATree

/-! ### Pruned, special, specializing (G1a §5.1, G1b §5.2) -/

/-- Pruned (G1a §1.1, §5.1): every node has extensions in `S` on every higher level. -/
def IsPruned (S : Set (Node.{u} β)) : Prop :=
  ∀ s ∈ S, ∀ γ : Omega1.{u}, s.len ≤ γ → ∃ t ∈ S, s ≤ t ∧ t.len = γ

/-- Special (G1a §1.1, §5.1): there is `g : S → ω` with `g s ≠ g t` whenever `s < t`. -/
def IsSpecialTree (S : Set (Node.{u} β)) : Prop :=
  ∃ g : Node.{u} β → ℕ, ∀ s ∈ S, ∀ t ∈ S, s < t → g s ≠ g t

/-- `c` is a specializing map for `T` (G1b §5.2, (H5); stated there for `β = Bool`). -/
def IsSpecializing (T : Set (Node.{u} β)) (c : Node.{u} β → ℕ) : Prop :=
  ∀ ⦃u⦄, u ∈ T → ∀ ⦃v⦄, v ∈ T → u < v → c u ≠ c v

theorem isSpecialTree_iff_exists_isSpecializing {S : Set (Node.{u} β)} :
    IsSpecialTree S ↔ ∃ c, IsSpecializing S c :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, fun _ hu _ hv huv ↦ hg _ hu _ hv huv⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun _ hs _ ht hst ↦ hc hs ht hst⟩⟩

/-- `S ↾ E` with the induced (end-extension) order (G1a §5.1). -/
abbrev restrictClub (S : Set (Node.{u} β)) (E : Set Omega1.{u}) : Type u :=
  {s : Node.{u} β // s ∈ S ∧ s.len ∈ E}

/-- The pruned part `T^X = {s ∈ T : {x ∈ X : s ≤ x} is uncountable}` (G1a Lemma 11, §5.1). -/
def prunedPart (T X : Set (Node.{u} β)) : Set (Node.{u} β) :=
  {s ∈ T | ¬ {x ∈ X | s ≤ x}.Countable}

/-! ### Subtrees, `⊥`, `cl` (GF6 §1.1) -/

/-- A subtree of `T` is an **uncountable** lower set `U ⊆ T` (GF6 §1.1, erratum 8; K §1.1). -/
def IsSubtree (T U : Set (Node.{u} β)) : Prop :=
  U ⊆ T ∧ IsLowerSet U ∧ ¬ U.Countable

/-- `F^⊥ = {U subtree of T : ∀ V ∈ F, U ∩ V countable}` (GF6 §1.1; K §1.1). -/
def perp (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) : Set (Set (Node.{u} β)) :=
  {U | IsSubtree T U ∧ ∀ V ∈ F, (U ∩ V).Countable}

/-- `cl(U) = U ∪ {t ∈ T : len t is a nonzero limit and t ↾ ν ∈ U for all ν < len t}` (GF6 §1.1).
"Nonzero limit" is `Order.IsSuccLimit` (false at `0`), so `cl T ∅ = ∅` (`cl_empty`). -/
def cl (T U : Set (Node.{u} β)) : Set (Node.{u} β) :=
  U ∪ {t ∈ T | Order.IsSuccLimit t.len ∧ ∀ ν < t.len, t.trunc ν ∈ U}

/-! ### The lexicographic view (blueprint F4d) -/

/-- The set `X ⊆ β^{<ω₁}` with the lexicographic order of `Order.EndExtensionLex` (blueprint §2,
`toLexSet`; GF6 §1.1 "Lex order"). The order instance needs `[LinearOrder β]`. -/
def toLexSet (X : Set (Node.{u} β)) : Type u :=
  {x : Order.EndExtensionLex Omega1.{u} β // Order.ofEndExtensionLex x ∈ X}

noncomputable instance [LinearOrder β] (X : Set (Node.{u} β)) : LinearOrder (toLexSet X) :=
  inferInstanceAs
    (LinearOrder {x : Order.EndExtensionLex Omega1.{u} β // Order.ofEndExtensionLex x ∈ X})

namespace toLexSet

variable {X : Set (Node.{u} β)}

/-- The node underlying a point of `toLexSet X`. -/
noncomputable def node (x : toLexSet X) : Node.{u} β :=
  Order.ofEndExtensionLex x.1

theorem node_mem (x : toLexSet X) : x.node ∈ X :=
  x.2

/-- The point of `toLexSet X` given by a node of `X`. -/
noncomputable def mk (t : Node.{u} β) (ht : t ∈ X) : toLexSet X :=
  ⟨Order.toEndExtensionLex t, ht⟩

@[simp] theorem node_mk (t : Node.{u} β) (ht : t ∈ X) : (mk t ht).node = t :=
  rfl

@[simp] theorem mk_node (x : toLexSet X) : mk x.node x.node_mem = x :=
  rfl

theorem node_injective : Function.Injective (node : toLexSet X → Node.{u} β) :=
  fun _ _ h ↦ Subtype.ext (Order.ofEndExtensionLex_injective h)

@[ext] theorem ext {x y : toLexSet X} (h : x.node = y.node) : x = y :=
  node_injective h

/-- The lexicographic order: `x ≤ y` iff `x` is an initial segment of `y`, or `x` is smaller at the
first difference (PaperLib `EndExtensionLex.le_iff`). -/
theorem le_iff [LinearOrder β] {x y : toLexSet X} :
    x ≤ y ↔ x.node ≤ y.node ∨ Order.EndExtensionLex.FirstDiffLt x.node y.node :=
  Iff.rfl

/-- `x < y` iff `x` is a proper initial segment of `y`, or `x` is smaller at the first difference
(PaperLib `EndExtensionLex.lt_iff`). -/
theorem lt_iff [LinearOrder β] {x y : toLexSet X} :
    x < y ↔ x.node < y.node ∨ Order.EndExtensionLex.FirstDiffLt x.node y.node :=
  Iff.rfl

/-- A proper initial segment is lexicographically smaller. -/
theorem lt_of_node_lt [LinearOrder β] {x y : toLexSet X} (h : x.node < y.node) : x < y :=
  lt_iff.mpr (Or.inl h)

/-- The inclusion `toLexSet X ↪o toLexSet Y` for `X ⊆ Y`. -/
noncomputable def inclusion [LinearOrder β] {Y : Set (Node.{u} β)} (h : X ⊆ Y) :
    toLexSet X ↪o toLexSet Y where
  toFun x := ⟨x.1, h x.2⟩
  inj' _ _ hxy := Subtype.ext (congrArg Subtype.val hxy :)
  map_rel_iff' := Iff.rfl

@[simp] theorem node_inclusion [LinearOrder β] {Y : Set (Node.{u} β)} (h : X ⊆ Y)
    (x : toLexSet X) : (inclusion h x).node = x.node :=
  rfl

end toLexSet

/-- `σF` for `σ = +` (GF6 §1.1; blueprint U1): the subtrees `U` of `T` with `(U, <_lex) ↪o C`. The
family `−F` is `orientedFamily T Cᵒᵈ`. -/
def orientedFamily [LinearOrder β] (T : Set (Node.{u} β)) (C : Type*) [LinearOrder C] :
    Set (Set (Node.{u} β)) :=
  {U | IsSubtree T U ∧ Nonempty (toLexSet U ↪o C)}

/-! ### K0: level enumerations (K §1.3) -/

/-- `τ` enumerates the levels of `T` (K0, K §1.3): `τ α n ∈ T_α` and every `t ∈ T` is some
`τ (len t) n`. -/
def IsLevelEnum (T : Set (Node.{u} β)) (τ : Omega1.{u} → ℕ → Node.{u} β) : Prop :=
  (∀ α n, τ α n ∈ T ∧ (τ α n).len = α) ∧ ∀ t ∈ T, ∃ n, τ t.len n = t

/-- K0: every A-tree has a level enumeration (levels are countable and nonempty). -/
theorem IsATree.exists_isLevelEnum {T : Set (Node.{u} β)} (hT : IsATree T) :
    ∃ τ, IsLevelEnum T τ := by
  choose f hf using fun α ↦ (hT.countable_level α).exists_eq_range (hT.nonempty_level α)
  refine ⟨f, fun α n ↦ ?_, fun t ht ↦ ?_⟩
  · have : f α n ∈ level T α := (hf α).symm ▸ mem_range_self n
    exact this
  · have : t ∈ range (f t.len) := hf t.len ▸ (⟨ht, rfl⟩ : t ∈ level T t.len)
    exact this

/-! ### The meet layer of [M06] §5 (G1b §1.2, §5.2; GB1b §1.1; G1c §1.1; G3 §1.1) -/

namespace Node

/-- `diff(s,t) = {ξ < min(len s, len t) : s(ξ) ≠ t(ξ)}` ([M06] Def 5.2; G1b §5.2, GB1b §1.1). -/
def diff (s t : Node.{u} β) : Set Omega1.{u} :=
  {ξ | ∃ (hs : ξ < s.len) (ht : ξ < t.len), s.val ⟨ξ, hs⟩ ≠ t.val ⟨ξ, ht⟩}

/-- `Δ(s,t) = min diff(s,t)` ([M06] Def 5.4; G1b §5.2). Junk value (`⊥`) when `s`, `t` are
comparable: always pair it with `IsTreeIncompatible s t`. -/
noncomputable def delta (s t : Node.{u} β) : Omega1.{u} :=
  sInf (diff s t)

/-- `s ⊓ b`: the largest common initial segment, `s ↾ min (diff(s,b) ∪ {min(len s, len b)})`
(G1b §1.2, §5.2). For incomparable nodes it is Moore's meet `s ∧ b = s ↾ Δ(s,b)`
(`meet_eq_trunc_delta`). -/
noncomputable def meet (s b : Node.{u} β) : Node.{u} β :=
  s.trunc (sInf (insert (min s.len b.len) (diff s b)))

/-- `σ_ξ(s)`: flip the bit at `ξ` (the identity when `len s ≤ ξ`; G1b §1.2, §5.2). -/
noncomputable def flip (ξ : Omega1.{u}) (s : Node.{u} Bool) : Node.{u} Bool :=
  ⟨s.len, fun i ↦ if i.1 = ξ then !(s.val i) else s.val i⟩

end Node

/-- `∧(X) = {s ∧ t : s, t ∈ X incomparable}` ([M06] Def 5.6; G1c §1.1, G3 §1.1). -/
def meets (X : Set (Node.{u} β)) : Set (Node.{u} β) :=
  {m | ∃ s ∈ X, ∃ t ∈ X, IsTreeIncompatible s t ∧ Node.meet s t = m}

/-- `Δ(Z,t) = {Δ(s,t) : s ∈ Z, s ⊥ t}` ([M06] Def 5.4; G1b §5.2, G3 §1.1). -/
def deltaSet (Z : Set (Node.{u} β)) (t : Node.{u} β) : Set Omega1.{u} :=
  {α | ∃ s ∈ Z, IsTreeIncompatible s t ∧ Node.delta s t = α}

/-- The standing hypotheses (H1)–(H4) of [M06] §5 (G1b §1.1, §5.2; GB1b §1.1): an A-tree
`T ⊆ 2^{<ω₁}` that is coherent and closed under (finitely many) flips. (H5), special, is
`IsSpecialTree T`. -/
structure IsStandingTree (T : Set (Node.{u} Bool)) : Prop where
  /-- (H1), (H2): `T` is an A-tree (in particular a lower set). -/
  aTree : IsATree T
  /-- (H3): `T` is coherent. -/
  coherent : ∀ ⦃s⦄, s ∈ T → ∀ ⦃t⦄, t ∈ T → (Node.diff s t).Finite
  /-- (H4): `T` is closed under finite changes; equivalently under single flips. -/
  flip_mem : ∀ ⦃s⦄, s ∈ T → ∀ ξ, Node.flip ξ s ∈ T

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
