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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.TreeLex
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma521

/-!
# G1c §1.1–§1.2 and Part C set-up: meets, `⌊·⌋_E`, `BIN_E`, club isomorphisms

Basic material for the proof of `BasisN` (G1c).

* (M1) `isTreeIncompatible_trunc` and `lex_lt_iff_trunc`; (M2) `isTreeIncompatible_of_le_of_le`,
  `delta_meet_of_le_of_le` (with (LX1) `lex_lt_iff_of_incomparable` of `Univ/Minimality/`); (M3)
  `lex_lt_or_gt`, `lex_lt_iff_not_gt` (G1c §1.1).
* `floorE E δ = max (E ∩ [0, δ])` (G1c §1.2) with `floorE_mem`, `floorE_le`, `lt_nextE_floorE`.
* `IsBinMeet E p`, the property `BIN_E(p)` of G1c §1.2 in the "no three distinct restrictions"
  form of G1c §5.1.
* `IsClubIso S T E F`: a club isomorphism `F̄ : S ↾ E → T ↾ E` (G1a Theorem A, G1c Part C) as a map
  of nodes; (F1) `IsClubIso.trunc`, (F2) `IsClubIso.isTreeIncompatible_iff`; `IsClubIso.ofOrderIso`
  (from G1a Theorem A's `≃o`) and `IsClubIso.insertBot` (the normalization `0 ∈ E` of G1c D2).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set

variable {β : Type}

/-! ### (M1)–(M3) (G1c §1.1) -/

/-- Incomparability persists under end-extension (G1c §1.1 (M2), first clause). -/
theorem isTreeIncompatible_of_le_of_le {s t s' t' : Node.{u} β} (h : IsTreeIncompatible s t)
    (hs : s ≤ s') (ht : t ≤ t') : IsTreeIncompatible s' t' := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rcases Node.le_total_of_le (hs.trans hle) ht with h' | h'
    · exact h.1 h'
    · exact h.2 h'
  · rcases Node.le_total_of_le hs (ht.trans hle) with h' | h'
    · exact h.1 h'
    · exact h.2 h'

/-- **(M2)** (G1c §1.1): if `s ⊥ t`, `s ≤ s'` and `t ≤ t'`, then `Δ(s′,t′) = Δ(s,t)` and
`s′ ∧ t′ = s ∧ t`. -/
theorem delta_meet_of_le_of_le {s t s' t' : Node.{u} β} (h : IsTreeIncompatible s t)
    (hs : s ≤ s') (ht : t ≤ t') :
    Node.delta s' t' = Node.delta s t ∧ Node.meet s' t' = Node.meet s t := by
  have h' := isTreeIncompatible_of_le_of_le h hs ht
  have hΔs := Moore2006.Node.delta_lt_len_left h
  have hΔt := Moore2006.Node.delta_lt_len_right h
  have hmem : Node.delta s t ∈ Node.diff s' t' :=
    (Moore2006B.mem_diff_iff_of_le hs ht hΔs hΔt).mp (Node.delta_mem_diff h)
  have hmin : Node.diff s' t' ∩ Iio (Node.delta s t) = ∅ := by
    refine eq_empty_of_forall_notMem fun α ⟨hα, hαΔ⟩ ↦ ?_
    have hα' : α ∈ Node.diff s t :=
      (Moore2006B.mem_diff_iff_of_le hs ht (hαΔ.trans hΔs) (hαΔ.trans hΔt)).mpr hα
    exact absurd (Node.delta_le hα') (not_le.mpr hαΔ)
  have hΔ := Moore2006.Node.delta_eq_of_mem_diff hmem hmin
  refine ⟨hΔ, ?_⟩
  rw [Node.meet_eq_trunc_delta h', Node.meet_eq_trunc_delta h, hΔ]
  exact (Node.trunc_eq_trunc_of_le hs hΔs.le).symm

/-- **(M1)** (G1c §1.1): if `s ⊥ t` and `Δ(s,t) < γ, γ′`, then `s ↾ γ ⊥ t ↾ γ′`,
`Δ(s ↾ γ, t ↾ γ′) = Δ(s,t)` and `(s ↾ γ) ∧ (t ↾ γ′) = s ∧ t`. -/
theorem isTreeIncompatible_trunc {s t : Node.{u} β} (h : IsTreeIncompatible s t)
    {γ γ' : Omega1.{u}} (hγ : Node.delta s t < γ) (hγ' : Node.delta s t < γ') :
    IsTreeIncompatible (s.trunc γ) (t.trunc γ') ∧
      Node.delta (s.trunc γ) (t.trunc γ') = Node.delta s t ∧
      Node.meet (s.trunc γ) (t.trunc γ') = Node.meet s t := by
  have hΔs := Moore2006.Node.delta_lt_len_left h
  have hΔt := Moore2006.Node.delta_lt_len_right h
  have hls : Node.delta s t < (s.trunc γ).len := by
    rw [Node.len_trunc]
    exact lt_min hγ hΔs
  have hlt : Node.delta s t < (t.trunc γ').len := by
    rw [Node.len_trunc]
    exact lt_min hγ' hΔt
  have hmem : Node.delta s t ∈ Node.diff (s.trunc γ) (t.trunc γ') :=
    (Moore2006B.mem_diff_iff_of_le (Node.trunc_le s γ) (Node.trunc_le t γ') hls hlt).mpr
      (Node.delta_mem_diff h)
  have hinc := Moore2006.Node.isTreeIncompatible_of_mem_diff hmem
  obtain ⟨h1, h2⟩ := delta_meet_of_le_of_le hinc (Node.trunc_le s γ) (Node.trunc_le t γ')
  exact ⟨hinc, h1.symm, h2.symm⟩

section Lex

variable [LinearOrder β]

/-- **(M1)**, lex part (G1c §1.1): if `s ⊥ t` and `Δ(s,t) < γ, γ′`, then
`s <lex t ↔ s ↾ γ <lex t ↾ γ′`. -/
theorem lex_lt_iff_trunc {s t : Node.{u} β} (h : IsTreeIncompatible s t) {γ γ' : Omega1.{u}}
    (hγ : Node.delta s t < γ) (hγ' : Node.delta s t < γ') :
    toEndExtensionLex s < toEndExtensionLex t ↔
      toEndExtensionLex (s.trunc γ) < toEndExtensionLex (t.trunc γ') :=
  (lex_lt_iff_of_incomparable (isTreeIncompatible_trunc h hγ hγ').1 (Node.trunc_le s γ)
    (Node.trunc_le t γ')).symm

/-- **(M3)** (G1c §1.1): for `s ⊥ t`, one of `s <lex t`, `t <lex s` holds. -/
theorem lex_lt_or_gt {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    toEndExtensionLex s < toEndExtensionLex t ∨ toEndExtensionLex t < toEndExtensionLex s :=
  lt_or_gt_of_ne fun heq ↦ h.ne (toEndExtensionLex_injective heq)

/-- **(M3)** (G1c §1.1): for `s ⊥ t`, `s <lex t ↔ ¬ t <lex s`. -/
theorem lex_lt_iff_not_gt {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    toEndExtensionLex s < toEndExtensionLex t ↔ ¬ toEndExtensionLex t < toEndExtensionLex s :=
  ⟨fun h' h'' ↦ lt_asymm h' h'', fun h' ↦ (lex_lt_or_gt h).resolve_right h'⟩

end Lex

/-! ### Levels in a club (G1c §1.2) -/

/-- `⌊δ⌋_E = max (E ∩ [0, δ])` (G1c §1.2, §5.1). It is meaningful when `E` is closed and `0 ∈ E`
(`floorE_mem`, `floorE_le`, `lt_nextE_floorE`). -/
noncomputable def floorE (E : Set Omega1.{u}) (δ : Omega1.{u}) : Omega1.{u} :=
  sSup (E ∩ Iic δ)

section Floor

variable {E : Set Omega1.{u}}

theorem bddAbove_inter_Iic (E : Set Omega1.{u}) (δ : Omega1.{u}) : BddAbove (E ∩ Iic δ) :=
  ⟨δ, fun _ h ↦ h.2⟩

/-- `⌊δ⌋_E ∈ E` for closed `E` with `0 ∈ E` (G1c §1.2). -/
theorem floorE_mem (hE : DirSupClosed E) (h0 : ⊥ ∈ E) (δ : Omega1.{u}) : floorE E δ ∈ E :=
  hE inter_subset_left ⟨⊥, h0, mem_Iic.mpr bot_le⟩ (DirectedOn.of_linearOrder _)
    (isLUB_csSup ⟨⊥, h0, mem_Iic.mpr bot_le⟩ (bddAbove_inter_Iic E δ))

/-- `⌊δ⌋_E ≤ δ` (G1c §1.2). -/
theorem floorE_le (E : Set Omega1.{u}) (δ : Omega1.{u}) : floorE E δ ≤ δ :=
  csSup_le' fun _ h ↦ h.2

/-- Every `ε ∈ E` with `ε ≤ δ` is `≤ ⌊δ⌋_E`. -/
theorem le_floorE {ε δ : Omega1.{u}} (hε : ε ∈ E) (hεδ : ε ≤ δ) : ε ≤ floorE E δ :=
  le_csSup (bddAbove_inter_Iic E δ) ⟨hε, hεδ⟩

/-- `δ < ⌊δ⌋_E⁺` (G1c §1.2: an element of `E` in `(⌊δ⌋, δ]` would contradict maximality). -/
theorem lt_nextE_floorE (hE : IsCofinal E) (δ : Omega1.{u}) : δ < nextE E (floorE E δ) := by
  by_contra hle
  rw [not_lt] at hle
  have h1 := le_floorE (nextE_mem hE (floorE E δ)) hle
  exact absurd (lt_nextE hE (floorE E δ)) (not_lt.mpr h1)

/-- If `ε ∈ E` and `ε > δ`, then `ε ≥ ⌊δ⌋_E⁺` (G1c §1.2). -/
theorem nextE_floorE_le {ε δ : Omega1.{u}} (hε : ε ∈ E) (hδε : δ < ε) :
    nextE E (floorE E δ) ≤ ε :=
  nextE_le hε ((floorE_le E δ).trans_lt hδε)

end Floor

/-! ### `BIN_E` (G1c §1.2, §5.1) -/

/-- **`BIN_E(p)`** (G1c §1.2, Lean form §5.1): for `γ ∈ E` and `w` of length `γ`, the set
`succ_p(w) = {x ↾ γ⁺ : x ∈ p, w < x}` (`γ⁺ = next_E(γ)`) has at most two elements; stated as "no
three elements of `p` above `w` have pairwise distinct restrictions to `γ⁺`". -/
def IsBinMeet (E : Set Omega1.{u}) (p : Set (Node.{u} β)) : Prop :=
  ∀ γ ∈ E, ∀ w : Node.{u} β, w.len = γ → ∀ x ∈ p, ∀ y ∈ p, ∀ z ∈ p, w < x → w < y → w < z →
    x.trunc (nextE E γ) = y.trunc (nextE E γ) ∨ y.trunc (nextE E γ) = z.trunc (nextE E γ) ∨
      x.trunc (nextE E γ) = z.trunc (nextE E γ)

/-- `BIN_E` is hereditary (G1c §1.2: it is a property of configurations of three nodes). -/
theorem IsBinMeet.mono {E : Set Omega1.{u}} {p q : Set (Node.{u} β)} (hp : IsBinMeet E p)
    (hqp : q ⊆ p) : IsBinMeet E q :=
  fun γ hγ w hw x hx y hy z hz ↦ hp γ hγ w hw x (hqp hx) y (hqp hy) z (hqp hz)

/-- `BIN_E` in the two-element form: if two elements `x, y` of `p` above `w` have different
restrictions to `γ⁺`, then every `z ∈ p` above `w` has the restriction of `x` or of `y`. -/
theorem IsBinMeet.trunc_eq_or {E : Set Omega1.{u}} {p : Set (Node.{u} β)} (hp : IsBinMeet E p)
    {γ : Omega1.{u}} (hγ : γ ∈ E) {w : Node.{u} β} (hw : w.len = γ) {x y z : Node.{u} β}
    (hx : x ∈ p) (hy : y ∈ p) (hz : z ∈ p) (hwx : w < x) (hwy : w < y) (hwz : w < z)
    (hxy : x.trunc (nextE E γ) ≠ y.trunc (nextE E γ)) :
    z.trunc (nextE E γ) = x.trunc (nextE E γ) ∨ z.trunc (nextE E γ) = y.trunc (nextE E γ) := by
  rcases hp γ hγ w hw x hx y hy z hz hwx hwy hwz with h | h | h
  · exact absurd h hxy
  · exact Or.inr h.symm
  · exact Or.inl h.symm

/-! ### The statements RelCAT and Th (G1c §1.4, §1.5, §5.1) -/

/-- **RelCAT(T)** (G1c §1.4; replaces blueprint B8): for every `K ⊆ T` and every uncountable
`Z₀ ⊆ T` there is an uncountable antichain `X ⊆ Z₀` with `∧(X) ⊆ K` or `∧(X) ∩ K = ∅`. -/
def RelCAT (T : Set (Node.{u} Bool)) : Prop :=
  ∀ K Z0 : Set (Node.{u} Bool), K ⊆ T → Z0 ⊆ T → ¬ Z0.Countable →
    ∃ X ⊆ Z0, ¬ X.Countable ∧ IsAntichain (· ≤ ·) X ∧ (meets X ⊆ K ∨ Disjoint (meets X) K)

/-- **Theorem Th** as a statement (G1c §1.5, Part B; proved under PFA as `thinStmt`):
for an Aronszajn tree `R ⊆ β^{<ω₁}`, a club `E ∋ 0` and an uncountable antichain `Z ⊆ R ↾ E`,
there is an uncountable `X ⊆ Z` with `BIN_E(X)`. -/
def ThinStmt (β : Type) : Prop :=
  ∀ ⦃R : Set (Node.{u} β)⦄, IsATree R → ∀ ⦃E : Set Omega1.{u}⦄, IsClub E →
    (⊥ : Omega1.{u}) ∈ E → ∀ ⦃Z : Set (Node.{u} β)⦄, Z ⊆ R → (∀ z ∈ Z, z.len ∈ E) →
      ¬ Z.Countable → IsAntichain (· ≤ ·) Z → ∃ X ⊆ Z, ¬ X.Countable ∧ IsBinMeet E X

/-! ### Club isomorphisms (G1a Theorem A; G1c Part C) -/

/-- Nodes of length `0` are the root. -/
theorem eq_bot_of_len_eq_bot {s : Node.{u} β} (h : s.len = ⊥) : s = ⊥ :=
  EndExtensionTree.ext (by rw [h]; rfl) fun _ hi ↦ absurd (h ▸ hi) (not_lt_bot)

/-- A **club isomorphism** `F̄ : S ↾ E → T ↾ E` (G1a Theorem A; G1c Part C, §5.1) given as a map of
nodes: it maps `S ↾ E` into `T`, preserves lengths, preserves and reflects `≤` on `S ↾ E`, and is
onto `T ↾ E`. -/
structure IsClubIso {β' : Type} (S : Set (Node.{u} β)) (T : Set (Node.{u} β'))
    (E : Set Omega1.{u}) (F : Node.{u} β → Node.{u} β') : Prop where
  /-- `F̄` maps `S ↾ E` into `T`. -/
  mem : ∀ s ∈ S, s.len ∈ E → F s ∈ T
  /-- `len F̄(s) = len s`. -/
  len_eq : ∀ s ∈ S, s.len ∈ E → (F s).len = s.len
  /-- `s ≤ s′ ↔ F̄(s) ≤ F̄(s′)` on `S ↾ E`. -/
  le_iff : ∀ s ∈ S, s.len ∈ E → ∀ s' ∈ S, s'.len ∈ E → (s ≤ s' ↔ F s ≤ F s')
  /-- `F̄` is onto `T ↾ E`. -/
  surj : ∀ t ∈ T, t.len ∈ E → ∃ s ∈ S, s.len ∈ E ∧ F s = t

namespace IsClubIso

variable {β' : Type} {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {E : Set Omega1.{u}}
  {F : Node.{u} β → Node.{u} β'}

/-- `F̄` is injective on `S ↾ E`. -/
theorem injOn (hF : IsClubIso S T E F) {s s' : Node.{u} β} (hs : s ∈ S) (hsE : s.len ∈ E)
    (hs' : s' ∈ S) (hs'E : s'.len ∈ E) (h : F s = F s') : s = s' :=
  le_antisymm ((hF.le_iff s hs hsE s' hs' hs'E).mpr h.le)
    ((hF.le_iff s' hs' hs'E s hs hsE).mpr h.ge)

/-- **(F2)** (G1c Part C): `s ⊥ s′ ↔ F̄ s ⊥ F̄ s′` on `S ↾ E`. -/
theorem isTreeIncompatible_iff (hF : IsClubIso S T E F) {s s' : Node.{u} β} (hs : s ∈ S)
    (hsE : s.len ∈ E) (hs' : s' ∈ S) (hs'E : s'.len ∈ E) :
    IsTreeIncompatible s s' ↔ IsTreeIncompatible (F s) (F s') := by
  rw [Order.isTreeIncompatible_iff, Order.isTreeIncompatible_iff, hF.le_iff s hs hsE s' hs' hs'E,
    hF.le_iff s' hs' hs'E s hs hsE]

/-- **(F1)** (G1c Part C): `F̄(s ↾ γ) = F̄(s) ↾ γ` for `γ ∈ E`, `γ ≤ len s`, when `S` is a lower
set. -/
theorem trunc (hF : IsClubIso S T E F) (hS : IsLowerSet S) {s : Node.{u} β} (hs : s ∈ S)
    (hsE : s.len ∈ E) {γ : Omega1.{u}} (hγ : γ ∈ E) (hγs : γ ≤ s.len) :
    F (s.trunc γ) = (F s).trunc γ := by
  have hts : s.trunc γ ∈ S := hS (Node.trunc_le s γ) hs
  have hlen : (s.trunc γ).len = γ := Node.len_trunc_of_le hγs
  have hγ' : (s.trunc γ).len ∈ E := by rwa [hlen]
  have hle : F (s.trunc γ) ≤ F s := (hF.le_iff _ hts hγ' s hs hsE).mp (Node.trunc_le s γ)
  have := Node.eq_trunc_of_le hle
  rw [hF.len_eq _ hts hγ', hlen] at this
  exact this.symm

open Classical in
/-- **G1a Theorem A, map form**: a length-preserving order isomorphism
`restrictClub S E ≃o restrictClub T E` gives a club isomorphism of nodes. -/
theorem ofOrderIso (G : restrictClub S E ≃o restrictClub T E)
    (hG : ∀ s, (G s).1.len = s.1.len) :
    IsClubIso S T E fun s ↦ if h : s ∈ S ∧ s.len ∈ E then (G ⟨s, h⟩).1 else ⊥ := by
  refine ⟨fun s hs hsE ↦ ?_, fun s hs hsE ↦ ?_, fun s hs hsE s' hs' hs'E ↦ ?_,
    fun t ht htE ↦ ?_⟩
  · simp only [hs, hsE, and_self, ↓reduceDIte]
    exact (G ⟨s, hs, hsE⟩).2.1
  · simp only [hs, hsE, and_self, ↓reduceDIte]
    exact hG ⟨s, hs, hsE⟩
  · simp only [hs, hsE, hs', hs'E, and_self, ↓reduceDIte]
    exact (G.le_iff_le (x := ⟨s, hs, hsE⟩) (y := ⟨s', hs', hs'E⟩)).symm
  · obtain ⟨⟨s, hs, hsE⟩, hst⟩ := G.surjective ⟨t, ht, htE⟩
    refine ⟨s, hs, hsE, ?_⟩
    simp only [hs, hsE, and_self, ↓reduceDIte, hst]

/-- **Normalization `0 ∈ E`** (G1c D2): a club isomorphism on `E` extends, by `F̄(∅) = ∅`, to one
on `E ∪ {0}`, provided the roots lie in `S` and `T`. -/
theorem insertBot (hF : IsClubIso S T E F) (hS : (⊥ : Node.{u} β) ∈ S)
    (hT : (⊥ : Node.{u} β') ∈ T) :
    IsClubIso S T (insert ⊥ E) fun s ↦ if s.len = ⊥ then ⊥ else F s := by
  have hlen : ∀ s ∈ S, s.len ∈ insert ⊥ E → s.len ≠ ⊥ → s.len ∈ E := fun s _ h hne ↦
    h.resolve_left hne
  refine ⟨fun s hs hsE ↦ ?_, fun s hs hsE ↦ ?_, fun s hs hsE s' hs' hs'E ↦ ?_,
    fun t ht htE ↦ ?_⟩
  · by_cases h : s.len = ⊥
    · simp only [h, ↓reduceIte]
      exact hT
    · simp only [h, ↓reduceIte]
      exact hF.mem s hs (hlen s hs hsE h)
  · by_cases h : s.len = ⊥
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte]
      exact hF.len_eq s hs (hlen s hs hsE h)
  · by_cases h : s.len = ⊥
    · obtain rfl := eq_bot_of_len_eq_bot h
      simp only [h, ↓reduceIte]
      exact iff_of_true bot_le bot_le
    by_cases h' : s'.len = ⊥
    · simp only [h, h', ↓reduceIte, le_bot_iff]
      constructor
      · intro hle
        exact absurd (h' ▸ Node.len_le_of_le hle) (fun h'' ↦ h (le_bot_iff.mp h''))
      · intro hle
        have h1 := hF.len_eq s hs (hlen s hs hsE h)
        rw [hle] at h1
        exact absurd h1.symm h
    simp only [h, h', ↓reduceIte]
    exact hF.le_iff s hs (hlen s hs hsE h) s' hs' (hlen s' hs' hs'E h')
  · by_cases h : t.len = ⊥
    · refine ⟨⊥, hS, Or.inl rfl, ?_⟩
      simp only [show (⊥ : Node.{u} β).len = ⊥ from rfl, ↓reduceIte]
      exact (eq_bot_of_len_eq_bot h).symm
    obtain ⟨s, hs, hsE, rfl⟩ := hF.surj t ht (htE.resolve_left h)
    refine ⟨s, hs, Or.inr hsE, ?_⟩
    have hne : s.len ≠ ⊥ := by
      rw [← hF.len_eq s hs hsE]
      exact h
    simp only [hne, ↓reduceIte]

end IsClubIso

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
