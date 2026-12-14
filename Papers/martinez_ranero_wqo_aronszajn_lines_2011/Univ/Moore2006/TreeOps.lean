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
# G1b Step 1: the tree facts (T1)–(T7)

Facts about `diff`, `Δ`, the meet `⊓` and the flips `σ_ξ` used by the proofs of [M06] Props
5.8–5.11 (G1b Step 1). All statements are about arbitrary nodes;
no tree hypothesis is needed except where a set `T` appears.

* **Common initial segments.** `Node.diff_inter_Iio_eq_of_le`: if `u ≤ s` and `u ≤ b`, then `s` and
  `b` have the same differences with any `t` below `len u`. This one lemma drives (T2)–(T4), the
  Key Lemma, Lemma L and Prop 5.10(b).
* **(T1)/(T3)** `Node.trunc_eq_trunc_iff`, `Node.isTreeIncompatible_of_trunc_ne`.
* **(T2)** `Node.diff_inter_Iio_delta` (agreement below `Δ`), `Node.trunc_delta_eq_trunc_delta`,
  and the converse `Node.isTreeIncompatible_of_mem_diff`, `Node.delta_eq_of_mem_diff`.
* **(T4)** `Node.le_meet` (`⊓` is the largest common initial segment), `Node.meet_mem`.
* **(T5)** for single flips: `Node.flip_le_flip_iff`, `Node.diff_flip_flip`,
  `Node.isTreeIncompatible_flip_flip_iff`, `Node.delta_flip_flip`, `Node.diff_flip_left_of_mem`
  (flipping a differing coordinate removes it from `diff`; this is where binarity is used) and
  `Node.eq_of_diff_eq_empty`. The finite flip `σ_F` of the gate is realised in Prop 5.8 by an
  induction over the finite set `diff(t₁,t)` (G1b §5.6, pitfall 3).
* **(T6)** `deltaSet_subset_Iio`, `deltaSet_mono`, `deltaSet_image_flip`.
* **(T7)** is `IsATree.nonempty_level` (`Univ/DefsTree.lean`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set

namespace Node

variable {β : Type}

/-! ### Common initial segments, (T1)–(T3) -/

/-- **Common initial segments.** If `u ≤ s` and `u ≤ b`, then below `len u` the nodes `s` and `b`
have the same differences with any node `t` (G1b Step 1, used in (T3), (T4), the Key Lemma and
Lemma L). -/
theorem diff_inter_Iio_eq_of_le {v s b : Node.{u} β} (hvs : v ≤ s) (hvb : v ≤ b)
    (t : Node.{u} β) : Node.diff s t ∩ Iio v.len = Node.diff b t ∩ Iio v.len := by
  ext i
  simp only [mem_inter_iff, mem_Iio]
  constructor
  · rintro ⟨⟨his, hit, hne⟩, hiv⟩
    refine ⟨⟨hiv.trans_le (Univ.Node.len_le_of_le hvb), hit, ?_⟩, hiv⟩
    have h1 := EndExtensionTree.val_eq_of_le hvs hiv
    have h2 := EndExtensionTree.val_eq_of_le hvb hiv
    rw [← h2, h1]
    exact hne
  · rintro ⟨⟨hib, hit, hne⟩, hiv⟩
    refine ⟨⟨hiv.trans_le (Univ.Node.len_le_of_le hvs), hit, ?_⟩, hiv⟩
    have h1 := EndExtensionTree.val_eq_of_le hvs hiv
    have h2 := EndExtensionTree.val_eq_of_le hvb hiv
    rw [← h1, h2]
    exact hne

/-- Two nodes with a common initial segment `v` do not differ below `len v`. -/
theorem diff_inter_Iio_eq_empty_of_le {v s t : Node.{u} β} (hvs : v ≤ s) (hvt : v ≤ t) :
    Node.diff s t ∩ Iio v.len = ∅ := by
  rw [diff_inter_Iio_eq_of_le hvs hvt t, Univ.Node.diff_self, empty_inter]

/-- **(T1)/(T3)**: for `γ ≤ len s, len t`, the restrictions to `γ` agree iff `s`, `t` do not differ
below `γ`. -/
theorem trunc_eq_trunc_iff {s t : Node.{u} β} {γ : Omega1.{u}} (hs : γ ≤ s.len)
    (ht : γ ≤ t.len) : s.trunc γ = t.trunc γ ↔ Node.diff s t ∩ Iio γ = ∅ := by
  constructor
  · intro h
    have hvs : s.trunc γ ≤ s := Univ.Node.trunc_le s γ
    have hvt : s.trunc γ ≤ t := h ▸ Univ.Node.trunc_le t γ
    have := diff_inter_Iio_eq_empty_of_le hvs hvt
    rwa [Univ.Node.len_trunc_of_le hs] at this
  · intro h
    have hlen : (s.trunc γ).len = (t.trunc γ).len := by
      rw [Univ.Node.len_trunc_of_le hs, Univ.Node.len_trunc_of_le ht]
    refine EndExtensionTree.ext hlen fun i hi ↦ ?_
    have hiγ : i < γ := by rwa [Univ.Node.len_trunc_of_le hs] at hi
    have h1 := EndExtensionTree.val_eq_of_le (Univ.Node.trunc_le s γ) hi
    have h2 := EndExtensionTree.val_eq_of_le (Univ.Node.trunc_le t γ) (hlen ▸ hi)
    rw [h1, h2]
    by_contra hne
    have hmem : i ∈ Node.diff s t ∩ Iio γ := ⟨⟨hiγ.trans_le hs, hiγ.trans_le ht, hne⟩, hiγ⟩
    rw [h] at hmem
    exact hmem

/-- `diff(s,t) ⊆ min(len s, len t)`; in particular `diff(s,t) ⊆ Iio (len s)`. -/
theorem diff_subset_Iio_left (s t : Node.{u} β) : Node.diff s t ⊆ Iio s.len :=
  fun _ ⟨hs, _, _⟩ ↦ hs

theorem diff_subset_Iio_right (s t : Node.{u} β) : Node.diff s t ⊆ Iio t.len :=
  fun _ ⟨_, ht, _⟩ ↦ ht

/-! ### (T2): the least difference -/

/-- A difference makes the nodes incomparable ((T1)). -/
theorem isTreeIncompatible_of_mem_diff {s t : Node.{u} β} {α : Omega1.{u}}
    (h : α ∈ Node.diff s t) : IsTreeIncompatible s t :=
  Univ.Node.isTreeIncompatible_iff_diff_nonempty.mpr ⟨α, h⟩

/-- **(T2)**, minimality: incomparable nodes do not differ below `Δ(s,t)`. -/
theorem diff_inter_Iio_delta (s t : Node.{u} β) :
    Node.diff s t ∩ Iio (Node.delta s t) = ∅ := by
  refine eq_empty_of_forall_notMem fun i ⟨hi, hlt⟩ ↦ ?_
  exact absurd (Univ.Node.delta_le hi) (not_le.mpr hlt)

/-- **(T2)**: `Δ(s,t) < len s`. -/
theorem delta_lt_len_left {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    Node.delta s t < s.len :=
  (Univ.Node.delta_mem_diff h).1

/-- **(T2)**: `Δ(s,t) < len t`. -/
theorem delta_lt_len_right {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    Node.delta s t < t.len :=
  (Univ.Node.delta_mem_diff h).2.1

/-- **(T2)**: `s ↾ Δ(s,t) = t ↾ Δ(s,t)`. -/
theorem trunc_delta_eq_trunc_delta {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    s.trunc (Node.delta s t) = t.trunc (Node.delta s t) :=
  (trunc_eq_trunc_iff (delta_lt_len_left h).le (delta_lt_len_right h).le).mpr
    (diff_inter_Iio_delta s t)

/-- **(T2)**, converse: if `α ∈ diff(s,t)` and `s`, `t` do not differ below `α`, then
`Δ(s,t) = α`. -/
theorem delta_eq_of_mem_diff {s t : Node.{u} β} {α : Omega1.{u}} (h : α ∈ Node.diff s t)
    (hmin : Node.diff s t ∩ Iio α = ∅) : Node.delta s t = α := by
  refine le_antisymm (Univ.Node.delta_le h) ?_
  by_contra hlt
  have hmem : Node.delta s t ∈ Node.diff s t ∩ Iio α :=
    ⟨Univ.Node.delta_mem_diff (isTreeIncompatible_of_mem_diff h), not_le.mp hlt⟩
  rw [hmin] at hmem
  exact hmem

/-- **(T3)**: if `γ ≤ len s, len t` and `s ↾ γ ≠ t ↾ γ`, then `s ⊥ t` and `Δ(s,t) < γ`. -/
theorem isTreeIncompatible_of_trunc_ne {s t : Node.{u} β} {γ : Omega1.{u}} (hs : γ ≤ s.len)
    (ht : γ ≤ t.len) (hne : s.trunc γ ≠ t.trunc γ) :
    IsTreeIncompatible s t ∧ Node.delta s t < γ := by
  rw [Ne, trunc_eq_trunc_iff hs ht, ← Ne, ← nonempty_iff_ne_empty] at hne
  obtain ⟨ξ, hξ, hξγ⟩ := hne
  exact ⟨isTreeIncompatible_of_mem_diff hξ, (Univ.Node.delta_le hξ).trans_lt hξγ⟩

/-! ### (T4): the meet -/

/-- **(T4)**: `s ⊓ b` is the largest common initial segment of `s` and `b`. -/
theorem le_meet {v s b : Node.{u} β} (hvs : v ≤ s) (hvb : v ≤ b) : v ≤ Node.meet s b := by
  have hζ : v.len ≤ sInf (insert (min s.len b.len) (Node.diff s b)) := by
    refine le_csInf (insert_nonempty _ _) fun x hx ↦ ?_
    rcases hx with rfl | hx
    · exact le_min (Univ.Node.len_le_of_le hvs) (Univ.Node.len_le_of_le hvb)
    · by_contra hlt
      have hmem : x ∈ Node.diff s b ∩ Iio v.len := ⟨hx, not_le.mp hlt⟩
      rw [diff_inter_Iio_eq_empty_of_le hvs hvb] at hmem
      exact hmem
  have hv : s.trunc v.len = v := Univ.Node.eq_trunc_of_le hvs
  calc v = s.trunc v.len := hv.symm
    _ ≤ s.trunc (sInf (insert (min s.len b.len) (Node.diff s b))) :=
      Univ.Node.trunc_mono s hζ
    _ = Node.meet s b := rfl

/-- **(T4)**: in a lower set, `s ∈ T` implies `s ⊓ b ∈ T`. -/
theorem meet_mem {T : Set (Node.{u} β)} (hT : IsLowerSet T) {s : Node.{u} β} (hs : s ∈ T)
    (b : Node.{u} β) : Node.meet s b ∈ T :=
  hT (Univ.Node.meet_le_left s b) hs

/-! ### (T5): flips -/

theorem val_flip (ξ : Omega1.{u}) (s : Node.{u} Bool) (i : Omega1.{u}) (hi : i < s.len) :
    (Node.flip ξ s).val ⟨i, hi⟩ = if i = ξ then !(s.val ⟨i, hi⟩) else s.val ⟨i, hi⟩ :=
  rfl

/-- `σ_ξ` does not change the coordinates `i ≠ ξ`. -/
theorem val_flip_of_ne {ξ i : Omega1.{u}} {s : Node.{u} Bool} (hi : i < s.len) (h : i ≠ ξ) :
    (Node.flip ξ s).val ⟨i, hi⟩ = s.val ⟨i, hi⟩ := by
  rw [val_flip]
  simp [h]

/-- `σ_ξ` flips the coordinate `ξ`. -/
theorem val_flip_self {ξ : Omega1.{u}} {s : Node.{u} Bool} (hξ : ξ < s.len) :
    (Node.flip ξ s).val ⟨ξ, hξ⟩ = !(s.val ⟨ξ, hξ⟩) := by
  rw [val_flip]
  simp

/-- A flip changes a value iff the coordinate is the flipped one. -/
theorem val_flip_eq_iff (ξ : Omega1.{u}) (s t : Node.{u} Bool) (i : Omega1.{u}) (hs : i < s.len)
    (ht : i < t.len) :
    (Node.flip ξ s).val ⟨i, hs⟩ = (Node.flip ξ t).val ⟨i, ht⟩ ↔ s.val ⟨i, hs⟩ = t.val ⟨i, ht⟩ := by
  rw [val_flip, val_flip]
  split_ifs
  · exact Bool.not_inj_iff
  · exact Iff.rfl

/-- **(T5)**: flips preserve and reflect `≤`. -/
theorem flip_le_flip_iff {ξ : Omega1.{u}} {s t : Node.{u} Bool} :
    Node.flip ξ s ≤ Node.flip ξ t ↔ s ≤ t :=
  ⟨fun ⟨h, hv⟩ ↦ ⟨h, fun i hi ↦ (val_flip_eq_iff ξ s t i hi (hi.trans_le h)).mp (hv i hi)⟩,
    fun ⟨h, hv⟩ ↦ ⟨h, fun i hi ↦ (val_flip_eq_iff ξ s t i hi (hi.trans_le h)).mpr (hv i hi)⟩⟩

theorem flip_le_flip {ξ : Omega1.{u}} {s t : Node.{u} Bool} (h : s ≤ t) :
    Node.flip ξ s ≤ Node.flip ξ t :=
  flip_le_flip_iff.mpr h

/-- **(T5)**: `diff(σ_ξ s, σ_ξ t) = diff(s,t)`. -/
theorem diff_flip_flip (ξ : Omega1.{u}) (s t : Node.{u} Bool) :
    Node.diff (Node.flip ξ s) (Node.flip ξ t) = Node.diff s t := by
  ext i
  exact ⟨fun ⟨hs, ht, hne⟩ ↦ ⟨hs, ht, fun h ↦ hne ((val_flip_eq_iff ξ s t i hs ht).mpr h)⟩,
    fun ⟨hs, ht, hne⟩ ↦ ⟨hs, ht, fun h ↦ hne ((val_flip_eq_iff ξ s t i hs ht).mp h)⟩⟩

/-- **(T5)**: `σ_ξ s ⊥ σ_ξ t ↔ s ⊥ t`. -/
theorem isTreeIncompatible_flip_flip_iff {ξ : Omega1.{u}} {s t : Node.{u} Bool} :
    IsTreeIncompatible (Node.flip ξ s) (Node.flip ξ t) ↔ IsTreeIncompatible s t := by
  rw [Univ.Node.isTreeIncompatible_iff_diff_nonempty,
    Univ.Node.isTreeIncompatible_iff_diff_nonempty, diff_flip_flip]

/-- **(T5)**: `Δ(σ_ξ s, σ_ξ t) = Δ(s,t)`. -/
theorem delta_flip_flip (ξ : Omega1.{u}) (s t : Node.{u} Bool) :
    Node.delta (Node.flip ξ s) (Node.flip ξ t) = Node.delta s t := by
  rw [Node.delta, Node.delta, diff_flip_flip]

/-- **(T5)**, binarity: flipping `s` at a coordinate where it differs from `t` removes that
coordinate from `diff(s,t)`. -/
theorem diff_flip_left_of_mem {ξ : Omega1.{u}} {s t : Node.{u} Bool}
    (hξ : ξ ∈ Node.diff s t) : Node.diff (Node.flip ξ s) t = Node.diff s t \ {ξ} := by
  have hbool : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  ext i
  constructor
  · rintro ⟨hs, ht, hne⟩
    by_cases h : i = ξ
    · subst h
      obtain ⟨hs', ht', hne'⟩ := hξ
      exact absurd ((val_flip_self (s := s) hs').trans (hbool _ _ hne')) hne
    · exact ⟨⟨hs, ht, fun heq ↦ hne ((val_flip_of_ne (s := s) hs h).trans heq)⟩, h⟩
  · rintro ⟨⟨hs, ht, hne⟩, h⟩
    exact ⟨hs, ht, fun heq ↦ hne ((val_flip_of_ne (s := s) hs h).symm.trans heq)⟩

/-- Two nodes of the same length with no difference are equal ((T1)). -/
theorem eq_of_diff_eq_empty {s t : Node.{u} β} (hlen : s.len = t.len)
    (h : Node.diff s t = ∅) : s = t := by
  refine EndExtensionTree.ext hlen fun i hi ↦ ?_
  by_contra hne
  have hmem : i ∈ Node.diff s t := ⟨hi, hlen ▸ hi, hne⟩
  rw [h] at hmem
  exact hmem

/-- **(T5)**: if `T` is closed under single flips (H4), it is closed under images of flips. -/
theorem image_flip_subset {T Z : Set (Node.{u} Bool)}
    (hflip : ∀ ⦃s⦄, s ∈ T → ∀ ξ, Node.flip ξ s ∈ T) (hZ : Z ⊆ T) (ξ : Omega1.{u}) :
    Node.flip ξ '' Z ⊆ T := by
  rintro _ ⟨s, hs, rfl⟩
  exact hflip (hZ hs) ξ

/-- **(T5)**: flips preserve the downward closure. -/
theorem flip_mem_lowerClosure {ξ : Omega1.{u}} {Z : Set (Node.{u} Bool)} {t : Node.{u} Bool}
    (ht : t ∈ lowerClosure Z) : Node.flip ξ t ∈ lowerClosure (Node.flip ξ '' Z) := by
  obtain ⟨s, hs, hts⟩ := ht
  exact ⟨Node.flip ξ s, mem_image_of_mem _ hs, flip_le_flip hts⟩

end Node

/-! ### (T6): `Δ(Z,t)` -/

section DeltaSet

variable {β : Type}

/-- **(T6)**: `Δ(Z,t) ⊆ ht t`. -/
theorem deltaSet_subset_Iio (Z : Set (Node.{u} β)) (t : Node.{u} β) :
    deltaSet Z t ⊆ Iio t.len := by
  rintro _ ⟨s, -, hst, rfl⟩
  exact Node.delta_lt_len_right hst

/-- **(T6)**: `Δ(Z,t)` is monotone in `Z`. -/
theorem deltaSet_mono {Z Z' : Set (Node.{u} β)} (h : Z ⊆ Z') (t : Node.{u} β) :
    deltaSet Z t ⊆ deltaSet Z' t := by
  rintro _ ⟨s, hs, hst, rfl⟩
  exact ⟨s, h hs, hst, rfl⟩

theorem mem_deltaSet {Z : Set (Node.{u} β)} {t : Node.{u} β} {α : Omega1.{u}} :
    α ∈ deltaSet Z t ↔ ∃ s ∈ Z, IsTreeIncompatible s t ∧ Node.delta s t = α :=
  Iff.rfl

end DeltaSet

/-- **(T5)/(T6)**: `Δ(σ_ξ[Z], σ_ξ t) = Δ(Z,t)`. -/
theorem deltaSet_image_flip (ξ : Omega1.{u}) (Z : Set (Node.{u} Bool)) (t : Node.{u} Bool) :
    deltaSet (Node.flip ξ '' Z) (Node.flip ξ t) = deltaSet Z t := by
  ext α
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hst, rfl⟩
    exact ⟨s, hs, Node.isTreeIncompatible_flip_flip_iff.mp hst,
      (Node.delta_flip_flip ξ s t).symm⟩
  · rintro ⟨s, hs, hst, rfl⟩
    exact ⟨Node.flip ξ s, mem_image_of_mem _ hs, Node.isTreeIncompatible_flip_flip_iff.mpr hst,
      Node.delta_flip_flip ξ s t⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
