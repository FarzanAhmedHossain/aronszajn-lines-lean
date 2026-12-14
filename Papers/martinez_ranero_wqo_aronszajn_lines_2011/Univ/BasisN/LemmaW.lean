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
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.TreeOps

/-!
# G1c Part C: Lemma W (meet correspondence; ZFC)

Setting (`WSetting`): `F̄ : S′ ↾ E → T ↾ E` is a club isomorphism (`IsClubIso`), `S′` is a lower
set, `E` is a club with `0 ∈ E`, and `X₁ ⊆ S′ ↾ E` is an antichain with `BIN_E(F̄[X₁])`.

* Lemma W (i) (G1c C.1): for `x ≠ x′ ∈ X₁` and `γ⁺ = lvl E F x x′ = ⌊len (F̄x ∧ F̄x′)⌋⁺`:
  `γ⁺ ≤ len x, len x′` (`lvl_le_len`), `x ↾ γ⁺ ≠ x′ ↾ γ⁺` (`trunc_ne`),
  `x ∧ x′ = (x ↾ γ⁺) ∧ (x′ ↾ γ⁺)` (`meet_eq`) and `agr(x,x′) ↔ agr₀(x ↾ γ⁺, x′ ↾ γ⁺)` (`agr_iff`).
* Lemma W (ii) (G1c C.1): the `T`-meet determines the pair at level `γ⁺` (`trunc_eq_of_meet_eq`),
  hence the `S′`-meet (`meet_eq_of_meet_eq`) and `agr` (`agr_iff_of_meet_eq`).
* G1c C.2: for `K = kW E F X₁ = {F̄x ∧ F̄x′ : x ≠ x′ ∈ X₁, agr(x,x′)}`,
  `F̄x ∧ F̄x′ ∈ K ↔ agr(x,x′)` (`mem_kW_iff`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set

variable {β β' : Type}

/-- Two distinct nodes of the same length are incomparable. -/
theorem isTreeIncompatible_of_ne_of_len_eq {s t : Node.{u} β} (hne : s ≠ t)
    (h : s.len = t.len) : IsTreeIncompatible s t := by
  refine (Moore2006.Node.isTreeIncompatible_of_trunc_ne (γ := s.len) le_rfl h.le ?_).1
  rwa [Node.trunc_len, h, Node.trunc_len]

/-- The meet is symmetric on incomparable nodes (as `Moore2006B.meet_comm_of_isTreeIncompatible`,
re-proved here to avoid importing G3's read-off layer). -/
theorem meet_comm_of_incomp {s t : Node.{u} β} (h : IsTreeIncompatible s t) :
    Node.meet s t = Node.meet t s := by
  rw [Node.meet_eq_trunc_delta h, Node.meet_eq_trunc_delta h.symm, Node.delta_comm t s]
  exact Moore2006.Node.trunc_delta_eq_trunc_delta h

/-- The meet of incomparable nodes is strictly below the left node. -/
theorem meet_lt_left {s t : Node.{u} β} (h : IsTreeIncompatible s t) : Node.meet s t < s := by
  refine lt_of_le_of_ne (Node.meet_le_left s t) fun heq ↦ ?_
  have h1 := Node.len_meet h
  rw [heq] at h1
  exact (Moore2006.Node.delta_lt_len_left h).ne' h1

/-- The meet of incomparable nodes is strictly below the right node. -/
theorem meet_lt_right {s t : Node.{u} β} (h : IsTreeIncompatible s t) : Node.meet s t < t := by
  refine lt_of_le_of_ne (Node.meet_le_right s t) fun heq ↦ ?_
  have h1 := Node.len_meet h
  rw [heq] at h1
  exact (Moore2006.Node.delta_lt_len_right h).ne' h1

section Agr

variable [LinearOrder β] [LinearOrder β']

/-- `agr₀(c,d)` (G1c C.1): `c <lex d ↔ F̄ c <lex F̄ d`. For `x ≠ x′ ∈ X₁` this is `agr(x,x′)`. -/
def Agr (F : Node.{u} β → Node.{u} β') (c d : Node.{u} β) : Prop :=
  (toEndExtensionLex c < toEndExtensionLex d ↔ toEndExtensionLex (F c) < toEndExtensionLex (F d))

/-- `agr₀` is symmetric on incomparable pairs with incomparable images (G1c C.1, by (M3)). -/
theorem agr_comm {F : Node.{u} β → Node.{u} β'} {c d : Node.{u} β} (h : IsTreeIncompatible c d)
    (h' : IsTreeIncompatible (F c) (F d)) : Agr F c d ↔ Agr F d c := by
  unfold Agr
  rw [lex_lt_iff_not_gt h, lex_lt_iff_not_gt h', not_iff_not]

end Agr

/-- The setting of Lemma W (G1c Part C): `F̄ : S′ ↾ E → T ↾ E` is a club isomorphism, `S′` is a
lower set, `E` is a club with `0 ∈ E`, and `X₁ ⊆ S′ ↾ E` is an antichain with `BIN_E(F̄[X₁])`. -/
structure WSetting (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (E : Set Omega1.{u})
    (F : Node.{u} β → Node.{u} β') (X1 : Set (Node.{u} β)) : Prop where
  iso : IsClubIso S T E F
  lower : IsLowerSet S
  club : IsClub E
  bot_mem : (⊥ : Omega1.{u}) ∈ E
  sub : X1 ⊆ S
  len_mem : ∀ x ∈ X1, x.len ∈ E
  antichain : IsAntichain (· ≤ ·) X1
  bin : IsBinMeet E (F '' X1)

/-- `γ⁺ = ⌊len (F̄x ∧ F̄x′)⌋_E⁺` (G1c C.1). -/
noncomputable def lvl (E : Set Omega1.{u}) (F : Node.{u} β → Node.{u} β') (x x' : Node.{u} β) :
    Omega1.{u} :=
  nextE E (floorE E (Node.meet (F x) (F x')).len)

namespace WSetting

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {E : Set Omega1.{u}}
  {F : Node.{u} β → Node.{u} β'} {X1 : Set (Node.{u} β)}
  {x x' : Node.{u} β}

theorem incomp (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    IsTreeIncompatible x x' :=
  ⟨h.antichain hx hx' hne, h.antichain hx' hx hne.symm⟩

/-- (F2) on `X₁`. -/
theorem incomp_F (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    IsTreeIncompatible (F x) (F x') :=
  (h.iso.isTreeIncompatible_iff (h.sub hx) (h.len_mem x hx) (h.sub hx')
    (h.len_mem x' hx')).mp (h.incomp hx hx' hne)

theorem lvl_mem (h : WSetting S T E F X1) (x x' : Node.{u} β) : lvl E F x x' ∈ E :=
  nextE_mem h.club.isCofinal _

/-- `len (F̄x ∧ F̄x′) < γ⁺` (G1c §1.2). -/
theorem len_meet_lt_lvl (h : WSetting S T E F X1) (x x' : Node.{u} β) :
    (Node.meet (F x) (F x')).len < lvl E F x x' :=
  lt_nextE_floorE h.club.isCofinal _

/-- Lemma W (i): `γ⁺ ≤ len x` (G1c C.1). -/
theorem lvl_le_len (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    lvl E F x x' ≤ x.len := by
  have hinc := h.incomp_F hx hx' hne
  have hlen := h.iso.len_eq x (h.sub hx) (h.len_mem x hx)
  have hE : (F x).len ∈ E := hlen ▸ h.len_mem x hx
  have hlt : (Node.meet (F x) (F x')).len < (F x).len := by
    rw [Node.len_meet hinc]
    exact Moore2006.Node.delta_lt_len_left hinc
  rw [← hlen]
  exact nextE_floorE_le hE hlt

/-- Lemma W (i): `γ⁺ ≤ len x′` (G1c C.1). -/
theorem lvl_le_len' (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    lvl E F x x' ≤ x'.len := by
  have hinc := h.incomp_F hx hx' hne
  have hlen := h.iso.len_eq x' (h.sub hx') (h.len_mem x' hx')
  have hE : (F x').len ∈ E := hlen ▸ h.len_mem x' hx'
  have hlt : (Node.meet (F x) (F x')).len < (F x').len := by
    rw [Node.len_meet hinc]
    exact Moore2006.Node.delta_lt_len_right hinc
  rw [← hlen]
  exact nextE_floorE_le hE hlt

/-- `F̄x ↾ γ⁺ ⊥ F̄x′ ↾ γ⁺` (G1c C.1: they differ at `Δ(F̄x, F̄x′) < γ⁺`). -/
theorem incomp_trunc_F (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    IsTreeIncompatible ((F x).trunc (lvl E F x x')) ((F x').trunc (lvl E F x x')) := by
  have hinc := h.incomp_F hx hx' hne
  have hΔ : Node.delta (F x) (F x') < lvl E F x x' := by
    rw [← Node.len_meet hinc]
    exact h.len_meet_lt_lvl x x'
  exact (isTreeIncompatible_trunc hinc hΔ hΔ).1

/-- (F1) at level `γ⁺` for `x`. -/
theorem F_trunc (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    F (x.trunc (lvl E F x x')) = (F x).trunc (lvl E F x x') :=
  h.iso.trunc h.lower (h.sub hx) (h.len_mem x hx) (h.lvl_mem x x') (h.lvl_le_len hx hx' hne)

/-- (F1) at level `γ⁺` for `x′`. -/
theorem F_trunc' (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    F (x'.trunc (lvl E F x x')) = (F x').trunc (lvl E F x x') :=
  h.iso.trunc h.lower (h.sub hx') (h.len_mem x' hx') (h.lvl_mem x x') (h.lvl_le_len' hx hx' hne)

/-- Lemma W (i): `x ↾ γ⁺ ⊥ x′ ↾ γ⁺`, in particular `x ↾ γ⁺ ≠ x′ ↾ γ⁺` (G1c C.1). -/
theorem incomp_trunc (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    IsTreeIncompatible (x.trunc (lvl E F x x')) (x'.trunc (lvl E F x x')) := by
  refine isTreeIncompatible_of_ne_of_len_eq (fun heq ↦ ?_) ?_
  · have h1 := h.F_trunc hx hx' hne
    rw [heq, h.F_trunc' hx hx' hne] at h1
    exact (h.incomp_trunc_F hx hx' hne).ne h1.symm
  · rw [Node.len_trunc_of_le (h.lvl_le_len hx hx' hne),
      Node.len_trunc_of_le (h.lvl_le_len' hx hx' hne)]

theorem trunc_ne (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    x.trunc (lvl E F x x') ≠ x'.trunc (lvl E F x x') :=
  (h.incomp_trunc hx hx' hne).ne

/-- Lemma W (i): `x ∧ x′ = (x ↾ γ⁺) ∧ (x′ ↾ γ⁺)` (G1c C.1, by (M2)). -/
theorem meet_eq (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    Node.meet x x' = Node.meet (x.trunc (lvl E F x x')) (x'.trunc (lvl E F x x')) :=
  (delta_meet_of_le_of_le (h.incomp_trunc hx hx' hne) (Node.trunc_le _ _)
    (Node.trunc_le _ _)).2

section Lex

variable [LinearOrder β] [LinearOrder β']

/-- Lemma W (i): `agr(x,x′) ↔ agr₀(x ↾ γ⁺, x′ ↾ γ⁺)` (G1c C.1, by (M2) and (F1)). -/
theorem agr_iff (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x') :
    Agr F x x' ↔ Agr F (x.trunc (lvl E F x x')) (x'.trunc (lvl E F x x')) := by
  unfold Agr
  rw [h.F_trunc hx hx' hne, h.F_trunc' hx hx' hne,
    lex_lt_iff_of_incomparable (h.incomp_trunc hx hx' hne) (Node.trunc_le x _)
      (Node.trunc_le x' _),
    lex_lt_iff_of_incomparable (h.incomp_trunc_F hx hx' hne) (Node.trunc_le (F x) _)
      (Node.trunc_le (F x') _)]

end Lex

/-- The node `w = v ↾ γ` of G1c C.1 lies strictly below every `F̄x₁` with `v < F̄x₁`, where
`v = F̄x ∧ F̄x′`; hence (BIN_E) `F̄x₁ ↾ γ⁺ ∈ {F̄x ↾ γ⁺, F̄x′ ↾ γ⁺}`. -/
theorem trunc_F_eq_or (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1) (hne : x ≠ x')
    {x₁ : Node.{u} β} (hx₁ : x₁ ∈ X1) (hv : Node.meet (F x) (F x') < F x₁) :
    (F x₁).trunc (lvl E F x x') = (F x).trunc (lvl E F x x') ∨
      (F x₁).trunc (lvl E F x x') = (F x').trunc (lvl E F x x') := by
  have hinc := h.incomp_F hx hx' hne
  set v := Node.meet (F x) (F x') with hv_def
  set γ := floorE E v.len with hγ_def
  have hγE : γ ∈ E := floorE_mem h.club.dirSupClosed h.bot_mem _
  have hwlen : (v.trunc γ).len = γ := Node.len_trunc_of_le (floorE_le E _)
  have hw : ∀ y, v < y → v.trunc γ < y := fun y hy ↦ lt_of_le_of_lt (Node.trunc_le v γ) hy
  exact h.bin.trunc_eq_or hγE hwlen (mem_image_of_mem F hx) (mem_image_of_mem F hx')
    (mem_image_of_mem F hx₁) (hw _ (meet_lt_left hinc)) (hw _ (meet_lt_right hinc)) (hw _ hv)
    (h.incomp_trunc_F hx hx' hne).ne

/-- If `F̄x₁ ∧ F̄x₁′ = F̄x ∧ F̄x′`, the two pairs have the same `γ⁺`. -/
theorem lvl_eq_of_meet_eq {x₁ x₁' : Node.{u} β}
    (hv : Node.meet (F x₁) (F x₁') = Node.meet (F x) (F x')) :
    lvl E F x₁ x₁' = lvl E F x x' := by
  unfold lvl
  rw [hv]

/-- **Lemma W (ii)** (G1c C.1): if `x₁ ≠ x₁′ ∈ X₁` and `F̄x₁ ∧ F̄x₁′ = F̄x ∧ F̄x′`, then
`{x₁ ↾ γ⁺, x₁′ ↾ γ⁺} = {x ↾ γ⁺, x′ ↾ γ⁺}`. -/
theorem trunc_eq_of_meet_eq (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1)
    (hne : x ≠ x') {x₁ x₁' : Node.{u} β} (hx₁ : x₁ ∈ X1) (hx₁' : x₁' ∈ X1) (hne₁ : x₁ ≠ x₁')
    (hv : Node.meet (F x₁) (F x₁') = Node.meet (F x) (F x')) :
    (x₁.trunc (lvl E F x x') = x.trunc (lvl E F x x') ∧
        x₁'.trunc (lvl E F x x') = x'.trunc (lvl E F x x')) ∨
      (x₁.trunc (lvl E F x x') = x'.trunc (lvl E F x x') ∧
        x₁'.trunc (lvl E F x x') = x.trunc (lvl E F x x')) := by
  have hL := lvl_eq_of_meet_eq (E := E) hv
  set L := lvl E F x x' with hL_def
  have hinc₁ := h.incomp_F hx₁ hx₁' hne₁
  have h₁ := h.trunc_F_eq_or hx hx' hne hx₁ (hv ▸ meet_lt_left hinc₁)
  have h₁' := h.trunc_F_eq_or hx hx' hne hx₁' (hv ▸ meet_lt_right hinc₁)
  have hne₁F : (F x₁).trunc L ≠ (F x₁').trunc L := by
    have := (h.incomp_trunc_F hx₁ hx₁' hne₁).ne
    rwa [hL] at this
  -- pull back along `F̄` on level `γ⁺`
  have hmemL : ∀ y ∈ X1, L ≤ y.len → y.trunc L ∈ S ∧ (y.trunc L).len ∈ E := fun y hy hLy ↦
    ⟨h.lower (Node.trunc_le y L) (h.sub hy), by
      rw [Node.len_trunc_of_le hLy]; exact h.lvl_mem x x'⟩
  have hFt : ∀ y ∈ X1, L ≤ y.len → F (y.trunc L) = (F y).trunc L := fun y hy hLy ↦
    h.iso.trunc h.lower (h.sub hy) (h.len_mem y hy) (h.lvl_mem x x') hLy
  have hLx := h.lvl_le_len hx hx' hne
  have hLx' := h.lvl_le_len' hx hx' hne
  have hLx₁ : L ≤ x₁.len := hL ▸ h.lvl_le_len hx₁ hx₁' hne₁
  have hLx₁' : L ≤ x₁'.len := hL ▸ h.lvl_le_len' hx₁ hx₁' hne₁
  have pull : ∀ y ∈ X1, ∀ z ∈ X1, L ≤ y.len → L ≤ z.len → (F y).trunc L = (F z).trunc L →
      y.trunc L = z.trunc L := fun y hy z hz hLy hLz heq ↦
    h.iso.injOn (hmemL y hy hLy).1 (hmemL y hy hLy).2 (hmemL z hz hLz).1 (hmemL z hz hLz).2
      (by rw [hFt y hy hLy, hFt z hz hLz, heq])
  rcases h₁ with e₁ | e₁ <;> rcases h₁' with e₁' | e₁'
  · exact absurd (e₁.trans e₁'.symm) hne₁F
  · exact Or.inl ⟨pull x₁ hx₁ x hx hLx₁ hLx e₁, pull x₁' hx₁' x' hx' hLx₁' hLx' e₁'⟩
  · exact Or.inr ⟨pull x₁ hx₁ x' hx' hLx₁ hLx' e₁, pull x₁' hx₁' x hx hLx₁' hLx e₁'⟩
  · exact absurd (e₁.trans e₁'.symm) hne₁F

/-- **Lemma W (ii)**, meets (G1c C.1): the `T`-meet determines the `S′`-meet. -/
theorem meet_eq_of_meet_eq (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1)
    (hne : x ≠ x') {x₁ x₁' : Node.{u} β} (hx₁ : x₁ ∈ X1) (hx₁' : x₁' ∈ X1) (hne₁ : x₁ ≠ x₁')
    (hv : Node.meet (F x₁) (F x₁') = Node.meet (F x) (F x')) :
    Node.meet x₁ x₁' = Node.meet x x' := by
  have hL := lvl_eq_of_meet_eq (E := E) hv
  rw [h.meet_eq hx₁ hx₁' hne₁, h.meet_eq hx hx' hne, hL]
  rcases h.trunc_eq_of_meet_eq hx hx' hne hx₁ hx₁' hne₁ hv with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e']
  · rw [e, e', meet_comm_of_incomp (h.incomp_trunc hx hx' hne)]

section Lex

variable [LinearOrder β] [LinearOrder β']

/-- **Lemma W (ii)**, agreement (G1c C.1): the `T`-meet determines `agr`. -/
theorem agr_iff_of_meet_eq (h : WSetting S T E F X1) (hx : x ∈ X1) (hx' : x' ∈ X1)
    (hne : x ≠ x') {x₁ x₁' : Node.{u} β} (hx₁ : x₁ ∈ X1) (hx₁' : x₁' ∈ X1) (hne₁ : x₁ ≠ x₁')
    (hv : Node.meet (F x₁) (F x₁') = Node.meet (F x) (F x')) :
    Agr F x₁ x₁' ↔ Agr F x x' := by
  have hL := lvl_eq_of_meet_eq (E := E) hv
  rw [h.agr_iff hx₁ hx₁' hne₁, h.agr_iff hx hx' hne, hL]
  rcases h.trunc_eq_of_meet_eq hx hx' hne hx₁ hx₁' hne₁ hv with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e']
  · rw [e, e']
    refine agr_comm (h.incomp_trunc hx hx' hne).symm ?_
    rw [h.F_trunc hx hx' hne, h.F_trunc' hx hx' hne]
    exact (h.incomp_trunc_F hx hx' hne).symm

end Lex

end WSetting

section Coloring

variable [LinearOrder β] [LinearOrder β']

/-- **The coloring `K`** of G1c C.2 / D5: `K = {F̄x ∧ F̄x′ : x ≠ x′ ∈ X₁, agr(x,x′)}`. -/
def kW (F : Node.{u} β → Node.{u} β') (X1 : Set (Node.{u} β)) : Set (Node.{u} β') :=
  {v | ∃ x ∈ X1, ∃ x' ∈ X1, x ≠ x' ∧ Agr F x x' ∧ Node.meet (F x) (F x') = v}

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {E : Set Omega1.{u}}
  {F : Node.{u} β → Node.{u} β'} {X1 : Set (Node.{u} β)}

/-- `K ⊆ T` (G1c C.2: `T` is a lower set). -/
theorem kW_subset (h : WSetting S T E F X1) (hT : IsLowerSet T) : kW F X1 ⊆ T := by
  rintro _ ⟨x, hx, x', -, -, -, rfl⟩
  exact hT (Node.meet_le_left _ _) (h.iso.mem x (h.sub hx) (h.len_mem x hx))

/-- **G1c C.2**: for `x ≠ x′ ∈ X₁`, `F̄x ∧ F̄x′ ∈ K ↔ agr(x,x′)`. -/
theorem mem_kW_iff (h : WSetting S T E F X1) {x x' : Node.{u} β} (hx : x ∈ X1) (hx' : x' ∈ X1)
    (hne : x ≠ x') : Node.meet (F x) (F x') ∈ kW F X1 ↔ Agr F x x' := by
  refine ⟨fun ⟨x₁, hx₁, x₁', hx₁', hne₁, hagr, hv⟩ ↦ ?_,
    fun hagr ↦ ⟨x, hx, x', hx', hne, hagr, rfl⟩⟩
  exact (h.agr_iff_of_meet_eq hx hx' hne hx₁ hx₁' hne₁ hv).mp hagr

end Coloring

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
