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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.LemmaW
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.Rejection
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma521

/-!
# G1c Part A, the tree combinatorics (§3 A.1, A.4 Steps 2–5)

G1c Part A (Theorem R). This file holds the parts of Theorem R that use no carrier: Corollary A3
and Case (ii) for a T-model `P` (`Moore2006.TModel`), with the two closure properties of `P` that
Case (ii) needs as explicit hypotheses (`Y ∈ P` and `Z ∩ cone(v) ∈ P`; the carrier file `PartA2`
provides them through the `ℵ₂`-list).

* `pushUp`: **Lemma A2** (push-up).
* `exists_antichain_meets_subset`: **Corollary A3** (with Lemma A1 from (H5)).
* `yMoore K Z`: **Moore's `Y`** (A.4 Step 3) and `disjoint_meets_yMoore` (**Step 4**,
  `∧(Y) ∩ K = ∅`).
* `meet_notMem_of_disjoint`: **(★)** of Step 2; `meet_mem_yMoore`: **Step 5(a)**;
  `exists_incomp_above`: **Step 5(b)**; `exists_caseII`: **Steps 2–5** for a T-model.
* `exists_antichain_caseII`: Case (ii) with Corollary A3 (**Step 6**).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set Moore2006

section General

variable {β : Type}

/-- `∧(·)` is monotone. -/
theorem meets_subset_meets {X Y : Set (Node.{u} β)} (h : Y ⊆ X) : meets Y ⊆ meets X := by
  rintro _ ⟨s, hs, t, ht, hst, rfl⟩
  exact ⟨s, h hs, t, h ht, hst, rfl⟩

/-- `∧(Z) ⊆ ↓Z`. -/
theorem meets_subset_lowerClosure (Z : Set (Node.{u} β)) : meets Z ⊆ lowerClosure Z := by
  rintro _ ⟨s, hs, t, -, -, rfl⟩
  exact ⟨s, hs, Node.meet_le_left s t⟩

/-- `∧(Z) ⊆ T` for `Z ⊆ T` and `T` a lower set. -/
theorem meets_subset_of_isLowerSet {T Z : Set (Node.{u} β)} (hT : IsLowerSet T) (hZ : Z ⊆ T) :
    meets Z ⊆ T := by
  rintro _ ⟨s, hs, t, -, -, rfl⟩
  exact Moore2006.Node.meet_mem hT (hZ hs) t

/-- **Lemma A2 (push-up)** (G1c §3 A.1). Let `W` be an antichain and `z` a map with `w ≤ z(w)` on
`W`. Then `z` is injective on `W`, `z[W]` is an antichain and `∧(z[W]) ⊆ ∧(W)` (by (M2),
`z(w) ∧ z(w′) = w ∧ w′`). -/
theorem pushUp {W : Set (Node.{u} β)} (hW : IsAntichain (· ≤ ·) W) {z : Node.{u} β → Node.{u} β}
    (hz : ∀ w ∈ W, w ≤ z w) :
    InjOn z W ∧ IsAntichain (· ≤ ·) (z '' W) ∧ meets (z '' W) ⊆ meets W := by
  have hinc : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → IsTreeIncompatible (z w) (z w') :=
    fun w hw w' hw' hne ↦
      isTreeIncompatible_of_le_of_le ⟨hW hw hw' hne, hW hw' hw hne.symm⟩ (hz w hw) (hz w' hw')
  refine ⟨fun w hw w' hw' heq ↦ ?_, ?_, ?_⟩
  · by_contra hne
    exact (hinc w hw w' hw' hne).1 (heq ▸ le_rfl)
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    have hne' : w ≠ w' := fun h ↦ hne (h ▸ rfl)
    exact (hinc w hw w' hw' hne').1
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, hst, rfl⟩
    have hne : w ≠ w' := by
      rintro rfl
      exact hst.1 le_rfl
    have hww' : IsTreeIncompatible w w' := ⟨hW hw hw' hne, hW hw' hw hne.symm⟩
    exact ⟨w, hw, w', hw', hww', (delta_meet_of_le_of_le hww' (hz w hw) (hz w' hw')).2.symm⟩

/-- **Corollary A3** (G1c §3 A.1). Let `T` be special and `W ⊆ T ∩ ↓Z0` uncountable. Then there is
an uncountable antichain `X ⊆ Z0` with `∧(X) ⊆ ∧(W)`. Proof: Lemma A1 (an uncountable antichain
`W′ ⊆ W`, from (H5)) and Lemma A2 (`X := z[W′]`). -/
theorem exists_antichain_meets_subset {T Z0 W : Set (Node.{u} β)} (hT : IsSpecialTree T)
    (hWT : W ⊆ T) (hWZ : W ⊆ lowerClosure Z0) (hW : ¬ W.Countable) :
    ∃ X ⊆ Z0, ¬ X.Countable ∧ IsAntichain (· ≤ ·) X ∧ meets X ⊆ meets W := by
  obtain ⟨W', hW'W, hW'c, hW'a⟩ := exists_antichain_of_isSpecialTree hT hWT hW
  have hz : ∀ w, ∃ z, w ∈ W' → z ∈ Z0 ∧ w ≤ z := fun w ↦ by
    by_cases hw : w ∈ W'
    · obtain ⟨z, hz, hwz⟩ := hWZ (hW'W hw)
      exact ⟨z, fun _ ↦ ⟨hz, hwz⟩⟩
    · exact ⟨w, fun h ↦ absurd h hw⟩
  choose z hz using hz
  obtain ⟨hinj, hanti, hmeets⟩ := pushUp hW'a fun w hw ↦ (hz w hw).2
  refine ⟨z '' W', ?_, fun hc ↦ hW'c (MapsTo.countable_of_injOn (mapsTo_image z W') hinj hc),
    hanti, hmeets.trans (meets_subset_meets hW'W)⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hz w hw).1

/-- If `u ⊥ v` and `u ∧ v ≤ t` with `Δ(u,v) < len t`, then `t` leaves `u` or `v` at `Δ(u,v)`:
`u ⊥ t` and `u ∧ t = u ∧ v`, or `v ⊥ t` and `v ∧ t = u ∧ v` (G1c §3 A.4 Step 5(a)). -/
theorem meet_eq_of_meet_le {u v t : Node.{u} β} (huv : IsTreeIncompatible u v)
    (hle : Node.meet u v ≤ t) (hlt : Node.delta u v < t.len) :
    (IsTreeIncompatible u t ∧ Node.meet u t = Node.meet u v) ∨
      (IsTreeIncompatible v t ∧ Node.meet v t = Node.meet u v) := by
  have hlen : (Node.meet u v).len = Node.delta u v := Node.len_meet huv
  have key : Node.delta u v ∈ Node.diff u t ∨ Node.delta u v ∈ Node.diff v t := by
    by_contra h
    rw [not_or] at h
    obtain ⟨hs, ht, hne⟩ := Node.delta_mem_diff huv
    apply hne
    have h1 : u.val ⟨Node.delta u v, hs⟩ = t.val ⟨Node.delta u v, hlt⟩ := by
      by_contra h'
      exact h.1 ⟨hs, hlt, h'⟩
    have h2 : v.val ⟨Node.delta u v, ht⟩ = t.val ⟨Node.delta u v, hlt⟩ := by
      by_contra h'
      exact h.2 ⟨ht, hlt, h'⟩
    rw [h1, h2]
  rcases key with h | h
  · left
    have hinc := Moore2006.Node.isTreeIncompatible_of_mem_diff h
    have hmin : Node.diff u t ∩ Iio (Node.delta u v) = ∅ := by
      rw [← hlen]
      exact Moore2006.Node.diff_inter_Iio_eq_empty_of_le (Node.meet_le_left u v) hle
    have hd : Node.delta u t = Node.delta u v := Moore2006.Node.delta_eq_of_mem_diff h hmin
    refine ⟨hinc, ?_⟩
    rw [Node.meet_eq_trunc_delta hinc, Node.meet_eq_trunc_delta huv, hd]
  · right
    have hinc := Moore2006.Node.isTreeIncompatible_of_mem_diff h
    have hmin : Node.diff v t ∩ Iio (Node.delta u v) = ∅ := by
      rw [← hlen]
      exact Moore2006.Node.diff_inter_Iio_eq_empty_of_le (Node.meet_le_right u v) hle
    have hd : Node.delta v t = Node.delta u v := Moore2006.Node.delta_eq_of_mem_diff h hmin
    refine ⟨hinc, ?_⟩
    rw [Node.meet_eq_trunc_delta hinc, hd, Node.meet_eq_trunc_delta huv,
      Moore2006.Node.trunc_delta_eq_trunc_delta huv]

/-! ### Moore's `Y` (A.4 Steps 3–4) -/

/-- **Moore's `Y`** (G1c §3 A.4 Step 3; [M06], proof of Lemma 5.20): the meets `w ∈ ∧(Z)` such
that no meet `u ∧ v ≤ w` of incomparable `u, v ∈ Z` lies in `K`. -/
def yMoore (K Z : Set (Node.{u} β)) : Set (Node.{u} β) :=
  {w | w ∈ meets Z ∧ ∀ u ∈ Z, ∀ v ∈ Z, IsTreeIncompatible u v → Node.meet u v ≤ w →
    Node.meet u v ∉ K}

theorem yMoore_subset_meets (K Z : Set (Node.{u} β)) : yMoore K Z ⊆ meets Z := fun _ h ↦ h.1

/-- **A.4 Step 4** ([M06], proof of Lemma 5.20): `∧(Y) ∩ K = ∅`. For `w₀ = u₀ ∧ v₀` and
`w₁ = u₁ ∧ v₁` in `Y` with `w₀ ⊥ w₁`, (M2) gives `u₀ ⊥ v₁` and `u₀ ∧ v₁ = w₀ ∧ w₁ ≤ w₀`. -/
theorem disjoint_meets_yMoore (K Z : Set (Node.{u} β)) : Disjoint (meets (yMoore K Z)) K := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨u₀, hu₀, v₀, -, -, rfl⟩, hY₀⟩, _, ⟨⟨u₁, -, v₁, hv₁, -, rfl⟩, -⟩, hw, rfl⟩
  obtain ⟨-, hm⟩ := delta_meet_of_le_of_le hw (Node.meet_le_left u₀ v₀) (Node.meet_le_right u₁ v₁)
  have hinc := isTreeIncompatible_of_le_of_le hw (Node.meet_le_left u₀ v₀)
    (Node.meet_le_right u₁ v₁)
  rw [← hm]
  exact hY₀ u₀ hu₀ v₁ hv₁ hinc (by rw [hm]; exact Node.meet_le_left _ _)

/-! ### Case (ii), Steps 2 and 5 (A.4) -/

/-- **(★)** (G1c §3 A.4 Step 2). Let `t′ = t ↾ δ` with `δ ≤ len t`, and `Δ(Z,t′) ∩ K({t}) = ∅`.
Then `u ∧ t′ ∉ K` for every `u ∈ Z` with `u ⊥ t′`. -/
theorem meet_notMem_of_disjoint {K Z : Set (Node.{u} Bool)} {t : Node.{u} Bool}
    {δ : Omega1.{u}} (hδ : δ ≤ t.len) (hdisj : Disjoint (deltaSet Z (t.trunc δ)) (kSet K {t}))
    {u : Node.{u} Bool}
    (hu : u ∈ Z) (hut : IsTreeIncompatible u (t.trunc δ)) : Node.meet u (t.trunc δ) ∉ K := by
  have hmem : Node.delta u (t.trunc δ) ∈ deltaSet Z (t.trunc δ) := ⟨u, hu, hut, rfl⟩
  have hnot : Node.delta u (t.trunc δ) ∉ kSet K {t} := Set.disjoint_left.mp hdisj hmem
  have hγ := Moore2006.Node.delta_lt_len_right hut
  rw [Node.len_trunc_of_le hδ] at hγ
  intro hK
  refine hnot fun s hs _ ↦ ?_
  rw [mem_singleton_iff.mp hs]
  rwa [Node.meet_eq_trunc_delta hut, Moore2006.Node.trunc_delta_eq_trunc_delta hut,
    Node.trunc_trunc, min_eq_right hγ.le] at hK

/-- **A.4 Step 5(a)**. Let `t′ = t ↾ δ ∈ ↓Z` with `δ ≤ len t`, and assume (★). If `s ∈ Z`,
`len s < δ` and `s ⊥ t`, then `s ∧ t ∈ Y`. -/
theorem meet_mem_yMoore {K Z : Set (Node.{u} β)} {t : Node.{u} β} {δ : Omega1.{u}}
    (hδ : δ ≤ t.len) (htZ : t.trunc δ ∈ lowerClosure Z)
    (hstar : ∀ u ∈ Z, IsTreeIncompatible u (t.trunc δ) → Node.meet u (t.trunc δ) ∉ K)
    {s : Node.{u} β} (hs : s ∈ Z) (hsδ : s.len < δ) (hst : IsTreeIncompatible s t) :
    Node.meet s t ∈ yMoore K Z := by
  have hΔ : Node.delta s t < δ := (Moore2006.Node.delta_lt_len_left hst).trans hsδ
  have hlen' : (t.trunc δ).len = δ := Node.len_trunc_of_le hδ
  have hst' : IsTreeIncompatible s (t.trunc δ) := by
    obtain ⟨h1, h2, h3⟩ := Node.delta_mem_diff hst
    have hmem : Node.delta s t ∈ Node.diff s (t.trunc δ) :=
      (Moore2006B.mem_diff_iff_of_le le_rfl (Node.trunc_le t δ) h1 (hlen'.symm ▸ hΔ)).mpr
        ⟨h1, h2, h3⟩
    exact Moore2006.Node.isTreeIncompatible_of_mem_diff hmem
  have hM2 := delta_meet_of_le_of_le hst' le_rfl (Node.trunc_le t δ)
  obtain ⟨z, hz, ht'z⟩ := htZ
  have hM2z := delta_meet_of_le_of_le hst' le_rfl ht'z
  have hsz := isTreeIncompatible_of_le_of_le hst' le_rfl ht'z
  refine ⟨⟨s, hs, z, hz, hsz, by rw [hM2z.2, hM2.2]⟩, fun u hu v hv huv hle ↦ ?_⟩
  have hle' : Node.meet u v ≤ t.trunc δ :=
    hle.trans (by rw [hM2.2]; exact Node.meet_le_right s (t.trunc δ))
  have hlt : Node.delta u v < (t.trunc δ).len := by
    rw [hlen', ← Node.len_meet huv]
    exact (Node.len_le_of_le hle).trans_lt (by rw [Node.len_meet hst]; exact hΔ)
  rcases meet_eq_of_meet_le huv hle' hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h2]
    exact hstar u hu h1
  · rw [← h2]
    exact hstar v hv h1

end General

section TModel

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} {K : Set (Node.{u} Bool)}

/-- **A.4 Step 5(b)**. Let `P` be a T-model closed under `Z ↦ Z ∩ cone(v)` (`v ∈ T_{<δ_P}`), let
`Z ∈ P` with `Z ⊆ T`, and `t ∈ T` with `δ_P < len t` and `t ↾ δ_P ∈ ↓Z`. For every `η < δ_P` there
is `s ∈ Z` with `len s < δ_P`, `s ⊥ t` and `t ↾ η ≤ s`. Uses 5.11, (C5), (C7) and (M2). -/
theorem exists_incomp_above (hT : IsATree T) (P : TModel T c)
    (hcone : ∀ Z ∈ P.sets, Z ⊆ T → ∀ v ∈ T, v.len < P.δ → {z ∈ Z | v ≤ z} ∈ P.sets)
    {Z : Set (Node.{u} Bool)} (hZ : Z ∈ P.sets) (hZT : Z ⊆ T) {t : Node.{u} Bool} (htT : t ∈ T)
    (hδt : P.δ < t.len) (htZ : t.trunc P.δ ∈ lowerClosure Z) {η : Omega1.{u}} (hη : η < P.δ) :
    ∃ s ∈ Z, s.len < P.δ ∧ IsTreeIncompatible s t ∧ t.trunc η ≤ s := by
  have hvT : t.trunc η ∈ T := hT.trunc_mem htT η
  have hvlen : (t.trunc η).len < P.δ := (Node.len_trunc_le t η).trans_lt hη
  have hZη : {z ∈ Z | t.trunc η ≤ z} ∈ P.sets := hcone Z hZ hZT _ hvT hvlen
  have hZηT : {z ∈ Z | t.trunc η ≤ z} ⊆ T := fun z hz ↦ hZT hz.1
  obtain ⟨z, hz, ht'z⟩ := htZ
  have hηt' : t.trunc η ≤ t.trunc P.δ := Node.trunc_mono t hη.le
  have ht'Zη : t.trunc P.δ ∈ lowerClosure {z ∈ Z | t.trunc η ≤ z} :=
    ⟨z, ⟨hz, hηt'.trans ht'z⟩, ht'z⟩
  have hunc := prop_5_11 P hZη hZηT (Node.len_trunc_of_le hδt.le) ht'Zη
  obtain ⟨v, hv, w, hw, hne, hlen, hvδ⟩ := P.split _ hZη hZηT hunc
  have hvw : IsTreeIncompatible v w := isTreeIncompatible_of_ne_of_len_eq hne hlen
  obtain ⟨a, ha, hva⟩ := hv
  obtain ⟨b, hb, hwb⟩ := hw
  obtain ⟨s₁, hs₁, hs₁δ, hvs₁⟩ := P.above _ hZη hZηT v (hT.isLowerSet hva (hZηT ha)) hvδ
    ⟨a, ha, hva⟩
  obtain ⟨s₂, hs₂, hs₂δ, hws₂⟩ := P.above _ hZη hZηT w (hT.isLowerSet hwb (hZηT hb))
    (hlen ▸ hvδ) ⟨b, hb, hwb⟩
  have hs₁₂ : IsTreeIncompatible s₁ s₂ := isTreeIncompatible_of_le_of_le hvw hvs₁ hws₂
  have hcomp : ∀ s : Node.{u} Bool, s.len < t.len → ¬ IsTreeIncompatible s t → s ≤ t :=
    fun s hs h ↦ by
      by_contra hst
      exact h ⟨hst, fun hts ↦ absurd (Node.len_le_of_le hts) (not_le.mpr hs)⟩
  by_cases h₁ : IsTreeIncompatible s₁ t
  · exact ⟨s₁, hs₁.1, hs₁δ, h₁, hs₁.2⟩
  by_cases h₂ : IsTreeIncompatible s₂ t
  · exact ⟨s₂, hs₂.1, hs₂δ, h₂, hs₂.2⟩
  exfalso
  rcases Node.le_total_of_le (hcomp s₁ (hs₁δ.trans hδt) h₁) (hcomp s₂ (hs₂δ.trans hδt) h₂) with
    h | h
  · exact hs₁₂.1 h
  · exact hs₁₂.2 h

/-- **G1c §3 A.4, Steps 2–5** (Case (ii)) for a T-model `P` closed under Moore's `Y` and under
`Z ↦ Z ∩ cone(v)`. If `P` rejects `{t}`, `Z0 ∈ P`, `Z0 ⊆ T`, `t ∈ T ∩ ↓Z0` and `δ_P < len t`, then
`Y` (built from the `Z ⊆ Z0` of Prop 5.9) is an uncountable subset of `T ∩ ↓Z0` with
`∧(Y) ∩ K = ∅`. -/
theorem exists_caseII (hT : IsStandingTree T) (hc : IsSpecializing T c) (P : TModel T c)
    (hY : ∀ Z ∈ P.sets, Z ⊆ T → yMoore K Z ∈ P.sets)
    (hcone : ∀ Z ∈ P.sets, Z ⊆ T → ∀ v ∈ T, v.len < P.δ → {z ∈ Z | v ≤ z} ∈ P.sets)
    {Z0 : Set (Node.{u} Bool)} (hZ0 : Z0 ∈ P.sets) (hZ0T : Z0 ⊆ T) {t : Node.{u} Bool}
    (htT : t ∈ T) (htZ0 : t ∈ lowerClosure Z0) (hδt : P.δ < t.len) (hrej : Rejects P K {t}) :
    ∃ W ⊆ T, W ⊆ lowerClosure Z0 ∧ ¬ W.Countable ∧ Disjoint (meets W) K := by
  have ht'T : t.trunc P.δ ∈ T := hT.aTree.trunc_mem htT _
  have ht'len : (t.trunc P.δ).len = P.δ := Node.len_trunc_of_le hδt.le
  have ht'Z0 : t.trunc P.δ ∈ lowerClosure Z0 := by
    obtain ⟨z, hz, htz⟩ := htZ0
    exact ⟨z, hz, (Node.trunc_le t _).trans htz⟩
  -- Step 2: Prop 5.9 inside `Z0`, and (★)
  obtain ⟨Z, hZ, hZZ0, ht'Z, hdisj⟩ := prop_5_9 hT hc P hrej hZ0 hZ0T ht'T ht'len ht'Z0
  have hZT : Z ⊆ T := hZZ0.trans hZ0T
  have hstar : ∀ u ∈ Z, IsTreeIncompatible u (t.trunc P.δ) → Node.meet u (t.trunc P.δ) ∉ K :=
    fun u hu hut ↦ meet_notMem_of_disjoint hδt.le hdisj hu hut
  -- Step 3: `Y`
  have hYT : yMoore K Z ⊆ T :=
    (yMoore_subset_meets K Z).trans (meets_subset_of_isLowerSet hT.aTree.isLowerSet hZT)
  refine ⟨yMoore K Z, hYT, fun w hw ↦ ?_, fun hcount ↦ ?_, disjoint_meets_yMoore K Z⟩
  · obtain ⟨a, ha, hwa⟩ := meets_subset_lowerClosure Z hw.1
    exact ⟨a, hZZ0 ha, hwa⟩
  -- Step 5(c): `Y` is uncountable
  obtain ⟨γ, hγ, hbound⟩ := P.bound _ (hY Z hZ hZT) hYT hcount
  obtain ⟨s, hs, hsδ, hst, hγs⟩ := exists_incomp_above hT.aTree P hcone hZ hZT htT hδt ht'Z hγ
  have hlt := hbound _ (meet_mem_yMoore hδt.le ht'Z hstar hs hsδ hst)
  rw [Node.len_meet hst] at hlt
  have hmin : Node.diff s t ∩ Iio (t.trunc γ).len = ∅ :=
    Moore2006.Node.diff_inter_Iio_eq_empty_of_le hγs (Node.trunc_le t γ)
  rw [Node.len_trunc_of_le (hγ.trans hδt).le] at hmin
  have hmem : Node.delta s t ∈ Node.diff s t ∩ Iio γ := ⟨Node.delta_mem_diff hst, hlt⟩
  rw [hmin] at hmem
  exact hmem

/-- **G1c §3 A.4** (Case (ii)) with **Step 6** (Corollary A3): under the hypotheses of
`exists_caseII`, and `T` special, there is an uncountable antichain `X ⊆ Z0` with
`∧(X) ∩ K = ∅`. -/
theorem exists_antichain_caseII (hT : IsStandingTree T) (hc : IsSpecializing T c)
    (P : TModel T c) (hY : ∀ Z ∈ P.sets, Z ⊆ T → yMoore K Z ∈ P.sets)
    (hcone : ∀ Z ∈ P.sets, Z ⊆ T → ∀ v ∈ T, v.len < P.δ → {z ∈ Z | v ≤ z} ∈ P.sets)
    {Z0 : Set (Node.{u} Bool)} (hZ0 : Z0 ∈ P.sets) (hZ0T : Z0 ⊆ T) {t : Node.{u} Bool}
    (htT : t ∈ T) (htZ0 : t ∈ lowerClosure Z0) (hδt : P.δ < t.len) (hrej : Rejects P K {t}) :
    ∃ X ⊆ Z0, ¬ X.Countable ∧ IsAntichain (· ≤ ·) X ∧ Disjoint (meets X) K := by
  obtain ⟨W, hWT, hWZ, hW, hWK⟩ := exists_caseII hT hc P hY hcone hZ0 hZ0T htT htZ0 hδt hrej
  obtain ⟨X, hXZ, hX, hXa, hXW⟩ := exists_antichain_meets_subset
    (isSpecialTree_iff_exists_isSpecializing.mpr ⟨c, hc⟩) hWT hWZ hW
  exact ⟨X, hXZ, hX, hXa, hWK.mono_left hXW⟩

end TModel

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
