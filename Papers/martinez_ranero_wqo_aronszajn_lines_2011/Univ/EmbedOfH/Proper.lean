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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Clique
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Amalgamation

/-!
# G2 E10: properness of `P` (G2 §3.6.3–§3.6.4)

* `skolem` is the Skolem function `h` of G2 §3.6.3 with its four parts `skH1`–`skH4`
  (`skH1` uses an ordinal `topOf l` above `O(u)` in place of `max O(u) + 1`, and `skH2` uses
  `𝔣(O(u))`, which contains every `𝔣(v)`, `v ⊆ O(u)`, by monotonicity of `𝔣`).
* `ordsZ Z` is `S_Z = ⋃ {ords p : p ∈ M_Z}` and `deltaZ Z = δ_Z` is the least ordinal not in
  `S_Z`; `mem_ordsZ_iff` says `S_Z = δ_Z`.
* (Z1) `deltaZ_mem_W`; (Z2) `inr_mem_of_ords_lt`, `ords_lt_of_inr_mem`; (Z3)
  `maxClique_subset_of_skolem`.
* **Theorem 3.6** `exists_master`, and the instance-level statement `isProper`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Set Order Set.CountableSubset

variable {A D : Type u} [LinearOrder A] [LinearOrder D] {𝔡 : Data A D} {I : Type u}

section Skolem

/-- `O(u)` (G2 §3.6.3): the ordinals of the conditions occurring in the list. -/
noncomputable def ordsOf (l : List (I ⊕ Cond 𝔡)) : Finset Omega1.{u} := by
  classical
  exact (l.filterMap Sum.getRight?).toFinset.biUnion Cond.ords

theorem mem_ordsOf {l : List (I ⊕ Cond 𝔡)} {ζ : Omega1.{u}} :
    ζ ∈ ordsOf l ↔ ∃ p, Sum.inr p ∈ l ∧ ζ ∈ p.ords := by
  classical
  simp only [ordsOf, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap,
    Sum.getRight?_eq_some_iff]
  constructor
  · rintro ⟨p, ⟨x, hx, rfl⟩, hζ⟩
    exact ⟨p, hx, hζ⟩
  · rintro ⟨p, hp, hζ⟩
    exact ⟨p, ⟨_, hp, rfl⟩, hζ⟩

/-- An ordinal above `O(u)` (plays the role of `max O(u) + 1` in G2 §3.6.3). -/
noncomputable def topOf (l : List (I ⊕ Cond 𝔡)) : Omega1.{u} :=
  Classical.choose (Omega1.exists_gt_of_countable (ordsOf l).countable_toSet)

theorem lt_topOf {l : List (I ⊕ Cond 𝔡)} {ζ : Omega1.{u}} (h : ζ ∈ ordsOf l) :
    ζ < topOf l :=
  Classical.choose_spec (Omega1.exists_gt_of_countable (ordsOf l).countable_toSet) ζ h

/-- `H1(u)`: the codes of the ordinals `≤ topOf u` (G2 §3.6.3). -/
noncomputable def skH1 (l : List (I ⊕ Cond 𝔡)) : Set (Cond 𝔡) :=
  𝔡.code '' Iic (topOf l)

/-- `H2(u)`: the codes of the ordinals in `𝔣(O(u))` (G2 §3.6.3). -/
noncomputable def skH2 (l : List (I ⊕ Cond 𝔡)) : Set (Cond 𝔡) :=
  𝔡.code '' 𝔡.frak (ordsOf l)

/-- `H3(u)`: the conditions all of whose ordinals lie in `O(u)` (G2 §3.6.3). -/
noncomputable def skH3 (l : List (I ⊕ Cond 𝔡)) : Set (Cond 𝔡) :=
  {p | p.ords ⊆ ordsOf l}

/-- `H4(u)`: the maximal cliques `𝒜(i, p', γ, k, m, m')` with `inl i, inr p' ∈ u` and
`γ ∈ O(u)` (G2 §3.6.3). -/
noncomputable def skH4 (Dfam : I → Set (Cond 𝔡)) (l : List (I ⊕ Cond 𝔡)) : Set (Cond 𝔡) :=
  ⋃ i ∈ Sum.inl ⁻¹' {x | x ∈ l}, ⋃ r0 ∈ Sum.inr ⁻¹' {x | x ∈ l},
    ⋃ γ ∈ (ordsOf l : Set Omega1.{u}), ⋃ k : ℕ, ⋃ m : Fin k → ℕ, ⋃ m' : Fin k → ℕ,
      maxClique (Dfam i) r0 γ k m m'

theorem countable_skH1 (l : List (I ⊕ Cond 𝔡)) : (skH1 l).Countable :=
  (Omega1.countable_Iic _).image _

theorem countable_skH2 (l : List (I ⊕ Cond 𝔡)) : (skH2 l).Countable :=
  (𝔡.countable_frak _).image _

theorem countable_skH3 (l : List (I ⊕ Cond 𝔡)) : (skH3 l).Countable := by
  classical
  set O := ordsOf l with hO
  set T : Finset (A × D) := (O.image 𝔡.ιA.symm) ×ˢ (O.image 𝔡.ιD.symm) with hT
  have hmaps : MapsTo (fun p : Cond 𝔡 ↦ (p.c, p.q)) (skH3 l)
      (↑(O.powerset ×ˢ T.powerset) : Set (Finset Omega1.{u} × Finset (A × D))) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨(Cond.c_subset_ords p).trans hp, fun x hx ↦ ?_⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image.mpr ⟨_, hp (Cond.fst_mem_ords hx), by simp⟩,
      Finset.mem_image.mpr ⟨_, hp (Cond.snd_mem_ords hx), by simp⟩⟩
  exact hmaps.countable_of_injOn
    (fun p _ p' _ h ↦ Cond.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (Finset.countable_toSet _)

theorem countable_skH4 (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hH : HStar A D) (Dfam : I → Set (Cond 𝔡)) (l : List (I ⊕ Cond 𝔡)) :
    (skH4 Dfam l).Countable := by
  refine Countable.biUnion ((List.finite_toSet l).countable.preimage Sum.inl_injective)
    fun i _ ↦ ?_
  refine Countable.biUnion ((List.finite_toSet l).countable.preimage Sum.inr_injective)
    fun r0 _ ↦ ?_
  refine Countable.biUnion (ordsOf l).countable_toSet fun γ _ ↦ ?_
  exact countable_iUnion fun k ↦ countable_iUnion fun m ↦ countable_iUnion fun m' ↦
    countable_maxClique hA hD hH

/-- The Skolem function `h` of G2 §3.6.3: `h(u) = inr[H1(u) ∪ H2(u) ∪ H3(u) ∪ H4(u)]`. -/
noncomputable def skolem (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hH : HStar A D) (Dfam : I → Set (Cond 𝔡)) (l : List (I ⊕ Cond 𝔡)) :
    Set.CountableSubset (I ⊕ Cond 𝔡) :=
  ⟨Sum.inr '' (skH1 l ∪ skH2 l ∪ skH3 l ∪ skH4 Dfam l),
    ((((countable_skH1 l).union (countable_skH2 l)).union (countable_skH3 l)).union
      (countable_skH4 hA hD hH Dfam l)).image _⟩

end Skolem

section ClubFacts

variable {hA : Order.IsAronszajnLine A} {hD : Order.IsAronszajnLine D} {hH : HStar A D}
  {Dfam : I → Set (Cond 𝔡)} {Z : Set.CountableSubset (I ⊕ Cond 𝔡)}

/-- Closure of `Z` under the Skolem function. -/
theorem inr_mem_of_skolem (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam))
    {l : List (I ⊕ Cond 𝔡)} (hl : ∀ x ∈ l, x ∈ Z) {p : Cond 𝔡}
    (hp : p ∈ skH1 l ∪ skH2 l ∪ skH3 l ∪ skH4 Dfam l) : Sum.inr p ∈ Z :=
  (mem_skolemClosedSet_iff.mp hZ l hl) (mem_image_of_mem Sum.inr hp)

/-- `S_Z = ⋃ {ords p : p ∈ M_Z}` (G2 §3.6.3). -/
def ordsZ (Z : Set (I ⊕ Cond 𝔡)) : Set Omega1.{u} :=
  {ζ | ∃ p, Sum.inr p ∈ Z ∧ ζ ∈ p.ords}

/-- `δ_Z`: the least ordinal not in `S_Z` (G2 §3.6.3). -/
noncomputable def deltaZ (Z : Set (I ⊕ Cond 𝔡)) : Omega1.{u} :=
  sInf (ordsZ Z)ᶜ

theorem countable_ordsZ {Z : Set (I ⊕ Cond 𝔡)} (hZ : Z.Countable) : (ordsZ Z).Countable := by
  have h : ordsZ Z = ⋃ p ∈ Sum.inr ⁻¹' Z, (p.ords : Set Omega1.{u}) := by
    ext ζ
    simp [ordsZ]
  rw [h]
  exact (hZ.preimage Sum.inr_injective).biUnion fun p _ ↦ p.ords.countable_toSet

theorem mem_ords_code (ζ : Omega1.{u}) : ζ ∈ (𝔡.code ζ).ords := by
  rw [Data.ords_code]
  exact Finset.mem_singleton_self ζ

/-- Codes of the ordinals `≤ topOf [inr p]` are in `M_Z` (from `H1`). -/
theorem code_mem_of_le (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {p : Cond 𝔡}
    (hp : Sum.inr p ∈ Z) {ζ : Omega1.{u}} (hζ : ζ ≤ topOf ([Sum.inr p] : List (I ⊕ Cond 𝔡))) :
    Sum.inr (𝔡.code ζ) ∈ Z :=
  inr_mem_of_skolem hZ (l := [Sum.inr p]) (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hp)
    (Or.inl (Or.inl (Or.inl ⟨ζ, hζ, rfl⟩)))

theorem lt_topOf_singleton {p : Cond 𝔡} {ζ : Omega1.{u}} (hζ : ζ ∈ p.ords) :
    ζ < topOf ([Sum.inr p] : List (I ⊕ Cond 𝔡)) :=
  lt_topOf (mem_ordsOf.mpr ⟨p, List.mem_singleton_self _, hζ⟩)

/-- `S_Z` is downward closed. -/
theorem mem_ordsZ_of_le (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {ζ ζ' : Omega1.{u}}
    (hζ : ζ ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡))) (h : ζ' ≤ ζ) : ζ' ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡)) := by
  obtain ⟨p, hp, hζp⟩ := hζ
  exact ⟨𝔡.code ζ', code_mem_of_le hZ hp (h.trans (lt_topOf_singleton hζp).le), mem_ords_code ζ'⟩

/-- `S_Z` has no largest element. -/
theorem exists_gt_mem_ordsZ (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {ζ : Omega1.{u}}
    (hζ : ζ ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡))) : ∃ ζ' ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡)), ζ < ζ' := by
  obtain ⟨p, hp, hζp⟩ := hζ
  exact ⟨topOf [Sum.inr p], ⟨𝔡.code _, code_mem_of_le hZ hp le_rfl, mem_ords_code _⟩,
    lt_topOf_singleton hζp⟩

/-- `S_Z = δ_Z` (G2 §3.6.3, (Z1)). -/
theorem mem_ordsZ_iff (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {ζ : Omega1.{u}} :
    ζ ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡)) ↔ ζ < deltaZ (Z : Set (I ⊕ Cond 𝔡)) := by
  have hne : (ordsZ (Z : Set (I ⊕ Cond 𝔡)))ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := Omega1.exists_gt_of_countable (countable_ordsZ Z.countable_coe)
    exact ⟨x, fun h ↦ lt_irrefl x (hx x h)⟩
  constructor
  · intro hζ
    by_contra hle
    exact csInf_mem hne (mem_ordsZ_of_le hZ hζ (not_lt.mp hle))
  · intro hζ
    by_contra hnot
    exact absurd (csInf_le (OrderBot.bddBelow _) hnot) (not_le.mpr hζ)

/-- `δ_Z` is a limit ordinal (G2 §3.6.3, (Z1)). -/
theorem isSuccLimit_deltaZ (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {p0 : Cond 𝔡}
    (hp0 : Sum.inr p0 ∈ Z) : IsSuccLimit (deltaZ (Z : Set (I ⊕ Cond 𝔡))) := by
  have hbot : (⊥ : Omega1.{u}) ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡)) :=
    ⟨𝔡.code ⊥, code_mem_of_le hZ hp0 bot_le, mem_ords_code ⊥⟩
  refine ⟨fun hmin ↦ ?_, fun b hb ↦ ?_⟩
  · exact absurd (hmin (bot_le : ⊥ ≤ deltaZ (Z : Set (I ⊕ Cond 𝔡))))
      (not_le.mpr ((mem_ordsZ_iff hZ).mp hbot))
  · obtain ⟨c, hc, hbc⟩ := exists_gt_mem_ordsZ hZ ((mem_ordsZ_iff hZ).mpr hb.lt)
    exact hb.2 hbc ((mem_ordsZ_iff hZ).mp hc)

/-- Finitely many ordinals of `S_Z` are carried by a list of conditions in `M_Z`. -/
theorem exists_list_of_subset (v : Finset Omega1.{u})
    (hv : ∀ ξ ∈ v, ξ ∈ ordsZ (Z : Set (I ⊕ Cond 𝔡))) :
    ∃ l : List (I ⊕ Cond 𝔡), (∀ x ∈ l, x ∈ Z) ∧ ∀ ξ ∈ v, ξ ∈ ordsOf l := by
  classical
  induction v using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert ξ v _ ih =>
    obtain ⟨l, hl, hlv⟩ := ih fun η hη ↦ hv η (Finset.mem_insert_of_mem hη)
    obtain ⟨p, hpZ, hξp⟩ := hv ξ (Finset.mem_insert_self ξ v)
    refine ⟨Sum.inr p :: l, fun x hx ↦ ?_, fun η hη ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hpZ
      · exact hl x hx
    · rcases Finset.mem_insert.mp hη with rfl | hη
      · exact mem_ordsOf.mpr ⟨p, List.mem_cons_self, hξp⟩
      · obtain ⟨p', hp', hηp'⟩ := mem_ordsOf.mp (hlv η hη)
        exact mem_ordsOf.mpr ⟨p', List.mem_cons_of_mem _ hp', hηp'⟩

/-- **(Z1)** (G2 §3.6.3): `δ_Z ∈ W`. -/
theorem deltaZ_mem_W (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {p0 : Cond 𝔡}
    (hp0 : Sum.inr p0 ∈ Z) : deltaZ (Z : Set (I ⊕ Cond 𝔡)) ∈ 𝔡.W := by
  refine ⟨isSuccLimit_deltaZ hZ hp0, fun v hv ζ hζ ↦ ?_⟩
  obtain ⟨l, hl, hvl⟩ := exists_list_of_subset (Z := Z) v fun ξ hξ ↦
    (mem_ordsZ_iff hZ).mpr (hv ξ hξ)
  have hcode : Sum.inr (𝔡.code ζ) ∈ Z := inr_mem_of_skolem hZ hl
    (Or.inl (Or.inl (Or.inr ⟨ζ, 𝔡.frak_mono (fun ξ hξ ↦ hvl ξ hξ) hζ, rfl⟩)))
  exact (mem_ordsZ_iff hZ).mp ⟨_, hcode, mem_ords_code ζ⟩

/-- **(Z2)**, `⊇` (G2 §3.6.3): a condition all of whose ordinals are `< δ_Z` lies in `M_Z`. -/
theorem inr_mem_of_ords_lt (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {p : Cond 𝔡}
    (hp : ∀ ζ ∈ p.ords, ζ < deltaZ (Z : Set (I ⊕ Cond 𝔡))) : Sum.inr p ∈ Z := by
  obtain ⟨l, hl, hpl⟩ := exists_list_of_subset (Z := Z) p.ords fun ζ hζ ↦
    (mem_ordsZ_iff hZ).mpr (hp ζ hζ)
  exact inr_mem_of_skolem hZ hl (Or.inl (Or.inr fun ζ hζ ↦ hpl ζ hζ))

/-- **(Z2)**, `⊆` (G2 §3.6.3). -/
theorem ords_lt_of_inr_mem (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {p : Cond 𝔡}
    (hp : Sum.inr p ∈ Z) : ∀ ζ ∈ p.ords, ζ < deltaZ (Z : Set (I ⊕ Cond 𝔡)) := fun _ hζ ↦
  (mem_ordsZ_iff hZ).mp ⟨p, hp, hζ⟩

/-- **(Z3)** (G2 §3.6.3): for `inl i ∈ Z`, `r° ∈ M_Z` and `γ < δ_Z`,
`𝒜(i, r°, γ, k, m, m') ⊆ M_Z`. -/
theorem maxClique_subset_of_skolem (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam)) {i : I}
    (hi : Sum.inl i ∈ Z) {r0 : Cond 𝔡} (hr0 : Sum.inr r0 ∈ Z) {γ : Omega1.{u}}
    (hγ : γ < deltaZ (Z : Set (I ⊕ Cond 𝔡))) (k : ℕ) (m m' : Fin k → ℕ) {s : Cond 𝔡}
    (hs : s ∈ maxClique (Dfam i) r0 γ k m m') : Sum.inr s ∈ Z := by
  have hcode : Sum.inr (𝔡.code γ) ∈ Z := inr_mem_of_ords_lt hZ (by
    rw [Data.ords_code]
    intro ζ hζ
    rw [Finset.mem_singleton.mp hζ]
    exact hγ)
  refine inr_mem_of_skolem hZ (l := [Sum.inl i, Sum.inr r0, Sum.inr (𝔡.code γ)]) ?_ (Or.inr ?_)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi
    · exact hr0
    · exact hcode
  · refine mem_iUnion₂.mpr ⟨i, by simp, mem_iUnion₂.mpr ⟨r0, by simp, mem_iUnion₂.mpr
      ⟨γ, mem_ordsOf.mpr ⟨𝔡.code γ, by simp, mem_ords_code γ⟩, ?_⟩⟩⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨m', hs⟩⟩⟩

end ClubFacts

section Master

/-- **Theorem 3.6** (G2 §3.6.4): assuming `(H*)`, for `Z` closed under the Skolem function and
`p ∈ M_Z`, the condition `p* = (c_p ∪ {δ_Z}, q_p)` is below `p` and is
`(M_Z, {D_i : inl i ∈ Z})`-master. -/
theorem exists_master (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D)
    (hH : HStar A D) (Dfam : I → Set (Cond 𝔡)) (hdense : ∀ i, Forcing.IsDense (Dfam i))
    {Z : Set.CountableSubset (I ⊕ Cond 𝔡)} (hZ : Z ∈ skolemClosedSet (skolem hA hD hH Dfam))
    (p : Cond 𝔡) (hp : Sum.inr p ∈ Z) :
    ∃ q ≤ p, Forcing.IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ Cond 𝔡)))
      {Dfam i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ Cond 𝔡))} q := by
  set δ := deltaZ (Z : Set (I ⊕ Cond 𝔡)) with hδdef
  have hδW : δ ∈ 𝔡.W := deltaZ_mem_W hZ hp
  have hδlim : IsSuccLimit δ := hδW.1
  have hpδ := ords_lt_of_inr_mem hZ hp
  -- `p* ∈ P`
  have hpstar : IsCond 𝔡.ιA 𝔡.ιD 𝔡.W (insert δ p.c) p.q := by
    refine ⟨fun ε hε ↦ ?_, p.isCond.iso, fun ε hε ↦ ?_⟩
    · rcases Finset.mem_insert.mp hε with rfl | hε
      · exact hδW
      · exact p.isCond.c_sub ε hε
    · rcases Finset.mem_insert.mp hε with rfl | hε
      · refine ⟨fun x hx ↦ iff_of_true (hpδ _ (Cond.fst_mem_ords hx))
          (hpδ _ (Cond.snd_mem_ords hx)), fun x hx x' hx' hne ↦ ?_⟩
        have hne2 : x.2 ≠ x'.2 := fun h ↦
          hne (congrArg Prod.fst (p.isCond.eq_of_snd_eq hx hx' h))
        exact iff_of_true ((deltaA_le_index_min hne).trans_lt
            (index_min_lt (hpδ _ (Cond.fst_mem_ords hx)) (hpδ _ (Cond.fst_mem_ords hx'))))
          ((deltaA_le_index_min hne2).trans_lt
            (index_min_lt (hpδ _ (Cond.snd_mem_ords hx)) (hpδ _ (Cond.snd_mem_ords hx'))))
      · exact p.isCond.resp ε hε
  refine ⟨⟨insert δ p.c, p.q, hpstar⟩, ⟨Finset.subset_insert _ _, subset_rfl⟩, ?_⟩
  rw [Forcing.isMasterCondition_iff]
  rintro _ ⟨i, hi, rfl⟩ r hr
  -- setup: `r' ≤ r` in `D_i`, `r° = (c_{r'} ∩ δ, q⁻)`
  obtain ⟨r', hr'r, hr'D⟩ := Forcing.isDense_iff.mp (hdense i) r
  have hδr' : δ ∈ r'.c := hr'r.1 (hr.1 (Finset.mem_insert_self δ p.c))
  have hR1δ := (r'.isCond.resp δ hδr').1
  set r0 : Cond 𝔡 := ⟨r'.c.filter (· < δ), r'.q.filter (fun x ↦ 𝔡.ιA x.1 < δ),
    r'.isCond.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩ with hr0def
  have hr0Z : Sum.inr r0 ∈ Z := inr_mem_of_ords_lt hZ (by
    intro ζ hζ
    rcases Cond.mem_ords.mp hζ with h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp hx).2
    · exact (hR1δ x (Finset.mem_filter.mp hx).1).mp (Finset.mem_filter.mp hx).2)
  have hr'r0 : r' ≤ r0 := ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  -- the choice of `γ*`
  set FA : Finset Omega1.{u} :=
    ((r'.q ×ˢ r'.q).image fun pp ↦ deltaA 𝔡.ιA pp.1.1 pp.2.1).filter (· < δ) with hFA
  set FD : Finset Omega1.{u} :=
    ((r'.q ×ˢ r'.q).image fun pp ↦ deltaA 𝔡.ιD pp.1.2 pp.2.2).filter (· < δ) with hFD
  set F : Finset Omega1.{u} := r'.c.filter (· < δ) ∪ FA ∪ FD with hF
  have hFlt : ∀ b ∈ F, b < δ := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact (Finset.mem_filter.mp hb).2
      · exact (Finset.mem_filter.mp hb).2
    · exact (Finset.mem_filter.mp hb).2
  have hδbot : (⊥ : Omega1.{u}) < δ :=
    bot_lt_iff_ne_bot.mpr fun h ↦ hδlim.1 (h ▸ isMin_bot)
  have hFδ : F.sup id < δ := (Finset.sup_lt_iff hδbot).mpr hFlt
  obtain ⟨γs, hγs1, hγs2⟩ : ∃ γs, F.sup id < γs ∧ γs < δ := by
    by_contra h
    push Not at h
    exact hδlim.2 (F.sup id) ⟨hFδ, fun c h1 h2 ↦ not_lt.mpr (h c h1) h2⟩
  have hFγ : ∀ b ∈ F, b < γs := fun b hb ↦ (Finset.le_sup (f := id) hb).trans_lt hγs1
  have hcF : ∀ ε ∈ r'.c, ε < δ → ε ∈ F := fun ε hε h ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hε, h⟩))
  -- the parameter `π = (i, r°, γ*, k, m, m')`
  set k := (Cond.newDom r0 r').card with hk
  set m : Fin k → ℕ := fun j ↦ 𝔡.clA γs (Cond.newX r0 k r' j) with hm
  set m' : Fin k → ℕ := fun j ↦ 𝔡.clD γs (Cond.newY r0 k r' j) with hm'
  have hS1r' : r'.c.filter (· < γs) = r0.c := by
    refine Finset.filter_congr fun ε hε ↦ ⟨fun h ↦ h.trans hγs2, fun h ↦ hFγ ε (hcF ε hε h)⟩
  have hδr'eq : r'.deltaS γs = δ := by
    refine le_antisymm (Cond.deltaS_le hδr' hγs2.le) ?_
    obtain ⟨h1, h2⟩ := Cond.deltaS_mem (s := r') ⟨δ, hδr', hγs2.le⟩
    by_contra hlt
    push Not at hlt
    exact absurd (hFγ _ (hcF _ h1 hlt)) (not_lt.mpr h2)
  have hnew : ∀ x ∈ Cond.newDom r0 r', δ ≤ 𝔡.ιA x := by
    intro x hx
    rw [Cond.newDom, Finset.mem_sdiff] at hx
    obtain ⟨y, hy, rfl⟩ := Cond.mem_dom.mp hx.1
    by_contra hlt
    push Not at hlt
    exact hx.2 (Cond.mem_dom.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩, rfl⟩)
  have hr'cand : r' ∈ candSet (Dfam i) r0 γs k m m' :=
    ⟨⟨hr'D, hr'r0⟩, ⟨hS1r', δ, hδr', hγs2.le⟩,
      ⟨hk.symm, fun x hx ↦ by rw [hδr'eq]; exact hnew x hx⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  -- maximality of `𝒜(π)` gives `s ∈ 𝒜(π) ⊆ M_Z` with `s ⋈ r'`
  have hr'notin : r' ∉ maxClique (Dfam i) r0 γs k m m' := fun h ↦
    lt_irrefl δ (ords_lt_of_inr_mem hZ (maxClique_subset_of_skolem hZ hi hr0Z hγs2 k m m' h) δ
      (Cond.c_subset_ords r' hδr'))
  obtain ⟨s, hs𝒜, hsperp⟩ := exists_not_perp_of_not_mem hr'cand hr'notin
  have hsZ : Sum.inr s ∈ Z := maxClique_subset_of_skolem hZ hi hr0Z hγs2 k m m' hs𝒜
  obtain ⟨⟨hsD, hsr0⟩, ⟨hS1s, hS1s'⟩, ⟨hcards, -⟩, hS3s⟩ := maxClique_subset hs𝒜
  have hsδ := ords_lt_of_inr_mem hZ hsZ
  have hδs := Cond.deltaS_mem hS1s'
  have hδsδ : s.deltaS γs < δ := hsδ _ (Cond.c_subset_ords s hδs.1)
  have hbow : Bowtie r0 γs k s r' := by
    by_contra hnb
    exact hsperp (Or.inr ⟨by rw [hδr'eq]; exact hδsδ, hnb⟩)
  -- the partners for Lemma AL
  have hpart : ∀ x ∈ s.q, x ∉ r'.q → ∃ x' ∈ r'.q, δ ≤ 𝔡.ιA x'.1 ∧
      γs ≤ deltaA 𝔡.ιA x.1 x'.1 ∧ deltaA 𝔡.ιA x.1 x'.1 < s.deltaS γs ∧
      γs ≤ deltaA 𝔡.ιD x.2 x'.2 ∧ deltaA 𝔡.ιD x.2 x'.2 < s.deltaS γs ∧
      (x.1 < x'.1 ↔ x.2 < x'.2) := by
    intro x hx hxr'
    have hxnew : x.1 ∈ Cond.newDom r0 s := by
      rw [Cond.newDom, Finset.mem_sdiff]
      refine ⟨Cond.fst_mem_dom hx, fun h ↦ ?_⟩
      obtain ⟨y, hy, hyx⟩ := Cond.mem_dom.mp h
      have hyx' : y = x := s.isCond.eq_of_fst_eq (hsr0.2 hy) hx hyx
      exact hxr' (hr'r0.2 (hyx' ▸ hy))
    obtain ⟨j, hj⟩ := Cond.exists_newX_eq hcards hxnew
    have hx2 : x.2 = Cond.newY r0 k s j := by rw [Cond.newY, hj, Cond.val_eq hx]
    have hmem := Cond.mk_newY_mem (r0 := r0) (s := r') (k := k) hk.symm j
    refine ⟨_, hmem, ?_⟩
    have hδx' : δ ≤ 𝔡.ιA (Cond.newX r0 k r' j) := hnew _ (Cond.newX_mem hk.symm j)
    have hδy' : δ ≤ 𝔡.ιD (Cond.newY r0 k r' j) :=
      not_lt.mp fun h ↦ absurd ((hR1δ _ hmem).mpr h) (not_lt.mpr hδx')
    have hxδ := hsδ _ (Cond.fst_mem_ords hx)
    have hyδ := hsδ _ (Cond.snd_mem_ords hx)
    have hne1 : x.1 ≠ Cond.newX r0 k r' j := fun h ↦ absurd (h ▸ hxδ) (not_lt.mpr hδx')
    have hne2 : x.2 ≠ Cond.newY r0 k r' j := fun h ↦ absurd (h ▸ hyδ) (not_lt.mpr hδy')
    obtain ⟨hb1, hb2, hb3⟩ := hbow j
    have hsimA : Sim 𝔡.ιA γs x.1 (Cond.newX r0 k r' j) := by
      rw [← hj]
      exact (𝔡.clA_eq_iff γs _ _).mp (hS3s j).1
    have hsimD : Sim 𝔡.ιD γs x.2 (Cond.newY r0 k r' j) := by
      rw [hx2]
      exact (𝔡.clD_eq_iff γs _ _).mp (hS3s j).2
    refine ⟨hδx', (sim_iff hne1).mp hsimA, by rw [← hj]; exact hb1, (sim_iff hne2).mp hsimD,
      by rw [hx2]; exact hb2, by rw [← hj, hx2]; exact hb3⟩
  -- Lemma AL
  have hAL := isCond_union_of_amalgamation (W := 𝔡.W) (γs := γs) r'.isCond s.isCond hδsδ hδr'
    (fun ε hε hεδ ↦ ⟨hFγ ε (hcF ε hε hεδ), hsr0.1 (Finset.mem_filter.mpr ⟨hε, hεδ⟩)⟩)
    (fun ε hε hεγ ↦ by
      have h : ε ∈ r0.c := by
        rw [← hS1s]
        exact Finset.mem_filter.mpr ⟨hε, hεγ⟩
      exact (Finset.mem_filter.mp h).1)
    (fun ε hε hγε ↦ ⟨Cond.deltaS_le hε hγε, hsδ ε (Cond.c_subset_ords s hε)⟩)
    (fun x hx hxδ ↦ hsr0.2 (Finset.mem_filter.mpr ⟨hx, hxδ⟩))
    (fun x hx ↦ ⟨hsδ _ (Cond.fst_mem_ords hx), hsδ _ (Cond.snd_mem_ords hx)⟩)
    hpart
    (fun x hx x' hx' _ h ↦ hFγ _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩,
        rfl⟩, h⟩))))
    (fun x hx x' hx' _ h ↦ hFγ _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩,
        rfl⟩, h⟩)))
  refine ⟨s, ⟨hsD, hsZ⟩, ⟨s.c ∪ r'.c, s.q ∪ r'.q, hAL⟩, ?_, ?_⟩
  · exact le_trans (b := r') ⟨Finset.subset_union_right, Finset.subset_union_right⟩ hr'r
  · exact ⟨Finset.subset_union_left, Finset.subset_union_left⟩

/-- **`IsProper P`** (G2 §3.6.4, Theorem 3.6): assuming `(H*)(A, D)`, the poset `P` is proper, with
the club `skolemClosedSet h` of G2 §3.6.3 for every family of dense sets. -/
theorem isProper (hA : Order.IsAronszajnLine A) (hD : Order.IsAronszajnLine D) (hH : HStar A D)
    (𝔡 : Data A D) : Forcing.IsProper (Cond 𝔡) :=
  ⟨fun _ Dfam hdense _ ↦ ⟨skolemClosedSet (skolem hA hD hH Dfam), isClub_skolemClosedSet _,
    fun _ hZ p hp ↦ exists_master hA hD hH Dfam hdense hZ p hp⟩⟩

end Master

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
