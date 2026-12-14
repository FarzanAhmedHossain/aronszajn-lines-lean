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
# Corollary U3 (GF6 §3.10): closure properties of perp families, exit levels, `Ŵ`

Let `T ⊆ β^{<ω₁}` be an A-tree and `G` a family of lower sets. The corollary U3 of GF6 §3.10 is
stated for `σF = (−σF)^⊥` (GF6 U2.5); its proof uses only that `σF` is a perp family `G^⊥` with `G`
consisting of lower sets (GF6 §3.10 (ii), last bullet). So it is formalized for `perp T G`.

* (i) `biUnion_mem_perp`, `iUnion_mem_perp`: `G^⊥` is closed under countable nonempty unions.
* (ii) `cl_mem_perp`: `G^⊥` is closed under `cl`; `cl_cl`: `cl` is idempotent on lower sets;
  `isLowerSet_cl`.
* Exit levels (GF6 §3.10): for a **closed** lower `W` containing the root and `x ∉ W`,
  `exitStart W x = β₀(x) = min {β : x ↾ β ∉ W}` is a successor `succ γ` (`succ_exitLevel`), and
  `exitLevel W x = γ_W(x)`. The exit node `x ↾ γ_W(x)` lies in `W` (`trunc_exitLevel_mem`) and
  `x ↾ (γ_W(x) + 1)` does not (`trunc_succ_exitLevel_notMem`). Closedness is needed exactly to
  exclude limit `β₀` (GF6 finding 2). `exitLevel_eq_of_le`: the exit level is shared by every
  `y ≤ x` with `y ∉ W`.
* (iii) `hatW_mem_perp`: for closed `W ∈ G^⊥` and a club `E`,
  `Ŵ = W ∪ {x ∈ T ∖ W : len x ≤ next_E(γ_W(x))}` (`hatW`) is again in `G^⊥`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set

namespace Universality

variable {β : Type}

/-! ### The root -/

/-- Two nodes of length `0` are equal (both are the root). -/
theorem eq_of_len_eq_bot {s t : Node.{u} β} (hs : s.len = ⊥) (ht : t.len = ⊥) : s = t :=
  EndExtensionTree.ext (hs.trans ht.symm) fun _ hi ↦ absurd (hs ▸ hi) not_lt_bot

/-- A nonempty lower set contains every node of length `0` (GF6 §3.10, "the root is in `W`"). -/
theorem mem_of_len_eq_bot {W : Set (Node.{u} β)} (hW : IsLowerSet W) (hne : W.Nonempty)
    {t : Node.{u} β} (ht : t.len = ⊥) : t ∈ W := by
  obtain ⟨w, hw⟩ := hne
  rw [eq_of_len_eq_bot ht (Node.len_trunc_of_le (bot_le : ⊥ ≤ w.len))]
  exact hW (Node.trunc_le w ⊥) hw

/-- The nodes of `T` of length `≤ c` form a countable set. -/
theorem countable_setOf_len_le {T : Set (Node.{u} β)} (hT : IsATree T) (c : Omega1.{u}) :
    {t ∈ T | t.len ≤ c}.Countable := by
  refine (countable_setOf_len_lt hT.countable_level (succ c)).mono ?_
  intro t ht
  exact ⟨ht.1, lt_succ_iff.mpr ht.2⟩

/-! ### `cl` -/

theorem cl_mono {T U V : Set (Node.{u} β)} (h : U ⊆ V) : cl T U ⊆ cl T V := by
  rintro t (ht | ⟨htT, hlim, hall⟩)
  · exact Or.inl (h ht)
  · exact Or.inr ⟨htT, hlim, fun ν hν ↦ h (hall ν hν)⟩

/-- `cl(U)` is downward closed (GF6 §3.10 (ii)): a proper restriction of an added node lies in
`U`. -/
theorem isLowerSet_cl {T U : Set (Node.{u} β)} (hU : IsLowerSet U) : IsLowerSet (cl T U) := by
  rintro t s hst (ht | ⟨htT, hlim, hall⟩)
  · exact Or.inl (hU hst ht)
  · rcases hst.lt_or_eq with hlt | rfl
    · left
      have := hall s.len (Node.len_lt_of_lt hlt)
      rwa [Node.eq_trunc_of_le hst] at this
    · exact Or.inr ⟨htT, hlim, hall⟩

/-- `cl` is idempotent on lower sets (GF6 §3.10 (ii)): an added node has nonzero limit length, so
its successor-length restrictions are not added nodes and lie in `U`. -/
theorem cl_cl {T U : Set (Node.{u} β)} (hU : IsLowerSet U) : cl T (cl T U) = cl T U := by
  refine Subset.antisymm ?_ (subset_cl T _)
  rintro t (ht | ⟨htT, hlim, hall⟩)
  · exact ht
  · refine Or.inr ⟨htT, hlim, fun ν hν ↦ ?_⟩
    have hs : succ ν < t.len := hlim.succ_lt hν
    rcases hall (succ ν) hs with h | ⟨-, hlim', -⟩
    · exact hU (Node.trunc_mono t (le_succ ν)) h
    · rw [Node.len_trunc_of_le hs.le] at hlim'
      exact absurd hlim' (not_isSuccLimit_succ ν)

/-! ### U3 (i), (ii): countable unions and `cl` -/

/-- **U3 (i)** (GF6 §3.10): a perp family is closed under countable nonempty unions. -/
theorem biUnion_mem_perp {T : Set (Node.{u} β)} {G : Set (Set (Node.{u} β))} {ι : Type*}
    {s : Set ι} (hs : s.Countable) (hne : s.Nonempty) {U : ι → Set (Node.{u} β)}
    (hU : ∀ i ∈ s, U i ∈ perp T G) : (⋃ i ∈ s, U i) ∈ perp T G := by
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨⟨iUnion₂_subset fun i hi ↦ (hU i hi).1.1,
    isLowerSet_iUnion₂ fun i hi ↦ (hU i hi).1.2.1,
    fun hc ↦ (hU i₀ hi₀).1.2.2 (hc.mono (subset_biUnion_of_mem hi₀))⟩, fun V hV ↦ ?_⟩
  rw [iUnion₂_inter]
  exact hs.biUnion fun i hi ↦ (hU i hi).2 V hV

/-- **U3 (i)** (GF6 §3.10, §5.1 `iUnion_mem_perp`), indexed form: for a countable nonempty index
type, `⋃ i, U i ∈ G^⊥` whenever each `U i ∈ G^⊥`. -/
theorem iUnion_mem_perp {T : Set (Node.{u} β)} {G : Set (Set (Node.{u} β))} {ι : Type*}
    [Countable ι] [Nonempty ι] {U : ι → Set (Node.{u} β)} (hU : ∀ i, U i ∈ perp T G) :
    (⋃ i, U i) ∈ perp T G := by
  have h := biUnion_mem_perp countable_univ univ_nonempty fun i (_ : i ∈ univ) ↦ hU i
  rwa [biUnion_univ] at h

/-- **U3 (ii)** (GF6 §3.10): if `G` consists of lower sets, `G^⊥` is closed under `cl`. For
`V ∈ G`, the lengths in `U ∩ V` are bounded by some `b`, and an added node in `V` has all its proper
restrictions in `U ∩ V`, so its length is `≤ b`. -/
theorem cl_mem_perp {T : Set (Node.{u} β)} (hT : IsATree T) {G : Set (Set (Node.{u} β))}
    (hG : ∀ V ∈ G, IsLowerSet V) {U : Set (Node.{u} β)} (hU : U ∈ perp T G) :
    cl T U ∈ perp T G := by
  refine ⟨⟨cl_subset hU.1.1, isLowerSet_cl hU.1.2.1,
    fun hc ↦ hU.1.2.2 (hc.mono (subset_cl T U))⟩, fun V hV ↦ ?_⟩
  have hUV := hU.2 V hV
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable (hUV.image fun t ↦ t.len)
  refine (hUV.union (countable_setOf_len_le hT b)).mono ?_
  rintro t ⟨ht | ⟨htT, -, hall⟩, htV⟩
  · exact Or.inl ⟨ht, htV⟩
  · refine Or.inr ⟨htT, not_lt.mp fun hlt ↦ ?_⟩
    have h1 : t.trunc b ∈ U ∩ V := ⟨hall b hlt, hG V hV (Node.trunc_le t b) htV⟩
    have h2 := hb _ (mem_image_of_mem _ h1)
    rw [Node.len_trunc_of_le hlt.le] at h2
    exact lt_irrefl b h2

/-! ### Exit levels (GF6 §3.10) -/

/-- `β₀(x) = min {β : x ↾ β ∉ W}` (GF6 §3.10, "Exit levels"). -/
noncomputable def exitStart (W : Set (Node.{u} β)) (x : Node.{u} β) : Omega1.{u} :=
  sInf {β | x.trunc β ∉ W}

/-- The **exit level** `γ_W(x)`, the predecessor of `β₀(x)` (GF6 §3.10, §5.6). It is meaningful
when `W` is a closed lower set containing the root and `x ∉ W` (`succ_exitLevel`); otherwise its
value is never used. -/
noncomputable def exitLevel (W : Set (Node.{u} β)) (x : Node.{u} β) : Omega1.{u} :=
  Classical.epsilon fun γ ↦ succ γ = exitStart W x

section ExitLevel

variable {W : Set (Node.{u} β)} {x : Node.{u} β}

/-- `x ↾ β₀(x) ∉ W`. -/
theorem trunc_exitStart_notMem (hx : x ∉ W) : x.trunc (exitStart W x) ∉ W := by
  have hne : {β | x.trunc β ∉ W}.Nonempty := ⟨x.len, by simpa using hx⟩
  exact csInf_mem hne

/-- `β₀(x) ≤ len x`. -/
theorem exitStart_le_len (hx : x ∉ W) : exitStart W x ≤ x.len :=
  csInf_le (OrderBot.bddBelow _) (show x.trunc x.len ∉ W by simpa using hx)

/-- Below `β₀(x)` the restrictions of `x` lie in `W`. -/
theorem trunc_mem_of_lt_exitStart {γ : Omega1.{u}} (h : γ < exitStart W x) : x.trunc γ ∈ W := by
  by_contra hγ
  exact absurd (csInf_le (OrderBot.bddBelow _) hγ) (not_le.mpr h)

/-- **Exit levels** (GF6 §3.10): if `W` is closed (`cl T W ⊆ W`), contains the root of `x` and
`x ∈ T ∖ W`, then `β₀(x)` is a successor: it is not `0` (the root is in `W`) and not a nonzero
limit (closedness would put `x ↾ β₀(x)` into `W`). -/
theorem exists_succ_eq_exitStart {T : Set (Node.{u} β)} (hTl : IsLowerSet T) (hxT : x ∈ T)
    (hcl : cl T W ⊆ W) (h0 : x.trunc ⊥ ∈ W) (hx : x ∉ W) : ∃ γ, succ γ = exitStart W x := by
  have hnot := trunc_exitStart_notMem hx
  have hmin : ¬ IsMin (exitStart W x) := by
    intro h
    rw [Omega1.isMin_iff_eq_bot.mp h] at hnot
    exact hnot h0
  have hlim : ¬ IsSuccLimit (exitStart W x) := by
    intro hl
    refine hnot (hcl (mem_cl_of_isSuccLimit (hTl (Node.trunc_le x _) hxT) ?_ fun ν hν ↦ ?_))
    · rwa [Node.len_trunc_of_le (exitStart_le_len hx)]
    · rw [Node.len_trunc_of_le (exitStart_le_len hx)] at hν
      rw [Node.trunc_trunc, min_eq_right hν.le]
      exact trunc_mem_of_lt_exitStart hν
  rcases not_isSuccLimit_iff.mp hlim with h | h
  · exact absurd h hmin
  · obtain ⟨γ, hγ⟩ := not_isSuccPrelimit_iff.mp h
    exact ⟨γ, hγ.succ_eq⟩

/-- `succ γ_W(x) = β₀(x)` (GF6 §3.10). -/
theorem succ_exitLevel (h : ∃ γ, succ γ = exitStart W x) :
    succ (exitLevel W x) = exitStart W x :=
  Classical.epsilon_spec h

/-- `γ_W(x) < len x`. -/
theorem exitLevel_lt_len (h : ∃ γ, succ γ = exitStart W x) (hx : x ∉ W) :
    exitLevel W x < x.len :=
  (lt_succ _).trans_le ((succ_exitLevel h).trans_le (exitStart_le_len hx))

/-- The exit node `x ↾ γ_W(x)` lies in `W` (GF6 §3.10). -/
theorem trunc_exitLevel_mem (h : ∃ γ, succ γ = exitStart W x) : x.trunc (exitLevel W x) ∈ W :=
  trunc_mem_of_lt_exitStart ((lt_succ _).trans_eq (succ_exitLevel h))

/-- `x ↾ (γ_W(x) + 1) ∉ W` (GF6 §3.10). -/
theorem trunc_succ_exitLevel_notMem (h : ∃ γ, succ γ = exitStart W x) (hx : x ∉ W) :
    x.trunc (succ (exitLevel W x)) ∉ W := by
  rw [succ_exitLevel h]
  exact trunc_exitStart_notMem hx

/-- If `x ↾ ν ∈ W`, then `ν ≤ γ_W(x)` (for lower `W`). -/
theorem le_exitLevel_of_trunc_mem (hW : IsLowerSet W) (h : ∃ γ, succ γ = exitStart W x)
    (hx : x ∉ W) {ν : Omega1.{u}} (hν : x.trunc ν ∈ W) : ν ≤ exitLevel W x := by
  by_contra hlt
  exact trunc_succ_exitLevel_notMem h hx
    (hW (Node.trunc_mono x (succ_le_of_lt (not_le.mp hlt))) hν)

/-- `β₀` is shared along `≤` outside `W` (GF6 §3.10 (iii), first bullet; U5 (S4)): if `y ≤ x` and
`y ∉ W` for a lower set `W`, then `β₀(y) = β₀(x)`. -/
theorem exitStart_eq_of_le (hW : IsLowerSet W) {y : Node.{u} β} (hyx : y ≤ x) (hy : y ∉ W) :
    exitStart W y = exitStart W x := by
  unfold exitStart
  congr 1
  ext b
  change y.trunc b ∉ W ↔ x.trunc b ∉ W
  rcases le_or_gt b y.len with hb | hb
  · rw [Node.trunc_eq_trunc_of_le hyx hb]
  · rw [Node.trunc_of_len_le hb.le]
    refine ⟨fun _ hxb ↦ hy ?_, fun _ ↦ hy⟩
    refine hW ?_ hxb
    rw [← Node.eq_trunc_of_le hyx]
    exact Node.trunc_mono x hb.le

/-- The exit level is shared along `≤` outside `W` (GF6 §3.10 (iii); U5 (S4), U5.2 Case X). -/
theorem exitLevel_eq_of_le (hW : IsLowerSet W) {y : Node.{u} β} (hyx : y ≤ x) (hy : y ∉ W) :
    exitLevel W y = exitLevel W x := by
  unfold exitLevel
  rw [exitStart_eq_of_le hW hyx hy]

end ExitLevel

/-! ### U3 (iii): `Ŵ` -/

/-- `Ŵ = W ∪ {x ∈ T ∖ W : len x ≤ next_E(γ_W(x))}` (GF6 §3.10 (iii)). -/
def hatW (T : Set (Node.{u} β)) (E : Set Omega1.{u}) (W : Set (Node.{u} β)) :
    Set (Node.{u} β) :=
  W ∪ {x ∈ T | x ∉ W ∧ x.len ≤ nextE E (exitLevel W x)}

theorem subset_hatW (T : Set (Node.{u} β)) (E : Set Omega1.{u}) (W : Set (Node.{u} β)) :
    W ⊆ hatW T E W :=
  subset_union_left

/-- **U3 (iii)** (GF6 §3.10): let `G` consist of lower sets, `W ∈ G^⊥` closed and `E` a club.
Then `Ŵ ∈ G^⊥`. `Ŵ` is downward closed because the exit level is shared below `x` outside `W`;
for `V ∈ G`, every `x ∈ V ∩ (Ŵ ∖ W)` has its exit node in `V ∩ W` and length at most `next_E` of
the length of that exit node. -/
theorem hatW_mem_perp {T : Set (Node.{u} β)} (hT : IsATree T) {G : Set (Set (Node.{u} β))}
    (hG : ∀ V ∈ G, IsLowerSet V) {W : Set (Node.{u} β)} (hW : W ∈ perp T G)
    (hcl : cl T W ⊆ W) (E : Set Omega1.{u}) : hatW T E W ∈ perp T G := by
  have hWl : IsLowerSet W := hW.1.2.1
  have hWne : W.Nonempty := nonempty_of_not_countable hW.1.2.2
  have hsucc : ∀ x ∈ T, x ∉ W → ∃ γ, succ γ = exitStart W x := fun x hxT hx ↦
    exists_succ_eq_exitStart hT.isLowerSet hxT hcl
      (mem_of_len_eq_bot hWl hWne (Node.len_trunc_of_le bot_le)) hx
  refine ⟨⟨union_subset hW.1.1 fun x hx ↦ hx.1, ?_,
    fun hc ↦ hW.1.2.2 (hc.mono (subset_hatW T E W))⟩, fun V hV ↦ ?_⟩
  · rintro x y hyx (hx | ⟨hxT, hxW, hxlen⟩)
    · exact Or.inl (hWl hyx hx)
    · by_cases hy : y ∈ W
      · exact Or.inl hy
      · refine Or.inr ⟨hT.isLowerSet hyx hxT, hy, ?_⟩
        rw [exitLevel_eq_of_le hWl hyx hy]
        exact (Node.len_le_of_le hyx).trans hxlen
  · have hWV := hW.2 V hV
    refine (hWV.union (hWV.biUnion fun r _ ↦ countable_setOf_len_le hT (nextE E r.len))).mono ?_
    rintro x ⟨hx | ⟨hxT, hxW, hxlen⟩, hxV⟩
    · exact Or.inl ⟨hx, hxV⟩
    · right
      have hs := hsucc x hxT hxW
      have hr : x.trunc (exitLevel W x) ∈ W ∩ V :=
        ⟨trunc_exitLevel_mem hs, hG V hV (Node.trunc_le _ _) hxV⟩
      refine mem_biUnion hr ⟨hxT, ?_⟩
      rwa [Node.len_trunc_of_le (exitLevel_lt_len hs hxW).le]

end Universality

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
