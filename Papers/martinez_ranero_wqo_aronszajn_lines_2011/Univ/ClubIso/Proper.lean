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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Amalgam

/-!
# G1a Lemma 7: `P(S, T, C₀)` is proper

G1a Step 7. Properness is PaperLib's combinatorial notion (D2): for
every family of dense sets `D : I → Set P` the club `skolemClosedSet h` of (D3), for the Skolem
operation `h = skolemOp` below, consists of countable `Z ⊆ I ⊕ P` such that every `p` with
`inr p ∈ Z` has a `(Z_P, {D(i) : i ∈ Z_I})`-master extension, namely `p⁺δ` with `δ = sup L`.

* `up p = p⁺γ` with `γ = nextE C₀ (sup x_p)`, the least element of `C₀` above every element of
  `x_p` (for `x_p = ∅` it is `nextE C₀ 0 = min C₀`, as `0 ∉ C₀`).
* Parameters `π = (r₀, α, Q) : Param S T C₀`, where `Q` is a finite set of quadruples
  `(σ(k), τ(k), c(k), d(k))`. The witness set `Phi gS gT D π` is `Φ(i, π)` of the proof with (Φ4)
  in the weaker form actually used in Claim 7.3 ((C5)): the quadruple
  `(t ↾ α, f_s(t) ↾ α, g_S(t), g_T(f_s(t)))` of every `t ∈ dom f_s ∩ S_{β_s}` lies in `Q`.
* `Par p` (countable, `countable_Par`), `witness`, `skolemOp`; Claims 7.1 (`isLUB_levZ`,
  `deltaZ_mem`, `lt_deltaZ`), 7.2 (`inr_witness_mem_of_lt`) and 7.3 (inside `exists_master`).
* `isProper`: **G1a Lemma 7**.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set Set.CountableSubset

variable {β β' : Type}

namespace ClubIsoCond

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C₀ : Set Omega1.{u}}

/-! ### Raising the top -/

/-- The least element of `C₀` above every element of `x_p` (Step 7 set-up). -/
noncomputable def upLevel (p : ClubIsoCond S T C₀) : Omega1.{u} :=
  nextE C₀ (p.lev.sup id)

theorem upLevel_mem (hC₀ : IsCofinal C₀) (p : ClubIsoCond S T C₀) : p.upLevel ∈ C₀ :=
  nextE_mem hC₀ _

theorem lt_upLevel (hC₀ : IsCofinal C₀) (p : ClubIsoCond S T C₀) {ζ : Omega1.{u}}
    (hζ : ζ ∈ p.lev) : ζ < p.upLevel :=
  (Finset.le_sup (f := id) hζ).trans_lt (lt_nextE hC₀ _)

/-- `up(p) = p⁺γ`, `γ = upLevel p` (Step 7 set-up; Lemma 4(e)). -/
noncomputable def up (hC₀ : IsCofinal C₀) (p : ClubIsoCond S T C₀) : ClubIsoCond S T C₀ :=
  p.addTop p.upLevel (p.upLevel_mem hC₀) fun _ hζ ↦ p.lt_upLevel hC₀ hζ

theorem upLevel_mem_up (hC₀ : IsCofinal C₀) (p : ClubIsoCond S T C₀) :
    p.upLevel ∈ (p.up hC₀).lev :=
  Finset.mem_insert_self _ _

/-! ### Parameters, witness sets, Skolem operation -/

/-- Parameters `π = (r₀, α, Q)` (Step 7). `Q` is a finite set of quadruples
`(σ(k), τ(k), c(k), d(k)) ∈ S_α × T_α × ω × ω`. -/
abbrev Param (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u}) : Type u :=
  ClubIsoCond S T C₀ × Omega1.{u} × Finset (Node.{u} β × Node.{u} β' × ℕ × ℕ)

/-- The quadruple of a pair `e ∈ f_s` at a level `α`. -/
noncomputable def quad (gS : Node.{u} β → ℕ) (gT : Node.{u} β' → ℕ) (α : Omega1.{u})
    (e : Node.{u} β × Node.{u} β') : Node.{u} β × Node.{u} β' × ℕ × ℕ :=
  (e.1.trunc α, e.2.trunc α, gS e.1, gT e.2)

/-- The witness set `Φ(i, π)` of Step 7 for `D = D(i)`:
(Φ1) `s ∈ D`; (Φ2) `x_s \ α ≠ ∅` and `x_s ∩ α = x_{r₀}`; (Φ3) `f_s ↾ {len < α} = f_{r₀}`;
(Φ4, as used) every `t ∈ dom f_s` of length `β_s = min (x_s \ α)` has its quadruple in `Q`. -/
def Phi (gS : Node.{u} β → ℕ) (gT : Node.{u} β' → ℕ) (D : Set (ClubIsoCond S T C₀))
    (π : Param S T C₀) : Set (ClubIsoCond S T C₀) :=
  {s | s ∈ D ∧ (∃ ζ ∈ s.lev, π.2.1 ≤ ζ) ∧ (∀ ζ, ζ ∈ s.lev ∧ ζ < π.2.1 ↔ ζ ∈ π.1.lev) ∧
    (∀ e, e ∈ s.graph ∧ e.1.len < π.2.1 ↔ e ∈ π.1.graph) ∧
    ∀ e ∈ s.graph, π.2.1 ≤ e.1.len → (∀ ζ ∈ s.lev, π.2.1 ≤ ζ → e.1.len ≤ ζ) →
      quad gS gT π.2.1 e ∈ π.2.2}

/-- The Skolem witness `W(i, π)`: an element of `Φ(i, π)` if there is one, else `r₀`. -/
noncomputable def witness (gS : Node.{u} β → ℕ) (gT : Node.{u} β' → ℕ)
    (D : Set (ClubIsoCond S T C₀)) (π : Param S T C₀) : ClubIsoCond S T C₀ :=
  open Classical in
  if h : (Phi gS gT D π).Nonempty then h.some else π.1

theorem witness_mem {gS : Node.{u} β → ℕ} {gT : Node.{u} β' → ℕ} {D : Set (ClubIsoCond S T C₀)}
    {π : Param S T C₀} (h : (Phi gS gT D π).Nonempty) : witness gS gT D π ∈ Phi gS gT D π := by
  unfold witness
  split_ifs
  exact h.some_mem

/-- `Par(p)`: the parameters with `α ≤ max x_p` (Step 7). -/
def Par (p : ClubIsoCond S T C₀) : Set (Param S T C₀) :=
  {π | (∃ γ ∈ p.lev, π.2.1 ≤ γ) ∧ (∀ ζ ∈ π.1.lev, ζ < π.2.1) ∧
    ∀ q ∈ π.2.2, q.1 ∈ level S π.2.1 ∧ q.2.1 ∈ level T π.2.1}

/-- `Par(p)` is countable (Step 7; Lemma 4(f)). -/
theorem countable_Par (hS : ∀ α, (level S α).Countable) (hT : ∀ α, (level T α).Countable)
    (p : ClubIsoCond S T C₀) : (Par p).Countable := by
  have hsub : Par p ⊆ ⋃ γ ∈ (p.lev : Set Omega1.{u}), ⋃ α ∈ Iic γ,
      {r₀ : ClubIsoCond S T C₀ | ∀ ζ ∈ r₀.lev, ζ < α} ×ˢ ({α} ×ˢ
        {Q : Finset (Node.{u} β × Node.{u} β' × ℕ × ℕ) |
          (Q : Set (Node.{u} β × Node.{u} β' × ℕ × ℕ)) ⊆
            level S α ×ˢ (level T α ×ˢ (univ : Set (ℕ × ℕ)))}) := by
    rintro ⟨r₀, α, Q⟩ ⟨⟨γ, hγ, hαγ⟩, hr₀, hQ⟩
    refine mem_iUnion₂.mpr ⟨γ, hγ, mem_iUnion₂.mpr ⟨α, hαγ, hr₀, rfl, fun q hq ↦ ?_⟩⟩
    exact ⟨(hQ q hq).1, (hQ q hq).2, mem_univ _⟩
  refine Countable.mono hsub ?_
  refine p.lev.countable_toSet.biUnion fun γ _ ↦ (Omega1.countable_Iic γ).biUnion fun α _ ↦ ?_
  exact (countable_lev_lt hS hT α).prod ((countable_singleton α).prod
    (countable_setOf_finset_subset ((hS α).prod ((hT α).prod countable_univ))))

variable {I : Type u}

/-- The Skolem operation `h : List (I ⊕ P) → [I ⊕ P]^{≤ω}` of Step 7:
`h([inr p]) = {inr up(p)}`, `h([inl i, inr p]) = {inr W(i, π) : π ∈ Par(p)}`, `h(u) = ∅` else. -/
noncomputable def skolemOp (hS : ∀ α, (level S α).Countable) (hT : ∀ α, (level T α).Countable)
    (hC₀ : IsCofinal C₀) (gS : Node.{u} β → ℕ) (gT : Node.{u} β' → ℕ)
    (Dfam : I → Set (ClubIsoCond S T C₀)) :
    List (I ⊕ ClubIsoCond S T C₀) → Set.CountableSubset (I ⊕ ClubIsoCond S T C₀)
  | [Sum.inr p] => ⟨{Sum.inr (p.up hC₀)}, countable_singleton _⟩
  | [Sum.inl i, Sum.inr p] =>
      ⟨Sum.inr '' (witness gS gT (Dfam i) '' Par p), ((countable_Par hS hT p).image _).image _⟩
  | _ => ⊥

/-! ### Closure facts (Claims 7.1 and 7.2) -/

section Claims

variable {hS : ∀ α, (level S α).Countable} {hT : ∀ α, (level T α).Countable}
  {hC₀ : IsCofinal C₀} {gS : Node.{u} β → ℕ} {gT : Node.{u} β' → ℕ}
  {Dfam : I → Set (ClubIsoCond S T C₀)} {Z : Set.CountableSubset (I ⊕ ClubIsoCond S T C₀)}

theorem inr_up_mem (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam))
    {p : ClubIsoCond S T C₀} (hp : Sum.inr p ∈ Z) : Sum.inr (p.up hC₀) ∈ Z :=
  (mem_skolemClosedSet_iff.mp hZ [Sum.inr p] fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hp)
    (mem_singleton _)

theorem inr_witness_mem (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam)) {i : I}
    (hi : Sum.inl i ∈ Z) {p : ClubIsoCond S T C₀} (hp : Sum.inr p ∈ Z) {π : Param S T C₀}
    (hπ : π ∈ Par p) : Sum.inr (witness gS gT (Dfam i) π) ∈ Z := by
  refine (mem_skolemClosedSet_iff.mp hZ [Sum.inl i, Sum.inr p] fun x hx ↦ ?_)
    (mem_image_of_mem _ (mem_image_of_mem _ hπ))
  rcases List.mem_pair.mp hx with rfl | rfl
  · exact hi
  · exact hp

/-- `L = ⋃ {x_p : p ∈ Z_P}` (Step 7). -/
def levZ (Z : Set (I ⊕ ClubIsoCond S T C₀)) : Set Omega1.{u} :=
  {ζ | ∃ p, Sum.inr p ∈ Z ∧ ζ ∈ p.lev}

theorem countable_levZ {Z : Set (I ⊕ ClubIsoCond S T C₀)} (hZ : Z.Countable) :
    (levZ Z).Countable := by
  have h : levZ Z = ⋃ p ∈ Sum.inr ⁻¹' Z, (p.lev : Set Omega1.{u}) := by
    ext ζ
    simp [levZ]
  rw [h]
  exact (hZ.preimage Sum.inr_injective).biUnion fun p _ ↦ p.lev.countable_toSet

theorem levZ_subset (Z : Set (I ⊕ ClubIsoCond S T C₀)) : levZ Z ⊆ C₀ := by
  rintro ζ ⟨p, -, hζ⟩
  exact p.lev_sub ζ hζ

/-- Claim 7.1: `L` has no maximum. -/
theorem exists_gt_mem_levZ (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam))
    {ζ : Omega1.{u}} (hζ : ζ ∈ levZ (Z : Set (I ⊕ ClubIsoCond S T C₀))) :
    ∃ ζ' ∈ levZ (Z : Set (I ⊕ ClubIsoCond S T C₀)), ζ < ζ' := by
  obtain ⟨p, hp, hζp⟩ := hζ
  exact ⟨p.upLevel, ⟨p.up hC₀, inr_up_mem hZ hp, p.upLevel_mem_up hC₀⟩, p.lt_upLevel hC₀ hζp⟩

/-- `δ = sup L` (Step 7). -/
noncomputable def deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)) : Omega1.{u} :=
  sSup (levZ Z)

/-- Claim 7.1: `L` is nonempty and `δ` is its least upper bound. -/
theorem isLUB_levZ (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam))
    {p₀ : ClubIsoCond S T C₀} (hp₀ : Sum.inr p₀ ∈ Z) :
    (levZ (Z : Set (I ⊕ ClubIsoCond S T C₀))).Nonempty ∧
      IsLUB (levZ (Z : Set (I ⊕ ClubIsoCond S T C₀))) (deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)))
      := by
  have hne : (levZ (Z : Set (I ⊕ ClubIsoCond S T C₀))).Nonempty :=
    ⟨p₀.upLevel, p₀.up hC₀, inr_up_mem hZ hp₀, p₀.upLevel_mem_up hC₀⟩
  exact ⟨hne, isLUB_csSup hne (Omega1.bddAbove_of_countable (countable_levZ Z.countable_coe))⟩

/-- Claim 7.1: every level of a condition in `Z_P` is below `δ`. -/
theorem lt_deltaZ (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam))
    {p : ClubIsoCond S T C₀} (hp : Sum.inr p ∈ Z) {ζ : Omega1.{u}} (hζ : ζ ∈ p.lev) :
    ζ < deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)) := by
  obtain ⟨ζ', hζ', hlt⟩ := exists_gt_mem_levZ hZ ⟨p, hp, hζ⟩
  exact hlt.trans_le ((isLUB_levZ hZ hp).2.1 hζ')

/-- Claim 7.1: `δ ∈ C₀`. -/
theorem deltaZ_mem (hC₀c : DirSupClosed C₀)
    (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam)) {p₀ : ClubIsoCond S T C₀}
    (hp₀ : Sum.inr p₀ ∈ Z) : deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)) ∈ C₀ :=
  hC₀c (levZ_subset _) (isLUB_levZ hZ hp₀).1 (DirectedOn.of_linearOrder _) (isLUB_levZ hZ hp₀).2

/-- Claim 7.2: if `inl i ∈ Z` and `π` is a parameter with `α < δ`, then `W(i, π) ∈ Z_P`. -/
theorem inr_witness_mem_of_lt (hZ : Z ∈ skolemClosedSet (skolemOp hS hT hC₀ gS gT Dfam))
    {p₀ : ClubIsoCond S T C₀} (hp₀ : Sum.inr p₀ ∈ Z) {i : I} (hi : Sum.inl i ∈ Z)
    {π : Param S T C₀} (hα : π.2.1 < deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)))
    (hr₀ : ∀ ζ ∈ π.1.lev, ζ < π.2.1)
    (hQ : ∀ q ∈ π.2.2, q.1 ∈ level S π.2.1 ∧ q.2.1 ∈ level T π.2.1) :
    Sum.inr (witness gS gT (Dfam i) π) ∈ Z := by
  obtain ⟨γ, ⟨p, hp, hγ⟩, hαγ⟩ := exists_lt_of_lt_csSup (isLUB_levZ hZ hp₀).1 hα
  exact inr_witness_mem hZ hi hp ⟨⟨γ, hγ, hαγ.le⟩, hr₀, hQ⟩

end Claims

/-! ### The master condition (Claim 7.3) and Lemma 7 -/

/-- **Claim 7.3** and the master condition of Step 7: for `Z` closed under `skolemOp` and
`inr p ∈ Z`, the condition `p⁺δ` (`δ = sup L`) extends `p` and is
`(Z_P, {D(i) : i ∈ Z_I})`-master. -/
theorem exists_master (hS : IsATree S) (hT : IsATree T) (hC₀ : IsClub C₀)
    (hC₀lim : ∀ γ ∈ C₀, IsSuccLimit γ) {gS : Node.{u} β → ℕ} {gT : Node.{u} β' → ℕ}
    (hgS : ∀ s ∈ S, ∀ t ∈ S, s < t → gS s ≠ gS t) (hgT : ∀ s ∈ T, ∀ t ∈ T, s < t → gT s ≠ gT t)
    (Dfam : I → Set (ClubIsoCond S T C₀)) (hdense : ∀ i, Forcing.IsDense (Dfam i))
    {Z : Set.CountableSubset (I ⊕ ClubIsoCond S T C₀)}
    (hZ : Z ∈ skolemClosedSet (skolemOp hS.countable_level hT.countable_level hC₀.isCofinal gS gT
      Dfam))
    (p : ClubIsoCond S T C₀) (hp : Sum.inr p ∈ Z) :
    ∃ q ≤ p, Forcing.IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ ClubIsoCond S T C₀)))
      {Dfam i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ ClubIsoCond S T C₀))} q := by
  classical
  set δ := deltaZ (Z : Set (I ⊕ ClubIsoCond S T C₀)) with hδdef
  have hδC₀ : δ ∈ C₀ := deltaZ_mem hC₀.dirSupClosed hZ hp
  have hδlim : IsSuccLimit δ := hC₀lim δ hδC₀
  -- the master condition `q = p⁺δ`
  refine ⟨p.addTop δ hδC₀ fun ζ hζ ↦ lt_deltaZ hZ hp hζ, p.addTop_le _ _, ?_⟩
  rw [Forcing.isMasterCondition_iff]
  rintro _ ⟨i, hi, rfl⟩ r hr
  obtain ⟨r', hr'r, hr'D⟩ := Forcing.isDense_iff.mp (hdense i) r
  have hδy : δ ∈ r'.lev :=
    (lev_subset_of_le (hr'r.trans hr)) (Finset.mem_insert_self _ _)
  -- `A = dom h' ∩ S_δ`, as pairs
  set A := r'.graph.filter (fun a ↦ a.1.len = δ) with hAdef
  have hA : ∀ a, a ∈ A ↔ a ∈ r'.graph ∧ a.1.len = δ := fun a ↦ Finset.mem_filter
  -- the choice of `α`
  obtain ⟨ζ₁, hζ₁δ, hζ₁⟩ := Node.exists_trunc_injOn hδlim (A.image Prod.fst) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ((hA a).mp ha).2)
  obtain ⟨ζ₂, hζ₂δ, hζ₂⟩ := Node.exists_trunc_injOn hδlim (A.image Prod.snd) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, haδ⟩ := (hA a).mp ha
    rw [r'.len_snd ha, haδ])
  set ζ₀ := (r'.lev.filter (· < δ)).sup id with hζ₀def
  have hζ₀δ : ζ₀ < δ := by
    rcases (r'.lev.filter (· < δ)).eq_empty_or_nonempty with h | h
    · rw [hζ₀def, h, Finset.sup_empty]
      exact bot_lt_iff_ne_bot.mpr fun h' ↦ hδlim.not_isMin (h' ▸ isMin_bot)
    · obtain ⟨ζ, hζ, hζeq⟩ := Finset.exists_mem_eq_sup _ h id
      rw [hζ₀def, hζeq]
      exact (Finset.mem_filter.mp hζ).2
  set α := succ (max ζ₀ (max ζ₁ ζ₂)) with hαdef
  have hαδ : α < δ := hδlim.succ_lt (max_lt hζ₀δ (max_lt hζ₁δ hζ₂δ))
  have hα1 : ∀ ζ ∈ r'.lev, ζ < δ → ζ < α := by
    intro ζ hζ hζδ
    refine lt_succ_of_le (le_max_of_le_left ?_)
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hζ, hζδ⟩)
  have hζ₁α : ζ₁ ≤ α := (le_max_left _ _).trans ((le_max_right _ _).trans (le_succ _))
  have hζ₂α : ζ₂ ≤ α := (le_max_right _ _).trans ((le_max_right _ _).trans (le_succ _))
  have hα2S : ∀ a ∈ A, ∀ a' ∈ A, a.1.trunc α = a'.1.trunc α → a.1 = a'.1 :=
    fun a ha a' ha' h ↦ hζ₁ α hζ₁α _ (Finset.mem_image_of_mem _ ha) _
      (Finset.mem_image_of_mem _ ha') h
  have hα2T : ∀ a ∈ A, ∀ a' ∈ A, a.2.trunc α = a'.2.trunc α → a.2 = a'.2 :=
    fun a ha a' ha' h ↦ hζ₂ α hζ₂α _ (Finset.mem_image_of_mem _ ha) _
      (Finset.mem_image_of_mem _ ha') h
  -- the parameter `π`
  set r₀ := r'.restrictBelow δ with hr₀def
  set π : Param S T C₀ := (r₀, α, A.image (quad gS gT α)) with hπdef
  -- `r' ∈ Φ(i, π)`
  have hr'Phi : r' ∈ Phi gS gT (Dfam i) π := by
    refine ⟨hr'D, ⟨δ, hδy, hαδ.le⟩, fun ζ ↦ ?_, fun e ↦ ?_, fun e he hαe hmin ↦ ?_⟩
    · change ζ ∈ r'.lev ∧ ζ < α ↔ ζ ∈ (r'.restrictBelow δ).lev
      rw [mem_lev_restrictBelow]
      exact ⟨fun h ↦ ⟨h.1, h.2.trans hαδ⟩, fun h ↦ ⟨h.1, hα1 ζ h.1 h.2⟩⟩
    · change e ∈ r'.graph ∧ e.1.len < α ↔ e ∈ (r'.restrictBelow δ).graph
      rw [mem_graph_restrictBelow]
      exact ⟨fun h ↦ ⟨h.1, h.2.trans hαδ⟩, fun h ↦ ⟨h.1, hα1 _ (r'.len_mem h.1) h.2⟩⟩
    · change quad gS gT α e ∈ A.image (quad gS gT α)
      refine Finset.mem_image_of_mem _ ((hA e).mpr ⟨he, ?_⟩)
      refine le_antisymm (hmin δ hδy hαδ.le) ?_
      by_contra hlt
      exact absurd (hα1 _ (r'.len_mem he) (not_le.mp hlt)) (not_lt.mpr hαe)
  -- `s = W(i, π) ∈ Φ(i, π) ∩ Z_P`
  set s := witness gS gT (Dfam i) π with hsdef
  have hsPhi : s ∈ Phi gS gT (Dfam i) π := witness_mem ⟨r', hr'Phi⟩
  have hsZ : Sum.inr s ∈ Z := by
    refine inr_witness_mem_of_lt hZ hp hi hαδ (fun ζ hζ ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨hζ, hζδ⟩ := (mem_lev_restrictBelow _).mp hζ
      exact hα1 ζ hζ hζδ
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨ha, haδ⟩ := (hA a).mp ha
      have hαa : α ≤ a.1.len := haδ ▸ hαδ.le
      exact ⟨⟨hS.trunc_mem (r'.fst_mem ha) α, Node.len_trunc_of_le hαa⟩,
        ⟨hT.trunc_mem (r'.snd_mem ha) α, Node.len_trunc_of_le (r'.len_snd ha ▸ hαa)⟩⟩
  obtain ⟨hsD, hsα, hsx, hsf, hsQ⟩ := hsPhi
  -- `β = β_s = min (x_s \ α)`
  have hsne : (s.lev.filter (α ≤ ·)).Nonempty := by
    obtain ⟨ζ, hζ, hαζ⟩ := hsα
    exact ⟨ζ, Finset.mem_filter.mpr ⟨hζ, hαζ⟩⟩
  set β₀ := (s.lev.filter (α ≤ ·)).min' hsne with hβ₀def
  obtain ⟨hβ₀s, hαβ₀⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hsne)
  have hβ₀min : ∀ ζ ∈ s.lev, α ≤ ζ → β₀ ≤ ζ :=
    fun ζ hζ hαζ ↦ Finset.min'_le _ ζ (Finset.mem_filter.mpr ⟨hζ, hαζ⟩)
  have hsδ : ∀ ζ ∈ s.lev, ζ < δ := fun ζ hζ ↦ lt_deltaZ hZ hsZ hζ
  have hβ₀δ : β₀ < δ := hsδ β₀ hβ₀s
  -- below `β₀` the levels of `x_s` are below `α`
  have hsβα : ∀ ζ ∈ s.lev, ζ < β₀ → ζ < α := fun ζ hζ hζβ ↦
    not_le.mp fun hαζ ↦ absurd (hβ₀min ζ hζ hαζ) (not_le.mpr hζβ)
  -- Lemma 6 for `s` at `β₀` and `r'` at `δ`
  obtain ⟨k, hks, hkr', -⟩ := exists_amalgam hS.isLowerSet hT.isLowerSet s r' hβ₀δ hβ₀s hδy hsδ
    (fun ζ ↦ by
      constructor
      · rintro ⟨hζ, hζβ⟩
        have := (hsx ζ).mp ⟨hζ, hsβα ζ hζ hζβ⟩
        exact (mem_lev_restrictBelow _).mp this
      · intro h
        have := (hsx ζ).mpr ((mem_lev_restrictBelow _).mpr h)
        exact ⟨this.1, this.2.trans_le hαβ₀⟩)
    (fun e ↦ by
      constructor
      · rintro ⟨he, heβ⟩
        have := (hsf e).mp ⟨he, hsβα _ (s.len_mem he) heβ⟩
        exact (mem_graph_restrictBelow _).mp this
      · intro h
        have := (hsf e).mpr ((mem_graph_restrictBelow _).mpr h)
        exact ⟨this.1, this.2.trans_le hαβ₀⟩)
    (fun a ha a' ha' haδ ha'δ h ↦ hα2S a ((hA a).mpr ⟨ha, haδ⟩) a' ((hA a').mpr ⟨ha', ha'δ⟩) (by
      rw [← Node.trunc_trunc_of_le a.1 hαβ₀, h, Node.trunc_trunc_of_le a'.1 hαβ₀]))
    (fun a ha a' ha' haδ ha'δ h ↦ hα2T a ((hA a).mpr ⟨ha, haδ⟩) a' ((hA a').mpr ⟨ha', ha'δ⟩) (by
      rw [← Node.trunc_trunc_of_le a.2 hαβ₀, h, Node.trunc_trunc_of_le a'.2 hαβ₀]))
    (fun c hc hcβ a ha haδ hca ↦ by
      obtain ⟨a'', ha'', hq⟩ := Finset.mem_image.mp
        (hsQ c hc (hcβ ▸ hαβ₀) fun ζ hζ hαζ ↦ hcβ ▸ hβ₀min ζ hζ hαζ)
      simp only [quad, Prod.mk.injEq] at hq
      obtain ⟨h1, -, h3, -⟩ := hq
      have hαc : α ≤ c.1.len := hcβ ▸ hαβ₀
      have h1' : a.1.trunc α = a''.1.trunc α := by
        rw [h1, Node.trunc_eq_trunc_of_le hca hαc]
      have haa'' := hα2S a ((hA a).mpr ⟨ha, haδ⟩) a'' ha'' h1'
      have hlt : c.1 < a.1 := lt_of_le_of_ne hca fun h ↦ by
        have := congrArg (fun t ↦ t.len) h
        rw [hcβ, haδ] at this
        exact absurd this hβ₀δ.ne
      exact hgS _ (s.fst_mem hc) _ (r'.fst_mem ha) hlt (by rw [← h3, haa'']))
    (fun c hc hcβ a ha haδ hca ↦ by
      obtain ⟨a'', ha'', hq⟩ := Finset.mem_image.mp
        (hsQ c hc (hcβ ▸ hαβ₀) fun ζ hζ hαζ ↦ hcβ ▸ hβ₀min ζ hζ hαζ)
      simp only [quad, Prod.mk.injEq] at hq
      obtain ⟨-, h2, -, h4⟩ := hq
      have hαc : α ≤ c.2.len := (s.len_snd hc).symm ▸ hcβ ▸ hαβ₀
      have h2' : a.2.trunc α = a''.2.trunc α := by
        rw [h2, Node.trunc_eq_trunc_of_le hca hαc]
      have haa'' := hα2T a ((hA a).mpr ⟨ha, haδ⟩) a'' ha'' h2'
      have hlt : c.2 < a.2 := lt_of_le_of_ne hca fun h ↦ by
        have := congrArg (fun t ↦ t.len) h
        rw [s.len_snd hc, r'.len_snd ha, hcβ, haδ] at this
        exact absurd this hβ₀δ.ne
      exact hgT _ (s.snd_mem hc) _ (r'.snd_mem ha) hlt (by rw [← h4, haa'']))
  exact ⟨s, ⟨hsD, hsZ⟩, k, hkr'.trans hr'r, hks⟩

/-- **G1a Lemma 7**: if `S`, `T` are A-trees with specializing maps, `C₀` is a club of limit
ordinals, then `P(S, T, C₀)` is proper in PaperLib's sense (D2), with the club
`skolemClosedSet (skolemOp …)` (D3). -/
theorem isProper (hS : IsATree S) (hT : IsATree T) (hC₀ : IsClub C₀)
    (hC₀lim : ∀ γ ∈ C₀, IsSuccLimit γ) {gS : Node.{u} β → ℕ} {gT : Node.{u} β' → ℕ}
    (hgS : ∀ s ∈ S, ∀ t ∈ S, s < t → gS s ≠ gS t) (hgT : ∀ s ∈ T, ∀ t ∈ T, s < t → gT s ≠ gT t) :
    Forcing.IsProper (ClubIsoCond S T C₀) :=
  ⟨fun _ Dfam hdense _ ↦ ⟨skolemClosedSet (skolemOp hS.countable_level hT.countable_level
      hC₀.isCofinal gS gT Dfam), isClub_skolemClosedSet _,
    fun _ hZ p hp ↦ exists_master hS hT hC₀ hC₀lim hgS hgT Dfam hdense hZ p hp⟩⟩

end ClubIsoCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
