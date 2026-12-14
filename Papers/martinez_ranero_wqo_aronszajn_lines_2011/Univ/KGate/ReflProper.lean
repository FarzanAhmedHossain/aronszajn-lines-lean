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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.ReflLimit
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.Lemma36

/-!
# K-gate, part 5: Proposition K3 (strong master conditions) and Corollary K3′ (K §3.7)

Transcription of PaperLib's `exists_club_strong_master` (`MappingReflectionPoset.lean`) for
`ReflCond T F τ i`, with the Skolem list of K §3.7 Step 1 / §5.3.

* Step 0 (choices in `V`): for a choice `e p a ∈ D_a` below `p` (`extCond`), `kstep e p a m x =
  step(p,a,m,x) := extCond(ext(p,{m,x}),a)`, `kQ e p a m A = Q_y(A)` (the top set of
  `step(y, c(A))`) and `H_y := gap ∘ Q_y`.
* Step 1 (the Skolem list): `gTop` (C2), `gHt` (C3), `hS` (C4), `hWS` (C5) and the club
  `kClub e hlev = C1 ∩ C2 ∩ C3 ∩ C4 ∩ C5` (`isClub_kClub`, by `IsClub.inter`).
* Step 2: the trace `M_W` (`trace W`) and the closure facts (W0) `inl_bot_mem_trace`,
  (W1) `top_le_trace`, (W2) `trace_hb`, (W3) `trace_ha`, (W4) `trace_hc`, (W5) `kstep_mem`.
* Step 3 (one fusion step; the Claim): `exists_step`. `Perp(M_W)` is decided once for the fixed
  `M_W`; in the case `¬Perp`, K2.3 (`lemma36_image`) is applied to `H_y = gap ∘ Q_y`.
* Steps 4–5 (fusion and master condition): **Proposition K3** `exists_club_strong_master_refl`.
* Step 6: **Corollary K3′** `isProper_reflCond`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset Forcing

variable {β : Type} {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}
  {τ : Omega1.{u} → ℕ → Node.{u} β} {i : ℕ} {I : Type u}

/-! ### Step 0 and the singleton codes -/

variable (T F τ i) in
/-- `sC(x) := π(sing x)` (K §1.6): a list entry `sC(x) ∈ W` stands for `x ∈ M_W`. -/
noncomputable def sC (x : KX.{u} β) : I ⊕ ReflCond T F τ i :=
  Sum.inr (sing T F τ i x)

theorem sC_injective :
    Function.Injective (sC T F τ i : KX.{u} β → I ⊕ ReflCond T F τ i) :=
  Sum.inr_injective.comp sing_injective

/-- The trace `M_W := {x ∈ X : sC(x) ∈ W}` of `W ∈ [𝒰]^{≤ω}` (K §1.6); countable since `sC` is
injective. -/
def trace (W : CountableSubset (I ⊕ ReflCond T F τ i)) : CountableSubset (KX.{u} β) :=
  ⟨{x | sC T F τ i x ∈ W}, W.countable_coe.preimage sC_injective⟩

theorem mem_trace {W : CountableSubset (I ⊕ ReflCond T F τ i)} {x : KX.{u} β} :
    x ∈ trace W ↔ sC T F τ i x ∈ W :=
  Iff.rfl

section Skolem

variable (e : ReflCond T F τ i → I → ReflCond T F τ i)

/-- `step(p, a, m, x) := extCond(ext(p, {m, x}), a)` (K §3.7 Step 0), where `e = extCond` chooses
an extension in `D_a`. -/
noncomputable def kstep (p : ReflCond T F τ i) (a : I) (m x : KX.{u} β) : ReflCond T F τ i :=
  e (ext p (CountableSubset.singleton m ⊔ CountableSubset.singleton x)) a

/-- `Q_y(A)` for `y = (p, a, m)`: the **top** set of `step(p, a, m, c(A))` (K §3.7 Step 0; the
top chain point is essential, negative control `first`, K §4.2 item 4). -/
noncomputable def kQ (p : ReflCond T F τ i) (a : I) (m : KX.{u} β) (A : Set (Node.{u} β)) :
    CountableSubset (KX.{u} β) :=
  (kstep e p a m (Sum.inr A)).ch (kstep e p a m (Sum.inr A)).top

/-- The ordinal codes below `bd(S)` for the set codes `c(S) ∈ Y` (the value of C3). -/
def htCodes (Y : Set (KX.{u} β)) : Set (KX.{u} β) :=
  {x | ∃ S α, (Sum.inr S : KX.{u} β) ∈ Y ∧ α < htBound S ∧ x = Sum.inl α}

theorem countable_htCodes {Y : Set (KX.{u} β)} (hY : Y.Countable) : (htCodes Y).Countable := by
  have hS : (Sum.inr ⁻¹' Y : Set (Set (Node.{u} β))).Countable := hY.preimage Sum.inr_injective
  refine (hS.biUnion fun S _ ↦ ((Omega1.countable_Iio (htBound S)).image
    (Sum.inl : Omega1.{u} → KX.{u} β))).mono ?_
  rintro x ⟨S, α, hSY, hα, rfl⟩
  exact mem_biUnion hSY (mem_image_of_mem _ hα)

/-- The witness codes `c(Wit_{H_y}(s))` for `y = (p, a, m)`, `m ∈ Y`, `o(α) ∈ Y'`, `s ∈ T_α` (the
first part of the value of C5). -/
def witCodes (p : ReflCond T F τ i) (a : I) (Y Y' : Set (KX.{u} β)) : Set (KX.{u} β) :=
  {x | ∃ m ∈ Y, ∃ α, (Sum.inl α : KX.{u} β) ∈ Y' ∧ ∃ s ∈ level T α,
    x = Sum.inr (wit F (fun A ↦ gap (kQ e p a m A)) s)}

theorem countable_witCodes (hlev : ∀ α, (level T α).Countable) (p : ReflCond T F τ i) (a : I)
    {Y Y' : Set (KX.{u} β)} (hY : Y.Countable) (hY' : Y'.Countable) :
    (witCodes e p a Y Y').Countable := by
  have hY'' : (Sum.inl ⁻¹' Y' : Set Omega1.{u}).Countable := hY'.preimage Sum.inl_injective
  refine (hY.biUnion fun m _ ↦ hY''.biUnion fun α _ ↦ (hlev α).image
    (fun s ↦ (Sum.inr (wit F (fun A ↦ gap (kQ e p a m A)) s) : KX.{u} β))).mono ?_
  rintro x ⟨m, hm, α, hα, s, hs, rfl⟩
  exact mem_biUnion hm (mem_biUnion hα (mem_image_of_mem _ hs))

end Skolem

/-! ### Step 1: the Skolem list (K §3.7 Step 1, §5.3) -/

/-- C2's unary map (`g2` in the template): `gTop(π r) := sC[r̂]` and `gTop(ι a) := ∅`. -/
noncomputable def gTop : I ⊕ ReflCond T F τ i → CountableSubset (I ⊕ ReflCond T F τ i)
  | Sum.inl _ => ⊥
  | Sum.inr r => ⟨sC T F τ i '' (r.ch r.top : Set (KX.{u} β)), (r.ch r.top).countable_coe.image _⟩

/-- C3's unary map: `gHt(π r) := {sC(o α) : ∃ S (c(S) ∈ r̂ ∧ α < bd(S))}` and `gHt(ι a) := ∅`. -/
noncomputable def gHt : I ⊕ ReflCond T F τ i → CountableSubset (I ⊕ ReflCond T F τ i)
  | Sum.inl _ => ⊥
  | Sum.inr r => ⟨sC T F τ i '' htCodes (r.ch r.top : Set (KX.{u} β)),
      (countable_htCodes (r.ch r.top).countable_coe).image _⟩

/-- C4's Skolem function: `h_S([π p, ι a, π r]) := {sC(c(S_{(p,a,m)})) : m ∈ r̂}`, `⊥` on every
other list. -/
noncomputable def hS (e : ReflCond T F τ i → I → ReflCond T F τ i) :
    List (I ⊕ ReflCond T F τ i) → CountableSubset (I ⊕ ReflCond T F τ i)
  | [Sum.inr p, Sum.inl a, Sum.inr r] =>
    ⟨(fun m ↦ sC T F τ i (Sum.inr (sTree T F (fun A ↦ gap (kQ e p a m A))))) ''
      (r.ch r.top : Set (KX.{u} β)), (r.ch r.top).countable_coe.image _⟩
  | _ => ⊥

/-- C5's Skolem function: `h_WS([π p, ι a, π r, π r']) := {sC(c(Wit_{(p,a,m)}(s))) : m ∈ r̂,
o(α) ∈ r̂', s ∈ T_α} ∪ {π(step(p,a,m,x)) : m ∈ r̂, x ∈ r̂'}`, `⊥` on every other list. -/
noncomputable def hWS (e : ReflCond T F τ i → I → ReflCond T F τ i)
    (hlev : ∀ α, (level T α).Countable) :
    List (I ⊕ ReflCond T F τ i) → CountableSubset (I ⊕ ReflCond T F τ i)
  | [Sum.inr p, Sum.inl a, Sum.inr r, Sum.inr r'] =>
    ⟨sC T F τ i '' witCodes e p a (r.ch r.top : Set (KX.{u} β)) (r'.ch r'.top : Set (KX.{u} β)) ∪
      (fun mx : KX.{u} β × KX.{u} β ↦ (Sum.inr (kstep e p a mx.1 mx.2) :
        I ⊕ ReflCond T F τ i)) '' ((r.ch r.top : Set (KX.{u} β)) ×ˢ (r'.ch r'.top : Set _)),
      ((countable_witCodes e hlev p a (r.ch r.top).countable_coe
        (r'.ch r'.top).countable_coe).image _).union
        (((r.ch r.top).countable_coe.prod (r'.ch r'.top).countable_coe).image _)⟩
  | _ => ⊥

/-- The club `𝒞 := C1 ∩ C2 ∩ C3 ∩ C4 ∩ C5` of K §3.7 Step 1. -/
noncomputable def kClub (e : ReflCond T F τ i → I → ReflCond T F τ i)
    (hlev : ∀ α, (level T α).Countable) :
    Set (CountableSubset (I ⊕ ReflCond T F τ i)) :=
  Set.Ici (CountableSubset.singleton (sC T F τ i (Sum.inl ⊥))) ∩ {W | ∀ z ∈ W, gTop z ≤ W} ∩
    {W | ∀ z ∈ W, gHt z ≤ W} ∩ skolemClosedSet (hS e) ∩ skolemClosedSet (hWS e hlev)

/-- `𝒞` is a club (four applications of `IsClub.inter`, as in the template). -/
theorem isClub_kClub (e : ReflCond T F τ i → I → ReflCond T F τ i)
    (hlev : ∀ α, (level T α).Countable) : CountableSubset.IsClub (kClub e hlev) :=
  ((((isClub_Ici _).inter (isClub_forall_mem _)).inter (isClub_forall_mem _)).inter
    (isClub_skolemClosedSet _)).inter (isClub_skolemClosedSet _)

/-! ### Step 2: the closure facts (W0)–(W5) (K §3.7 Step 2) -/

section Closure

variable {e : ReflCond T F τ i → I → ReflCond T F τ i} {hlev : ∀ α, (level T α).Countable}
  {W : CountableSubset (I ⊕ ReflCond T F τ i)}

/-- (W0): `o(0) ∈ M_W`, by C1. -/
theorem inl_bot_mem_trace (hW : W ∈ kClub e hlev) : (Sum.inl ⊥ : KX.{u} β) ∈ trace W :=
  mem_trace.mpr (singleton_le_iff.mp (mem_Ici.mp hW.1.1.1.1))

/-- (W1): `π(p) ∈ W → p̂ ⊆ M_W`, by C2 (`hmem_M_of_W`). -/
theorem top_le_trace (hW : W ∈ kClub e hlev) {p : ReflCond T F τ i}
    (hp : (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W) : p.ch p.top ≤ trace W :=
  fun x hx ↦ hW.1.1.1.2 (Sum.inr p) hp ⟨x, hx, rfl⟩

/-- (W2): `M_W` satisfies (M-b), by C3 at `sC(c S)`, whose top set is `{c(S)}`. -/
theorem trace_hb (hW : W ∈ kClub e hlev) :
    ∀ S, (Sum.inr S : KX.{u} β) ∈ trace W → ∀ α < htBound S, (Sum.inl α : KX.{u} β) ∈ trace W :=
  fun S hS α hα ↦ hW.1.1.2 (sC T F τ i (Sum.inr S)) hS ⟨Sum.inl α, ⟨S, α, rfl, hα, rfl⟩, rfl⟩

/-- (W3): `M_W` satisfies (M-a) for `H_y`, `y = (p, a, m)`, by C4 at `[π p, ι a, sC m]`. -/
theorem trace_ha (hW : W ∈ kClub e hlev) {p : ReflCond T F τ i} {a : I} {m : KX.{u} β}
    (hp : (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W) (ha : (Sum.inl a : I ⊕ ReflCond T F τ i) ∈ W)
    (hm : m ∈ trace W) :
    (Sum.inr (sTree T F (fun A ↦ gap (kQ e p a m A))) : KX.{u} β) ∈ trace W := by
  have hcl := hW.1.2 [Sum.inr p, Sum.inl a, sC T F τ i m] (by simp [hp, ha, hm.out])
  exact hcl ⟨m, rfl, rfl⟩

/-- (W4): `M_W` satisfies (M-c) for `H_y`, by C5 at `[π p, ι a, sC m, sC(o α)]`. -/
theorem trace_hc (hW : W ∈ kClub e hlev) {p : ReflCond T F τ i} {a : I} {m : KX.{u} β}
    (hp : (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W) (ha : (Sum.inl a : I ⊕ ReflCond T F τ i) ∈ W)
    (hm : m ∈ trace W) :
    ∀ α, (Sum.inl α : KX.{u} β) ∈ trace W → ∀ s ∈ T, s.len = α →
      (Sum.inr (wit F (fun A ↦ gap (kQ e p a m A)) s) : KX.{u} β) ∈ trace W := by
  intro α hα s hs hslen
  have hcl := hW.2 [Sum.inr p, Sum.inl a, sC T F τ i m, sC T F τ i (Sum.inl α)]
    (by simp [hp, ha, hm.out, hα.out])
  exact hcl (Or.inl ⟨_, ⟨m, rfl, α, rfl, s, ⟨hs, hslen⟩, rfl⟩, rfl⟩)

/-- (W5): `π(step(y, x)) ∈ W` for `x ∈ M_W`, by C5 at `[π p, ι a, sC m, sC x]` (the template's
`hqW`). -/
theorem kstep_mem (hW : W ∈ kClub e hlev) {p : ReflCond T F τ i} {a : I} {m x : KX.{u} β}
    (hp : (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W) (ha : (Sum.inl a : I ⊕ ReflCond T F τ i) ∈ W)
    (hm : m ∈ trace W) (hx : x ∈ trace W) :
    (Sum.inr (kstep e p a m x) : I ⊕ ReflCond T F τ i) ∈ W := by
  have hcl := hW.2 [Sum.inr p, Sum.inl a, sC T F τ i m, sC T F τ i x]
    (by simp [hp, ha, hm.out, hx.out])
  exact hcl (Or.inr ⟨(m, x), ⟨rfl, rfl⟩, rfl⟩)

end Closure

/-! ### Step 3: one fusion step (the Claim; K §3.7 Step 3) -/

/-- **The Claim of K3 Step 3** (the template's `hstep`). For `W ∈ 𝒞`, `π(p) ∈ W`,
`ι(a) ∈ W` and `m ∈ M_W` there is `q` with `π(q) ∈ W`, `q ≤ p`, `top_p < top_q`, `q ∈ D_a`,
`m ∈ q̂` and `ch_q(ξ) ∈ Σ^i(M_W)` for every `ξ ∈ (top_p, top_q]`. In the case `¬Perp(M_W)` the
witness of K2.3 for `Q_y` is put into the extension, and `P' ⊆ q̂ = Q_y(A)` uses (R1). -/
theorem exists_step (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A) (hτ : IsLevelEnum T τ)
    {D : I → Set (ReflCond T F τ i)} {e : ReflCond T F τ i → I → ReflCond T F τ i}
    (he_le : ∀ p a, e p a ≤ p) (he_mem : ∀ p a, e p a ∈ D a)
    {W : CountableSubset (I ⊕ ReflCond T F τ i)} (hW : W ∈ kClub e hT.countable_level)
    {p : ReflCond T F τ i} (hp : (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W) {a : I}
    (ha : (Sum.inl a : I ⊕ ReflCond T F τ i) ∈ W) {m : KX.{u} β} (hm : m ∈ trace W) :
    ∃ q : ReflCond T F τ i, (Sum.inr q : I ⊕ ReflCond T F τ i) ∈ W ∧ q ≤ p ∧ p.top < q.top ∧
      q ∈ D a ∧ m ∈ q.ch q.top ∧
      ∀ ξ, p.top < ξ → ξ ≤ q.top → q.ch ξ ∈ SigmaK T F τ i (trace W) := by
  have key : ∃ x ∈ trace W, ∀ ξ, p.top < ξ → ξ ≤ (kstep e p a m x).top →
      (kstep e p a m x).ch ξ ∈ SigmaK T F τ i (trace W) := by
    by_cases hP : Perp T F τ i (trace W)
    · exact ⟨m, hm, fun ξ _ _ ↦ Or.inl hP⟩
    · obtain ⟨A, -, hAM, hall⟩ := lemma36_image hT hFl hτ (kQ e p a m) (trace W)
        (trace_ha hW hp ha hm) (trace_hb hW) (trace_hc hW hp ha hm) hP
      refine ⟨Sum.inr A, hAM, fun ξ hξ1 _ ↦ hall _ ?_ ?_⟩
      · exact mem_ch_of_le_ext (he_le _ a) (Or.inr rfl) hξ1
      · exact (kstep e p a m (Sum.inr A)).ch_le_top ξ
  obtain ⟨x, hx, hrefl⟩ := key
  have hle : kstep e p a m x ≤ ext p (CountableSubset.singleton m ⊔ CountableSubset.singleton x) :=
    he_le _ a
  exact ⟨kstep e p a m x, kstep_mem hW hp ha hm hx, hle.trans (ext_le p _), top_lt_of_le_ext hle,
    he_mem _ a, mem_ch_of_le_ext hle (Or.inl rfl) (top_lt_of_le_ext hle), hrefl⟩

/-! ### Steps 4–6: fusion, master condition, properness (K §3.7) -/

/-- **Proposition K3** (strong master conditions; K §1.7, §3.7). For dense `D : I → Set 𝒫_i` there
is a club `𝒞 ⊆ [I ⊕ 𝒫_i]^{≤ω}` such that for every `W ∈ 𝒞` and every `p°` with `π(p°) ∈ W` some
`q* ≤ p°` lies below some `s ∈ D_a` with `π(s) ∈ W`, simultaneously for every `a` with
`ι(a) ∈ W`. `q*` is the limit condition `lim((p_n), M_W)` of the fusion sequence (Steps 4–5). -/
theorem exists_club_strong_master_refl (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A)
    (hτ : IsLevelEnum T τ) (D : I → Set (ReflCond T F τ i)) (hD : ∀ a, IsDense (D a)) :
    ∃ 𝒞 : Set (CountableSubset (I ⊕ ReflCond T F τ i)), CountableSubset.IsClub 𝒞 ∧
      ∀ W ∈ 𝒞, ∀ p₀ : ReflCond T F τ i, (Sum.inr p₀ : I ⊕ ReflCond T F τ i) ∈ W →
        ∃ q ≤ p₀, ∀ a, (Sum.inl a : I ⊕ ReflCond T F τ i) ∈ W →
          ∃ s ∈ D a, (Sum.inr s : I ⊕ ReflCond T F τ i) ∈ W ∧ q ≤ s := by
  choose e he_le he_mem using fun (p : ReflCond T F τ i) (a : I) ↦ isDense_iff.mp (hD a) p
  refine ⟨kClub e hT.countable_level, isClub_kClub e hT.countable_level, fun W hW p₀ hp₀W ↦ ?_⟩
  by_cases hWI : (Sum.inl ⁻¹' (W : Set (I ⊕ ReflCond T F τ i))).Nonempty
  swap
  · exact ⟨p₀, le_rfl, fun a haW ↦ (hWI ⟨a, haW⟩).elim⟩
  have : Nonempty ↥(Sum.inl ⁻¹' (W : Set (I ⊕ ReflCond T F τ i))) := hWI.to_subtype
  have : Countable ↥(Sum.inl ⁻¹' (W : Set (I ⊕ ReflCond T F τ i))) :=
    (W.countable_coe.preimage Sum.inl_injective).to_subtype
  obtain ⟨enumI, henumI⟩ := exists_surjective_nat ↥(Sum.inl ⁻¹' (W : Set (I ⊕ ReflCond T F τ i)))
  have : Nonempty ↥((trace W : CountableSubset (KX.{u} β)) : Set (KX.{u} β)) :=
    ⟨⟨_, inl_bot_mem_trace hW⟩⟩
  have : Countable ↥((trace W : CountableSubset (KX.{u} β)) : Set (KX.{u} β)) :=
    (trace W).countable_coe.to_subtype
  obtain ⟨enumM, henumM⟩ :=
    exists_surjective_nat ↥((trace W : CountableSubset (KX.{u} β)) : Set (KX.{u} β))
  have hstep : ∀ (n : ℕ) (p : ReflCond T F τ i), (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W →
      ∃ q : ReflCond T F τ i, (Sum.inr q : I ⊕ ReflCond T F τ i) ∈ W ∧ q ≤ p ∧
        p.top < q.top ∧ q ∈ D (enumI n).1 ∧ (enumM n).1 ∈ q.ch q.top ∧
        ∀ ξ, p.top < ξ → ξ ≤ q.top → q.ch ξ ∈ SigmaK T F τ i (trace W) :=
    fun n p hp ↦ exists_step hT hFl hτ he_le he_mem hW hp (enumI n).2 (enumM n).2
  -- Step 4: the fusion sequence (`stepFn`).
  let stepFn : ℕ → {p : ReflCond T F τ i // (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W} →
      {p : ReflCond T F τ i // (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W} := fun n acc ↦
    ⟨(hstep n acc.1 acc.2).choose, (hstep n acc.1 acc.2).choose_spec.1⟩
  let seq : ℕ → {p : ReflCond T F τ i // (Sum.inr p : I ⊕ ReflCond T F τ i) ∈ W} :=
    fun n ↦ Nat.rec ⟨p₀, hp₀W⟩ stepFn n
  let pseq : ℕ → ReflCond T F τ i := fun n ↦ (seq n).1
  have hspec : ∀ n, pseq (n + 1) = (hstep n (seq n).1 (seq n).2).choose := fun _ ↦ rfl
  have hdec : ∀ n, pseq (n + 1) ≤ pseq n := fun n ↦ by
    rw [hspec]; exact (hstep n (seq n).1 (seq n).2).choose_spec.2.1
  have hinc : ∀ n, (pseq n).top < (pseq (n + 1)).top := fun n ↦ by
    rw [hspec]; exact (hstep n (seq n).1 (seq n).2).choose_spec.2.2.1
  have hmemD : ∀ n, pseq (n + 1) ∈ D (enumI n).1 := fun n ↦ by
    rw [hspec]; exact (hstep n (seq n).1 (seq n).2).choose_spec.2.2.2.1
  have hmemM : ∀ n, (enumM n).1 ∈ (pseq (n + 1)).ch (pseq (n + 1)).top := fun n ↦ by
    rw [hspec]; exact (hstep n (seq n).1 (seq n).2).choose_spec.2.2.2.2.1
  have hrefl_seq : ∀ n ξ, (pseq n).top < ξ → ξ ≤ (pseq (n + 1)).top →
      (pseq (n + 1)).ch ξ ∈ SigmaK T F τ i (trace W) := fun n ↦ by
    rw [hspec]; exact (hstep n (seq n).1 (seq n).2).choose_spec.2.2.2.2.2
  -- (L1): `M_W = ⋃ₙ p̂ₙ` (`hM_union`).
  have hM_union : ((trace W : CountableSubset (KX.{u} β)) : Set (KX.{u} β)) =
      ⋃ n, ((pseq n).ch (pseq n).top : Set (KX.{u} β)) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hxM
      obtain ⟨n, hn⟩ := henumM ⟨x, hxM⟩
      exact ⟨n + 1, by simpa [hn] using hmemM n⟩
    · rintro ⟨n, hx⟩
      exact top_le_trace hW (seq n).2 hx
  -- Step 5: the master condition `q* := lim((p_n), M_W)` (`q_lim`).
  let q_lim := lim pseq hdec hinc (trace W) hM_union hrefl_seq
  refine ⟨q_lim, lim_le pseq hdec hinc (trace W) hM_union hrefl_seq 0, fun a haW ↦ ?_⟩
  obtain ⟨n, hn⟩ := henumI ⟨a, haW⟩
  have heq : (enumI n).1 = a := congrArg Subtype.val hn
  exact ⟨pseq (n + 1), heq ▸ hmemD n, (seq (n + 1)).2,
    lim_le pseq hdec hinc (trace W) hM_union hrefl_seq (n + 1)⟩

/-- **Corollary K3′** (K §3.7 Step 6; `isProper_mrpCond`): `𝒫_i` is proper. The hypothesis
`IsLowerSet (D a)` of `IsProper` is not used. -/
theorem isProper_reflCond (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A)
    (hτ : IsLevelEnum T τ) : IsProper (ReflCond T F τ i) := by
  rw [isProper_iff]
  intro I D hD _
  obtain ⟨𝒞, h𝒞, hmaster⟩ := exists_club_strong_master_refl hT hFl hτ D hD
  refine ⟨𝒞, h𝒞, fun W hW p₀ hp₀W ↦ ?_⟩
  obtain ⟨q, hq_le, hq_strong⟩ := hmaster W hW p₀ hp₀W
  refine ⟨q, hq_le, ?_⟩
  rintro _ ⟨a, haW, rfl⟩ r hr
  obtain ⟨s, hsD, hsW, hqs⟩ := hq_strong a haW
  exact ⟨s, ⟨hsD, hsW⟩, compat_iff.mpr ⟨r, le_rfl, hr.trans hqs⟩⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
