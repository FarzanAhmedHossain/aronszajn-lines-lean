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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Setup522
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Club521

/-!
# Lemma B for `D*` and the read-off (G3 22.6, 22.11, 22.12)

* `Prm.e f q`: the enumeration of `Y_q` matching an enumeration `f` of `F` (for `q ∈ D*`,
  `t ↦ (t ↾ ζ, c(t))` is a bijection `Y_q → F`). These are "the same enumerations as in Lemma B"
  of 22.12; no lexicographic order is used (G3 §1.4).
* `Prm.lemmaB`: **Lemma B** (G3 22.6) for `q, q′ ∈ D*`.
* `Prm.readOff`: **22.11–22.12**: no filter of `∂(K)` meets every `E^bad_α`, provided `F` has the
  properties of 22.3 and `E′ ∈ 𝓔`. The recursion `α_ξ` of 22.11 is a well-founded recursion on
  `ω₁` (`exists_rec`, with `ρ(q)` from `exists_rho`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

/-- For incomparable nodes, `s ∧ t = t ∧ s`. -/
theorem meet_comm_of_isTreeIncompatible {β : Type} {s t : Node.{u} β}
    (h : IsTreeIncompatible s t) : Node.meet s t = Node.meet t s := by
  rw [Univ.Node.meet_eq_trunc_delta h, Univ.Node.meet_eq_trunc_delta h.symm,
    Univ.Node.delta_comm t s]
  exact Moore2006.Node.trunc_delta_eq_trunc_delta h

/-- If `X, X′ ∈ H(K)` but `X ∪ X′ ∉ H(K)`, the bad pair can be taken across (G3 22.6, first
paragraph). -/
theorem exists_cross_of_not_meets_subset {K X X' : Set (Node.{u} Bool)} (hX : meets X ⊆ K)
    (hX' : meets X' ⊆ K) (h : ¬ meets (X ∪ X') ⊆ K) :
    ∃ x ∈ X, ∃ y ∈ X', IsTreeIncompatible x y ∧ Node.meet x y ∉ K := by
  obtain ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, hm⟩ := not_subset.mp h
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hX ⟨x, hx, y, hy, hxy, rfl⟩) hm
  · exact ⟨x, hx, y, hy, hxy, hm⟩
  · exact ⟨y, hy, x, hx, hxy.symm, by rwa [← meet_comm_of_isTreeIncompatible hxy]⟩
  · exact absurd (hX' ⟨x, hx, y, hy, hxy, rfl⟩) hm

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

namespace Prm

variable (π : Prm tw T c K)

/-- The enumeration of `Y_q` matching the enumeration `f` of `F` (G3 22.12). -/
noncomputable def e {n : ℕ} (f : Fin n → Node.{u} Bool × ℕ) (q : PHK tw T c K) (j : Fin n) :
    Node.{u} Bool :=
  Function.invFunOn π.g (π.Y q.X q.Ns) (f j)

variable {π}

section Enum

variable {n : ℕ} {f : Fin n → Node.{u} Bool × ℕ} {q : PHK tw T c K}

theorem exists_g_eq (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) :
    ∃ t ∈ π.Y q.X q.Ns, π.g t = f j :=
  hq.2.2.2.1.surjOn (hfF ▸ mem_range_self j)

theorem e_mem (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) :
    π.e f q j ∈ π.Y q.X q.Ns :=
  Function.invFunOn_mem (exists_g_eq hfF hq j)

theorem g_e (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) : π.g (π.e f q j) = f j :=
  Function.invFunOn_eq (exists_g_eq hfF hq j)

theorem range_e (hfF : range f = π.F) (hq : q ∈ π.Dstar) : range (π.e f q) = π.Y q.X q.Ns := by
  refine Subset.antisymm (range_subset_iff.mpr (e_mem hfF hq)) fun t ht ↦ ?_
  obtain ⟨j, hj⟩ : π.g t ∈ range f := hfF ▸ hq.2.2.2.1.mapsTo ht
  exact ⟨j, hq.2.2.2.1.injOn (e_mem hfF hq j) ht (by rw [g_e hfF hq j, hj])⟩

theorem trunc_e (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) :
    (π.e f q j).trunc π.ζ = (f j).1 :=
  congrArg Prod.fst (g_e hfF hq j)

theorem c_e (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) : c (π.e f q j) = (f j).2 :=
  congrArg Prod.snd (g_e hfF hq j)

theorem e_mem_T (hT : IsATree T) (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) :
    π.e f q j ∈ T :=
  yOf_subset hT q.adm_X.1 _ (e_mem hfF hq j)

theorem len_e (hfF : range f = π.F) (hq : q ∈ π.Dstar) (j : Fin n) :
    (π.e f q j).len = dlt (π.N q.Ns) :=
  len_of_mem_yOf (e_mem hfF hq j)

end Enum

/-! ### Lemma B (G3 22.6) -/

/-- Facts about `N(q)` for `q ∈ D*`: it is a side model of `q`, not in `N_{r0}`, countable,
basic and `TClosed` (G3 Z4(b)). -/
theorem N_facts (hW : tWit T c ≤ tw.L₀.h) (hT : ∀ α, (level T α).Countable)
    {q : PHK tw T c K} (hq : ¬ q.Ns ⊆ π.r0.Ns) :
    π.N q.Ns ∈ q.Ns ∧ π.N q.Ns ∉ π.r0.Ns ∧ π.N q.Ns ∈ tw.SM ∧
      ((π.N q.Ns : ZFSet.{u}) : Set ZFSet.{u}).Countable ∧
      IsBasic ((π.N q.Ns : ZFSet.{u}) : Set ZFSet.{u}) ∧
      TClosed T c ((π.N q.Ns : ZFSet.{u}) : Set ZFSet.{u}) := by
  have hmem := lowM_mem q hq
  have hSM := q.mem_SM _ hmem.1
  exact ⟨hmem.1, hmem.2, hSM, tw.countable_of_mem_SM hSM, tw.isBasic_of_mem_SM hSM,
    tClosed_of_mem_SM hW hT hSM⟩

/-- A node of `T` outside `N(q)` has height `≥ δ_{N(q)}` (G3 Z4(b): `T_{<δ_N} ⊆ N`). -/
theorem dlt_le_len_of_notMem (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T)
    {q : PHK tw T c K} (hq : ¬ q.Ns ⊆ π.r0.Ns) {x : Node.{u} Bool} (hxT : x ∈ T)
    (hx : nodeCode x ∉ π.N q.Ns) : dlt (π.N q.Ns) ≤ x.len := by
  obtain ⟨-, -, -, hNc, -, hNT⟩ := π.N_facts hW hT.countable_level hq
  rw [dlt_eq hNc]
  exact not_lt.mp fun hlt ↦ hx ((hNT.nodeCode_mem_iff hT.countable_level hNc hxT).mpr hlt)

/-- **Lemma B** (G3 22.6, pair lemma). Let `F` be as in 22.3: its pairs have first coordinates of
height `ζ`, pairwise distinct, with pairwise meets in `K`; let `f` enumerate `F` injectively. If
`q, q′ ∈ D*`, `δ_{N(q)} < δ_{N(q′)}` and `X_q ∪ X_{q′} ∉ H(K)`, then for some `j`,
`Y_q(j) ⊥ Y_{q′}(j)` and `Y_q(j) ∧ Y_{q′}(j) ∉ K`. -/
theorem lemmaB (hT : IsStandingTree T) (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h)
    (hFζ : ∀ p ∈ π.F, p.1.len = π.ζ) (hF1 : InjOn Prod.fst π.F)
    (hFK : ∀ p ∈ π.F, ∀ p' ∈ π.F, p.1 ≠ p'.1 → Node.meet p.1 p'.1 ∈ K)
    {n : ℕ} {f : Fin n → Node.{u} Bool × ℕ} (hf : Function.Injective f) (hfF : range f = π.F)
    {q q' : PHK tw T c K} (hq : q ∈ π.Dstar) (hq' : q' ∈ π.Dstar)
    (hδ : dlt (π.N q.Ns) < dlt (π.N q'.Ns)) (hK : ¬ meets (q.X ∪ q'.X) ⊆ K) :
    ∃ j, IsTreeIncompatible (π.e f q j) (π.e f q' j) ∧
      Node.meet (π.e f q j) (π.e f q' j) ∉ K := by
  obtain ⟨x, hx, y, hy, hxy, hm⟩ := exists_cross_of_not_meets_subset q.adm_X.2 q'.adm_X.2 hK
  have hxT : x ∈ T := q.adm_X.1 hx
  have hyT : y ∈ T := q'.adm_X.1 hy
  -- `x ∉ N(q)` and `y ∉ N(q′)`, by (4)
  have hxN : nodeCode x ∉ π.N q.Ns := fun hxN ↦ by
    have hx0 : x ∈ π.r0.X := hq.2.2.1 ▸ ⟨hx, hxN⟩
    rw [← hq'.2.2.1] at hx0
    exact hm (q'.adm_X.2 ⟨x, hx0.1, y, hy, hxy, rfl⟩)
  have hyN : nodeCode y ∉ π.N q'.Ns := fun hyN ↦ by
    have hy0 : y ∈ π.r0.X := hq'.2.2.1 ▸ ⟨hy, hyN⟩
    rw [← hq.2.2.1] at hy0
    exact hm (q.adm_X.2 ⟨x, hx, y, hy0.1, hxy, rfl⟩)
  have hδx := π.dlt_le_len_of_notMem hW hT.aTree hq.2.1 hxT hxN
  have hδy := π.dlt_le_len_of_notMem hW hT.aTree hq'.2.1 hyT hyN
  -- `u = x ↾ δ = Y_q(j₁)`, `v = y ↾ δ′ = Y_{q′}(j₂)`
  obtain ⟨j₁, hj₁⟩ : x.trunc (dlt (π.N q.Ns)) ∈ range (π.e f q) := by
    rw [range_e hfF hq]
    exact ⟨x, ⟨hx, hδx⟩, rfl⟩
  obtain ⟨j₂, hj₂⟩ : y.trunc (dlt (π.N q'.Ns)) ∈ range (π.e f q') := by
    rw [range_e hfF hq']
    exact ⟨y, ⟨hy, hδy⟩, rfl⟩
  have hw : Function.Injective fun j ↦ (f j).1 := fun j₁ j₂ h ↦
    hf (hF1 (hfF ▸ mem_range_self j₁) (hfF ▸ mem_range_self j₂) h)
  have hζδ : π.ζ ≤ dlt (π.N q.Ns) := by
    have h1 := congrArg (fun t : Node.{u} Bool ↦ t.len) (trunc_e hfF hq j₁)
    rw [Univ.Node.len_trunc, len_e hfF hq, hFζ _ (hfF ▸ mem_range_self j₁)] at h1
    exact min_eq_left_iff.mp h1
  refine lemmaB_core (A := fun j ↦ {t | t ∈ T ∧ c t = (f j).2}) (w := fun j ↦ (f j).1)
    (fun j a ha b hb hab hle ↦ hc ha.1 hb.1 (lt_of_le_of_ne hle hab) (ha.2.trans hb.2.symm))
    (fun j ↦ ⟨e_mem_T hT.aTree hfF hq j, c_e hfF hq j⟩)
    (fun j ↦ ⟨e_mem_T hT.aTree hfF hq' j, c_e hfF hq' j⟩)
    (len_e hfF hq) (len_e hfF hq') hζδ hδ (trunc_e hfF hq) (trunc_e hfF hq') hw
    (fun j₁ j₂ hne ↦ hFK _ (hfF ▸ mem_range_self j₁) _ (hfF ▸ mem_range_self j₂)
      fun h ↦ hne (hw h)) hxy hm hδx hδy hj₁.symm hj₂.symm

/-! ### The read-off (G3 22.11–22.12) -/

/-- `ρ(q)` (G3 22.11): a countable ordinal above the heights of the side models and of the nodes
of `q`. -/
theorem exists_rho (q : PHK tw T c K) :
    ∃ ρ : Omega1.{u}, (∀ N ∈ q.Ns, dlt N < ρ) ∧ ∀ x ∈ q.X, x.len < ρ := by
  obtain ⟨ρ, hρ⟩ := Omega1.exists_gt_of_countable
    ((q.finite_Ns.image dlt).union (q.finite_X.image fun t : Node.{u} Bool ↦ t.len)).countable
  exact ⟨ρ, fun N hN ↦ hρ _ (Or.inl ⟨N, hN, rfl⟩), fun x hx ↦ hρ _ (Or.inr ⟨x, hx, rfl⟩)⟩

/-- **The recursion of G3 22.11**: for any `F : ω₁ → ω₁` there is `g : ω₁ → ω₁` with
`F(g(η)) < g(ξ)` for all `η < ξ` (`α_ξ := sup_{η<ξ} (ρ(q_η) + 1)`). -/
theorem exists_rec (F : Omega1.{u} → Omega1.{u}) :
    ∃ g : Omega1.{u} → Omega1.{u}, ∀ ξ η, η < ξ → F (g η) < g ξ := by
  have hb : ∀ ξ : Omega1.{u}, ∀ IH : (η : Omega1.{u}) → η < ξ → Omega1.{u},
      ∃ α, ∀ η (h : η < ξ), F (IH η h) < α := by
    intro ξ IH
    have := (Omega1.countable_Iio ξ).to_subtype
    obtain ⟨α, hα⟩ := Omega1.exists_gt_of_countable
      (countable_range fun η : Iio ξ ↦ F (IH η.1 η.2))
    exact ⟨α, fun η h ↦ hα _ ⟨⟨η, h⟩, rfl⟩⟩
  let G : (ξ : Omega1.{u}) → ((η : Omega1.{u}) → η < ξ → Omega1.{u}) → Omega1.{u} :=
    fun ξ IH ↦ (hb ξ IH).choose
  refine ⟨wellFounded_lt.fix G, fun ξ η h ↦ ?_⟩
  rw [wellFounded_lt.fix_eq G ξ]
  exact (hb ξ _).choose_spec η h

/-- **G3 22.11–22.12** (read-off in `V` and contradiction). Let `F` be as in 22.3 and enumerated
injectively by `f`, and let `E′ ∈ 𝓔`. Then no filter `G` of `∂(K)` meets every `E^bad_α`.

22.11: choose `q^α ∈ D^bad` with `q^α ∈ G` and `δ_{N(q^α)} > α`, and `q_ξ = q^{α_ξ}` by the
recursion `exists_rec`; for `η < ξ`, `q_η ∈ D0 ∩ N(q_ξ)` (∈-chain argument, Z4(b),(c)), so
`q_ξ ⊥ q_η` in `∂H(K)`, CF gives `X_{q_η} ∪ X_{q_ξ} ∉ H(K)` and Lemma B a bad `j`. 22.12: Lemma 5.21
for `E′` gives a pair with no bad `j`. -/
theorem readOff (hT : IsStandingTree T) (hc : IsSpecializing T c) (hW : tWit T c ≤ tw.L₀.h)
    (hFζ : ∀ p ∈ π.F, p.1.len = π.ζ) (hF1 : InjOn Prod.fst π.F)
    (hFK : ∀ p ∈ π.F, ∀ p' ∈ π.F, p.1 ≠ p'.1 → Node.meet p.1 p'.1 ∈ K)
    {n : ℕ} {f : Fin n → Node.{u} Bool × ℕ} (hf : Function.Injective f) (hfF : range f = π.F)
    (hE' : tw.IsClubE π.E') (G : Order.PFilter (PK tw T c K))
    (hG : ∀ α, (π.Ebad α ∩ (G : Set (PK tw T c K))).Nonempty) : False := by
  -- choices `q^α`
  have hch : ∀ α : Omega1.{u}, ∃ q ∈ π.Dbad, embedPHK tw T c K q ∈ G ∧ α < dlt (π.N q.Ns) := by
    intro α
    obtain ⟨s, ⟨q, hqD, hsq, hα⟩, hsG⟩ := hG α
    exact ⟨q, hqD, G.mem_of_le hsq hsG, hα⟩
  choose Q hQD hQG hQα using hch
  choose ρ hρN hρX using fun q : PHK tw T c K ↦ exists_rho q
  obtain ⟨g, hg⟩ := exists_rec fun α ↦ ρ (Q α)
  set R : Omega1.{u} → PHK tw T c K := fun ξ ↦ Q (g ξ) with hR
  have hRD : ∀ ξ, R ξ ∈ π.Dstar := fun ξ ↦ (hQD (g ξ)).1
  have hRN : ∀ ξ, ¬ (R ξ).Ns ⊆ π.r0.Ns := fun ξ ↦ (hRD ξ).2.1
  -- heights: `ρ(q_η) < α_ξ < δ_{N(q_ξ)}`
  have hρlt : ∀ ξ η, η < ξ → ρ (R η) < dlt (π.N (R ξ).Ns) := fun ξ η h ↦
    (hg ξ η h).trans (hQα (g ξ))
  have hNρ : ∀ ξ, dlt (π.N (R ξ).Ns) < ρ (R ξ) := fun ξ ↦
    hρN _ _ (π.N_facts hW hT.aTree.countable_level (hRN ξ)).1
  have hmono : StrictMono fun ξ ↦ dlt (π.N (R ξ).Ns) := fun η ξ h ↦
    (hNρ η).trans (hρlt ξ η h)
  -- the Claim of 22.11 and Lemma B
  have hbad : ∀ ξ η, η < ξ → ∃ j, IsTreeIncompatible (π.e f (R η) j) (π.e f (R ξ) j) ∧
      Node.meet (π.e f (R η) j) (π.e f (R ξ) j) ∉ K := by
    intro ξ η h
    obtain ⟨s, hsG, hsη, hsξ⟩ := G.directed _ (hQG (g η)) _ (hQG (g ξ))
    obtain ⟨hNmem, -, hNSM, hNc, hNb, hNT⟩ := π.N_facts hW hT.aTree.countable_level (hRN ξ)
    have hsNs : (R ξ).Ns ⊆ s.Ns := hsξ.2
    have hcode : (R η).code ∈ π.N (R ξ).Ns := by
      refine (SCond.code_mem_iff hNb (R η)).mpr ⟨fun x hx ↦ ?_, fun N' hN' ↦ ?_⟩
      · have hlt : x.len < delta1 _ hNc := by
          rw [← dlt_eq hNc]
          exact (hρX _ x hx).trans (hρlt ξ η h)
        exact (hNT.nodeCode_mem_iff hT.aTree.countable_level hNc ((R η).adm_X.1 hx)).mpr hlt
      · have hN's : N' ∈ s.Ns := hsη.2 hN'
        have hN'c := tw.countable_of_mem_SM ((R η).mem_SM N' hN')
        have hlt : dlt N' < dlt (π.N (R ξ).Ns) := (hρN _ N' hN').trans (hρlt ξ η h)
        exact (s.isEpsChain.mem_iff_delta_lt tw.L₂.basic_le isRegular_theta1 aleph0_lt_theta1
          (fun N hN ↦ tw.mem_SM.mp (s.mem_SM N hN)) hN's (hsNs hNmem)).mpr
          ((dlt_lt_dlt_iff hN'c hNc).mp hlt)
    have hinc := (hQD (g ξ)).2 (R η) (π.Dstar_subset_D0 (hRD η)) hcode
    have hK := not_meets_subset_of_forall_not_le hsξ hsη fun r hr ↦ hinc ⟨r, hr⟩
    rw [union_comm] at hK
    exact π.lemmaB hT hc hW hFζ hF1 hFK hf hfF (hRD η) (hRD ξ) (hmono h) hK
  -- 22.12: Lemma 5.21 for `E′`
  obtain ⟨ξ, η, hne, hall⟩ := lemma_5_21_club (K := K) hT hW hE' (fun ξ ↦ π.e f (R ξ))
    (fun ξ j ↦ e_mem_T hT.aTree hfF (hRD ξ) j)
    (fun ξ η hne ↦ by
      refine disjoint_left.mpr fun t ht ht' ↦ hne (hmono.injective ?_)
      rw [range_e hfF (hRD ξ)] at ht
      rw [range_e hfF (hRD η)] at ht'
      exact (len_of_mem_yOf ht).symm.trans (len_of_mem_yOf ht'))
    (fun ξ P hP ↦ by
      rw [range_e hfF (hRD ξ)]
      exact (hRD ξ).2.2.2.2 P hP)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨j, -, hj⟩ := hbad η ξ h
    exact hj (hall j).2
  · obtain ⟨j, hj, hjK⟩ := hbad ξ η h
    exact hjK (by rw [meet_comm_of_isTreeIncompatible hj]; exact (hall j).2)

end Prm

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
