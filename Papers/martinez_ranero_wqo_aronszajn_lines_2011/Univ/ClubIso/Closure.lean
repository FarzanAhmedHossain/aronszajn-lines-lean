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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Basic

/-!
# G1a Lemma 10: closing up a level isomorphism

G1a Step 10 ([Kr17] Lemma 3.4, re-proved). A length-preserving
isomorphism `F : S ↾ C → T ↾ C` (`C` unbounded) is given by its graph `R`, with the properties
collected in `IsLevelIso S T C R`. For pruned sequence trees `S`, `T` it extends to a
length-preserving order isomorphism `F̄ : S ↾ E ≃o T ↾ E` with `E = cl(C) = clubClosure C`, a club
(`IsLevelIso.exists_orderIso`).

* (∗) `IsLevelIso.trunc_eq_of_le`: `F(s ↾ ζ) = F(s) ↾ ζ`.
* (∗∗) `IsLevelIso.trunc_eq`: `F(t) ↾ len s` does not depend on the choice of `t ≥ s` with
  `len t ∈ C`, for `len s ∈ cl(C)` (by (T3) when `len s ∈ acc C`).
* `F̄(s) = F(t) ↾ len s` and `Ḡ(v) = F⁻¹(w) ↾ len v`; `Ḡ ∘ F̄ = id`, `F̄ ∘ Ḡ = id`, and both are
  monotone.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β β' : Type}

/-- `R ⊆ S × T` is the graph of a bijection `F : S ↾ C → T ↾ C` with `len F(s) = len s` and
`s ≤ s' ↔ F(s) ≤ F(s')` (the conclusion of G1a Lemma 9 and the hypothesis of Lemma 10). -/
structure IsLevelIso (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C : Set Omega1.{u})
    (R : Set (Node.{u} β × Node.{u} β')) : Prop where
  /-- `dom F ⊆ S ↾ C`, `ran F ⊆ T`, and `F` preserves length. -/
  mem : ∀ e ∈ R, e.1 ∈ S ∧ e.2 ∈ T ∧ e.1.len ∈ C ∧ e.2.len = e.1.len
  /-- `F` is a function. -/
  func : ∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1 → e = e'
  /-- `F` is injective. -/
  inj : ∀ e ∈ R, ∀ e' ∈ R, e.2 = e'.2 → e = e'
  /-- `dom F = S ↾ C`. -/
  total : ∀ s ∈ S, s.len ∈ C → ∃ e ∈ R, e.1 = s
  /-- `ran F = T ↾ C`. -/
  onto : ∀ v ∈ T, v.len ∈ C → ∃ e ∈ R, e.2 = v
  /-- `F` is an order isomorphism onto its range. -/
  le_iff : ∀ e ∈ R, ∀ e' ∈ R, e.1 ≤ e'.1 ↔ e.2 ≤ e'.2

namespace IsLevelIso

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C : Set Omega1.{u}}
  {R : Set (Node.{u} β × Node.{u} β')}

/-- The inverse `F⁻¹ : T ↾ C → S ↾ C` has the same properties. -/
theorem symm (hR : IsLevelIso S T C R) : IsLevelIso T S C (Prod.swap ⁻¹' R) where
  mem e he := by
    obtain ⟨h1, h2, h3, h4⟩ := hR.mem _ he
    exact ⟨h2, h1, h4 ▸ h3, h4.symm⟩
  func e he e' he' h := by
    have := hR.inj _ he _ he' h
    simpa using congrArg Prod.swap this
  inj e he e' he' h := by
    have := hR.func _ he _ he' h
    simpa using congrArg Prod.swap this
  total v hv hvC := by
    obtain ⟨e, he, rfl⟩ := hR.onto v hv hvC
    exact ⟨e.swap, by simpa using he, rfl⟩
  onto s hs hsC := by
    obtain ⟨e, he, rfl⟩ := hR.total s hs hsC
    exact ⟨e.swap, by simpa using he, rfl⟩
  le_iff e he e' he' := (hR.le_iff _ he _ he').symm

/-- (∗) of Lemma 10: if `F(c)`, `F(t)` are defined and `c ≤ t`, then `F(c) = F(t) ↾ len c`. -/
theorem trunc_eq_of_le (hR : IsLevelIso S T C R) {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ R)
    (he' : e' ∈ R) (h : e.1 ≤ e'.1) : e'.2.trunc e.1.len = e.2 := by
  rw [← (hR.mem e he).2.2.2]
  exact Node.eq_trunc_of_le ((hR.le_iff e he e' he').mp h)

/-- Every node of a pruned `S` lies below a node of `dom F` (`C` is unbounded). -/
theorem exists_le (hR : IsLevelIso S T C R) (hSp : IsPruned S) (hC : IsCofinal C) {s : Node.{u} β}
    (hs : s ∈ S) : ∃ e ∈ R, s ≤ e.1 := by
  obtain ⟨c, hcC, hsc⟩ := hC s.len
  obtain ⟨t, ht, hst, htc⟩ := hSp s hs c hsc
  obtain ⟨e, he, rfl⟩ := hR.total t ht (htc ▸ hcC)
  exact ⟨e, he, hst⟩

/-- (∗∗) of Lemma 10: for `len s ∈ cl(C)` and `t, t' ∈ dom F` above `s`,
`F(t) ↾ len s = F(t') ↾ len s`. When `len s ∈ acc C` this uses (T3). -/
theorem trunc_eq (hR : IsLevelIso S T C R) (hSl : IsLowerSet S) {s : Node.{u} β} (hs : s ∈ S)
    (hsE : s.len ∈ clubClosure C) {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ R) (he' : e' ∈ R)
    (hse : s ≤ e.1) (hse' : s ≤ e'.1) : e.2.trunc s.len = e'.2.trunc s.len := by
  -- agreement at every `ζ ∈ C`, `ζ ≤ len s`
  have hC : ∀ ζ ∈ C, ζ ≤ s.len → e.2.trunc ζ = e'.2.trunc ζ := by
    intro ζ hζC hζ
    have hζlen : (s.trunc ζ).len = ζ := Node.len_trunc_of_le hζ
    obtain ⟨e₀, he₀, he₀1⟩ := hR.total _ (hSl (Node.trunc_le s ζ) hs) (by rw [hζlen]; exact hζC)
    have h1 : e₀.1 ≤ e.1 := he₀1 ▸ (Node.trunc_le s ζ).trans hse
    have h2 : e₀.1 ≤ e'.1 := he₀1 ▸ (Node.trunc_le s ζ).trans hse'
    have hlen₀ : e₀.1.len = ζ := by rw [he₀1, hζlen]
    rw [← hlen₀, hR.trunc_eq_of_le he₀ he h1, hR.trunc_eq_of_le he₀ he' h2]
  rcases hsE with hsC | hsacc
  · exact hC _ hsC le_rfl
  · have hlen : ∀ e₁ ∈ R, s ≤ e₁.1 → (e₁.2.trunc s.len).len = s.len := fun e₁ he₁ hse₁ ↦
      Node.len_trunc_of_le ((hR.mem e₁ he₁).2.2.2 ▸ Node.len_le_of_le hse₁)
    refine Node.eq_of_forall_mem_trunc_eq ((hlen e he hse).trans (hlen e' he' hse').symm)
      ((hlen e he hse).symm ▸ isSuccLimit_of_mem_acc hsacc) fun η hη ↦ ?_
    rw [hlen e he hse] at hη
    obtain ⟨ξ, hξC, hηξ, hξs⟩ := hsacc.2 η hη
    refine ⟨ξ, hηξ.le, (hlen e he hse).symm ▸ hξs, ?_⟩
    rw [Node.trunc_trunc_of_le _ hξs.le, Node.trunc_trunc_of_le _ hξs.le]
    exact hC ξ hξC hξs.le

/-- **G1a Lemma 10** (closing up; [Kr17] Lemma 3.4): if `S`, `T` are pruned sequence trees, `C` is
unbounded and `R` is the graph of a length-preserving isomorphism `S ↾ C → T ↾ C`, then there is
a length-preserving order isomorphism `F̄ : S ↾ cl(C) ≃o T ↾ cl(C)` extending it. -/
theorem exists_orderIso (hR : IsLevelIso S T C R) (hSl : IsLowerSet S) (hTl : IsLowerSet T)
    (hSp : IsPruned S) (hTp : IsPruned T) (hC : IsCofinal C) :
    ∃ F : restrictClub S (clubClosure C) ≃o restrictClub T (clubClosure C),
      (∀ s, (F s).1.len = s.1.len) ∧ ∀ s, ∀ e ∈ R, e.1 = s.1 → (F s).1 = e.2 := by
  choose eS heSR heS using fun s : restrictClub S (clubClosure C) ↦ hR.exists_le hSp hC s.2.1
  choose eT heTR heT using fun v : restrictClub T (clubClosure C) ↦
    hR.symm.exists_le hTp hC v.2.1
  -- `eT v` is a pair of `F⁻¹`; as a pair of `R` it is `(eT v).swap`
  have hlenS : ∀ s : restrictClub S (clubClosure C), ((eS s).2.trunc s.1.len).len = s.1.len :=
    fun s ↦ Node.len_trunc_of_le ((hR.mem _ (heSR s)).2.2.2 ▸ Node.len_le_of_le (heS s))
  have hlenT : ∀ v : restrictClub T (clubClosure C), ((eT v).2.trunc v.1.len).len = v.1.len :=
    fun v ↦ Node.len_trunc_of_le ((hR.symm.mem _ (heTR v)).2.2.2 ▸ Node.len_le_of_le (heT v))
  let F : restrictClub S (clubClosure C) → restrictClub T (clubClosure C) := fun s ↦
    ⟨(eS s).2.trunc s.1.len, hTl (Node.trunc_le _ _) (hR.mem _ (heSR s)).2.1,
      (hlenS s).symm ▸ s.2.2⟩
  let G : restrictClub T (clubClosure C) → restrictClub S (clubClosure C) := fun v ↦
    ⟨(eT v).2.trunc v.1.len, hSl (Node.trunc_le _ _) (hR.symm.mem _ (heTR v)).2.1,
      (hlenT v).symm ▸ v.2.2⟩
  -- (∗∗) for `F` and for `G`
  have hF : ∀ s, ∀ e ∈ R, s.1 ≤ e.1 → (F s).1 = e.2.trunc s.1.len := fun s e he hse ↦
    hR.trunc_eq hSl s.2.1 s.2.2 (heSR s) he (heS s) hse
  have hG : ∀ v, ∀ e ∈ R, v.1 ≤ e.2 → (G v).1 = e.1.trunc v.1.len := fun v e he hve ↦
    hR.symm.trunc_eq hTl v.2.1 v.2.2 (heTR v) (e := (eT v)) (e' := e.swap) he (heT v) hve
  have hFmono : ∀ s s', s ≤ s' → F s ≤ F s' := by
    intro s s' h
    have h' : s.1 ≤ s'.1 := h
    change (F s).1 ≤ (F s').1
    rw [hF s (eS s') (heSR s') (h'.trans (heS s')), hF s' (eS s') (heSR s') (heS s')]
    exact Node.trunc_mono _ (Node.len_le_of_le h')
  have hGmono : ∀ v v', v ≤ v' → G v ≤ G v' := by
    intro v v' h
    have h' : v.1 ≤ v'.1 := h
    change (G v).1 ≤ (G v').1
    have he := heTR v'
    rw [hG v (eT v').swap he (h'.trans (heT v')), hG v' (eT v').swap he (heT v')]
    exact Node.trunc_mono _ (Node.len_le_of_le h')
  have hGF : ∀ s, G (F s) = s := by
    intro s
    apply Subtype.ext
    have hle : (F s).1 ≤ (eS s).2 := Node.trunc_le _ _
    rw [hG (F s) (eS s) (heSR s) hle, hlenS s]
    exact Node.eq_trunc_of_le (heS s)
  have hFG : ∀ v, F (G v) = v := by
    intro v
    apply Subtype.ext
    have hle : (G v).1 ≤ (eT v).2 := Node.trunc_le _ _
    rw [hF (G v) (eT v).swap (heTR v) hle, hlenT v]
    exact Node.eq_trunc_of_le (heT v)
  refine ⟨⟨⟨F, G, hGF, hFG⟩, fun {s s'} ↦ ⟨fun h ↦ ?_, hFmono s s'⟩⟩, hlenS, ?_⟩
  · have := hGmono _ _ h
    simp only [Equiv.coe_fn_mk] at this
    rwa [hGF, hGF] at this
  · intro s e he hes
    change (F s).1 = e.2
    rw [hF s e he hes.symm.le, ← hes, ← (hR.mem e he).2.2.2, Node.trunc_len]

end IsLevelIso

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
