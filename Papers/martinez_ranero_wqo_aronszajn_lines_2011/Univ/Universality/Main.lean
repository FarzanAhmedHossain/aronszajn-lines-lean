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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Order
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Oriented
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.PerpCover
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.MA
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree

/-!
# Construction U4 and Corollary U6 (GF6 §3.12, §5.1)

* **U4** (`exists_signedCover`): under PFA, `EmbedOfH`, `BasisN` and `PhiPFA`, every A-tree `T`
  over a countable linearly ordered alphabet carries a `SignedCover T C`. With `F := +F`,
  `F^⊥ = −F` and `F^⊥⊥ = F` (U2), K6 gives `(U_ξ) ⊆ +F ∪ −F` and a club `E`; `σ_ξ` is the
  sign of `U_ξ`, and `W^σ_δ = cl(⋃{U_ξ : ξ ≤ δ, σ_ξ = σ})`, which is `∅` or a closed member of
  `σF` (U3 (i), (ii)). For `W^σ_δ ≠ ∅`, `Ŵ^σ_δ ∈ σF` (U3 (iii)), so `(Ŵ^σ_δ, <_lex) ↪o σC`, and
  `f σ δ` is this embedding followed by `ι_+ : C ↪o ζ_C` (`inr ∘ inr`) or `ι_− : Cᵒᵈ ↪o ζ_C`
  (`inl`).
* **U6** (`mooreUniversality_of`): for an Aronszajn line `A`, `A ↪o (T_A, <_lex)` (Lemma F3) and
  `(T_A, <_lex) ↪o η_C` (Theorem U5).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Universality

namespace Universality

/-- `ι_+ : C ↪o ζ_C`, `c ↦ inr (inr c)` (GF6 §3.12 U4). -/
noncomputable def iotaPos (C : Type u) [LinearOrder C] : C ↪o MooreZeta C :=
  (OrderEmbedding.ofStrictMono (fun c : C ↦ toLex (Sum.inr c : PUnit.{u + 1} ⊕ C))
    Sum.Lex.inr_strictMono).trans
  (OrderEmbedding.ofStrictMono
    (fun x : PUnit.{u + 1} ⊕ₗ C ↦ toLex (Sum.inr x : Cᵒᵈ ⊕ (PUnit.{u + 1} ⊕ₗ C)))
    Sum.Lex.inr_strictMono)

/-- `ι_− : Cᵒᵈ ↪o ζ_C`, `c ↦ inl c` (GF6 §3.12 U4). -/
noncomputable def iotaNeg (C : Type u) [LinearOrder C] : Cᵒᵈ ↪o MooreZeta C :=
  OrderEmbedding.ofStrictMono (fun c : Cᵒᵈ ↦ toLex (Sum.inl c : Cᵒᵈ ⊕ (PUnit.{u + 1} ⊕ₗ C)))
    Sum.Lex.inl_strictMono

variable {β : Type} [LinearOrder β] {C : Type u} [LinearOrder C]

/-- An embedding `(X, <_lex) ↪o D` followed by `D ↪o ζ_C` gives a map on nodes that is
lex-increasing on `X` (GF6 §3.12 U4, the maps `f^σ_δ`). -/
theorem exists_strictMono_of_embedding {X : Set (Node.{u} β)} {D : Type u} [LinearOrder D]
    (e : toLexSet X ↪o D) (ι : D ↪o MooreZeta C) :
    ∃ g : Node.{u} β → MooreZeta C, ∀ s ∈ X, ∀ t ∈ X,
      toEndExtensionLex s < toEndExtensionLex t → g s < g t := by
  classical
  refine ⟨fun s ↦ if h : s ∈ X then ι (e (toLexSet.mk s h)) else MooreZeta.zero C,
    fun s hs t ht hst ↦ ?_⟩
  simp only [dite_eq_left hs, dite_eq_left ht]
  exact ι.strictMono (e.strictMono hst)

end Universality

open Universality

/-- **Construction U4** (GF6 §3.12, §5.1 `exists_signedCover`): under PFA, `EmbedOfH`, `BasisN` and
`PhiPFA` (K5, used through K6), every A-tree `T` over a countable linearly ordered alphabet and
every Countryman line `C` admit a signed cover. -/
theorem exists_signedCover {β : Type} [LinearOrder β] [Countable β] {C : Type u} [LinearOrder C]
    (hPFA : Forcing.ProperForcingAxiom.{u}) (hS : EmbedOfH.{u}) (hN : BasisN.{u})
    (hK : PhiPFA.{u}) (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) :
    Nonempty (SignedCover T C) := by
  classical
  -- U2: `(+F)^⊥ = −F`, `(−F)^⊥ = +F`
  have hP : perp T (orientedFamily T C) = orientedFamily T Cᵒᵈ :=
    perp_orientedFamily hPFA hS hN hC hT
  have hM : perp T (orientedFamily T Cᵒᵈ) = orientedFamily T C :=
    perp_orientedFamily_orderDual hPFA hS hN hC hT
  have hF : perp T (perp T (orientedFamily T C)) = orientedFamily T C := by rw [hP, hM]
  -- K6 for `F = +F`
  obtain ⟨U, E, hE, hU, hcov⟩ := exists_cover_of_perp_perp hK hPFA hT hF
  rw [hP] at hU
  -- the families `σF` and the signs `σ_ξ`
  let fam : Bool → Set (Set (Node.{u} β)) := fun σ ↦
    cond σ (orientedFamily T C) (orientedFamily T Cᵒᵈ)
  have hfam : ∀ σ, perp T (fam (!σ)) = fam σ := by
    intro σ
    cases σ
    · exact hP
    · exact hM
  have hfamS : ∀ σ, ∀ V ∈ fam σ, IsSubtree T V := by
    intro σ V hV
    cases σ
    · exact hV.1
    · exact hV.1
  let sgn : Omega1.{u} → Bool := fun ξ ↦ decide (U ξ ∈ orientedFamily T C)
  have hsgn : ∀ ξ, U ξ ∈ fam (sgn ξ) := by
    intro ξ
    by_cases h : U ξ ∈ orientedFamily T C
    · have h' : sgn ξ = true := decide_eq_true h
      rw [h']
      exact h
    · have h' : sgn ξ = false := decide_eq_false h
      rw [h']
      exact (hU ξ).resolve_left h
  have hUL : ∀ ξ, IsLowerSet (U ξ) := fun ξ ↦ (hfamS _ _ (hsgn ξ)).2.1
  -- `W^σ_δ = cl(⋃{U_ξ : ξ ≤ δ, σ_ξ = σ})`
  let I : Bool → Omega1.{u} → Set Omega1.{u} := fun σ δ ↦ {ξ | ξ ≤ δ ∧ sgn ξ = σ}
  let W : Bool → Omega1.{u} → Set (Node.{u} β) := fun σ δ ↦ cl T (⋃ ξ ∈ I σ δ, U ξ)
  have hUnionL : ∀ σ δ, IsLowerSet (⋃ ξ ∈ I σ δ, U ξ) := fun σ δ ↦
    isLowerSet_iUnion₂ fun ξ _ ↦ hUL ξ
  have hWL : ∀ σ δ, IsLowerSet (W σ δ) := fun σ δ ↦ isLowerSet_cl (hUnionL σ δ)
  have hWcl : ∀ σ δ, cl T (W σ δ) ⊆ W σ δ := fun σ δ ↦ (cl_cl (hUnionL σ δ)).subset
  -- U3 (i), (ii): a nonempty `W^σ_δ` is in `σF = (−σF)^⊥`
  have hWmem : ∀ σ δ, (W σ δ).Nonempty → W σ δ ∈ perp T (fam (!σ)) := by
    intro σ δ hne
    have hIne : (I σ δ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have hW0 : W σ δ = ∅ := by
        change cl T (⋃ ξ ∈ I σ δ, U ξ) = ∅
        rw [h, biUnion_empty, cl_empty]
      rw [hW0] at hne
      exact not_nonempty_empty hne
    refine cl_mem_perp hT (fun V hV ↦ (hfamS _ V hV).2.1)
      (biUnion_mem_perp ((Omega1.countable_Iic δ).mono fun ξ (hξ : ξ ∈ I σ δ) ↦ hξ.1) hIne
        fun ξ hξ ↦ ?_)
    rw [hfam, ← hξ.2]
    exact hsgn ξ
  -- U3 (iii) and the maps `f σ δ`
  have hf : ∀ σ δ, ∃ g : Node.{u} β → MooreZeta C, (W σ δ).Nonempty →
      ∀ s ∈ hatW T E (W σ δ), ∀ t ∈ hatW T E (W σ δ),
        toEndExtensionLex s < toEndExtensionLex t → g s < g t := by
    intro σ δ
    by_cases hne : (W σ δ).Nonempty
    · have hhat : hatW T E (W σ δ) ∈ fam σ := by
        rw [← hfam]
        exact hatW_mem_perp hT (fun V hV ↦ (hfamS _ V hV).2.1) (hWmem σ δ hne) (hWcl σ δ) E
      cases σ
      · obtain ⟨-, ⟨e⟩⟩ := hhat
        obtain ⟨g, hg⟩ := exists_strictMono_of_embedding e (iotaNeg C)
        exact ⟨g, fun _ ↦ hg⟩
      · obtain ⟨-, ⟨e⟩⟩ := hhat
        obtain ⟨g, hg⟩ := exists_strictMono_of_embedding e (iotaPos C)
        exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨fun _ ↦ MooreZeta.zero C, fun h ↦ absurd h hne⟩
  choose f hf using hf
  -- (COV), strict form, from K6
  have hcover : ∀ t ∈ T, t.len ∈ E → ∃ ξ < t.len, ∃ σ, ∀ δ, ξ ≤ δ → t ∈ W σ δ := by
    intro t ht htE
    obtain ⟨ξ, hξ, htU⟩ := hcov t ht htE
    exact ⟨ξ, hξ, sgn ξ, fun δ hδ ↦ subset_cl T _ (mem_biUnion (show ξ ∈ I (sgn ξ) δ from
      ⟨hδ, rfl⟩) htU)⟩
  -- (COV0): the root lies in `U_0 ⊆ W^{σ_0}_0`
  have hcover₀ : ∀ t ∈ T, t.len = ⊥ → t ∈ W (sgn ⊥) ⊥ := by
    intro t _ ht0
    have hU0 : t ∈ U ⊥ :=
      mem_of_len_eq_bot (hUL ⊥) (nonempty_of_not_countable (hfamS _ _ (hsgn ⊥)).2.2) ht0
    exact subset_cl T _ (mem_biUnion (show ⊥ ∈ I (sgn ⊥) ⊥ from ⟨le_rfl, rfl⟩) hU0)
  exact ⟨{
    isLowerSet_tree := hT.isLowerSet
    E := E
    isClub := hE
    W := W
    isLowerSet_W := hWL
    cl_W_subset := hWcl
    cover := hcover
    sign₀ := sgn ⊥
    cover₀ := hcover₀
    f := f
    strictMono := hf }⟩

/-- **Corollary U6** (Moore Thm 1.2; GF6 §1.3, §3.12, §5.1): `EmbedOfH`, `BasisN` and `PhiPFA` (K5)
imply `MooreUniversality`: under PFA, for every Countryman line `C`, every Aronszajn line `A`
embeds into `η_C`, via `A ↪o (T_A, <_lex)` (Lemma F3) and `(T_A, <_lex) ↪o η_C` (Theorem U5). -/
theorem mooreUniversality_of (hS : EmbedOfH.{u}) (hN : BasisN.{u}) (hK : PhiPFA.{u}) :
    MooreUniversality.{u} := by
  intro hPFA C _ hC A _ hA
  obtain ⟨ι⟩ := Minimality.nonempty_equiv_omega1 (IsAronszajnLine.mk_eq_aleph_one hA)
  obtain ⟨E, hE, hΔ, hTA, -⟩ := exists_lineTree ι hA
  obtain ⟨S⟩ := exists_signedCover hPFA hS hN hK hC hTA
  exact ⟨(lineNodeEmb hE.isCofinal hΔ).trans S.phiMapEmb⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
