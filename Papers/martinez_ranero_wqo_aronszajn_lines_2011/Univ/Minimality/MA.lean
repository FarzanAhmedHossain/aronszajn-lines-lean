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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.ChainClub

/-!
# Theorem S3-MA (GF6 §3.6): `MA_ℵ₁` embeds a Countryman line into its ℵ₁-dense non-stationary
suborders

`embed_of_countryman`: under `MA_ℵ₁`, if `A` is Countryman, `D` is ℵ₁-dense and non-stationary
and `f : D ↪o A`, then `A ↪o D`.

The proof (GF6 §3.6.1, §3.6.4): fix enumerations, a non-stationarity filtration of `D` and chains
`K_m` covering `A × A`; take a club `E` of admissible promises (`IsGood`, Lemma W) inside `E_f`
(M0) and every `E_{K_m}` (M1); apply `MA_ℵ₁` to `Q = RespCond ιA ιD E` (ccc by Prop CCC) and the
`ℵ₁` dense sets `D_a` (Prop DENS); read off the embedding from the generic filter.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

open Order Set Cardinal

/-- An enumeration of a line of size `ℵ₁` by `ω₁`. -/
theorem nonempty_equiv_omega1 {L : Type u} (hL : #L = ℵ₁) : Nonempty (L ≃ Omega1.{u}) := by
  rw [← Cardinal.eq, hL, mk_toType, card_ord]

/-- **Read-off** (GF6 §3.6.4): a filter of `Q` meeting every `D_a` yields `A ↪o D`. -/
theorem nonempty_orderEmbedding_of_generic {A D : Type u} [LinearOrder A] [LinearOrder D]
    {ιA : A ≃ Omega1.{u}} {ιD : D ≃ Omega1.{u}} {E : Set Omega1.{u}}
    (G : Order.PFilter (RespCond ιA ιD E)) (hG : ∀ a, (domSet ιA ιD E a ∩ (G : Set _)).Nonempty) :
    Nonempty (A ↪o D) := by
  choose q hq using hG
  choose g hg using fun a ↦ (hq a).1
  have hmono : StrictMono g := by
    intro a a' haa'
    obtain ⟨r, hr, hr'⟩ := compatible_iff.mp
      (Order.PFilter.compatible_of_mem (hq a).2 (hq a').2)
    have h1 : (a, g a) ∈ r.graph := RespCond.le_iff.mp hr (hg a)
    have h2 : (a', g a') ∈ r.graph := RespCond.le_iff.mp hr' (hg a')
    exact (r.orderCond _ h1 _ h2).mp haa'
  exact ⟨OrderEmbedding.ofStrictMono g hmono⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Order Set Cardinal Minimality

/-- **Theorem S3-MA** (GF6 §3.6; Moore Thm 3.1 via Lemma 3.10): under `MA_ℵ₁`, if `A` is
Countryman, `D` is ℵ₁-dense and non-stationary, and `D ↪o A`, then `A ↪o D`. -/
theorem embed_of_countryman (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A D : Type u} [LinearOrder A] [LinearOrder D] (hA : IsCountryman A) (hD : IsAleph1Dense D)
    (hns : IsNonStationary D) (f : D ↪o A) : Nonempty (A ↪o D) := by
  have hA' : Order.IsAronszajnLine A := hA.isAronszajnLine
  have hDC : IsCountryman D := hA.of_orderEmbedding f hD.1
  have hD' : Order.IsAronszajnLine D := hDC.isAronszajnLine
  obtain ⟨ιA⟩ := nonempty_equiv_omega1 hA.mk_eq_aleph_one
  obtain ⟨ιD⟩ := nonempty_equiv_omega1 hDC.mk_eq_aleph_one
  obtain ⟨Dfil, hfc, hfm, hfl, hfu, hcomp⟩ := hns
  obtain ⟨K, hKcov, hKch⟩ := hA.exists_isChain
  obtain ⟨E, hE, hEP⟩ := ((clubMany_isGood ιA ιD Dfil hA' hD' hD hfc hfm hfl hfu).and
    ((clubMany_coherent hD' ιA ιD f).and
      (clubMany_forall_nat fun m ↦ clubMany_chain_iff hA' ιA (hKch m)))).exists_club
  have hEW : ∀ ε ∈ E, IsGood ιA ιD Dfil ε := fun ε hε ↦ (hEP hε).1
  have hyp : CCCHyp ιA ιD E f K :=
    { aronszajnA := hA'
      aronszajnD := hD'
      club := hE
      not_isMin := fun ε hε ↦ (hEW ε hε).not_isMin
      cover := hKcov
      chain := hKch
      chain_delta := fun ε hε m ↦ (hEP hε).2.2 m
      coherent := fun ε hε ↦ (hEP hε).2.1 }
  have hne : NoEndpoints Dfil := hcomp
  obtain ⟨G, hG⟩ := martinsAxiom_iff.mp hMA (RespCond ιA ιD E) (hasCCC hyp)
    (range (domSet ιA ιD E)) (by
      rintro _ ⟨a, rfl⟩
      exact isDenseSet_domSet hE hEW hne hD a)
    (mk_range_le.trans_eq hA.mk_eq_aleph_one)
  exact nonempty_orderEmbedding_of_generic G fun a ↦ hG _ ⟨a, rfl⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
