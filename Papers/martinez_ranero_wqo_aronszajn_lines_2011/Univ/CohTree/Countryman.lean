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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Psi
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.TypeChain

/-!
# Theorem 2 and Corollary 4 (GB1b Steps 9, 10; L9)

* `isCountryman_cohTree`: **Theorem 2**, `(cohTree, <_lex)` is Countryman. The Type-Chain Theorem
  (Theorem 3) applies to `𝓕 = Ψ[T]` over `(V, π)`: `V` is countable and `π` is monotone
  (Lemma 6.1), `Ψ[T]` is coherent (Lemma 7.2) and finite-to-one (Lemma 7.3). The chains pull back
  to `T` along `Ψ`, which is strictly increasing (Lemma 7.1), by `IsCountryman.of_orderEmbedding`
  (GB1b D3).
* `isSpecialTree_cohTree`: **Corollary 4**, under PFA `cohTree` is special. G1a Theorem B is taken
  as an argument (proved in `Univ/ClubIso/`). Specialness in ZFC is not claimed (GB1b §4, N1).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Set Order CohTree

namespace CohTree

/-- `Ψ` as a map `(T, <_lex) → (Ψ[T], <_lex)` (GB1b Step 9). -/
noncomputable def blocksMap (x : toLexSet cohTree.{u}) : toLexSet (blocks '' cohTree.{u}) :=
  toLexSet.mk (blocks x.node) ⟨x.node, x.node_mem, rfl⟩

/-- **Lemma 7.1** (GB1b Step 7): `Ψ : (T, <_lex) → (Ψ[T], <_lex)` is strictly increasing. -/
theorem strictMono_blocksMap : StrictMono blocksMap.{u} := by
  intro x y hxy
  rw [toLexSet.lt_iff_key_lt] at hxy ⊢
  exact key_blocks_lt_key_blocks x.node_mem y.node_mem hxy

/-- **Lemma 7.1** (GB1b Step 7): `Ψ` is an order isomorphism of `(T, <_lex)` onto `(Ψ[T], <_lex)`;
we use it as an order embedding. -/
noncomputable def blocksEmbedding : toLexSet cohTree.{u} ↪o toLexSet (blocks '' cohTree.{u}) :=
  OrderEmbedding.ofStrictMono blocksMap strictMono_blocksMap

/-- `Ψ` is injective on `T` (Lemma 7.1). -/
theorem injOn_blocks : InjOn blocks cohTree.{u} := by
  intro u hu v hv huv
  rcases lt_trichotomy (toLex u.key) (toLex v.key) with h | h | h
  · have h' := key_blocks_lt_key_blocks hu hv h
    rw [huv] at h'
    exact absurd h' (lt_irrefl _)
  · exact Node.key_injective (toLex.injective h)
  · have h' := key_blocks_lt_key_blocks hv hu h
    rw [huv] at h'
    exact absurd h' (lt_irrefl _)

/-- `Ψ[T]` is uncountable (GB1b 4.5 and Lemma 7.1). -/
theorem not_countable_image_blocks : ¬ (blocks '' cohTree.{u}).Countable := fun h ↦
  not_countable_cohTree ((mapsTo_image blocks cohTree).countable_of_injOn injOn_blocks h)

/-- `(Ψ[T], <_lex)` is Countryman: Theorem 3 with `V`, `π`, `𝓕 = Ψ[T]` (GB1b Step 9). -/
theorem isCountryman_image_blocks : IsCountryman (toLexSet (blocks '' cohTree.{u})) :=
  isCountryman_of_coherent_finiteToOne Block.lead Block.monotone_lead _ not_countable_image_blocks
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact finite_diff_blocks hu hv)
    (by
      rintro _ ⟨u, hu, rfl⟩ N
      exact finite_lead_blocks hu N)

end CohTree

/-- **Theorem 2** (GB1b Step 9): `(cohTree, <_lex)` is Countryman. -/
theorem isCountryman_cohTree : IsCountryman (toLexSet cohTree.{u}) :=
  isCountryman_image_blocks.of_orderEmbedding blocksEmbedding
    (uncountable_toLexSet not_countable_cohTree)

/-- **Corollary 4** (GB1b Step 10): under PFA, `cohTree` is special. G1a Theorem B
(`isSpecialTree_of_pfa`, proved in `Univ/ClubIso/`) is the argument `thmB`; it is applied to the
Aronszajn tree `cohTree ⊆ 2^{<ω₁}` (Theorem 1). Specialness in ZFC is not claimed (GB1b §4, N1). -/
theorem isSpecialTree_cohTree
    (thmB : Forcing.ProperForcingAxiom.{u} →
      ∀ {S : Set (Node.{u} Bool)}, IsATree S → IsSpecialTree S)
    (hPFA : Forcing.ProperForcingAxiom.{u}) : IsSpecialTree (cohTree.{u}) :=
  thmB hPFA isATree_cohTree

/-- (H5) for `cohTree` in the form of G1b §5.2, under PFA (Corollary 4). -/
theorem exists_isSpecializing_cohTree
    (thmB : Forcing.ProperForcingAxiom.{u} →
      ∀ {S : Set (Node.{u} Bool)}, IsATree S → IsSpecialTree S)
    (hPFA : Forcing.ProperForcingAxiom.{u}) : ∃ c, IsSpecializing (cohTree.{u}) c :=
  isSpecialTree_iff_exists_isSpecializing.mp (isSpecialTree_cohTree thmB hPFA)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
