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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Poset

/-!
# G2 E11a: applying PFA and reading off the embedding (G2 §3.7)

* `nonempty_orderEmbedding_of_generic`: if a filter `G ⊆ P` meets every `D_a`, then
  `f = ⋃ {q_p : p ∈ G}` is an order embedding `A ↪o D` (directedness of `Order.PFilter`).
* `nonempty_orderEmbedding_of_pfa`: under PFA, if `P` is proper and every `D_a` is dense, then
  `A ↪o D` (the family `{D_a : a ∈ A}` has size `≤ #A = ℵ₁`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set Cardinal

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- **Read-off** (G2 §3.7): a filter meeting every `D_a` yields `A ↪o D`. For `a <_A a'` a common
extension `r ∈ G` of the witnesses for `a` and `a'` contains both pairs, and `q_r` is
order-preserving. -/
theorem nonempty_orderEmbedding_of_generic (𝔡 : Data A D) (G : Order.PFilter (Cond 𝔡))
    (hG : ∀ a, ∃ p ∈ G, p ∈ 𝔡.denseSet a) : Nonempty (A ↪o D) := by
  choose p hpG d hd using hG
  refine ⟨OrderEmbedding.ofStrictMono d fun a a' haa' ↦ ?_⟩
  obtain ⟨r, -, hr1, hr2⟩ := G.directed (p a) (hpG a) (p a') (hpG a')
  have h1 : (a, d a) ∈ r.q := hr1.2 (hd a)
  have h2 : (a', d a') ∈ r.q := hr2.2 (hd a')
  exact (r.isCond.iso _ h1 _ h2).mp haa'

/-- **PFA application** (G2 §3.7): under PFA, if `P` is proper and every `D_a` is dense, then
`A ↪o D`. -/
theorem nonempty_orderEmbedding_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (𝔡 : Data A D)
    [Forcing.IsProper (Cond 𝔡)] (hdense : ∀ a, Forcing.IsDense (𝔡.denseSet a))
    (hA : #A ≤ ℵ₁) : Nonempty (A ↪o D) := by
  obtain ⟨G, hG⟩ := hPFA (Cond 𝔡) (range 𝔡.denseSet) (by rintro _ ⟨a, rfl⟩; exact hdense a)
    (mk_range_le.trans hA)
  refine nonempty_orderEmbedding_of_generic 𝔡 G fun a ↦ ?_
  obtain ⟨p, hpD, hpG⟩ := hG (𝔡.denseSet a) (mem_range_self a)
  exact ⟨p, hpG, hpD⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
