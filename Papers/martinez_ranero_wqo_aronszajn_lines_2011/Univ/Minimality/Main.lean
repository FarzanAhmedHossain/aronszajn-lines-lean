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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.MA

/-!
# Theorem M8 (GF6 §3.8): `MooreMinimality`

Under `MA_ℵ₁`, every Countryman line `D` embeds into each of its uncountable suborders `S`
(Moore 2007, Theorem 1.6; [MR] Fact 3.10; the minimality half of Moore 2009, Theorem 1.2).

Proof (GF6 §3.8): `↥S` is Countryman, hence Aronszajn; Theorem F6 gives an uncountable
`S' ⊆ S` that is ℵ₁-dense and non-stationary; Theorem S3-MA (`embed_of_countryman`), applied to
the Countryman line `D`, the line `↥S'` and the inclusion `↥S' ↪o D`, gives `D ↪o ↥S'`, and
`↥S' ↪o ↥S`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open Minimality

/-- **Theorem M8** (GF6 §1.3, §3.8): `MA_ℵ₁` implies that every Countryman line embeds into each
of its uncountable suborders. Unconditional: it uses Theorem F6 (`exists_aleph1Dense_nonStationary`)
and Theorem S3-MA (`embed_of_countryman`). -/
theorem mooreMinimality : MooreMinimality.{u} := by
  intro hMA D _ hD S hS
  have hSc : ¬ S.Countable := fun h ↦ not_countable (α := S) h.to_subtype
  obtain ⟨S', -, hS'd, hS'ns⟩ :=
    exists_aleph1Dense_nonStationary (hD.subtype S hSc).isAronszajnLine
  obtain ⟨g⟩ := embed_of_countryman hMA hD hS'd hS'ns
    ((OrderEmbedding.subtype (· ∈ S')).trans (OrderEmbedding.subtype (· ∈ S)))
  exact ⟨g.trans (OrderEmbedding.subtype (· ∈ S'))⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
