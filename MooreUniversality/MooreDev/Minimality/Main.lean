/-
Unit MIN (`mooreMinimality`), Moore 2009 "A universal Aronszajn line", Thm 1.2.
Development harness only (MooreDev); see `MooreDev/Minimality/PROGRESS.md`.
-/
module

public import MooreDev.Minimality.MA
public import MooreDev.Minimality.NonStationary
public import MooreDev.Minimality.LineTree
public import MooreDev.Minimality.TreeLex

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
