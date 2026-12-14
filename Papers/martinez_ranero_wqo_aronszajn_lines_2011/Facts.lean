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
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreStatements
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# [MR] Facts 3.10 and 3.11: minimality of Countryman lines under `MA(ℵ₁)`

`mooreMinimality` proves the statement `MooreMinimality` (Moore 2007, Theorem 1.6; [MR]
Fact 3.10): under `MA(ℵ₁)`, every Countryman line embeds into each of its uncountable suborders.
The proof is in `Univ/Minimality/`. This module derives the consequences used in [MR]: Facts 3.10
and 3.11, and the bi-embeddability of a Countryman line with each of its uncountable suborders
and with each uncountable line embedding into it.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `mooreMinimality`: Moore's minimality theorem, `MooreMinimality.{u}`.
- `fact_3_10`, `fact_3_11`: [MR] Facts 3.10 and 3.11 (`MA(ℵ₁)`), for every Countryman line;
  `fact_3_10_of_pfa`, `fact_3_11_of_pfa`: the same under `PFA`.
- `IsCountryman.equi_of_orderEmbedding`: an uncountable line embedding into a Countryman line `C`
  is bi-embeddable with `C` (`MA(ℵ₁)`).

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Facts 3.10 and 3.11.
- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), no. 2, 437–457, Theorem 1.6, DOI: 10.1307/mmj/1187647002.
- S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics 263,
  Birkhäuser (2007), Theorem 2.1.12.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.Laver

/-- **Minimality of Countryman lines** (Moore 2007, Theorem 1.6; [MR] Fact 3.10, citing
Todorčević's *Walks*): `MA(ℵ₁)` implies that every Countryman line embeds into each of its
uncountable suborders. Proved in `Univ/Minimality/` (`Univ.mooreMinimality`). -/
theorem mooreMinimality : MooreMinimality.{u} :=
  Univ.mooreMinimality

variable {C : Type u} [LinearOrder C]

/-- **[MR] Fact 3.10** (`MA(ℵ₁)`): a Countryman line `C` is bi-embeddable with each of its
uncountable suborders.

[MR] states this for its fixed (`ℵ₁`-dense) Countryman line `C`; it is stated here for every
Countryman line. -/
theorem fact_3_10 (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (S : Set C) (hS : Uncountable S) : Equi C S :=
  ⟨mooreMinimality hma C hC S hS, ⟨OrderEmbedding.subtype _⟩⟩

/-- **[MR] Fact 3.11** (`MA(ℵ₁)`): a Countryman line `C` is bi-embeddable with its
lexicographic square `C ×ₗ C`.

[MR] proves this from Fact 3.10 and Fact 3.9 (a Countryman line contains no Suslin suborder)
for its fixed `ℵ₁`-dense `C`. Here it is proved for every Countryman line, without Fact 3.9:
`C ×ₗ C` is itself Countryman (`IsCountryman.lexSquare`), so by minimality it embeds into the
copy `{(c, c₀) : c ∈ C}` of `C`. -/
theorem fact_3_11 (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) : Equi C (C ×ₗ C) := by
  have : Uncountable C := hC.uncountable
  obtain ⟨f⟩ : Emb C (C ×ₗ C) := emb_lex_left
  have hS : Uncountable (Set.range f) := f.orderIso.toEquiv.uncountable_iff.mp inferInstance
  obtain ⟨g⟩ := mooreMinimality hma _ hC.lexSquare _ hS
  exact ⟨⟨f⟩, ⟨g.trans f.orderIso.symm.toOrderEmbedding⟩⟩

/-- [MR] Fact 3.10 under `PFA` (which implies `MA(ℵ₁)`). -/
theorem fact_3_10_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    (S : Set C) (hS : Uncountable S) : Equi C S :=
  fact_3_10 hPFA.martinsAxiom_aleph_one hC S hS

/-- [MR] Fact 3.11 under `PFA` (which implies `MA(ℵ₁)`). -/
theorem fact_3_11_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C) :
    Equi C (C ×ₗ C) :=
  fact_3_11 hPFA.martinsAxiom_aleph_one hC

/-- Under `MA(ℵ₁)`, an uncountable order embedding into a Countryman line `C` is bi-embeddable
with `C`. -/
theorem IsCountryman.equi_of_orderEmbedding
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C)
    {D : Type u} [LinearOrder D] (hD : Uncountable D) (f : D ↪o C) : Equi D C := by
  have hS : Uncountable (Set.range f) := f.orderIso.toEquiv.uncountable_iff.mp hD
  obtain ⟨g⟩ := mooreMinimality hma C hC _ hS
  exact ⟨⟨f⟩, ⟨g.trans f.orderIso.symm.toOrderEmbedding⟩⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
