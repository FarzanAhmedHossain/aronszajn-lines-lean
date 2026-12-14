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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsBridgeMR
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary

/-!
# Non-vacuity witnesses (ZFC)

The headline theorems of `Main.lean` and the labelled results of [MR] quantify over Aronszajn
lines, the literal class `IsLiteralA`, Countryman lines, fragmented lines and the hierarchy
`Lvl`. This file shows, in ZFC (no forcing axiom), that none of these is empty and that the
relevant dichotomies have both sides inhabited:

* there are Aronszajn lines (`nonempty_aronszajnLine`), including two incomparable ones
  (`exists_incomparable_aronszajnLines`), so the wqo of [MR] Theorem 1.2 is not about a class
  of pairwise bi-embeddable lines;
* the literal class `𝒜` contains uncountable members and countable ones
  (`isLiteralA_denseCountrymanLine`, `isLiteralA_rat`);
* the binders `IsCountryman C` and `[DenselyOrdered C]` of [MR] Lemma 4.7 and Theorem 4.5 are
  jointly satisfied, by `DenseCountrymanLine` (`denseCountrymanLine_binders`);
* `η_C` is an Aronszajn line (`isAronszajnLine_mooreEta_denseCountrymanLine`) and is not
  fragmented, while `C` itself is fragmented and lies in level `0` of the hierarchy
  (`isFragmented_self`, `lvl_zero_self`); so both sides of [MR] Theorem 4.5 are inhabited;
* [MR] Definition 3.7 (`IsAleph1Dense`) is satisfiable: `η_C` is `ℵ₁`-dense whenever `C` is an
  Aronszajn line (`MooreEta.isAleph1Dense`, `isAleph1Dense_mooreEta_denseCountrymanLine`); it
  is not a Countryman line (`MooreEta.not_isCountryman`);
* [MR]'s standing assumption, an `ℵ₁`-dense Countryman line, is satisfiable: every Countryman
  line has an `ℵ₁`-dense Countryman suborder (`exists_isCountryman_isAleph1Dense_subset`, from
  Moore's Fact 2.3, `Univ.exists_aleph1Dense_nonStationary`), so such a line exists
  (`exists_isCountryman_isAleph1Dense`).

`PFA` is **not** witnessed: it is independent of ZFC. The three results of Moore that [MR]
cites (`MooreMinimality`, `MooreUniversality`, `MooreDichotomy`) are not hypotheses of any
theorem: they are proved in this package (`Facts.lean`, `Moore.lean`).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`
- `isLiteralA_denseCountrymanLine`, `isLiteralA_rat`
- `denseCountrymanLine_binders`
- `isAronszajnLine_mooreEta_denseCountrymanLine`, `not_isFragmented_mooreEta`
- `isFragmented_self`, `lvl_zero_self`
- `MooreEta.isAleph1Dense`, `isAleph1Dense_mooreEta_denseCountrymanLine`,
  `MooreEta.not_isCountryman`
- `exists_isCountryman_isAleph1Dense_subset`, `exists_isCountryman_isAleph1Dense`

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.Laver

/-- There is an Aronszajn line in every universe (ZFC): the class of [MR] Theorems 1.2 and 4.8
is nonempty. -/
theorem nonempty_aronszajnLine : Nonempty {L : LinOrd.{u} // Order.IsAronszajnLine L} :=
  ⟨⟨LinOrd.of DenseCountrymanLine.{u}, isCountryman_denseCountrymanLine.isAronszajnLine⟩⟩

/-- There are two **incomparable** Aronszajn lines (ZFC): a Countryman line `C` and its reverse
`C*`. -/
theorem exists_incomparable_aronszajnLines :
    ∃ A B : {L : LinOrd.{u} // Order.IsAronszajnLine L},
      ¬ Nonempty (A.1 ↪o B.1) ∧ ¬ Nonempty (B.1 ↪o A.1) := by
  have hC := isCountryman_denseCountrymanLine.{u}
  refine ⟨⟨LinOrd.of DenseCountrymanLine.{u}, hC.isAronszajnLine⟩,
    ⟨LinOrd.of DenseCountrymanLine.{u}ᵒᵈ, hC.orderDual.isAronszajnLine⟩, ?_, ?_⟩
  · exact not_nonempty_iff.mpr hC.isEmpty_orderEmbedding_orderDual
  · exact not_nonempty_iff.mpr hC.isEmpty_orderDual_orderEmbedding

/-- The literal class `𝒜` of [MR] §1 has an uncountable member. -/
theorem isLiteralA_denseCountrymanLine :
    IsLiteralA DenseCountrymanLine.{u} ∧ ¬ Countable DenseCountrymanLine.{u} :=
  isAronszajnLine_iff_isLiteralA.mp isCountryman_denseCountrymanLine.isAronszajnLine

/-- The literal class `𝒜` of [MR] §1 contains countable orders, e.g. `ℚ`. -/
theorem isLiteralA_rat : IsLiteralA (ULift.{u} ℚ) :=
  IsLiteralA.of_countable _

/-- The binders `IsCountryman C` and `[DenselyOrdered C]` of [MR] Lemma 4.7 (`lemma_4_7`) and
Theorem 4.5 (`theorem_4_5`) are jointly satisfied in ZFC, by `DenseCountrymanLine`. -/
theorem denseCountrymanLine_binders :
    IsCountryman DenseCountrymanLine.{u} ∧ DenselyOrdered DenseCountrymanLine.{u} :=
  ⟨isCountryman_denseCountrymanLine, inferInstance⟩

/-- `η_C` is an Aronszajn line for the Countryman line `C = DenseCountrymanLine` (ZFC). -/
theorem isAronszajnLine_mooreEta_denseCountrymanLine :
    Order.IsAronszajnLine (MooreEta DenseCountrymanLine.{u}) :=
  isCountryman_denseCountrymanLine.isAronszajnLine_mooreEta

/-- `η_C` is not fragmented ([MR] Definition 4.1): it embeds into itself. -/
theorem not_isFragmented_mooreEta {C : Type u} [LinearOrder C] :
    ¬ IsFragmented C (MooreEta C) :=
  fun h ↦ h.2 ⟨RelEmbedding.refl _⟩

/-- A Countryman line `C` is a fragmented Aronszajn line ([MR] Definition 4.1): `η_C ⋠ C`,
since `C* ⪯ η_C` and `C* ⋠ C`. -/
theorem isFragmented_self {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    IsFragmented C C := by
  refine ⟨hC.isAronszajnLine, fun ⟨f⟩ ↦ ?_⟩
  obtain ⟨g⟩ := MooreEta.nonempty_orderDual_orderEmbedding (C := C)
  exact hC.isEmpty_orderDual_orderEmbedding.false (g.trans f)

/-- Every line `C` lies in level `0` of its own hierarchy ([MR] Definition 4.4, repaired). -/
theorem lvl_zero_self (C : Type u) [LinearOrder C] : Lvl C 0 (LinOrd.of C) :=
  Lvl.base (Or.inl ⟨RelEmbedding.refl _⟩)

/-! ### An `ℵ₁`-dense line -/

namespace MooreEta

variable {C : Type u} [LinearOrder C]

/-- The sequence `f ∈ η_C` with its `m`-th coordinate replaced by `z`. -/
private def setAt (f : MooreEta C) (m : ℕ) (z : MooreZeta C) : MooreEta C :=
  ⟨toLex (Function.update (ofLex f.1) m z), by
    obtain ⟨N, hN⟩ := f.2
    refine ⟨max N (m + 1), fun n hn ↦ ?_⟩
    rw [ofLex_toLex, Function.update_of_ne (by omega)]
    exact hN n (le_of_max_le_left hn)⟩

/-- The point `c` of the copy of `C` in `ζ_C = C* + 1 + C`. -/
private def pos (c : C) : MooreZeta C := toLex (Sum.inr (toLex (Sum.inr c)))

/-- The point `c` of the copy of `C*` in `ζ_C = C* + 1 + C`. -/
private def neg (c : C) : MooreZeta C := toLex (Sum.inl (OrderDual.toDual c))

private theorem neg_lt_zero (c : C) : neg c < MooreZeta.zero C :=
  Sum.Lex.inl_lt_inr _ _

private theorem zero_lt_pos (c : C) : MooreZeta.zero C < pos c :=
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

omit [LinearOrder C] in
private theorem pos_injective : Function.Injective (pos (C := C)) := fun c c' h ↦ by
  simpa [pos] using h

/-- If `f < g` and `m` lies beyond both the first difference of `f` and `g` and the support of
`f`, then every modification of `f` at `m` stays below `g`. -/
private theorem setAt_lt {f g : MooreEta C} (h : f < g) :
    ∃ M, ∀ m, M ≤ m → ∀ z, setAt f m z < g := by
  obtain ⟨i, hi, hlt⟩ := lt_iff.mp h
  refine ⟨i + 1, fun m hm z ↦ lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩⟩
  · change Function.update (ofLex f.1) m z j = _
    rw [Function.update_of_ne (by omega)]
    exact hi j hj
  · change Function.update (ofLex f.1) m z i < _
    rwa [Function.update_of_ne (by omega)]

/-- Raising a vanishing coordinate of `f` to a point of `C` gives an element above `f`. -/
private theorem lt_setAt_pos {f : MooreEta C} {m : ℕ} (hm : ofLex f.1 m = MooreZeta.zero C)
    (c : C) : f < setAt f m (pos c) := by
  refine lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩
  · change _ = Function.update (ofLex f.1) m (pos c) j
    rw [Function.update_of_ne (by omega)]
  · change _ < Function.update (ofLex f.1) m (pos c) m
    rw [Function.update_self, hm]
    exact zero_lt_pos c

/-- Lowering a vanishing coordinate of `f` to a point of `C*` gives an element below `f`. -/
private theorem setAt_neg_lt {f : MooreEta C} {m : ℕ} (hm : ofLex f.1 m = MooreZeta.zero C)
    (c : C) : setAt f m (neg c) < f := by
  refine lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩
  · change Function.update (ofLex f.1) m (neg c) j = _
    rw [Function.update_of_ne (by omega)]
  · change Function.update (ofLex f.1) m (neg c) m < _
    rw [Function.update_self, hm]
    exact neg_lt_zero c

omit [LinearOrder C] in
private theorem setAt_injective (f : MooreEta C) (m : ℕ) :
    Function.Injective fun c : C ↦ setAt f m (pos c) := fun c c' h ↦ by
  have := congrArg (fun g : MooreEta C ↦ ofLex g.1 m) h
  simp only [setAt, ofLex_toLex, Function.update_self] at this
  exact pos_injective this

/-- **`η_C` is `ℵ₁`-dense** ([MR] Definition 3.7) whenever `C` is an Aronszajn line (ZFC):
`#η_C = ℵ₁`, `η_C` has no end-points, and every nonempty open interval `(f, g)` has `ℵ₁`
elements, since it contains a copy of `C` obtained by changing `f` at one coordinate beyond its
support and beyond the first difference of `f` and `g`. -/
theorem isAleph1Dense (hC : Order.IsAronszajnLine C) : IsAleph1Dense (MooreEta C) := by
  have hmk : Cardinal.mk (MooreEta C) = Cardinal.aleph 1 :=
    IsAronszajnLine.mk_eq_aleph_one (isAronszajnLine hC)
  have := hC.uncountable
  obtain ⟨c⟩ : Nonempty C := inferInstance
  refine ⟨hmk, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, fun f g hfg ↦ ?_⟩
  · obtain ⟨N, hN⟩ := f.2
    exact ⟨_, setAt_neg_lt (hN N le_rfl) c⟩
  · obtain ⟨N, hN⟩ := f.2
    exact ⟨_, lt_setAt_pos (hN N le_rfl) c⟩
  · obtain ⟨N, hN⟩ := f.2
    obtain ⟨M, hM⟩ := setAt_lt hfg
    have hm := hN (max N M) (le_max_left _ _)
    refine le_antisymm ((Cardinal.mk_set_le _).trans hmk.le) ?_
    rw [← IsAronszajnLine.mk_eq_aleph_one hC]
    exact Cardinal.mk_le_of_injective (f := fun c ↦ (⟨setAt f (max N M) (pos c),
      lt_setAt_pos hm c, hM _ (le_max_right _ _) _⟩ : Set.Ioo f g))
      fun c c' h ↦ setAt_injective f _ (congrArg Subtype.val h)

/-- For an uncountable `C`, `η_C` is **not** a Countryman line: it contains both `C` and `C*`,
and no uncountable order embeds both into a Countryman line and into its reverse. -/
theorem not_isCountryman [Uncountable C] : ¬ IsCountryman (MooreEta C) := fun hD ↦
  not_countable_iff.mpr ‹Uncountable C›
    (hD.countable_of_orderEmbedding_of_orderEmbedding_orderDual nonempty_orderEmbedding.some
      (emb_dual_left.mp nonempty_orderDual_orderEmbedding).some)

end MooreEta

/-- [MR] Definition 3.7 is satisfiable in ZFC: `η_C` for `C = DenseCountrymanLine` is an
`ℵ₁`-dense line. It is an Aronszajn line but not a Countryman line
(`MooreEta.not_isCountryman`); an `ℵ₁`-dense *Countryman* line, as fixed in [MR], is given by
`exists_isCountryman_isAleph1Dense` below. -/
theorem isAleph1Dense_mooreEta_denseCountrymanLine :
    IsAleph1Dense (MooreEta DenseCountrymanLine.{u}) :=
  MooreEta.isAleph1Dense isCountryman_denseCountrymanLine.isAronszajnLine

/-! ### An `ℵ₁`-dense Countryman line -/

/-- Every Countryman line `C` has an `ℵ₁`-dense ([MR] Definition 3.7) Countryman suborder (ZFC).
By Moore's Fact 2.3 (`Univ.exists_aleph1Dense_nonStationary`), `C` has an uncountable subset `S`
in which every interval `(a, b)` with `a < b` in `S ∪ {−∞, +∞}` is uncountable; `S` is a
Countryman line, so `#S = ℵ₁`, and for lines of cardinality `ℵ₁` this is Definition 3.7
(`Univ.isAleph1Dense_iff_mr`). -/
theorem exists_isCountryman_isAleph1Dense_subset {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) : ∃ S : Set C, IsCountryman S ∧ IsAleph1Dense S := by
  obtain ⟨S, hSc, hSd, -⟩ := Univ.exists_aleph1Dense_nonStationary hC.isAronszajnLine
  have hS : IsCountryman S := hC.subtype S hSc
  exact ⟨S, hS, (Univ.isAleph1Dense_iff_mr
    (IsAronszajnLine.mk_eq_aleph_one hS.isAronszajnLine)).mp hSd⟩

/-- **[MR]'s standing assumption is satisfiable in ZFC**: there is an `ℵ₁`-dense Countryman line
(an `ℵ₁`-dense suborder of `DenseCountrymanLine`). -/
theorem exists_isCountryman_isAleph1Dense :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ IsAleph1Dense C := by
  obtain ⟨S, hS, hd⟩ :=
    exists_isCountryman_isAleph1Dense_subset isCountryman_denseCountrymanLine.{u}
  exact ⟨S, inferInstance, hS, hd⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
