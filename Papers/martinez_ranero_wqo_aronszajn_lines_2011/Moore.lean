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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Facts
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Dichotomy.Main
import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# Moore's universality theorem and dichotomy, and their consequences in [MR]

`mooreUniversality` proves `MooreUniversality` (Moore 2009, Theorem 1.2; [MR] Theorem 1.4):
under `PFA`, every Aronszajn line embeds into `η_C` for every Countryman line `C`. The proof is
in `Univ/` (`Univ.mooreUniversality`, assembled in `Univ/Main.lean`).

`mooreDichotomy` proves `MooreDichotomy` (Moore 2009, Proposition 6.1, corrected; [MR]
Theorem 3.12): under `PFA`, every Aronszajn line is bi-embeddable with `η_C` or has a nonempty
interval bi-embeddable with `C` or with `C*`. Moore states it without proof; the proof in
`Univ/Dichotomy/` is new.

This module derives the forms used in [MR]: Theorems 1.3, 1.4 and 3.12, and the facts about
`η_C` and about Countryman lines used in Section 4.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `mooreUniversality`, `mooreDichotomy`: `MooreUniversality.{u}` and `MooreDichotomy.{u}`.
- `theorem_1_4`, `theorem_3_12`, `theorem_1_3`: [MR] Theorems 1.4, 3.12 and 1.3 (`PFA`).
- `MooreEta.equi_of_orderEmbedding`, `MooreEta.isGreatest`, `MooreEta.equi_of_isCountryman`:
  `η_C` is the greatest Aronszajn line, independent of `C` up to bi-embeddability (`PFA`).
- `IsCountryman.equi_or_equi_orderDual`: every Countryman line is bi-embeddable with `C` or with
  `C*` (`PFA`).

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorems 1.3, 1.4 and 3.12.
- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131,
  Theorem 1.2 and Proposition 6.1, DOI: 10.4310/MRL.2009.v16.n1.a12.
- J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2) 163
  (2006), no. 2, 669–688, DOI: 10.4007/annals.2006.163.669.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open OrderDual PaperLib.Order.Laver

/-- **Moore's universal Aronszajn line** (Moore 2009, Theorem 1.2; [MR] Theorem 1.4): under
`PFA`, for every Countryman line `C`, every Aronszajn line embeds into `η_C`. Proved in `Univ/`
(`Univ.mooreUniversality`). -/
theorem mooreUniversality : MooreUniversality.{u} :=
  Univ.mooreUniversality

/-- **Moore's dichotomy** (Moore 2009, Proposition 6.1, corrected; [MR] Theorem 3.12): under
`PFA`, for a Countryman line `C` and an Aronszajn line `A`, either `A` is bi-embeddable with
`η_C`, or some nonempty interval of `A` is bi-embeddable with `C` or with `C*`. Proved in
`Univ/Dichotomy/` (`Univ.mooreDichotomy`). -/
theorem mooreDichotomy : MooreDichotomy.{u} :=
  Univ.mooreDichotomy

variable {C : Type u} [LinearOrder C] {A : Type u} [LinearOrder A]

/-- **[MR] Theorem 1.4** (`PFA`, Moore): every Aronszajn line embeds into `η_C`, for any
Countryman line `C`. -/
theorem theorem_1_4 (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    (hA : Order.IsAronszajnLine A) : Nonempty (A ↪o MooreEta C) :=
  mooreUniversality hPFA C hC A hA

/-- **[MR] Theorem 3.12** (`PFA`, Moore): an Aronszajn line `A` is bi-embeddable with `η_C`,
or contains a nonempty interval bi-embeddable with `C` or with `C*`. -/
theorem theorem_3_12 (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    (hA : Order.IsAronszajnLine A) :
    Equi A (MooreEta C) ∨ ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ) :=
  mooreDichotomy hPFA C A hC hA

/-- **[MR] Theorem 1.3** (`PFA`, Moore's basis theorem for Aronszajn lines): every Aronszajn
line contains a copy of `C` or a copy of `C*`, for any Countryman line `C`.

Derived here from the dichotomy (`theorem_3_12`) and `C ⪯ η_C`. -/
theorem theorem_1_3 (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    (hA : Order.IsAronszajnLine A) : Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) := by
  rcases theorem_3_12 hPFA hC hA with h | ⟨I, -, -, h | h⟩
  · exact Or.inl (Emb.trans (MooreEta.nonempty_orderEmbedding (C := C)) h.2)
  · exact Or.inl (h.2.trans ⟨OrderEmbedding.subtype _⟩)
  · exact Or.inr (h.2.trans ⟨OrderEmbedding.subtype _⟩)

/-- Under `PFA`, an Aronszajn line into which `η_C` embeds is bi-embeddable with `η_C` ([MR],
remark opening Section 4). -/
theorem MooreEta.equi_of_orderEmbedding (hPFA : Forcing.ProperForcingAxiom.{u})
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) (h : Nonempty (MooreEta C ↪o A)) :
    Equi A (MooreEta C) :=
  ⟨theorem_1_4 hPFA hC hA, h⟩

/-- Under `PFA`, `η_C` is the greatest Aronszajn line: it is an Aronszajn line, and every
Aronszajn line embeds into it. -/
theorem MooreEta.isGreatest (hPFA : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C) :
    Order.IsAronszajnLine (MooreEta C) ∧
      ∀ (B : Type u) [LinearOrder B], Order.IsAronszajnLine B → Nonempty (B ↪o MooreEta C) :=
  ⟨hC.isAronszajnLine_mooreEta, fun _ _ hB ↦ theorem_1_4 hPFA hC hB⟩

/-- Under `PFA`, `η_C` does not depend on the Countryman line `C` up to bi-embeddability. -/
theorem MooreEta.equi_of_isCountryman (hPFA : Forcing.ProperForcingAxiom.{u})
    (hC : IsCountryman C) {C' : Type u} [LinearOrder C'] (hC' : IsCountryman C') :
    Equi (MooreEta C) (MooreEta C') :=
  ⟨theorem_1_4 hPFA hC' hC.isAronszajnLine_mooreEta,
    theorem_1_4 hPFA hC hC'.isAronszajnLine_mooreEta⟩

/-- Under `PFA`, every Countryman line `D` is bi-embeddable with `C` or with `C*`, for any
Countryman line `C` (Moore's basis theorem plus minimality). -/
theorem IsCountryman.equi_or_equi_orderDual (hPFA : Forcing.ProperForcingAxiom.{u})
    (hC : IsCountryman C) {D : Type u} [LinearOrder D] (hD : IsCountryman D) :
    Equi D C ∨ Equi D Cᵒᵈ := by
  have hma := hPFA.martinsAxiom_aleph_one
  rcases theorem_1_3 hPFA hC hD.isAronszajnLine with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl (hD.equi_of_orderEmbedding hma hC.uncountable f).symm
  · exact Or.inr (hD.equi_of_orderEmbedding hma hC.orderDual.uncountable f).symm

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
