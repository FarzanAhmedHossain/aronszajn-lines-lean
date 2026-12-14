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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.PhiPFA
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Main

/-!
# Moore's universality theorem (GF6 §5.1)

* `mooreUniversality : MooreUniversality.{u}` (Moore 2009, Thm 1.2; GF6 §1.3 Corollary U6): under
  PFA, for every Countryman line `C`, every Aronszajn line embeds into `η_C = MooreEta C`. It is
  `mooreUniversality_of embedOfH BasisN.basisN phiPFA`.
* `mooreMinimality : MooreMinimality.{u}` (Moore 2007 / Todorčević; GF6 §1.3 Theorem M8) is
  proved in `Univ/Minimality/Main.lean`, which this module imports publicly.

Both are restated at the top level of the package (`Facts.lean`, `Moore.lean`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- **Moore's universal Aronszajn line** (J. T. Moore, *A universal Aronszajn line*, Math. Res.
Lett. 16 (2009), Thm 1.2; GF6 §1.3 Corollary U6, §5.1): under PFA, for every Countryman line `C`,
every Aronszajn line embeds into `η_C`. Assembled from `mooreUniversality_of` (GF6 §3.9–§3.12)
and the proved hypotheses `embedOfH` (`EmbedOfH`), `BasisN.basisN` (`BasisN`) and `phiPFA` (K5). -/
theorem mooreUniversality : MooreUniversality.{u} :=
  mooreUniversality_of embedOfH BasisN.basisN phiPFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
