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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.PhiTranslate
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.ReadOff

/-!
# K-gate, part 9: `phiPFA : PhiPFA` (K §3.10.1; GF6 §3.11.0, §5.1)

* `phiPFA` (**Theorem K5** = [U] Thm 4.2 in the `PhiProp` form): under PFA, for every A-tree
  `T ⊆ β^{<ω₁}` and every family `F` of subtrees of `T`, `PhiProp T F` holds.

The proof is Proposition K5a (`KGate.klmvPhi_of_pfa`: PFA gives `KLMVPhi T F`, via the reflection
posets `𝒫_i` of K §2–§3.8, proper by K3′ and generic for `ℵ₁` dense sets by PFA) followed by
GF6 Lemma K5T (`KGate.phiProp_of_klmvPhi`, ZFC). Neither step uses `Countable β`; it is part of the
statement `PhiPFA` because that is the form in which K5 is consumed (GF6 K6, G3 U.3).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- **`phiPFA`** (K §3.10.1: Theorem K5 = [U] Thm 4.2; GF6 §5.1 `PhiPFA`): under PFA, for every
countable `β`, every A-tree `T ⊆ β^{<ω₁}` and every family `F` of subtrees of `T`, `PhiProp T F`
holds. Proposition K5a (`KGate.klmvPhi_of_pfa`) gives [KLMV]'s `ϕ(F)` as `KLMVPhi T F`, and GF6
Lemma K5T (`KGate.phiProp_of_klmvPhi`) translates it into `PhiProp T F`. -/
theorem phiPFA : PhiPFA.{u} := by
  intro hPFA β _ T hT F hF
  exact KGate.phiProp_of_klmvPhi (KGate.klmvPhi_of_pfa hPFA hT hF)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
