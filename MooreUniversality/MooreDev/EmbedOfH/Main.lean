/-
G2 unit (`embedOfH`), file E11: the theorem `embedOfH : EmbedOfH`.
Development harness only (MooreDev); see `MooreDev/EmbedOfH/PROGRESS.md`.
-/
module

public import MooreDev.EmbedOfH.Density
public import MooreDev.EmbedOfH.Proper
public import MooreDev.EmbedOfH.ReadOff

/-!
# G2 E11: `EmbedOfH` (G2 §1.3, Theorems A and A\*)

* `G2.embedOfHStar` (**Theorem A\***): under PFA, for `A` Aronszajn and `D` Countryman, ℵ₁-dense
  and non-stationary with `(H*)(A, D)`, `A ↪o D`.
* `embedOfH` (**Theorem A**, `EmbedOfH`): the same with `(H)(A, D)`, via Proposition B
  (`(H) ⟹ (H*)`, G2 §3.2).

The proof applies PFA to the single poset `P` of G2 §3.4 (in `V`): it is proper by Theorem 3.6
(`G2.isProper`), the sets `D_a` are dense by Lemma 3.5 (`G2.isDense_denseSet`), and a filter meeting
all `D_a` yields the embedding (G2 §3.7, `G2.nonempty_orderEmbedding_of_pfa`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

namespace G2

/-- **Theorem A\*** (G2 §1.3): under PFA, if `A` is an Aronszajn line and `D` is a Countryman,
ℵ₁-dense, non-stationary line with `(H*)(A, D)`, then `A ↪o D`. -/
theorem embedOfHStar (hPFA : Forcing.ProperForcingAxiom.{u}) {A D : Type u} [LinearOrder A]
    [LinearOrder D] (hA : Order.IsAronszajnLine A) (hC : IsCountryman D) (hAD : IsAleph1Dense D)
    (hNS : IsNonStationary D) (hH : HStar A D) : Nonempty (A ↪o D) := by
  obtain ⟨𝔡⟩ := Data.exists_data hA hC.isAronszajnLine hNS
  have : Forcing.IsProper (Cond 𝔡) := isProper hA hC.isAronszajnLine hH 𝔡
  exact nonempty_orderEmbedding_of_pfa hPFA 𝔡 (fun a ↦ isDense_denseSet hAD a)
    (IsAronszajnLine.mk_eq_aleph_one hA).le

end G2

/-- **`EmbedOfH`** (G2 §1.3, Theorem A): under PFA, if `A` is an Aronszajn line and `D` is a
Countryman, ℵ₁-dense, non-stationary line such that every uncountable `X ⊆ A` contains a copy of
`D`, then `A ↪o D`. Proposition B (G2 §3.2) reduces it to Theorem A\*. -/
theorem embedOfH : EmbedOfH.{u} := by
  intro hPFA A _ D _ hA hC hAD hNS hH
  exact G2.embedOfHStar hPFA hA hC hAD hNS (G2.hStar_of_forall_embedding hC hH)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
