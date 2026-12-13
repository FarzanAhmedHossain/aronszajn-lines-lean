/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source attribution (new proof of a stated result):
   Statement from: Justin Tatch Moore, "A universal Aronszajn line", Math. Res. Lett. 16 (2009),
   121-131, Proposition 6.1, stated there without proof; cited as Theorem 3.12 in Carlos
   Martinez-Ranero, "Well-quasi-ordering Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1, which is copyright (c) the author(s) and licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). The proof of Proposition 6.1 in this
   unit is new (AI-generated Lean 4 formalization) and is not adapted from either paper; it uses
   [MR] Fact 3.11 and the definitions and theorems of the Martinez-Ranero work package. The
   statement on [MR] p. 205 (Theorem W) is likewise taken from [MR]; its proof here is new. No
   endorsement by the original authors is implied. See README.md.
-/

public import MooreDev.Dichotomy.Fusion

/-!
# Moore's dichotomy, part 3: mixed lines contain `η_C`

Third file of the proof of Moore's dichotomy (Moore 2009, Proposition 6.1; [MR] Theorem 3.12).
It proves the mixed case under `MA(ℵ₁)` alone:

**(★′)** If `C` is Countryman and the Aronszajn line `A` is `C`-mixed, then `η_C ⪯ A`.

The splitting lemma (`exists_split`) splits a pointed interval `(J, x)` of a mixed line: choose
admissible points `k < x < l` of `J` (Lemma AP); the mixed hypothesis gives `C* ⪯ J ∩ (-∞, k)` and
`C ⪯ J ∩ (l, ∞)`; Lemma F turns these into families of uncountable intervals ordered as `C*` and
as `C`; admissible points make them pointed intervals; and `(J ∩ (k, l), x)` is the centre piece.
The fusion of `Fusion.lean`, started at `(A, x₀)` for an admissible `x₀`, gives `η_C ↪o A`.

## Main declarations

- `exists_split`: the splitting lemma for `C`-mixed Aronszajn lines (`MA(ℵ₁)`).
- `emb_of_mixed`: (★′), a `C`-mixed Aronszajn line contains a copy of `η_C` (`MA(ℵ₁)`).

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Fact 3.11 and Theorem 3.12.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open PaperLib.Order.Laver Set

namespace Dichotomy

section Split

variable {A : Type u} [LinearOrder A] {C : Type u} [LinearOrder C]

/-- **Splitting lemma** (`MA(ℵ₁)`). In a `C`-mixed Aronszajn line, every pointed interval
`(J, x)` splits into pointed intervals `(J_z, x_z)` (`z ∈ ζ_C`) with `J_z ⊆ J` (S1),
`J_z < J_{z'}` for `z < z'` (S2) and `x_0 = x` (S3). These are the hypotheses of the fusion lemma
`phi_strictMono`. -/
theorem exists_split (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) (hmix : Mixed C A) (P : PInt A) :
    ∃ Q : MooreZeta C → PInt A, (Q (MooreZeta.zero C)).x = P.x ∧ (∀ z, (Q z).J ⊆ P.J) ∧
      ∀ z z', z < z' → ∀ y ∈ (Q z).J, ∀ y' ∈ (Q z').J, y < y' := by
  obtain ⟨k, ⟨hkJ, hkx⟩, hk1, hk2⟩ := exists_admissible hA P.left
  obtain ⟨l, ⟨hlJ, hxl⟩, hl1, hl2⟩ := exists_admissible hA P.right
  have hK'c : (P.J ∩ Iio k).OrdConnected := P.conn.inter ordConnected_Iio
  have hs1 : (P.J ∩ Iio P.x) ∩ Iio k ⊆ P.J ∩ Iio k := fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  have hK'u : ¬ (P.J ∩ Iio k).Countable := fun h ↦ hk1 (h.mono hs1)
  have hL'c : (P.J ∩ Ioi l).OrdConnected := P.conn.inter ordConnected_Ioi
  have hs2 : (P.J ∩ Ioi P.x) ∩ Ioi l ⊆ P.J ∩ Ioi l := fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  have hL'u : ¬ (P.J ∩ Ioi l).Countable := fun h ↦ hl2 (h.mono hs2)
  obtain ⟨-, ⟨eN⟩⟩ := hmix _ hK'c hK'u
  obtain ⟨⟨eP⟩, -⟩ := hmix _ hL'c hL'u
  obtain ⟨JN, hJNc, hJNu, hJNs, hJNo⟩ := exists_family hMA hC.orderDual hK'c eN
  obtain ⟨JP, hJPc, hJPu, hJPs, hJPo⟩ := exists_family hMA hC hL'c eP
  choose xN hxN using fun d ↦ exists_admissible hA (hJNu d)
  choose xP hxP using fun c ↦ exists_admissible hA (hJPu c)
  let FN : Cᵒᵈ → PInt A := fun d ↦ ⟨JN d, xN d, (hxN d).1, hJNc d, (hxN d).2.1, (hxN d).2.2⟩
  let FP : C → PInt A := fun c ↦ ⟨JP c, xP c, (hxP c).1, hJPc c, (hxP c).2.1, (hxP c).2.2⟩
  have hs3 : (P.J ∩ Iio P.x) ∩ Ioi k ⊆ (P.J ∩ Ioo k l) ∩ Iio P.x := fun _ hy ↦
    ⟨⟨hy.1.1, hy.2, hy.1.2.trans hxl⟩, hy.1.2⟩
  have hmidl : ¬ ((P.J ∩ Ioo k l) ∩ Iio P.x).Countable := fun h ↦ hk2 (h.mono hs3)
  have hs4 : (P.J ∩ Ioi P.x) ∩ Iio l ⊆ (P.J ∩ Ioo k l) ∩ Ioi P.x := fun _ hy ↦
    ⟨⟨hy.1.1, hkx.trans hy.1.2, hy.2⟩, hy.1.2⟩
  have hmidr : ¬ ((P.J ∩ Ioo k l) ∩ Ioi P.x).Countable := fun h ↦ hl1 (h.mono hs4)
  let mid : PInt A := ⟨P.J ∩ Ioo k l, P.x, ⟨P.mem, hkx, hxl⟩, P.conn.inter ordConnected_Ioo,
    hmidl, hmidr⟩
  let Q : MooreZeta C → PInt A := fun z ↦
    Sum.elim FN (fun w ↦ Sum.elim (fun _ ↦ mid) FP (ofLex w)) (ofLex z)
  -- regions
  have hQN : ∀ d, (Q (toLex (Sum.inl d))).J ⊆ P.J ∩ Iio k := fun d ↦ hJNs d
  have hQ0 : (Q (MooreZeta.zero C)).J ⊆ P.J ∩ Ioo k l := subset_rfl
  have hQP : ∀ c, (Q (toLex (Sum.inr (toLex (Sum.inr c))))).J ⊆ P.J ∩ Ioi l := fun c ↦ hJPs c
  refine ⟨Q, rfl, fun z ↦ ?_, fun z z' hzz' y hy y' hy' ↦ ?_⟩
  · rcases zeta_cases z with ⟨d, rfl⟩ | rfl | ⟨c, rfl⟩
    · exact fun y hy ↦ (hQN d hy).1
    · exact fun y hy ↦ (hQ0 hy).1
    · exact fun y hy ↦ (hQP c hy).1
  · rcases zeta_cases z with ⟨d, rfl⟩ | rfl | ⟨c, rfl⟩ <;>
      rcases zeta_cases z' with ⟨d', rfl⟩ | rfl | ⟨c', rfl⟩
    · exact hJNo d d' (Sum.Lex.inl_lt_inl_iff.mp hzz') y hy y' hy'
    · exact (hQN d hy).2.trans (hQ0 hy').2.1
    · exact (hQN d hy).2.trans (hkx.trans (hxl.trans (hQP c' hy').2))
    · exact absurd hzz' Sum.Lex.not_inr_lt_inl
    · exact absurd hzz' (lt_irrefl _)
    · exact (hQ0 hy).2.2.trans (hQP c' hy').2
    · exact absurd hzz' Sum.Lex.not_inr_lt_inl
    · exfalso
      exact Sum.Lex.not_inr_lt_inl (Sum.Lex.inr_lt_inr_iff.mp hzz')
    · exact hJPo c c' (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hzz')) y hy y' hy'

end Split

/-- **(★′)** (`MA(ℵ₁)`). If `C` is Countryman and the Aronszajn line `A` is `C`-mixed, then `A`
contains a copy of `η_C`: the fusion map of the splitting lemma, started at `(A, x₀)` for an
admissible point `x₀`. This is the first alternative of Moore's dichotomy
(Moore 2009, Prop. 6.1; [MR] Theorem 3.12), together with `η_C`-universality. -/
theorem emb_of_mixed {A : Type u} [LinearOrder A] {C : Type u} [LinearOrder C]
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C)
    (hA : Order.IsAronszajnLine A) (hmix : Mixed C A) : Nonempty (MooreEta C ↪o A) := by
  choose split hzero hsub hord using exists_split hMA hC hA hmix
  have hu : ¬ (univ : Set A).Countable := fun h ↦
    not_countable_iff.mpr hA.uncountable (countable_univ_iff.mp h)
  obtain ⟨x0, -, hx0l, hx0r⟩ := exists_admissible hA hu
  let P0 : PInt A := ⟨univ, x0, mem_univ _, ordConnected_univ, hx0l, hx0r⟩
  exact ⟨OrderEmbedding.ofStrictMono (phi split P0) (phi_strictMono split P0 hsub hzero hord)⟩

end Dichotomy

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
