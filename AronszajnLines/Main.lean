import AronszajnLines.MRHyp
import AronszajnLines.Thm45
import AronszajnLines.LevelBQO
import AronszajnLines.LvlALine
import AronszajnLines.LiteralClass

/-!
# Main results: Aronszajn lines are bqo under the hypotheses `MRHyp` (milestones M6–M7)

Formalization of C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213
(2011) 197–211 ([MR]). This file collects the headline statements.

## Hypotheses

Everything below is a theorem of Lean + Mathlib (axioms `propext`, `Classical.choice`,
`Quot.sound`) **relative to** `MRHyp C` (`MRHyp.lean`) for a linear order `C : Type u`:

* `countryman`, `aleph1Dense`: `C` is an `ℵ₁`-dense Countryman line (ZFC-satisfiable choice of
  the parameter);
* `minimal` (MA_ℵ₁; Todorcevic, *Walks* 2.1.12, confirmed by Moore–Todorcevic 2026 Rem. 4.4):
  every Countryman line is minimal;
* `dichotomy` (PFA; Moore 2009 Prop. 6.1 = [MR] Thm 3.12);
* `universal` (PFA; Moore 2009 Thm 1.2 = [MR] Thm 1.4).

The statement "MA_ℵ₁ implies that any two Countryman lines are equivalent or reverse
equivalent", which is consistently false (Moore–Todorcevic 2026, Polymeris 2026), is **not**
assumed; its consequence used in [MR] is derived (`MRHyp.countryman_equi`). The hypotheses are
**not** derived from PFA in Lean.

## Where each hypothesis is used

* `HypC C` (`MRHyp.hypC`; ZFC + `minimal`): Lemma 4.7, and the bqo of every level
  (`lvl_bqo`) and of `⋃_{α<ω₂} 𝒜^α` (`inH_bqo`).
* `dichotomy`: Thm 4.5 (`inH_of_fragmented`).
* `universal`: the top class `{A | A ≡ η_C}` in the final assembly, and the converse inclusion
  of Thm 4.5 (`MRHyp.fragmented_of_inH`).

## Final assembly (repair of [MR]'s last step)

[MR] ends with "the class of Aronszajn lines is bqo" after proving that each `𝒜^α` is bqo; the
passage to the union over `α < ω₂` and the addition of `η_C` are not spelled out. Here: an A-line
`A` either contains `η_C` (and then `A ≡ η_C` by universality), or is fragmented, hence in
`⋃_{α<ω₂} 𝒜^α` (Thm 4.5), which is bqo by the rank lemma. The code `A ↦ inl ⋆` / `inr A` into
`PUnit ⊕ ⋃_{α<ω₂} 𝒜^α` reflects embeddability, and the disjoint sum of two bqos is bqo
(`Laver.IsBQO.sum`).
-/

universe u

namespace AronszajnLines

open LOEmb Laver Cardinal

namespace MRHyp

variable {C : Type u} [LinearOrder C] (h : MRHyp C)
include h

/-- The dichotomy field, in the form used by `Thm45.lean`. -/
theorem dichotomy' : Dichotomy C := h.dichotomy

/-- **[MR] Theorem 4.5 (PFA), `𝒜_F ⊆ ⋃_{α<ω₂} 𝒜^α`** (repaired hierarchy): every fragmented
A-line lies in some level `𝒜^α` with `α < ω₂`. -/
theorem inH_of_fragmented {A : Type u} [LinearOrder A] (hF : IsFragmented C A) :
    InH C (LinOrd.of A) :=
  AronszajnLines.inH_of_fragmented h.hypC h.dichotomy' hF.1 hF.2

/-- **[MR] Theorem 4.5 (PFA), `⋃_{α<ω₂} 𝒜^α ∩ 𝒜 ⊆ 𝒜_F`**: an A-line in some level `𝒜^α`,
`α < ω₂`, is fragmented. (If `η_C ⪯ A ∈ 𝒜^α`, then by universality `D^+_{α+1} ⪯ η_C ⪯ A`, so
`rank D^+_{α+1} ≤ α`, contradicting `DD_rank`.) -/
theorem fragmented_of_inH {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A)
    (hH : InH C (LinOrd.of A)) : IsFragmented C A := by
  refine ⟨hA, fun hη => ?_⟩
  obtain ⟨α, hα, hl⟩ := hH
  have hα1 : (α + 1).card ≤ ℵ₁ := by
    rw [Ordinal.card_add_one]
    calc α.card + 1 ≤ ℵ₁ + 1 := add_le_add_left hα 1
      _ = ℵ₁ := add_one_eq (aleph0_le_aleph 1)
  have hD := DD_isAronszajnLine h.hypC hα1 true
  have h1 : Lvl C α (DD C (α + 1) true) :=
    hl.of_emb ((h.universal _ hD).trans hη)
  have h2 := rank_le h1
  rw [DD_rank h.hypC hα1 true] at h2
  exact absurd h2 (not_le.mpr (Order.lt_add_one_iff.mpr le_rfl))

/-- **[MR] Theorem 4.5 (PFA)**, both inclusions: an A-line is fragmented iff it lies in some
level `𝒜^α` (repaired hierarchy) with `α < ω₂`. -/
theorem fragmented_iff_inH {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A) :
    IsFragmented C A ↔ InH C (LinOrd.of A) :=
  ⟨h.inH_of_fragmented, h.fragmented_of_inH hA⟩

/-- **[MR] Lemma 4.7** (needs only `HypC`, i.e. MA_ℵ₁ minimality): for `α < ω₂` the lines
`D^+_α = DD C α true` and `D^-_α = DD C α false` are A-lines of rank `α`, incomparable,
`C × D^+_α ≡ D^+_α`, `C* × D^-_α ≡ D^-_α`, `D^±_α ⪯ C^± × D^∓_α`, and every `A ∈ 𝒜^α` is
`≡ D^+_α`, `≡ D^-_α`, or strictly below both. -/
theorem lemma47 {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) (b : Bool) :
    IsAronszajnLine (DD C α b) ∧ rank C (DD C α b) = α ∧ ¬ Emb (DD C α b) (DD C α (!b)) ∧
      Equi ((Bse C b) ×ₗ DD C α b) (DD C α b) ∧
      Emb (DD C α b) ((Bse C b) ×ₗ DD C α (!b)) ∧
      ∀ A : LinOrd.{u}, Lvl C α A →
        Equi A (DD C α true) ∨ Equi A (DD C α false) ∨
          (∀ b, Emb A (DD C α b) ∧ ¬ Emb (DD C α b) A) :=
  ⟨DD_isAronszajnLine h.hypC hα b, DD_rank h.hypC hα b, DD_incomparable h.hypC hα b,
    lemma47_one h.hypC hα b, lemma47_two h.hypC hα b,
    fun _ hA => (lemma47_three h.hypC hα hA).imp_right (Or.imp_right And.right)⟩

/-- **[MR] Thm 4.8, induction statement**: every level `𝒜^α`, `α < ω₂`, is bqo under
embeddability. -/
theorem lvl_bqo {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) :
    IsBQO (fun A B : {A : LinOrd.{u} // Lvl C α A} => Emb A.1 B.1) :=
  AronszajnLines.lvl_bqo h.hypC α hα

/-- **The fragmented A-lines are bqo** under embeddability. -/
theorem fragmented_bqo :
    IsBQO (fun A B : {A : LinOrd.{u} // IsFragmented C A} => Emb A.1 B.1) :=
  IsBQO.of_reflect (fun A => (⟨A.1, h.inH_of_fragmented A.2⟩ : EmbQ (InH C)))
    (fun _ _ hAB => hAB) (inH_bqo h.hypC)

/-- **[MR] Theorem 4.8**: under `MRHyp C`, the Aronszajn lines (carriers in `Type u`) are bqo
under embeddability. -/
theorem theorem48 : MRTheorem48.{u} := by
  classical
  have hC := h.hypC
  have key : ∀ A : ALine.{u}, ∃ s : PUnit.{1} ⊕ EmbQ (InH C),
      Sum.elim (fun _ => Emb (EtaC C) A.1) (fun X : EmbQ (InH C) => Equi A.1 X.1) s := by
    intro A
    by_cases hη : Emb (EtaC C) A.1
    · exact ⟨Sum.inl PUnit.unit, hη⟩
    · exact ⟨Sum.inr ⟨A.1, h.inH_of_fragmented ⟨A.2, hη⟩⟩, Equi.refl _⟩
  choose σ hσ using key
  refine IsBQO.of_reflect σ (fun A B hAB => ?_)
    (IsBQO.sum (bqo_of_wellFoundedLT PUnit.{1}) (inH_bqo hC))
  have hA := hσ A
  have hB := hσ B
  revert hA hB hAB
  generalize σ A = s
  generalize σ B = t
  intro hAB hA hB
  cases hAB with
  | inl _ =>
    exact (h.universal A.1 A.2).trans (hB : Emb (EtaC C) B.1)
  | @inr X Y hXY =>
    have hXY' : Emb X.1 Y.1 := hXY
    exact (hA : Equi A.1 X.1).1.trans (hXY'.trans (hB : Equi B.1 Y.1).2)

/-- **[MR] Theorem 1.2**: under `MRHyp C`, the Aronszajn lines are wqo under embeddability. -/
theorem theorem12 : MRTheorem12.{u} :=
  h.theorem48.wqo

end MRHyp

/-- **Main theorem (milestone M7).** For every linear order `C : Type u` satisfying the
hypotheses `MRHyp C` (`ℵ₁`-dense Countryman; MA_ℵ₁ minimality; Moore's PFA dichotomy and
universality of `η_C`), the class of Aronszajn lines with carriers in `Type u` is bqo under
embeddability ([MR] Theorem 4.8). -/
theorem mr_main : MRMainTarget.{u} := fun _ _ h => h.theorem48

/-- **Corollary** ([MR] Theorem 1.2): under `MRHyp C`, the Aronszajn lines are wqo under
embeddability. -/
theorem mr_main_wqo {C : Type u} [LinearOrder C] (h : MRHyp C) : MRTheorem12.{u} :=
  mr_main.wqo h

/-- The elementary form of the corollary: in every sequence of Aronszajn lines there are
`i < j` with `A i ⪯ A j`. -/
theorem mr_main_seq {C : Type u} [LinearOrder C] (h : MRHyp C) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Emb (A i) (A j) :=
  mr_main_wqo h (fun n => ⟨LinOrd.of (A n), hA n⟩)

/-- **Main theorem for the literal class `𝒜` of [MR] §1** (stage-6 referee fix R1): under
`MRHyp C`, the class of linear orders (carriers in `Type u`) with no `ω₁`, no `ω₁*` and no
uncountable real-type suborder, *countable orders included*, is bqo under embeddability.
The countable members are handled by Laver's theorem (`MRTheorem48.literal`). -/
theorem mr_main_literal {C : Type u} [LinearOrder C] (h : MRHyp C) : MRLiteral48.{u} :=
  (mr_main C h).literal

/-- Wqo form of `mr_main_literal`. -/
theorem mr_main_literal_wqo {C : Type u} [LinearOrder C] (h : MRHyp C) :
    WellQuasiOrdered (fun A B : LiteralALine.{u} => Emb A.1 B.1) :=
  (mr_main C h).literal_wqo

end AronszajnLines
