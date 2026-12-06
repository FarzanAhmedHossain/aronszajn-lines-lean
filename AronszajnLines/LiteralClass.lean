import AronszajnLines.MRHyp
import AronszajnLines.ALineBasic
import LOEmb.Laver.Main.Theorem

/-!
# The literal class `𝒜` of [MR] §1 (stage-6 referee fix R1)

[MR] §1 defines `𝒜` as "the class of those linear orderings which do not contain uncountable
separable suborders or `ω₁` or `ω₁*`". Read literally, this class also contains all countable
linear orders. Our `IsAronszajnLine` (following Moore) adds **uncountability** (see
`Defs.lean`), so `MRTheorem48` is literally about the uncountable members of `𝒜`.

This file shows that nothing is lost: from the bqo of the (uncountable) A-lines
(`MRTheorem48`) we get the bqo of the literal class `MRLiteralA`
(`MRTheorem48.literal`). Proof: send a countable member `L` to `inl L` in the class of
σ-scattered orders (bqo by Laver's theorem, `Laver.sigmaScattered_bqo`, via
`Laver.sigmaScattered_of_countable`) and an uncountable member to `inr L` in `ALine`; the
disjoint sum of two bqos is bqo (`Laver.IsBQO.sum`), and the code reflects embeddability
(`Sum.LiftRel` only relates elements on the same side).

For orientation we also record the order between the two parts: every countable order
embeds into every A-line (`IsAronszajnLine.emb_of_countable`), and no A-line embeds into a
countable order (`IsAronszajnLine.not_emb_countable`).
-/

universe u

namespace AronszajnLines

open LOEmb Laver

/-- **The literal class `𝒜` of [MR] §1**: linear orders containing no `ω₁`, no `ω₁*` and no
uncountable suborder of real type ("separable", read as in `Defs.lean`). Unlike
`IsAronszajnLine`, uncountability is not required, so every countable order belongs to it. -/
structure IsLiteralA (A : Type u) [LinearOrder A] : Prop where
  /-- `ω₁ ⋠ A`. -/
  not_emb_omega1 : ¬ Emb Omega1.{u} A
  /-- `ω₁* ⋠ A`. -/
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ A
  /-- Every suborder of real type is countable. -/
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

/-- A-lines are exactly the uncountable members of the literal class. -/
theorem isAronszajnLine_iff_isLiteralA {A : Type u} [LinearOrder A] :
    IsAronszajnLine A ↔ IsLiteralA A ∧ ¬ Countable A :=
  ⟨fun h => ⟨⟨h.not_emb_omega1, h.not_emb_omega1_dual, h.countable_of_emb_real⟩, h.uncountable⟩,
   fun ⟨h, hc⟩ => ⟨hc, h.not_emb_omega1, h.not_emb_omega1_dual, h.countable_of_emb_real⟩⟩

/-- Every countable linear order belongs to the literal class. -/
theorem IsLiteralA.of_countable (A : Type u) [LinearOrder A] [Countable A] : IsLiteralA A := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ?_, fun S _ => Set.to_countable S⟩
  · exact omega1_not_countable (Function.Injective.countable f.injective)
  · exact omega1_not_countable
      (Function.Injective.countable (f.injective.comp (OrderDual.toDual (α := Omega1.{u})).injective))

/-- No A-line embeds into a countable order. -/
theorem IsAronszajnLine.not_emb_countable {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A)
    (L : Type u) [LinearOrder L] [Countable L] : ¬ Emb A L :=
  fun ⟨f⟩ => hA.uncountable (Function.Injective.countable f.injective)

/-- The literal class `𝒜` of [MR] §1 with carriers in `Type u`. -/
abbrev LiteralALine : Type (u + 1) := {L : LinOrd.{u} // IsLiteralA L}

/-- [MR] Thm 4.8 for the literal class `𝒜` (countable orders included). -/
def MRLiteral48 : Prop := IsBQO (fun A B : LiteralALine.{u} => Emb A.1 B.1)

/-- **The literal form of [MR] Thm 4.8 follows from `MRTheorem48`** (stage-6 fix R1):
countable members are handled by Laver's theorem, uncountable ones by `MRTheorem48`. -/
theorem MRTheorem48.literal (h : MRTheorem48.{u}) : MRLiteral48.{u} := by
  classical
  let σ : LiteralALine.{u} → {L : LinOrd.{u} // SigmaScattered L} ⊕ ALine.{u} := fun A =>
    if hc : Countable A.1 then Sum.inl ⟨A.1, @sigmaScattered_of_countable _ _ hc⟩
    else Sum.inr ⟨A.1, isAronszajnLine_iff_isLiteralA.2 ⟨A.2, hc⟩⟩
  refine IsBQO.of_reflect σ (fun A B hAB => ?_) (IsBQO.sum sigmaScattered_bqo h)
  simp only [σ] at hAB
  split_ifs at hAB with h1 h2 h2
  · cases hAB with | inl h => exact h
  · exact absurd hAB (by simp)
  · exact absurd hAB (by simp)
  · cases hAB with | inr h => exact h

/-- The wqo form of `MRTheorem48.literal` ([MR] Thm 1.2 for the literal class). -/
theorem MRTheorem48.literal_wqo (h : MRTheorem48.{u}) :
    WellQuasiOrdered (fun A B : LiteralALine.{u} => Emb A.1 B.1) :=
  IsBQO.wellQuasiOrdered h.literal

end AronszajnLines
