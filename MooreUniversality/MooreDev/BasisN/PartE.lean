/-
Unit G1C, Moore 2009 "A universal Aronszajn line", Thm 1.2.
Development harness only (MooreDev); see `MooreDev/BasisN/PROGRESS.md`.
-/
module

public import MooreDev.Minimality.Main
public import MooreDev.CohTree.Countryman
public import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# G1c Part E: `BasisN` from `(N_T)` and minimality (Theorem 12; blueprint B12)

* `NT`: the statement `(N_T)` (G1c §1.4) without its PFA antecedent: every Aronszajn line
  embeds `C_T = toLexSet cohTree` or its reverse.
* `basisN_of_nT`: G1c Part E. If PFA implies `(N_T)`, then `BasisN` holds. It uses
  GB1b Theorem 2 (`isCountryman_cohTree`), GF6 Theorem M8 (`mooreMinimality`) and the package
  fact `IsCountryman.isAronszajnLine`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order

/-- **(N_T)** (G1c §1.4; blueprint B11), stated without its PFA antecedent: every Aronszajn line
`A : Type u` admits an order embedding of `C_T = toLexSet cohTree` or of its reverse. -/
def NT : Prop :=
  ∀ (A : Type u) [LinearOrder A], Order.IsAronszajnLine A →
    Nonempty (toLexSet cohTree.{u} ↪o A) ∨ Nonempty ((toLexSet cohTree.{u})ᵒᵈ ↪o A)

/-- G1c Part E, step 2: under `MA_ℵ₁`, if an uncountable linear order `D` embeds into a
Countryman line `C`, then `C` embeds into `D` (GF6 Theorem M8 applied to `range k`). -/
theorem nonempty_embedding_of_embedding (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 :
    Cardinal.{u})) {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u}
    [LinearOrder D] [Uncountable D] (k : D ↪o C) : Nonempty (C ↪o D) := by
  have hS : Uncountable (Set.range k) :=
    (Equiv.ofInjective k k.injective).injective.uncountable
  obtain ⟨m⟩ := mooreMinimality hMA C hC (Set.range k) hS
  exact ⟨m.trans (k.strictMono.orderIso k).symm.toOrderEmbedding⟩

/-- `C_T` is uncountable (GB1b Theorem 2). -/
theorem uncountable_cT : Uncountable (toLexSet cohTree.{u}) :=
  isCountryman_cohTree.1

/-- The reverse of `C_T` is uncountable. -/
theorem uncountable_cT_dual : Uncountable (toLexSet cohTree.{u})ᵒᵈ :=
  haveI := uncountable_cT.{u}
  (OrderDual.toDual (α := toLexSet cohTree.{u})).injective.uncountable

/-- **Theorem 12** (G1c Part E; blueprint B12): `(N_T)` under PFA, together with GB1b Theorem 2
and GF6 Theorem M8, gives `BasisN`. -/
theorem basisN_of_nT (hN : Forcing.ProperForcingAxiom.{u} → NT.{u}) : BasisN.{u} := by
  intro hPFA C _ hC X _ hX
  have hMA := Forcing.ProperForcingAxiom.martinsAxiom_aleph_one hPFA
  have := uncountable_cT.{u}
  have := uncountable_cT_dual.{u}
  rcases hN hPFA C hC.isAronszajnLine with hk | hk <;>
    rcases hN hPFA X hX with hk' | hk' <;>
    obtain ⟨k⟩ := hk <;> obtain ⟨k'⟩ := hk'
  · obtain ⟨h⟩ := nonempty_embedding_of_embedding hMA hC k
    exact Or.inl ⟨h.trans k'⟩
  · obtain ⟨h⟩ := nonempty_embedding_of_embedding hMA hC k
    exact Or.inr ⟨h.dual.trans k'⟩
  · obtain ⟨h⟩ := nonempty_embedding_of_embedding hMA hC k
    exact Or.inr ⟨(h.dual.trans (OrderIso.dualDual _).symm.toOrderEmbedding).trans k'⟩
  · obtain ⟨h⟩ := nonempty_embedding_of_embedding hMA hC k
    exact Or.inl ⟨h.trans k'⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
