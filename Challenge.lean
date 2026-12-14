/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib

/-!
# Challenge: Aronszajn lines under PFA

The trusted statement file: WHAT IS CLAIMED. It imports only Mathlib. Each theorem below is stated
with a `sorry` proof (expect "declaration uses 'sorry'" warnings when building this module);
`Solution.lean` proves exactly these statements, and comparator (`lake comparator`, built into
Lake; see the README) checks that the statements agree and that only the axioms `propext`,
`Quot.sound`, `Classical.choice` are used.

* `exists_countryman_line` (ZFC; Shelah 1976): Countryman lines exist.
* `countryman_minimal_of_MA` (`MA(ℵ₁)`; Moore 2007, Thm 1.6; Todorčević, *Walks*, Thm 2.1.12):
  every Countryman line embeds into each of its uncountable suborders.
* `moore_universality` (`PFA`; Moore 2009, Thm 1.2): for every Countryman line `C`, every
  Aronszajn line embeds into Moore's line `η_C`.
* `moore_dichotomy` (`PFA`; Moore 2009, Prop. 6.1, corrected): every Aronszajn line is
  bi-embeddable with `η_C` or has a nonempty interval bi-embeddable with `C` or `C*`.
* `aronszajn_contains_countryman_or_reverse` (`PFA`; Moore 2006; Martinez-Ranero 2011, Thm 1.3):
  every Aronszajn line contains a copy of `C` or of `C*`, for every Countryman line `C`.
* `aronszajn_lines_wqo`, `aronszajn_lines_wqo_seq` (`PFA`; Martinez-Ranero 2011, Thm 1.2): the
  Aronszajn lines are well-quasi-ordered by embeddability.
* `aronszajn_lines_bqo` (`PFA`; Martinez-Ranero 2011, Thm 4.8): they are even
  better-quasi-ordered.
* `aronszajn_or_countable_wqo`, `aronszajn_or_countable_bqo` (`PFA`): the same for the class `𝒜`
  of Martinez-Ranero 2011, §1 (Aronszajn lines together with the countable linear orders).

`PFA` and `MA(ℵ₁)` quantify over forcing notions in `Type u`, the universe of the linear orders.

The definitions below (forcing notions, `MA`, properness, `PFA`, Aronszajn and Countryman lines,
`η_C`, better-quasi-orders) are inlined character-for-character from `ChallengeDeps.lean`, the
Mathlib-only definition layer that `Solution.lean` imports, so that this module's only import is
Mathlib while the constants it names are the same as on the solution side. Each one copies a
definition of PaperLib or of the Martinez-Ranero package (see the `Mirrors:` comments and
README.md).
-/

@[expose] public section

universe u v

namespace AronszajnPFA

/-! ## 1. Forcing preliminaries

Forcing convention: `q ≤ p` means that `q` is a stronger condition than `p`. -/

section Forcing

variable {P : Type*} [Preorder P]

-- Mirrors: `Forcing.Compat` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- Two conditions are compatible if they have a common strengthening. -/
def Compat (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

-- Mirrors: `Forcing.IsDense` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- `D` is dense: every condition has a strengthening in `D`. -/
def IsDense (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

-- Mirrors: `Forcing.IsPredenseBelow` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `S` is predense below `q`: every `r ≤ q` is compatible with some element of `S`. -/
def IsPredenseBelow (q : P) (S : Set P) : Prop := ∀ r ≤ q, ∃ s ∈ S, Compat r s

-- Mirrors: `Forcing.IsMasterFor` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `q` is `(M, D)`-generic: `D ∩ M` is predense below `q`. -/
def IsMasterFor (M D : Set P) (q : P) : Prop := IsPredenseBelow q (D ∩ M)

-- Mirrors: `Forcing.IsMasterCondition` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `q` is an `(M, 𝒟)`-master condition: `q` is `(M, D)`-generic for every `D ∈ 𝒟`. -/
def IsMasterCondition (M : Set P) (𝒟 : Set (Set P)) (q : P) : Prop :=
  ∀ D ∈ 𝒟, IsMasterFor M D q

-- Mirrors: `Order.PFilter.IsGeneric` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- The order filter `G` (Mathlib's `Order.PFilter`) is `𝒟`-generic: it meets every `D ∈ 𝒟`. -/
def IsGenericFilter (𝒟 : Set (Set P)) (G : Order.PFilter P) : Prop :=
  ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty

end Forcing

/-! ## 2. Martin's Axiom `MA(ℵ₁)` -/

section MA

-- Mirrors: `Order.Compatible` (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- Compatibility of two conditions (common lower bound), for a type with `≤`. -/
def Compatible {P : Type*} [LE P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

-- Mirrors: `Order.Incompatible` (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- Two conditions are incompatible if they have no common lower bound. -/
def Incompatible {P : Type*} [LE P] (p q : P) : Prop :=
  ¬ Compatible p q

-- Mirrors: `Order.IsForcingAntichain`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- A (strong, forcing) antichain: any two distinct elements are incompatible. -/
def IsForcingAntichain {P : Type*} [LE P] (A : Set P) : Prop :=
  A.Pairwise Incompatible

-- Mirrors: `Order.IsDenseSet` (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- `D` is (downward) dense: every condition has an extension in `D`. -/
def IsDenseSet {P : Type*} [LE P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

-- Mirrors: `Order.HasCountableChainCondition`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- The countable chain condition (ccc): every forcing antichain is countable. -/
class HasCountableChainCondition (P : Type*) [LE P] : Prop where
  /-- Every forcing antichain in `P` is countable. -/
  countable_of_isForcingAntichain : ∀ ⦃A : Set P⦄, IsForcingAntichain A → A.Countable

-- Mirrors: `Cardinal.MartinsAxiom`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- **Martin's Axiom at `κ`** (`MA(κ)`): for every nonempty ccc preorder `P : Type u` and every
family `𝒟` of at most `κ` dense subsets of `P`, there is a `𝒟`-generic filter on `P`. -/
def MartinsAxiom (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P], HasCountableChainCondition P →
    ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, IsDenseSet D) →
      Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, IsGenericFilter 𝒟 G

end MA

/-! ## 3. Countable subsets and clubs in `[X]^{≤ω}` -/

-- Mirrors: `Set.CountableSubset` (PaperLib/SetTheory/IteratedProperForcing/CountableClub.lean).
/-- The partially ordered set `[X]^{≤ω}` of countable subsets of a type `X`, ordered by
inclusion. -/
structure CountableSubset (X : Type u) : Type u where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Countability of `carrier`. -/
  countable' : carrier.Countable

namespace CountableSubset

-- Mirrors: `Set.CountableSubset.instSetLike`.
/-- Each `a : CountableSubset X` is identified with its underlying subset. -/
instance instSetLike (X : Type u) : SetLike (CountableSubset X) X where
  coe := carrier
  coe_injective a b h := by cases a; cases b; congr

-- Mirrors: `Set.CountableSubset.instPartialOrder`.
/-- The inclusion order on `CountableSubset X`. -/
instance instPartialOrder (X : Type u) : PartialOrder (CountableSubset X) :=
  .ofSetLike (CountableSubset X)

variable {X : Type u}

-- Mirrors: `Set.CountableSubset.omegaSup`.
/-- The union `⋃ n, f n` of a sequence of countable subsets. -/
def omegaSup (f : ℕ → CountableSubset X) : CountableSubset X :=
  ⟨⋃ n, (f n : Set X), Set.countable_iUnion fun n ↦ (f n).countable'⟩

-- Mirrors: `Set.CountableSubset.IsOmegaChainClosed`.
/-- `𝒞` is closed under unions of increasing `ω`-sequences. -/
def IsOmegaChainClosed (𝒞 : Set (CountableSubset X)) : Prop :=
  ∀ f : ℕ → CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) → omegaSup f ∈ 𝒞

-- Mirrors: `Set.CountableSubset.IsClub`.
/-- `𝒞` is a club in `[X]^{≤ω}`: closed under unions of increasing `ω`-sequences and cofinal. -/
def IsClub (𝒞 : Set (CountableSubset X)) : Prop := IsOmegaChainClosed 𝒞 ∧ IsCofinal 𝒞

end CountableSubset

/-! ## 4. Proper posets and the Proper Forcing Axiom -/

-- Mirrors: `Forcing.IsProper` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- A preorder `P : Type u` is **proper** if for every family `D : I → Set P` (`I : Type u`) of
dense lower subsets there is a club `𝒞` in `[I ⊕ P]^{≤ω}` such that for every `Z ∈ 𝒞` every
`p ∈ Z ∩ P` has a `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthening `q ≤ p`. -/
class IsProper (P : Type u) [Preorder P] : Prop where
  /-- Club existence of `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthenings. -/
  exists_club_master :
    ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) →
      ∃ 𝒞 : Set (CountableSubset (I ⊕ P)), CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
          IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
            {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q

-- Mirrors: `Forcing.ProperForcingAxiomAt`
-- (PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean).
/-- `PFA(κ)`: for every nonempty proper preorder `P : Type u` and every family `𝒟` of at most `κ`
dense subsets of `P`, there is a `𝒟`-generic filter on `P`. -/
def ProperForcingAxiomAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
    (∀ D ∈ 𝒟, IsDense D) → Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, IsGenericFilter 𝒟 G

-- Mirrors: `Forcing.ProperForcingAxiom`
-- (PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean).
/-- The **Proper Forcing Axiom** `PFA = PFA(ℵ₁)` (for preorders in `Type u`). -/
def ProperForcingAxiom : Prop :=
  ProperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u})

/-! ## 5. Aronszajn lines, Countryman lines, embeddability, Moore's line `η_C` -/

-- Mirrors: `Order.IsAronszajnLine` (PaperLib/Topology/Order/SuslinLine/Defs.lean).
/-- An **Aronszajn line**: an uncountable linear order into which neither `ω₁`, nor `ω₁*`, nor any
uncountable set of reals order-embeds. -/
def IsAronszajnLine (X : Type u) [LinearOrder X] : Prop :=
  Uncountable X ∧
    IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
    ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X)

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman` (Countryman.lean).
/-- A **Countryman line**: an uncountable linear order whose square, with the coordinatewise
order, is covered by countably many chains. -/
def IsCountryman (C : Type u) [LinearOrder C] : Prop :=
  Uncountable C ∧ ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n)

-- Mirrors: `PaperLib.Order.Laver.Emb` (PaperLib/Order/LinearOrder/Laver/Embeddability.lean).
/-- `α` order-embeds into `β`. -/
def Emb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Nonempty (α ↪o β)

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Equi` (Embedding.lean).
/-- `α` and `β` are bi-embeddable: each order-embeds into the other. -/
def Equi (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Emb α β ∧ Emb β α

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreZeta` (MooreLine.lean).
/-- Moore's `ζ_C = C* + 1 + C`. -/
abbrev MooreZeta (C : Type u) : Type u := Cᵒᵈ ⊕ₗ (PUnit.{u + 1} ⊕ₗ C)

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreZeta.zero` (MooreLine.lean).
/-- The middle point `0` of `ζ_C`. -/
def MooreZeta.zero (C : Type u) : MooreZeta C :=
  toLex (Sum.inr (toLex (Sum.inl PUnit.unit)))

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreEta` (MooreLine.lean).
/-- **Moore's line `η_C`**: the eventually-zero sequences in `ζ_C^ℕ`, ordered
lexicographically. -/
def MooreEta (C : Type u) : Type u :=
  {f : Lex (ℕ → MooreZeta C) // ∃ N, ∀ n, N ≤ n → ofLex f n = MooreZeta.zero C}

-- Mirrors: the `LinearOrder (MooreEta C)` instance of MooreLine.lean.
/-- The lexicographic linear order on `η_C`. -/
noncomputable instance instLinearOrderMooreEta (C : Type u) [LinearOrder C] :
    LinearOrder (MooreEta C) :=
  inferInstanceAs (LinearOrder
    {f : Lex (ℕ → MooreZeta C) // ∃ N, ∀ n, N ≤ n → ofLex f n = MooreZeta.zero C})

/-! ## 6. Better-quasi-orders (Nash-Williams) -/

-- Mirrors: `Descriptive.InfSubNat` (PaperLib/SetTheory/Descriptive/EllentuckTopology.lean).
/-- The space `[ℕ]^∞` of infinite subsets of `ℕ`. -/
structure InfSubNat where
  /-- The underlying infinite subset of `ℕ`. -/
  carrier : Set ℕ
  /-- The underlying subset is infinite. -/
  infinite' : carrier.Infinite

namespace InfSubNat

-- Mirrors: `Descriptive.InfSubNat.instSetLike`.
/-- Each `X : InfSubNat` is identified with its underlying subset of `ℕ`. -/
instance instSetLike : SetLike InfSubNat ℕ where
  coe := InfSubNat.carrier
  coe_injective X Y h := by cases X; cases Y; congr

-- Mirrors: `Descriptive.InfSubNat.toCantor`.
/-- The characteristic function `X ↦ (n ↦ decide (n ∈ X))`, into Cantor space `ℕ → Bool`. -/
noncomputable def toCantor (X : InfSubNat) : ℕ → Bool := by classical exact fun n ↦ decide (n ∈ X)

-- Mirrors: `Descriptive.InfSubNat.instTopologicalSpace`.
/-- The topology of `[ℕ]^∞`: the subspace topology from Cantor space, via `toCantor`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace InfSubNat :=
  TopologicalSpace.induced toCantor inferInstance

-- Mirrors: `Descriptive.InfSubNat.enum`.
/-- The increasing enumeration of `X`. -/
noncomputable def enum (X : InfSubNat) (i : ℕ) : ℕ := Nat.nth (· ∈ X) i

-- Mirrors: `Descriptive.InfSubNat.min`.
/-- The least element of `X`. -/
noncomputable def min (X : InfSubNat) : ℕ := X.enum 0

-- Mirrors: `Descriptive.shiftMap`.
/-- The shift `X ↦ X \ {min X}`. -/
noncomputable def shiftMap (X : InfSubNat) : InfSubNat :=
  ⟨(X : Set ℕ) \ {X.min}, X.infinite'.sdiff (Set.finite_singleton X.min)⟩

end InfSubNat

-- Mirrors: `Descriptive.IsBetterBinaryRelation`
-- (PaperLib/SetTheory/Descriptive/BetterQuasiOrder.lean).
/-- `P` is a **better binary relation**: for every map `φ : [ℕ]^∞ → A` that is locally constant
(all fibres `φ ⁻¹' {a}` open), there is `X` with `P (φ X) (φ (X \ {min X}))`. -/
def IsBetterBinaryRelation {A : Type*} (P : A → A → Prop) : Prop :=
  ∀ φ : InfSubNat → A, (∀ a : A, IsOpen (φ ⁻¹' {a})) →
    ∃ X : InfSubNat, P (φ X) (φ (InfSubNat.shiftMap X))

-- Mirrors: `Descriptive.IsBetterQuasiOrder` (PaperLib/SetTheory/Descriptive/BetterQuasiOrder.lean).
/-- A **better-quasi-order** (Nash-Williams): a transitive better binary relation. -/
def IsBetterQuasiOrder {A : Type*} (P : A → A → Prop) : Prop :=
  IsBetterBinaryRelation P ∧ IsTrans A P

end AronszajnPFA

/-! ## The statements -/

open AronszajnPFA

/-- **Shelah: Countryman lines exist (ZFC).** In every universe there is a Countryman line (so the
hypotheses `IsCountryman C` below are satisfiable). -/
theorem exists_countryman_line : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C := by
  sorry

/-- **Minimality of Countryman lines under `MA(ℵ₁)`** (Moore 2007, Theorem 1.6; Todorčević,
*Walks on ordinals*, Theorem 2.1.12; [MR] Fact 3.10): every Countryman line embeds into each of
its uncountable suborders. -/
theorem countryman_minimal_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (D : Type u) [LinearOrder D] (hD : IsCountryman D) (S : Set D) (hS : Uncountable S) :
    Nonempty (D ↪o S) := by
  sorry

/-- **Moore's universal Aronszajn line** (Moore 2009, Theorem 1.2; [MR] Theorem 1.4): under
`PFA`, for every Countryman line `C`, every Aronszajn line order-embeds into `η_C`. -/
theorem moore_universality (hPFA : ProperForcingAxiom.{u}) (C : Type u) [LinearOrder C]
    (hC : IsCountryman C) (A : Type u) [LinearOrder A] (hA : IsAronszajnLine A) :
    Nonempty (A ↪o MooreEta C) := by
  sorry

/-- **Moore's dichotomy** (Moore 2009, Proposition 6.1, with the misprint `C` corrected to `η_C`;
[MR] Theorem 3.12): under `PFA`, for every Countryman line `C`, every Aronszajn line `A` is
bi-embeddable with `η_C`, or has a nonempty interval (order-convex subset) bi-embeddable with `C`
or with its reverse `C*`. -/
theorem moore_dichotomy (hPFA : ProperForcingAxiom.{u}) (C A : Type u) [LinearOrder C]
    [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Equi A (MooreEta C) ∨
      ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ) := by
  sorry

/-- **Moore's basis theorem for Aronszajn lines** ([MR] Theorem 1.3; Moore 2006): under `PFA`, for
every Countryman line `C`, every Aronszajn line contains a copy of `C` or a copy of `C*`. -/
theorem aronszajn_contains_countryman_or_reverse (hPFA : ProperForcingAxiom.{u}) (C A : Type u)
    [LinearOrder C] [LinearOrder A] (hC : IsCountryman C) (hA : IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) := by
  sorry

/-- **[MR] Theorem 1.2** (`PFA`): the Aronszajn lines are well-quasi-ordered by embeddability. -/
theorem aronszajn_lines_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) := by
  sorry

/-- **[MR] Theorem 1.2** (`PFA`), sequence form: in every sequence `A 0, A 1, …` of Aronszajn
lines there are indices `i < j` such that `A i` order-embeds into `A j`. -/
theorem aronszajn_lines_wqo_seq (hPFA : ProperForcingAxiom.{u}) (A : ℕ → Type u)
    [∀ n, LinearOrder (A n)] (hA : ∀ n, IsAronszajnLine (A n)) :
    ∃ i j, i < j ∧ Nonempty (A i ↪o A j) := by
  sorry

/-- **[MR] Theorem 4.8** (`PFA`): the Aronszajn lines are better-quasi-ordered by
embeddability. -/
theorem aronszajn_lines_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) := by
  sorry

/-- **[MR] Theorem 1.2 for the class `𝒜` of [MR] §1** (`PFA`): the linear orders that are
Aronszajn lines or countable are well-quasi-ordered by embeddability. -/
theorem aronszajn_or_countable_wqo (hPFA : ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦
        Nonempty (A.1 ↪o B.1)) := by
  sorry

/-- **[MR] Theorem 4.8 for the class `𝒜` of [MR] §1** (`PFA`): the linear orders that are
Aronszajn lines or countable are better-quasi-ordered by embeddability. -/
theorem aronszajn_or_countable_bqo (hPFA : ProperForcingAxiom.{u}) :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsAronszajnLine L ∨ Countable L} ↦
        Nonempty (A.1 ↪o B.1)) := by
  sorry
