import LOEmb.Laver.Main.Theorem

/-!
# Aronszajn lines, Countryman lines, `η_C`: definitions (milestone M1)

Formalization of the basic notions of

* C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011) 197–211
  (henceforth **[MR]**),

on top of the embeddability API of `LOEmb` (`LOEmb.Emb`, `LOEmb.Equi`, lexicographic sums
`Σₗ`).

## Conventions

* `Emb A B` (`A ⪯ B` in [MR]) : there is a strictly increasing map `A → B`
  ([MR] §1: "`A ⪯ B` iff there is a strictly increasing map `f : A → B`").
  `Equi A B` is `A ≡ B` ([MR] §3).
* The reverse order `A*` is `Aᵒᵈ`.
* The product `A × B` of [MR] Def 2.3(1) is the lexicographic product with the *first*
  coordinate dominant, i.e. "`A` copies of `B`"; in Lean this is `A ×ₗ B = Lex (A × B)`.
* `C²` in the definition of Countryman lines ([MR] Def 3.8) carries the *coordinatewise*
  partial order; in Lean this is Mathlib's default order on `C × C`.

## The definition of Aronszajn line

[MR] §1: "the class `𝒜` of those linear orderings which do not contain uncountable separable
suborders or `ω₁` or `ω₁*`. These linear orders are known as Aronszajn lines". Moore
(*A five element basis for the uncountable linear orders*, Ann. Math. 2006, and *A universal
Aronszajn line*, 2009) adds explicitly that an Aronszajn line is **uncountable**; [MR] uses the
notion only for uncountable orders (e.g. Theorem 1.3 would fail for countable orders), so we
include uncountability. "Uncountable separable suborder" is formalized, as in Moore's papers,
by "uncountable real type", i.e. an uncountable suborder which embeds into `ℝ`.

Remark (standard, not formalized): every real type is separable, and conversely every
uncountable separable linear order `X` (with countable topologically dense `D`) contains an
uncountable real type: if `J` is the set of left end-points of jumps, then `x ↦ {d ∈ D | d < x}`
is strictly increasing on `X ∖ J` and `x ↦ {d ∈ D | d ≤ x}` is strictly increasing on `J`,
and the cuts of a countable set embed into `ℝ`. Hence the two readings define the same class.

We do **not** build `#A = ℵ₁` into the definition; it is a ZFC theorem
(`AronszajnLines.IsAronszajnLine.mk_eq_aleph_one` in `AronszajnLines.Card`).
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal Ordinal

/-- The first uncountable ordinal `ω₁`, as a well-ordered type in universe `u`. -/
abbrev Omega1 : Type u := (ω₁ : Ordinal.{u}).ToType

/-- A linear order is an **Aronszajn line** (A-line): it is uncountable and contains no copy of
`ω₁`, no copy of `ω₁*`, and no uncountable suborder of real type (= embeddable into `ℝ`).
See the module docstring for the comparison with [MR] §1 and Moore. The paper's literal class
(uncountability dropped, so countable orders included) is `IsLiteralA` in `LiteralClass.lean`;
the main theorem transfers to it (`mr_main_literal`). -/
structure IsAronszajnLine (A : Type u) [LinearOrder A] : Prop where
  /-- Aronszajn lines are uncountable. -/
  uncountable : ¬ Countable A
  /-- `ω₁ ⋠ A`. -/
  not_emb_omega1 : ¬ Emb Omega1.{u} A
  /-- `ω₁* ⋠ A`. -/
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ A
  /-- Every suborder of real type is countable. -/
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

/-- **Countryman line** ([MR] Def 3.8): an uncountable linear order `C` such that `C × C`, with
the coordinatewise order, is a countable union of chains. -/
structure IsCountryman (C : Type u) [LinearOrder C] : Prop where
  /-- Countryman lines are uncountable. -/
  uncountable : ¬ Countable C
  /-- `C²` (coordinatewise order) is covered by countably many chains. -/
  chains : ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n)

/-- **`ℵ₁`-dense** linear order ([MR] Def 3.7): cardinality `ℵ₁`, no end-points, and between any
two elements there are exactly `ℵ₁` elements. -/
structure IsAleph1Dense (A : Type u) [LinearOrder A] : Prop where
  mk_eq : #A = ℵ₁
  noMin : NoMinOrder A
  noMax : NoMaxOrder A
  mk_Ioo : ∀ a b : A, a < b → #(Set.Ioo a b) = ℵ₁

/-- An *interval* of a linear order: a convex subset ([MR] Thm 3.12, Moore). -/
abbrev IsInterval {A : Type u} [LinearOrder A] (I : Set A) : Prop := I.OrdConnected

/-! ## Moore's line `η_C` -/

/-- `D = C* + 1 + C` ([MR] Thm 1.4). -/
abbrev EtaD (C : Type u) [LinearOrder C] : Type u := Cᵒᵈ ⊕ₗ (PUnit.{u+1} ⊕ₗ C)

/-- The middle point ("zero") of `D = C* + 1 + C`. -/
def etaZero (C : Type u) [LinearOrder C] : EtaD C := toLex (Sum.inr (toLex (Sum.inl PUnit.unit)))

/-- **Moore's universal Aronszajn line `η_C`** ([MR] Thm 1.4, quoting Moore 2009): "Let
`D = C* + 1 + C`; then `η_C` consists of all elements of `D^ω` which are eventually zero, ordered
lexicographically." -/
def EtaC (C : Type u) [LinearOrder C] : Type u :=
  {f : Lex (ℕ → EtaD C) // ∃ N, ∀ n, N ≤ n → ofLex f n = etaZero C}

noncomputable instance (C : Type u) [LinearOrder C] : LinearOrder (EtaC C) :=
  inferInstanceAs (LinearOrder {f : Lex (ℕ → EtaD C) // ∃ N, ∀ n, N ≤ n → ofLex f n = etaZero C})

/-! ## The class of Aronszajn lines -/

/-- The class of Aronszajn lines with carriers in `Type u`, as a subtype of `LinOrd.{u}`. -/
abbrev ALine : Type (u + 1) := {L : LinOrd.{u} // IsAronszajnLine L}

/-- The embeddability quasi-order on `ALine`. -/
def ALine.Emb (A B : ALine.{u}) : Prop := LOEmb.Emb A.1 B.1

end AronszajnLines
