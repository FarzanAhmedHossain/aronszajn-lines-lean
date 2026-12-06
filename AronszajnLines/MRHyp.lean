import AronszajnLines.EtaMono
import AronszajnLines.LexSquare
import AronszajnLines.Card
import AronszajnLines.Setup
import AronszajnLines.Hierarchy

/-!
# The forcing-axiom hypotheses `MRHyp` and the Countryman algebra (milestones M1, M3)

`MRHyp C` bundles **exactly** the set-theoretic inputs of [MR] that are not ZFC theorems, for a
fixed linear order `C` (the paper's fixed `ℵ₁`-dense Countryman line `C ⊆ C(ρ₀)`). Each field is
a faithful statement of a published result; see the docstrings. (Note: `minimal` is assumed for
all Countryman lines, as in the published MA_ℵ₁ theorem, not only for `C` as in [MR] Fact 3.10;
this generality is what makes `MRHyp.countryman_equi` derivable.) Under PFA, all fields hold for
any `ℵ₁`-dense Countryman line `C` (and such a `C` exists in ZFC: Todorcevic, *Walks on
ordinals*, p. 25 / Shelah 1976 — existence is not formalized here, see `NOTES.md`).

**What is deliberately NOT a field.** We do *not* assume "MA_ℵ₁ ⇒ any two Countryman lines are
equivalent or reverse-equivalent" (Todorcevic, *Walks* Cor 2.1.13; Moore 2009 Thm 1.1). This is
consistently false: Moore–Todorcevic arXiv:2610.05574 Thm 4.3(2) and Polymeris arXiv:2610.05582
Thm A show that MA_ℵ₁ is consistent with `2^ℵ₁` pairwise far Countryman lines. The fact that
every Countryman line is `≡ C` or `≡ C*` (needed in [MR] Lemma 4.7(3), case `α = 0`) is instead
**derived** (`MRHyp.countryman_equi`) from the two-element basis (`MRHyp.basis`, itself derived
from the PFA dichotomy) together with the MA_ℵ₁ minimality of *every* Countryman line
(`minimal`), which survives the 2026 corrections (MT2026, Remark 4.4).

**Derived, no longer fields (stage-2 referee fixes F1, F2).**
* `MRHyp.square` ([MR] Fact 3.11, `C × C ≡ C`): from the ZFC theorem
  `IsCountryman.lexSquare` (`C ×ₗ C` is Countryman) and `minimal`. This also removes [MR]'s use
  of Fact 3.9 (no Suslin suborders).
* `MRHyp.basis` (Moore 2006 / [MR] Thm 1.3, `C ⪯ A` or `C* ⪯ A` for every A-line `A`): from
  `dichotomy` and the ZFC fact `C ⪯ η_C`. Set-theoretic accounting: the basis theorem alone
  needs only PFA restricted to Moore 2006 (BPFA suffices, Krueger–Moore arXiv:2510.03581); we
  get it here from the (PFA) dichotomy because that is assumed anyway.

**Independence of the choice of `C`.** `MRHyp.of_countryman`: if `MRHyp C` holds and `C'` is
any `ℵ₁`-dense Countryman line (in `Type u`), then `MRHyp C'` holds. It rests on the ZFC facts
`η_C ≡ η_{C'}` whenever `C ≡ C'` or `C ≡ C'*` (`EtaMono.lean`). Hence Moore's theorems, proved
for *his* fixed Countryman line, give `MRHyp C` for every `ℵ₁`-dense Countryman `C` under PFA,
provided some `ℵ₁`-dense Countryman line satisfies them (Moore's `C` may be shrunk to an
`ℵ₁`-dense suborder `C₀`, which is `≡ C` by minimality; then `η_{C₀} ≡ η_C`, so the dichotomy
and universality transfer to `C₀` by the same argument). This informal non-vacuity argument
uses the ZFC fact "every Countryman line has an `ℵ₁`-dense (hence Countryman) suborder", which
is **not formalized** (see `NOTES.md`, open problems); no Lean statement depends on it.

All quantifications over linear orders range over `Type u` (the universe of `C`); A-lines have
size `ℵ₁` (`IsAronszajnLine.mk_eq_aleph_one`), so nothing is lost.
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal OrderDual

/-- The forcing-axiom consequences used by Martinez-Ranero, for a fixed linear order `C`.

* `countryman`, `aleph1Dense`: the choice of `C` ([MR] §3: "we fix an `ℵ₁`-dense Countryman line
  … an `ℵ₁`-dense subordering `C` of `C(ρ₀)`"). These are ZFC-satisfiable properties of the
  parameter, not axioms.
* `minimal`: Todorcevic, *Walks on ordinals and their characteristics* (2007), Thm 2.1.12
  (MA_ℵ₁): every Countryman line is a minimal uncountable order, i.e. embeds into each of its
  uncountable suborders. [MR] Fact 3.10 is the case of `C`. *Caveat (stage-6 fix O1):* the field
  is assumed for **every** Countryman line `D : Type u`, not only for `C`; this is strictly
  stronger than Fact 3.10 as stated in [MR], and it is needed to derive
  `MRHyp.countryman_equi` (every Countryman line is `≡ C` or `≡ C*`, used in Lemma 4.7(3),
  `α = 0`). It is the published MA_ℵ₁ theorem (Walks 2.1.12) verbatim.
  Confirmed by Moore–Todorcevic
  arXiv:2610.05574, Remark 4.4 ("MA_ℵ₁ implies that every Countryman line is minimal").
  *Citation hygiene:* the Walks numbering 2.1.12 was checked only through secondary sources
  (MT2026 Remark 4.4, PM2025); the book itself was not accessed directly.
* `dichotomy`: [MR] Thm 3.12 = Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009),
  Prop. 6.1 (PFA): every A-line is `≡ η_C` or contains an interval (convex subset) `≡ C` or
  `≡ C*`. (Moore gives only a sketch; see the research report.)
* `universal`: [MR] Thm 1.4 = Moore 2009, Thm 1.2 (PFA): every A-line embeds into `η_C`.
-/
structure MRHyp (C : Type u) [LinearOrder C] : Prop where
  /-- `C` is a Countryman line (choice of `C`). -/
  countryman : IsCountryman C
  /-- `C` is `ℵ₁`-dense (choice of `C`). -/
  aleph1Dense : IsAleph1Dense C
  /-- MA_ℵ₁ (Todorcevic, Walks 2.1.12): every Countryman line is minimal. -/
  minimal : ∀ (D : Type u) [LinearOrder D], IsCountryman D →
    ∀ S : Set D, ¬ S.Countable → Emb D S
  /-- PFA (Moore 2009 Prop 6.1, [MR] Thm 3.12): the `η_C` dichotomy. -/
  dichotomy : ∀ (A : Type u) [LinearOrder A], IsAronszajnLine A →
    Equi A (EtaC C) ∨ ∃ I : Set A, IsInterval I ∧ (Equi I C ∨ Equi I Cᵒᵈ)
  /-- PFA (Moore 2009 Thm 1.2, [MR] Thm 1.4): `η_C` is universal for A-lines. -/
  universal : ∀ (A : Type u) [LinearOrder A], IsAronszajnLine A → Emb A (EtaC C)

/-- The statement of [MR] Theorem 4.8 ("(PFA) The class of Aronszajn lines is bqo under
embeddability"), in LOEmb's bqo framework, for carriers in `Type u`. Proved from `MRHyp C` in
`Main.lean` (`MRHyp.theorem48`, `mr_main`). Wqo follows by `Laver.IsBQO.wellQuasiOrdered`
([MR] Thm 1.2).

*Definition of bqo.* `Laver.IsBQO` is the Simpson/Pequignot definition (every locally constant
map from `[ℕ]^ω` (LOEmb's `InfSeq`) to the quasi-order is good for the shift); [MR] Def 2.6
uses Borel maps for the Ellentuck topology instead. The two are equivalent by a standard
argument (Ellentuck / Galvin–Prikry: a Borel map is locally constant on a set `[A]^ω`); this
equivalence is **not formalized**. LOEmb proves the equivalence of `IsBQO` with the
barrier/block definition.

*Uncountability.* `ALine` contains only *uncountable* orders (see `IsAronszajnLine`); [MR]'s
literal class `𝒜` also contains the countable orders. The literal version is derived in
`LiteralClass.lean` (`MRTheorem48.literal`, `mr_main_literal`). -/
def MRTheorem48 : Prop := Laver.IsBQO ALine.Emb.{u}

/-- The statement of [MR] Theorem 1.2 ("(PFA) The class of Aronszajn lines is well-quasi-ordered
by embeddability"), for carriers in `Type u`. -/
def MRTheorem12 : Prop := WellQuasiOrdered ALine.Emb.{u}

/-- [MR] Thm 4.8 (bqo) implies [MR] Thm 1.2 (wqo). -/
theorem MRTheorem48.wqo (h : MRTheorem48.{u}) : MRTheorem12.{u} :=
  Laver.IsBQO.wellQuasiOrdered h

/-- **The final target of the formalization (milestone M7):** under the hypotheses `MRHyp C`
(for some linear order `C` in `Type u`), the A-lines in `Type u` are bqo under embeddability.
Stated as a `Prop` (fixed since stage 2) so that later stages cannot drift from it; proved as
`AronszajnLines.mr_main : MRMainTarget` in `Main.lean`. -/
def MRMainTarget : Prop := ∀ (C : Type u) [LinearOrder C], MRHyp C → MRTheorem48.{u}

/-- The wqo form of the final target ([MR] Thm 1.2). -/
theorem MRMainTarget.wqo (h : MRMainTarget.{u}) {C : Type u} [LinearOrder C] (hC : MRHyp C) :
    MRTheorem12.{u} :=
  (h C hC).wqo

/-- A **fragmented** A-line ([MR] Def 4.1): an A-line into which `η_C` does not embed. -/
def IsFragmented (C : Type u) [LinearOrder C] (A : Type v) [LinearOrder A] : Prop :=
  IsAronszajnLine A ∧ ¬ Emb (EtaC C) A

/-- A sum of `⪯ X`-many lines each `⪯ X` is `⪯ X`, when `X × X ⪯ X`. -/
theorem sigma_emb_of_square {X : Type w} [LinearOrder X] (hX : Emb (X ×ₗ X) X)
    {I : Type v} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Emb I X) (hA : ∀ i, Emb (A i) X) : Emb (Σₗ i, A i) X :=
  (emb_sigma_lex hA).trans ((emb_lex hI (Emb.refl X)).trans hX)

namespace MRHyp

variable {C : Type u} [LinearOrder C] (h : MRHyp C)
include h

/-! ### ZFC consequences of the choice of `C` -/

theorem nonempty : Nonempty C := by
  by_contra hne
  exact h.countryman.uncountable (by rw [not_nonempty_iff] at hne; infer_instance)

theorem isAronszajnLine : IsAronszajnLine C := h.countryman.isAronszajnLine

theorem dual_countryman : IsCountryman Cᵒᵈ := h.countryman.dual

theorem dual_isAronszajnLine : IsAronszajnLine Cᵒᵈ := h.isAronszajnLine.dual

theorem not_emb_dual : ¬ Emb C Cᵒᵈ := h.countryman.not_emb_dual

theorem not_dual_emb : ¬ Emb Cᵒᵈ C := h.countryman.not_dual_emb

/-- Every countable order embeds into `C`. -/
theorem emb_of_countable (L : Type v) [LinearOrder L] [Countable L] : Emb L C :=
  h.isAronszajnLine.emb_of_countable L

/-- Every countable order embeds into `C*`. -/
theorem emb_dual_of_countable (L : Type v) [LinearOrder L] [Countable L] : Emb L Cᵒᵈ :=
  h.dual_isAronszajnLine.emb_of_countable L

/-! ### Minimality ([MR] Fact 3.10) -/

/-- [MR] Fact 3.10: `C` is equivalent to each of its uncountable suborders. -/
theorem minimal_C (S : Set C) (hS : ¬ S.Countable) : Equi S C :=
  ⟨⟨OrderEmbedding.subtype _⟩, h.minimal C h.countryman S hS⟩

/-- An uncountable order embeddable into a Countryman line `D` is `≡ D` (MA_ℵ₁ minimality). -/
theorem equi_of_emb_countryman {D : Type u} [LinearOrder D] (hD : IsCountryman D)
    {X : Type v} [LinearOrder X] (hX : ¬ Countable X) (f : X ↪o D) : Equi X D := by
  refine ⟨⟨f⟩, ?_⟩
  have hS : ¬ (Set.range f).Countable := by
    rw [← Set.countable_coe_iff]
    intro hc
    exact hX (Function.Injective.countable (f := f.orderIso) f.orderIso.injective)
  exact (h.minimal D hD _ hS).trans (Emb.ofIso f.orderIso.symm)

/-- Every uncountable order embeddable into `C` is `≡ C`. -/
theorem equi_C_of_emb {X : Type v} [LinearOrder X] (hX : ¬ Countable X) (hXC : Emb X C) :
    Equi X C :=
  let ⟨f⟩ := hXC
  -- transport `X` to `Set.range f ⊆ C` to stay in universe `u`
  have hS : ¬ (Set.range f).Countable := by
    rw [← Set.countable_coe_iff]
    intro hc
    exact hX (Function.Injective.countable (f := f.orderIso) f.orderIso.injective)
  (Equi.ofIso f.orderIso).trans (h.minimal_C _ hS)

/-- Every uncountable order embeddable into `C*` is `≡ C*`. -/
theorem equi_dual_of_emb {X : Type v} [LinearOrder X] (hX : ¬ Countable X)
    (hXC : Emb X Cᵒᵈ) : Equi X Cᵒᵈ := by
  have h1 : Equi Xᵒᵈ C := h.equi_C_of_emb hX (emb_dual_left.mpr hXC)
  exact ⟨hXC, emb_dual_right.mp h1.2⟩

/-! ### Derived hypotheses: the basis theorem and Fact 3.11 -/

/-- **Moore's two-element basis** ([MR] Thm 1.3, citing Moore 2006; PFA, BPFA suffices): every
A-line contains `C` or `C*`. *Derived* from `dichotomy`: if `A ≡ η_C` then `C ⪯ η_C ⪯ A`;
otherwise `A` has an interval `≡ C` or `≡ C*`. (Stage-2 referee fix F2: formerly a field.) -/
theorem basis (A : Type u) [LinearOrder A] (hA : IsAronszajnLine A) : Emb C A ∨ Emb Cᵒᵈ A := by
  rcases h.dichotomy A hA with hE | ⟨I, -, hI | hI⟩
  · exact Or.inl (emb_etaC.trans hE.2)
  · exact Or.inl (hI.2.trans ⟨OrderEmbedding.subtype _⟩)
  · exact Or.inr (hI.2.trans ⟨OrderEmbedding.subtype _⟩)

/-- **[MR] Fact 3.11: `C × C ≡ C`** (MA_ℵ₁). *Derived* from the ZFC theorem
`IsCountryman.lexSquare` and minimality: `C ⪯ C ×ₗ C` (first coordinate, with any fixed second
coordinate) and `C ×ₗ C` is Countryman, hence minimal, hence `C ×ₗ C ⪯` its uncountable suborder
`C × {c₀} ≅ C`. This bypasses [MR]'s proof via Fact 3.9. (Stage-2 referee fix F1: formerly a
field.) -/
theorem square : Equi (C ×ₗ C) C :=
  have := h.nonempty
  (h.equi_of_emb_countryman h.countryman.lexSquare h.countryman.uncountable
    (emb_lex_left (A := C) (B := C)).some).symm

/-! ### Countryman lines are `≡ C` or `≡ C*` -/

/-- **Every Countryman line is `≡ C` or `≡ C*`** ([MR] Lemma 4.7(3) for `α = 0`; Thm 4.8 base
case). Derived from the PFA basis theorem and MA_ℵ₁ minimality of every Countryman line — *not*
from MA_ℵ₁ alone, which does not suffice (MT2026, P2026). The two alternatives are exclusive
(`MRHyp.countryman_not_equi_both`). -/
theorem countryman_equi {D : Type u} [LinearOrder D] (hD : IsCountryman D) :
    Equi D C ∨ Equi D Cᵒᵈ := by
  rcases h.basis D hD.isAronszajnLine with hf | hf
  · exact Or.inl (h.equi_of_emb_countryman hD h.countryman.uncountable hf.some).symm
  · exact Or.inr (h.equi_of_emb_countryman hD h.dual_countryman.uncountable hf.some).symm

/-- No line is both `≡ C` and `≡ C*`. -/
theorem countryman_not_equi_both {D : Type v} [LinearOrder D] (h₁ : Equi D C)
    (h₂ : Equi D Cᵒᵈ) : False :=
  h.not_emb_dual (h₁.2.trans h₂.1)

/-- An order is Countryman iff it is `≡ C` or `≡ C*` (for orders in `Type u`). -/
theorem isCountryman_iff {D : Type u} [LinearOrder D] :
    IsCountryman D ↔ Equi D C ∨ Equi D Cᵒᵈ := by
  refine ⟨h.countryman_equi, ?_⟩
  rintro (h' | h')
  · exact h.countryman.of_emb h'.1 fun hc =>
      h.countryman.uncountable (let ⟨g⟩ := h'.2; Function.Injective.countable g.injective)
  · exact h.dual_countryman.of_emb h'.1 fun hc =>
      h.dual_countryman.uncountable (let ⟨g⟩ := h'.2; Function.Injective.countable g.injective)

/-! ### Squares and sums ([MR] Fact 3.11 and consequences) -/

/-- `C* × C* ≡ C*`. -/
theorem square_dual : Equi (Cᵒᵈ ×ₗ Cᵒᵈ) Cᵒᵈ :=
  equi_lex_dual.symm.trans h.square.dual

/-- `∑_{i∈I} A_i ⪯ C` whenever `I ⪯ C` and every `A_i ⪯ C`. -/
theorem sigma_emb_C {I : Type v} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Emb I C) (hA : ∀ i, Emb (A i) C) : Emb (Σₗ i, A i) C :=
  sigma_emb_of_square h.square.1 hI hA

/-- `∑_{i∈I} A_i ⪯ C*` whenever `I ⪯ C*` and every `A_i ⪯ C*`. -/
theorem sigma_emb_dual {I : Type v} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Emb I Cᵒᵈ) (hA : ∀ i, Emb (A i) Cᵒᵈ) : Emb (Σₗ i, A i) Cᵒᵈ :=
  sigma_emb_of_square h.square_dual.1 hI hA

/-- `∑_{i∈I} A_i ≡ C` whenever `I ⪯ C`, every `A_i ⪯ C` and some `A_{i₀} ⪰ C`. -/
theorem sigma_equi_C {I : Type v} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Emb I C) (hA : ∀ i, Emb (A i) C) (i₀ : I) (h₀ : Emb C (A i₀)) :
    Equi (Σₗ i, A i) C :=
  ⟨h.sigma_emb_C hI hA, h₀.to_sigma⟩

/-- `∑_{i∈I} A_i ≡ C*` whenever `I ⪯ C*`, every `A_i ⪯ C*` and some `A_{i₀} ⪰ C*`. -/
theorem sigma_equi_dual {I : Type v} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Emb I Cᵒᵈ) (hA : ∀ i, Emb (A i) Cᵒᵈ) (i₀ : I) (h₀ : Emb Cᵒᵈ (A i₀)) :
    Equi (Σₗ i, A i) Cᵒᵈ :=
  ⟨h.sigma_emb_dual hI hA, h₀.to_sigma⟩

/-- **`∑_{x∈C} L ≡ C` for countable nonempty `L`** (i.e. `C × L ≡ C`). -/
theorem lex_countable_equi (L : Type v) [LinearOrder L] [Countable L] [Nonempty L] :
    Equi (C ×ₗ L) C :=
  ⟨(emb_lex (Emb.refl C) (h.emb_of_countable L)).trans h.square.1, emb_lex_left⟩

/-- `∑_{x∈C} L ≡ C` for countable nonempty `L`, as an indexed sum. -/
theorem sigma_const_countable_equi (L : Type v) [LinearOrder L] [Countable L] [Nonempty L] :
    Equi (Σₗ (_ : C), L) C :=
  equi_sigma_const.trans (h.lex_countable_equi L)

/-- **Countable sums of copies of `C`**: `∑_{i∈I} C ≡ C` (i.e. `I × C ≡ C`) for countable
nonempty `I`. -/
theorem countable_lex_equi (I : Type v) [LinearOrder I] [Countable I] [Nonempty I] :
    Equi (I ×ₗ C) C :=
  ⟨(emb_lex (h.emb_of_countable I) (Emb.refl C)).trans h.square.1, emb_lex_right⟩

/-- A countable sum of lines each `≡ C` is `≡ C`. -/
theorem countable_sigma_equi_C {I : Type u} [LinearOrder I] [Countable I] [Nonempty I]
    {A : I → Type u} [∀ i, LinearOrder (A i)] (hA : ∀ i, Equi (A i) C) :
    Equi (Σₗ i, A i) C :=
  h.sigma_equi_C (h.emb_of_countable I) (fun i => (hA i).1) (Classical.arbitrary I)
    (hA _).2

/-- A countable sum of lines each `≡ C*` is `≡ C*`. -/
theorem countable_sigma_equi_dual {I : Type u} [LinearOrder I] [Countable I] [Nonempty I]
    {A : I → Type u} [∀ i, LinearOrder (A i)] (hA : ∀ i, Equi (A i) Cᵒᵈ) :
    Equi (Σₗ i, A i) Cᵒᵈ :=
  h.sigma_equi_dual (h.emb_dual_of_countable I) (fun i => (hA i).1) (Classical.arbitrary I)
    (hA _).2

/-! ### `η_C` -/

/-- Under `MRHyp`, `η_C` is the greatest A-line: it is an A-line and every A-line embeds into
it. -/
theorem etaC_greatest :
    IsAronszajnLine (EtaC C) ∧ ∀ (A : Type u) [LinearOrder A], IsAronszajnLine A →
      Emb A (EtaC C) :=
  ⟨etaC_isAronszajnLine h.isAronszajnLine, h.universal⟩

/-- [MR] §4: "if `A` is an Aronszajn line which contains `η_C`, then `A` is equivalent to
`η_C`". -/
theorem equi_etaC_of_emb {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A)
    (hη : Emb (EtaC C) A) : Equi A (EtaC C) :=
  ⟨h.universal A hA, hη⟩

/-- Under `MRHyp`, an A-line is fragmented iff it is not `≡ η_C`. -/
theorem isFragmented_iff {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A) :
    IsFragmented C A ↔ ¬ Equi A (EtaC C) :=
  ⟨fun hF hE => hF.2 hE.2, fun hE => ⟨hA, fun hη => hE (h.equi_etaC_of_emb hA hη)⟩⟩

/-- Moore's dichotomy for fragmented lines: a fragmented A-line contains an interval `≡ C` or
`≡ C*`. -/
theorem fragmented_interval {A : Type u} [LinearOrder A] (hF : IsFragmented C A) :
    ∃ I : Set A, IsInterval I ∧ (Equi I C ∨ Equi I Cᵒᵈ) := by
  rcases h.dichotomy A hF.1 with hE | hI
  · exact absurd hE.2 hF.2
  · exact hI

omit h in
/-- **Independence of the choice of `C`** (justifies "for any `ℵ₁`-dense Countryman line" in the
docstring of `MRHyp`): if `MRHyp C` and `C'` is an `ℵ₁`-dense Countryman line, then `MRHyp C'`.
Uses `countryman_equi` (`C' ≡ C` or `C' ≡ C*`) and the ZFC facts `η_{C'} ≡ η_C` in both cases
(`etaC_equi_of_equi`, `etaC_equi_of_equi_dual`). -/
theorem of_countryman (h : MRHyp C) {C' : Type u} [LinearOrder C'] (hC' : IsCountryman C')
    (hD : IsAleph1Dense C') : MRHyp C' := by
  have := h.nonempty
  have : Nonempty C' := by
    by_contra hne
    exact hC'.uncountable (by rw [not_nonempty_iff] at hne; infer_instance)
  -- `η_C ≡ η_{C'}` and `C ≡ C'` or `C ≡ C'*`
  have hcases : (Equi C C' ∨ Equi C C'ᵒᵈ) := by
    rcases h.countryman_equi hC' with h' | h'
    · exact Or.inl h'.symm
    · refine Or.inr ⟨emb_dual_right.mpr h'.2, ?_⟩
      exact emb_dual_left.mpr h'.1
  have hη : Equi (EtaC C) (EtaC C') := by
    rcases hcases with h' | h'
    · exact etaC_equi_of_equi h'
    · exact etaC_equi_of_equi_dual h'
  refine ⟨hC', hD, h.minimal, fun A _ hA => ?_, fun A _ hA => (h.universal A hA).trans hη.1⟩
  rcases h.dichotomy A hA with hE | ⟨I, hIi, hI⟩
  · exact Or.inl (hE.trans hη)
  · refine Or.inr ⟨I, hIi, ?_⟩
    rcases hcases with h' | h'
    · rcases hI with hI | hI
      · exact Or.inl (hI.trans h')
      · exact Or.inr (hI.trans h'.dual)
    · have h'' : Equi Cᵒᵈ C' := ⟨emb_dual_left.mpr h'.1, emb_dual_right.mpr h'.2⟩
      rcases hI with hI | hI
      · exact Or.inr (hI.trans h')
      · exact Or.inl (hI.trans h'')

/-! ### The abstract §4 hypotheses `HypC` (milestones M4–M5) -/

omit h in
/-- An Aronszajn line `B` with the listed extra properties is a base line in the sense of
`IsBase` (the remaining fields are ZFC consequences of being Aronszajn). -/
theorem isBase_of {B : Type u} [LinearOrder B] (hA : IsAronszajnLine B) (hd : DenselyOrdered B)
    (hsq : Emb (B ×ₗ B) B) (hmin : ∀ (X : Type u) [LinearOrder X], ¬ Countable X → Emb X B →
      Emb B X) : IsBase B where
  uncountable := hA.uncountable
  dense := hd
  not_emb_omega1 := hA.not_emb_omega1
  not_emb_omega1_dual := hA.not_emb_omega1_dual
  real := hA.countable_of_emb_real
  square := hsq
  nat := hA.emb_of_countable ℕ
  countable := fun L _ _ => hA.emb_of_countable L
  minimal := hmin
  inj := by
    have hmk : #B ≤ #Omega1.{u} := by
      rw [mk_toType, Ordinal.card_omega, hA.mk_eq_aleph_one]
    obtain ⟨j⟩ := hmk
    exact ⟨j, j.injective⟩

/-- `C` is densely ordered (it is `ℵ₁`-dense). -/
theorem denselyOrdered : DenselyOrdered C := by
  refine ⟨fun a b hab => ?_⟩
  have hne : Nonempty (Set.Ioo a b) := by
    rw [← Cardinal.mk_ne_zero_iff, h.aleph1Dense.mk_Ioo a b hab]
    exact (aleph_pos 1).ne'
  obtain ⟨⟨x, hx⟩⟩ := hne
  exact ⟨x, hx⟩

/-- **`MRHyp C` implies the abstract hypotheses `HypC C`** used by the §4 files
(`Setup.lean`, `Lemma47.lean`). -/
theorem hypC : HypC C := by
  have hd := h.denselyOrdered
  exact {
    base := isBase_of h.isAronszajnLine hd h.square.1 fun X _ hX hXC => (h.equi_C_of_emb hX hXC).2
    base_dual := isBase_of h.dual_isAronszajnLine inferInstance h.square_dual.1
      fun X _ hX hXC => (h.equi_dual_of_emb hX hXC).2
    not_emb_dual := h.not_emb_dual
    not_dual_emb := h.not_dual_emb }

/-- Under `MRHyp C`, [MR]'s literal hierarchy (Def 4.4: Countryman lines at level `0`, `≡` to
sums at higher levels) is contained in the repaired one (`Hierarchy.lean`). -/
theorem origLvl_lvl {α : Ordinal.{u}} {A : LinOrd.{u}} (hA : OrigLvl C α A) : Lvl C α A :=
  hA.lvl fun _ _ hD => (h.countryman_equi hD).imp (fun e => e.1) fun e => e.1

end MRHyp

end AronszajnLines
