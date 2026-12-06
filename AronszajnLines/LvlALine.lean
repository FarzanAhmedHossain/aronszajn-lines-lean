import AronszajnLines.Lemma47
import AronszajnLines.EtaC

/-!
# Members of the repaired hierarchy are "A-lines up to countability"; `D^±_α` are A-lines

[MR] Lemma 4.7 asserts that `D^+_α`, `D^-_α` are "two incomparable **A-lines** of rank `α`".
Rank and incomparability are proved in `Lemma47.lean` (`DD_rank`, `DD_incomparable`); here we
prove the A-line part (referee fix F1, stage 3):

* `NoBad.sigma`: the class `NoBad` (no `ω₁`, no `ω₁*`, no uncountable real type; `EtaC.lean`)
  is closed under lexicographic sums `Σₗ i, A i` with a `NoBad` index order (ZFC);
* `Lvl.noBad`: under `HypC C`, every member of every level `𝒜^α` (repaired hierarchy) is
  `NoBad`; hence every **uncountable** member is an A-line (`Lvl.isAronszajnLine`);
* `DD_isAronszajnLine`: `D^±_α` is an A-line for `α < ω₂`.

Only ZFC reasoning is used on top of `HypC` (in fact only the fields `uncountable`,
`not_emb_omega1`, `not_emb_omega1_dual`, `real` of `IsBase`, plus `good` for `D^±_α ∈ 𝒜^α`).
-/

universe u v

namespace AronszajnLines

open LOEmb Cardinal OrderDual

namespace NoBad

section SigmaNoBad

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]

/-- The reverse of a lexicographic sum embeds into the reversed sum of the reversed summands. -/
theorem emb_sigma_dual :
    Emb (Σₗ i, A i)ᵒᵈ (Σₗ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) := by
  refine Emb.ofStrictMono (fun x => toLex (⟨toDual (ofLex (ofDual x)).1,
    toDual (ofLex (ofDual x)).2⟩ : Σ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ)) fun x y hxy => ?_
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  change (toLex ⟨j, b⟩ : Σₗ i, A i) < toLex ⟨i, a⟩ at hxy
  change toLex (⟨toDual i, toDual a⟩ : Σ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) <
    toLex ⟨toDual j, toDual b⟩
  rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact Sigma.Lex.left _ _ (toDual_lt_toDual.mpr h)
  · exact Sigma.Lex.right _ _ (toDual_lt_toDual.mpr h)

/-- No `ω₁` in a lexicographic sum of orders without `ω₁` over an index without `ω₁`. -/
theorem not_emb_omega1_sigma (hI : ¬ Emb Omega1.{0} I) (hA : ∀ i, ¬ Emb Omega1.{0} (A i)) :
    ¬ Emb Omega1.{0} (Σₗ i, A i) := by
  rintro ⟨f⟩
  let π : Omega1.{0} → I := fun a => (ofLex (f a)).1
  have hπ : Monotone π := fun a b hab => sigma_fst_le_of_le (f.monotone hab)
  let T : Set Omega1.{0} := {a | ∀ b < a, π b < π a}
  by_cases hT : T.Countable
  · have hcov : ∀ a, ∃ t ∈ T, π a = π t := by
      intro a
      let F : Set Omega1.{0} := {b | π b = π a}
      have hF : F.Nonempty := ⟨a, rfl⟩
      refine ⟨WellFounded.min wellFounded_lt F hF, fun b hb => ?_,
        (WellFounded.min_mem _ F hF).symm⟩
      have hle := hπ hb.le
      refine lt_of_le_of_ne hle fun heq => ?_
      have : b ∈ F := heq.trans (WellFounded.min_mem _ F hF)
      exact WellFounded.not_lt_min _ F this hb
    have : ∃ t ∈ T, ¬ ({b | π b = π t} : Set Omega1.{0}).Countable := by
      by_contra hc
      push Not at hc
      apply omega1_not_countable.{0}
      rw [← Set.countable_univ_iff]
      refine (hT.biUnion hc).mono fun a _ => ?_
      obtain ⟨t, ht, hat⟩ := hcov a
      exact Set.mem_biUnion ht hat
    obtain ⟨t, -, ht⟩ := this
    apply hA (π t)
    exact (emb_omega1_of_not_countable _ ht).trans (Emb.ofStrictMono
      (fun b => sget (π t) (f b.1) b.2) fun b b' hbb' =>
        sget_lt _ _ (f.lt_iff_lt.mpr (show b.1 < b'.1 from hbb')))
  · apply hI
    exact (emb_omega1_of_not_countable T hT).trans (Emb.ofStrictMono (fun a => π a.1)
      fun a b hab => b.2 a.1 hab)

/-- No uncountable real type in a lexicographic sum of `NoBad` orders over a `NoBad` index. -/
theorem countable_of_emb_real_sigma (hI : ∀ S : Set I, Emb S ℝ → S.Countable)
    (hA : ∀ i, ∀ S : Set (A i), Emb S ℝ → S.Countable) (S : Set (Σₗ i, A i)) (hS : Emb S ℝ) :
    S.Countable := by
  obtain ⟨g⟩ := hS
  let π : (Σₗ i, A i) → I := fun p => (ofLex p).1
  let X : Set I := π '' S
  have hs : ∀ x : X, ∃ p ∈ S, π p = x := fun x => x.2
  choose s hsS hsπ using hs
  have hX : X.Countable := hI X (Emb.ofStrictMono (fun x => g ⟨s x, hsS x⟩) fun x x' hxx' => by
    apply g.lt_iff_lt.mpr
    show s x < s x'
    apply sigma_lt_of_fst_lt
    show π (s x) < π (s x')
    rw [hsπ x, hsπ x']
    exact hxx')
  have hT : ∀ x : I, ({a : A x | toLex (⟨x, a⟩ : Σ i, A i) ∈ S} : Set (A x)).Countable :=
    fun x => hA x _ (Emb.ofStrictMono (fun a => g ⟨toLex ⟨x, a.1⟩, a.2⟩) fun a a' haa' =>
      g.lt_iff_lt.mpr (show toLex (⟨x, a.1⟩ : Σ i, A i) < toLex ⟨x, a'.1⟩ from
        Sigma.Lex.right _ _ haa'))
  refine (hX.biUnion fun x _ => (hT x).image fun a => toLex (⟨x, a⟩ : Σ i, A i)).mono
    fun p hp => ?_
  obtain ⟨i, a⟩ := p
  exact Set.mem_biUnion (x := i) ⟨toLex ⟨i, a⟩, hp, rfl⟩ ⟨a, hp, rfl⟩

/-- **`NoBad` is closed under lexicographic sums** with a `NoBad` index order (ZFC). -/
theorem sigma (hI : NoBad I) (hA : ∀ i, NoBad (A i)) : NoBad (Σₗ i, A i) := by
  refine ⟨not_emb_omega1_sigma hI.not_emb_omega1 fun i => (hA i).not_emb_omega1,
    fun h => ?_, countable_of_emb_real_sigma hI.countable_of_emb_real
      fun i => (hA i).countable_of_emb_real⟩
  have h' : Emb Omega1.{0} (Σₗ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) :=
    (emb_dual_right.mpr h).trans emb_sigma_dual
  exact not_emb_omega1_sigma hI.dual.not_emb_omega1
    (fun i => (hA (ofDual i)).dual.not_emb_omega1) h'

end SigmaNoBad

/-- A base line (`IsBase`) is `NoBad`. -/
theorem of_isBase {B : Type u} [LinearOrder B] (hB : IsBase B) : NoBad B :=
  ⟨fun h => hB.not_emb_omega1 (emb_omega1_iff.mp h),
    fun h => hB.not_emb_omega1_dual (emb_omega1_dual_iff.mp h), hB.real⟩

end NoBad

variable {C : Type u} [LinearOrder C]

/-- Under `HypC C`, every member of every level of the repaired hierarchy is `NoBad`
(no `ω₁`, no `ω₁*`, no uncountable real type). ZFC on top of `HypC`. -/
theorem Lvl.noBad (hC : HypC C) {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A) :
    NoBad A := by
  induction h with
  | base h =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp h
    exact (NoBad.of_isBase (hC.isBase b)).of_emb hb
  | sum I hI F ξ hξ hF hA ih =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp hI
    exact (NoBad.sigma ((NoBad.of_isBase (hC.isBase b)).of_emb hb) ih).of_emb hA

/-- Under `HypC C`, every **uncountable** member of the repaired hierarchy is an A-line. -/
theorem Lvl.isAronszajnLine (hC : HypC C) {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A)
    (hA : ¬ Countable A) : IsAronszajnLine A :=
  (h.noBad hC).isAronszajnLine hA

/-- **`D^±_α` are A-lines** ([MR] Lemma 4.7, "two incomparable A-lines of rank `α`"; together
with `DD_incomparable` and `DD_rank`), for `α < ω₂`. -/
theorem DD_isAronszajnLine (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) (b : Bool) :
    IsAronszajnLine (DD C α b) := by
  refine (DD_mem hC hα b).isAronszajnLine hC fun hc => (hC.isBase b).uncountable ?_
  obtain ⟨f⟩ := bse_emb_DD hC α b
  exact Function.Injective.countable f.injective

end AronszajnLines
