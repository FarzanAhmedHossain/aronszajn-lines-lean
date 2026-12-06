import AronszajnLines.ALineBasic
import AronszajnLines.LexProd

/-!
# `η_C` is an Aronszajn line (ZFC)

`etaC_isAronszajnLine : IsAronszajnLine C → IsAronszajnLine (EtaC C)`.

Together with the field `MRHyp.universal` this makes `η_C` the *greatest* A-line type
(`MRHyp.etaC_greatest`, in `MRHyp.lean`).

Proof: the class `NoBad` of orders with no `ω₁`, no `ω₁*` and no uncountable real type is closed
under suborders, countable covers, `⊕ₗ`, and lexicographic products `×ₗ`; `D = C* + 1 + C` is
`NoBad`, the set `E_N` of sequences vanishing from `N` on embeds into `D × E_{N-1}`, and
`η_C = ⋃_N E_N`.
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal OrderDual

/-- No `ω₁`, no `ω₁*`, no uncountable real type (an A-line minus uncountability). -/
structure NoBad (A : Type u) [LinearOrder A] : Prop where
  not_emb_omega1 : ¬ Emb Omega1.{0} A
  not_emb_omega1_dual : ¬ Emb (Omega1.{0})ᵒᵈ A
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

namespace NoBad

variable {A : Type u} [LinearOrder A] {B : Type v} [LinearOrder B]

theorem of_isAronszajnLine (h : IsAronszajnLine A) : NoBad A :=
  ⟨fun h' => h.not_emb_omega1 (emb_omega1_iff.mp h'),
    fun h' => h.not_emb_omega1_dual (emb_omega1_dual_iff.mp h'), h.countable_of_emb_real⟩

theorem isAronszajnLine (h : NoBad A) (hA : ¬ Countable A) : IsAronszajnLine A :=
  ⟨hA, fun h' => h.not_emb_omega1 (emb_omega1_iff.mp h'),
    fun h' => h.not_emb_omega1_dual (emb_omega1_dual_iff.mp h'), h.countable_of_emb_real⟩

theorem of_emb (hB : NoBad B) (h : Emb A B) : NoBad A := by
  obtain ⟨f⟩ := h
  exact ⟨fun h' => hB.not_emb_omega1 (h'.trans ⟨f⟩),
    fun h' => hB.not_emb_omega1_dual (h'.trans ⟨f⟩),
    IsAronszajnLine.countable_of_emb_real_of_emb hB.countable_of_emb_real f⟩

theorem of_countable [Countable A] : NoBad A :=
  ⟨fun ⟨f⟩ => omega1_not_countable (Function.Injective.countable f.injective),
    fun ⟨f⟩ => omega1_not_countable (Function.Injective.countable (f := fun a => f (toDual a))
      (f.injective.comp toDual.injective)),
    fun S _ => Set.to_countable S⟩

theorem dual (h : NoBad A) : NoBad Aᵒᵈ := by
  refine ⟨fun h' => h.not_emb_omega1_dual (emb_dual_right.mp h'),
    fun h' => h.not_emb_omega1 (emb_dual_iff.mp h'), fun S hS => ?_⟩
  obtain ⟨g⟩ := hS
  let T : Set A := {a | toDual a ∈ S}
  have hT : T.Countable := by
    refine h.countable_of_emb_real T (Emb.ofStrictMono
      (fun a : T => -(g ⟨toDual a.1, a.2⟩)) fun a a' haa' => ?_)
    have : (⟨toDual a'.1, a'.2⟩ : S) < ⟨toDual a.1, a.2⟩ := by
      show toDual a'.1 < toDual a.1
      exact toDual_lt_toDual.mpr haa'
    exact neg_lt_neg (g.lt_iff_lt.mpr this)
  exact (hT.image toDual).mono (fun x (hx : x ∈ S) => (⟨ofDual x, hx, rfl⟩ : x ∈ toDual '' T))

/-- `NoBad` is closed under countable covers. -/
theorem of_cover {L : Type u} [LinearOrder L] {ι : Type} [Countable ι] (S : ι → Set L) (hcov : ∀ x, ∃ n, x ∈ S n)
    (h : ∀ n, NoBad (S n)) : NoBad L := by
  have hω : ∀ (W : Type) [LinearOrder W], (∀ n, ¬ Emb W (S n)) → ¬ Countable W →
      (∀ P : Set W, ¬ P.Countable → Emb W P) → ¬ Emb W L := by
    intro W _ hn hW hP ⟨f⟩
    obtain ⟨n, hn'⟩ := exists_not_countable_of_cover hW (fun n => f ⁻¹' S n)
      (fun a => hcov (f a))
    exact hn n ((hP _ hn').trans (Emb.ofStrictMono (fun a : f ⁻¹' S n => (⟨f a, a.2⟩ : S n))
      fun a b hab => f.lt_iff_lt.mpr hab))
  refine ⟨hω _ (fun n => (h n).not_emb_omega1) omega1_not_countable
      (fun P hP => emb_omega1_of_not_countable P hP), ?_, ?_⟩
  · refine hω _ (fun n => (h n).not_emb_omega1_dual)
      (fun hc => omega1_not_countable.{0} hc) (fun P hP => ?_)
    have : Emb Omega1.{0} (ofDual ⁻¹' P : Set Omega1.{0}) := emb_omega1_of_not_countable _
      (fun hc => hP ((hc.image toDual).mono fun x (hx : x ∈ P) =>
        (⟨ofDual x, hx, rfl⟩ : x ∈ toDual '' (ofDual ⁻¹' P))))
    exact this.dual.trans (Emb.ofStrictMono (fun a => ⟨toDual (ofDual a).1, (ofDual a).2⟩)
      fun a b hab => hab)
  · intro T ⟨g⟩
    have hc : ∀ n, ({y : S n | (y : L) ∈ T} : Set (S n)).Countable := fun n =>
      (h n).countable_of_emb_real _ (Emb.ofStrictMono (fun y => g ⟨y.1.1, y.2⟩)
        fun a b hab => g.lt_iff_lt.mpr hab)
    refine (Set.countable_iUnion fun n => (hc n).image Subtype.val).mono fun x hx => ?_
    obtain ⟨n, hn⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hn⟩, hx, rfl⟩

/-- `NoBad` is closed under `⊕ₗ`. -/
theorem sum (hA : NoBad A) (hB : NoBad B) : NoBad (A ⊕ₗ B) := by
  let S : Bool → Set (A ⊕ₗ B) := fun b => match b with
    | true => Set.range (fun a : A => toLex (Sum.inl a))
    | false => Set.range (fun b : B => toLex (Sum.inr b))
  refine of_cover S (fun x => ?_) (fun b => ?_)
  · rcases x with a | b
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, b, rfl⟩
  · cases b
    · show NoBad (Set.range (fun b : B => (toLex (Sum.inr b) : A ⊕ₗ B)))
      refine hB.of_emb (Emb.ofStrictMono (fun y => (Classical.choose y.2)) fun y y' hyy' => ?_)
      have h1 := Classical.choose_spec y.2
      have h2 := Classical.choose_spec y'.2
      have : (y : A ⊕ₗ B) < y' := hyy'
      rw [← h1, ← h2] at this
      simpa using this
    · show NoBad (Set.range (fun a : A => (toLex (Sum.inl a) : A ⊕ₗ B)))
      refine hA.of_emb (Emb.ofStrictMono (fun y => (Classical.choose y.2)) fun y y' hyy' => ?_)
      have h1 := Classical.choose_spec y.2
      have h2 := Classical.choose_spec y'.2
      have : (y : A ⊕ₗ B) < y' := hyy'
      rw [← h1, ← h2] at this
      simpa using this

/-- No `ω₁` in a lexicographic product of orders without `ω₁`. -/
theorem not_emb_omega1_lex (hA : ¬ Emb Omega1.{0} A) (hB : ¬ Emb Omega1.{0} B) :
    ¬ Emb Omega1.{0} (A ×ₗ B) := by
  rintro ⟨f⟩
  let π : Omega1.{0} → A := fun a => (ofLex (f a)).1
  have hπ : Monotone π := fun a b hab => by
    rcases hab.lt_or_eq with h | rfl
    · have := f.lt_iff_lt.mpr h
      obtain ⟨p, q⟩ := f a; obtain ⟨p', q'⟩ := f b
      rcases lex_lt_iff.mp this with h' | ⟨h', -⟩
      · exact h'.le
      · exact h'.le
    · exact le_rfl
  let T : Set Omega1.{0} := {a | ∀ b < a, π b < π a}
  by_cases hT : T.Countable
  · -- some fibre is uncountable
    have hcov : ∀ a, ∃ t ∈ T, π a = π t := by
      intro a
      let F : Set Omega1.{0} := {b | π b = π a}
      have hF : F.Nonempty := ⟨a, rfl⟩
      refine ⟨WellFounded.min wellFounded_lt F hF, fun b hb => ?_, (WellFounded.min_mem _ F hF).symm⟩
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
    apply hB
    refine (emb_omega1_of_not_countable _ ht).trans (Emb.ofStrictMono
      (fun b => (ofLex (f b.1)).2) fun b b' hbb' => ?_)
    have h1 := f.lt_iff_lt.mpr (show b.1 < b'.1 from hbb')
    have e : π b.1 = π b'.1 := b.2.trans b'.2.symm
    revert h1 e
    simp only [π]
    generalize f b.1 = p; generalize f b'.1 = p'
    obtain ⟨p1, p2⟩ := p; obtain ⟨p1', p2'⟩ := p'
    intro h1 e
    rcases lex_lt_iff.mp h1 with h' | ⟨-, h'⟩
    · exact absurd e h'.ne
    · exact h'
  · apply hA
    exact (emb_omega1_of_not_countable T hT).trans (Emb.ofStrictMono (fun a => π a.1)
      fun a b hab => b.2 a.1 hab)

/-- No uncountable real type in a lexicographic product of `NoBad` orders. -/
theorem countable_of_emb_real_lex (hA : ∀ S : Set A, Emb S ℝ → S.Countable)
    (hB : ∀ S : Set B, Emb S ℝ → S.Countable) (S : Set (A ×ₗ B)) (hS : Emb S ℝ) :
    S.Countable := by
  obtain ⟨g⟩ := hS
  let π : A ×ₗ B → A := fun p => (ofLex p).1
  let X : Set A := π '' S
  have hs : ∀ x : X, ∃ p ∈ S, π p = x := fun x => x.2
  choose s hsS hsπ using hs
  have hX : X.Countable := hA X (Emb.ofStrictMono (fun x => g ⟨s x, hsS x⟩) fun x x' hxx' => by
    apply g.lt_iff_lt.mpr
    show s x < s x'
    have h1 := hsπ x; have h2 := hsπ x'
    revert h1 h2
    simp only [π]
    generalize s x = p; generalize s x' = p'
    obtain ⟨p1, p2⟩ := p; obtain ⟨p1', p2'⟩ := p'
    intro h1 h2
    have e1 : p1 = x := h1
    have e2 : p1' = x' := h2
    exact lex_lt_iff.mpr (Or.inl (by rw [e1, e2]; exact hxx')))
  have hT : ∀ x : A, ({b : B | toLex (x, b) ∈ S} : Set B).Countable := fun x =>
    hB _ (Emb.ofStrictMono (fun b => g ⟨toLex (x, b.1), b.2⟩) fun b b' hbb' =>
      g.lt_iff_lt.mpr (show toLex (x, b.1) < toLex (x, b'.1) from
        lex_lt_iff.mpr (Or.inr ⟨rfl, hbb'⟩)))
  refine (hX.biUnion fun x _ => (hT x).image fun b => toLex (x, b)).mono fun p hp => ?_
  obtain ⟨p1, p2⟩ := p
  exact Set.mem_biUnion (x := p1) ⟨toLex (p1, p2), hp, rfl⟩ ⟨p2, hp, rfl⟩

/-- `NoBad` is closed under lexicographic products. -/
theorem lex (hA : NoBad A) (hB : NoBad B) : NoBad (A ×ₗ B) := by
  refine ⟨not_emb_omega1_lex hA.not_emb_omega1 hB.not_emb_omega1, fun h => ?_,
    countable_of_emb_real_lex hA.countable_of_emb_real hB.countable_of_emb_real⟩
  have h' : Emb Omega1.{0} (Aᵒᵈ ×ₗ Bᵒᵈ) := (emb_dual_right.mpr h).trans emb_lex_dual
  exact not_emb_omega1_lex hA.dual.not_emb_omega1 hB.dual.not_emb_omega1 h'

end NoBad

section Eta

variable {C : Type u} [LinearOrder C]

/-- The sequences of `η_C` vanishing from `N` on. -/
def etaLevel (C : Type u) [LinearOrder C] (N : ℕ) : Set (EtaC C) :=
  {f | ∀ n, N ≤ n → ofLex f.1 n = etaZero C}

/-- Shift of an element of `η_C`. -/
def etaShift (f : EtaC C) : EtaC C :=
  ⟨toLex fun n => ofLex f.1 (n + 1), by
    obtain ⟨N, hN⟩ := f.2
    exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩⟩

theorem etaC_lt_iff {f g : EtaC C} :
    f < g ↔ ∃ i, (∀ j < i, ofLex f.1 j = ofLex g.1 j) ∧ ofLex f.1 i < ofLex g.1 i := Iff.rfl

theorem etaLevel_succ_emb (N : ℕ) :
    Emb (etaLevel C (N + 1)) (EtaD C ×ₗ etaLevel C N) := by
  refine Emb.ofStrictMono (fun f => toLex (ofLex f.1.1 0, ⟨etaShift f.1, fun n hn =>
    f.2 (n + 1) (by omega)⟩)) fun f g hfg => ?_
  obtain ⟨i, hi, hlt⟩ := etaC_lt_iff.mp (show f.1 < g.1 from hfg)
  rcases i with _ | k
  · exact lex_lt_iff.mpr (Or.inl hlt)
  · refine lex_lt_iff.mpr (Or.inr ⟨hi 0 (Nat.succ_pos _), ?_⟩)
    show etaShift f.1 < etaShift g.1
    exact etaC_lt_iff.mpr ⟨k, fun j hj => hi (j + 1) (by omega), hlt⟩

theorem etaD_noBad (hC : IsAronszajnLine C) : NoBad (EtaD C) :=
  (NoBad.of_isAronszajnLine hC.dual).sum (NoBad.of_countable.sum (NoBad.of_isAronszajnLine hC))

theorem etaLevel_noBad (hC : IsAronszajnLine C) (N : ℕ) : NoBad (etaLevel C N) := by
  induction N with
  | zero =>
    have : Subsingleton (etaLevel C 0) := ⟨fun f g => by
      apply Subtype.ext; apply Subtype.ext
      funext n
      exact (f.2 n (Nat.zero_le n)).trans (g.2 n (Nat.zero_le n)).symm⟩
    exact NoBad.of_countable
  | succ N ih => exact ((etaD_noBad hC).lex ih).of_emb (etaLevel_succ_emb N)

/-- `C ⪯ η_C`, via `c ↦ (c, 0, 0, …)`. -/
theorem emb_etaC : Emb C (EtaC C) := by
  refine Emb.ofStrictMono (fun c => (⟨toLex (Function.update (fun _ => etaZero C) 0
    (toLex (Sum.inr (toLex (Sum.inr c))))), ⟨1, fun n hn => by
      simp [Function.update, show n ≠ 0 by omega]⟩⟩ : EtaC C)) fun c c' hcc' => ?_
  refine etaC_lt_iff.mpr ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  simp only [ofLex_toLex, Function.update_self]
  simpa using hcc'

/-- **`η_C` is an Aronszajn line** whenever `C` is (ZFC). -/
theorem etaC_isAronszajnLine (hC : IsAronszajnLine C) : IsAronszajnLine (EtaC C) := by
  refine (NoBad.of_cover (etaLevel C) (fun f => ?_) (etaLevel_noBad hC)).isAronszajnLine
    fun h => hC.uncountable ?_
  · obtain ⟨N, hN⟩ := f.2; exact ⟨N, hN⟩
  · obtain ⟨g⟩ := emb_etaC (C := C)
    exact Function.Injective.countable g.injective

end Eta

end AronszajnLines
