import AronszajnLines.Omega1

/-!
# Aronszajn lines have cardinality `ℵ₁` (milestone M2, ZFC)

`IsAronszajnLine.mk_eq_aleph_one : #A = ℵ₁`.

The proof is a closing-off argument (our own, written for this formalization; it is a
streamlined form of Todorcevic's partition-tree argument):

* For a countable `S ⊆ L`, call `x, y ∉ S` *`S`-equivalent* if no point of `S` lies between them.
  A set `R` of representatives of the classes is pairwise separated by points of the countable
  set `S`, hence embeds into `ℝ` (`x ↦ ∑_{d ∈ S, d < x} 2^{-e(d)}`), hence is countable if `L`
  has no uncountable real type (`exists_reps`).
* Build an increasing sequence of countable sets `D a` (`a < ω₁`), where `D a` is the union over
  `b < a` of `D b` plus a set of representatives for `L ∖ D b`.
* If some `x` is in no `D a`, let `r_a` be the representative of the class of `x` modulo `D a`.
  For `a < b`, `r_a ∈ D b` is not between `x` and `r_b`; so the `r_a` lying below `x` increase and
  those above `x` decrease, giving `ω₁` or `ω₁*` in `L`.
* Hence `L = ⋃_{a<ω₁} D a`, so `#L ≤ ℵ₁`.
-/

universe u v

namespace AronszajnLines

open LOEmb Cardinal Ordinal OrderDual

section Reps

variable {L : Type u} [LinearOrder L]

/-- `x` and `y` are *separated* by `S`: some point of `S` lies in the closed interval between
them. -/
def Sep (S : Set L) (x y : L) : Prop := ∃ d ∈ S, (x ≤ d ∨ y ≤ d) ∧ (d ≤ x ∨ d ≤ y)

theorem not_sep_trans {S : Set L} {x y z : L} (h₁ : ¬ Sep S x y) (h₂ : ¬ Sep S y z) :
    ¬ Sep S x z := by
  rintro ⟨d, hd, h, h'⟩
  rcases le_total d y with hdy | hdy
  · rcases h with h | h
    · exact h₁ ⟨d, hd, Or.inl h, Or.inr hdy⟩
    · exact h₂ ⟨d, hd, Or.inr h, Or.inl hdy⟩
  · rcases h' with h' | h'
    · exact h₁ ⟨d, hd, Or.inr hdy, Or.inl h'⟩
    · exact h₂ ⟨d, hd, Or.inl hdy, Or.inr h'⟩

theorem not_sep_symm {S : Set L} {x y : L} (h : ¬ Sep S x y) : ¬ Sep S y x := by
  rintro ⟨d, hd, h1, h2⟩; exact h ⟨d, hd, h1.symm, h2.symm⟩

theorem not_sep_refl {S : Set L} {x : L} (hx : x ∉ S) : ¬ Sep S x x := by
  rintro ⟨d, hd, h1, h2⟩
  have : d = x := le_antisymm (h2.elim id id) (h1.elim id id)
  exact hx (this ▸ hd)

/-- The equivalence "not separated by `S`" on `L ∖ S`. -/
def sepSetoid (S : Set L) : Setoid {x : L // x ∉ S} where
  r x y := ¬ Sep S x.1 y.1
  iseqv := ⟨fun x => not_sep_refl x.2, not_sep_symm, not_sep_trans⟩

/-- A set pairwise separated by points of a countable set embeds into `ℝ`. -/
theorem emb_real_of_separated (S : Set L) (hS : S.Countable) (R : Set L)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r < r' → ∃ d ∈ S, r < d ∧ d < r') : Emb R ℝ := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hS
  let w : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hw : Summable w := summable_geometric_two
  let T : L → Set ℕ := fun r => {n | ∃ d : S, e d = n ∧ (d : L) < r}
  let φ : L → ℝ := fun r => ∑' n, (T r).indicator w n
  have hsum : ∀ r, Summable ((T r).indicator w) := fun r => hw.indicator _
  refine Emb.ofStrictMono (fun r : R => φ r) fun r r' hrr' => ?_
  obtain ⟨d, hd, h1, h2⟩ := hsep r.1 r.2 r'.1 r'.2 hrr'
  refine Summable.tsum_lt_tsum (i := e ⟨d, hd⟩) (fun n => ?_) ?_ (hsum _) (hsum _)
  · by_cases hn : n ∈ T r
    · have hn' : n ∈ T r' := by
        obtain ⟨d', hd'1, hd'2⟩ := hn
        exact ⟨d', hd'1, hd'2.trans (lt_trans h1 h2)⟩
      rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn']
    · rw [Set.indicator_of_notMem hn]
      exact Set.indicator_nonneg (fun n _ => by positivity) n
  · have hn : e ⟨d, hd⟩ ∉ T r := by
      rintro ⟨d', hd'1, hd'2⟩
      have := he hd'1
      subst this
      exact lt_asymm h1 hd'2
    have hn' : e ⟨d, hd⟩ ∈ T r' := ⟨⟨d, hd⟩, rfl, h2⟩
    rw [Set.indicator_of_notMem hn, Set.indicator_of_mem hn']
    positivity

/-- If `L` has no uncountable real type, then for countable `S` there is a countable set of
representatives of the classes of `L ∖ S` modulo "not separated by `S`". -/
theorem exists_reps (hreal : ∀ S : Set L, Emb S ℝ → S.Countable) {S : Set L}
    (hS : S.Countable) :
    ∃ R : Set L, R.Countable ∧ ∀ x, x ∉ S → ∃ r ∈ R, r ∉ S ∧ ¬ Sep S x r := by
  let rep : Quotient (sepSetoid S) → L := fun q => q.out.1
  refine ⟨Set.range rep, hreal _ (emb_real_of_separated S hS _ ?_), fun x hx => ?_⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hlt
    have hne : q ≠ q' := by rintro rfl; exact lt_irrefl _ hlt
    have hsep : Sep S (rep q) (rep q') := by
      by_contra hc
      apply hne
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound hc
    obtain ⟨d, hd, h1, h2⟩ := hsep
    have hq : rep q ∉ S := q.out.2
    have hq' : rep q' ∉ S := q'.out.2
    refine ⟨d, hd, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact lt_of_le_of_ne h1 (fun h => hq (h ▸ hd))
      · exact absurd (lt_of_lt_of_le hlt h1) (fun h => by
          rcases h2 with h2 | h2
          · exact absurd (lt_of_lt_of_le hlt (le_trans h1 h2)) (lt_irrefl _)
          · exact absurd (h1.antisymm h2 ▸ hd) hq')
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact absurd (le_antisymm h2 h1 ▸ hd) hq
        · exact absurd (lt_of_lt_of_le hlt (le_trans h1 h2)) (lt_irrefl _)
      · exact lt_of_le_of_ne h2 (fun h => hq' (h ▸ hd))
  · refine ⟨rep ⟦⟨x, hx⟩⟧, ⟨_, rfl⟩, (Quotient.out ⟦(⟨x, hx⟩ : {x // x ∉ S})⟧).2, ?_⟩
    have := Quotient.mk_out (s := sepSetoid S) (⟨x, hx⟩ : {x // x ∉ S})
    exact not_sep_symm this

end Reps

section Card

variable {L : Type u} [LinearOrder L]
  (hreal : ∀ S : Set L, Emb S ℝ → S.Countable)

open Classical in
/-- One closing-off step: add representatives of `L ∖ S` modulo `S`. -/
noncomputable def closeStep (S : Set L) : Set L :=
  S ∪ if h : S.Countable then (exists_reps hreal h).choose else ∅

theorem subset_closeStep (S : Set L) : S ⊆ closeStep hreal S := Set.subset_union_left

theorem closeStep_countable {S : Set L} (hS : S.Countable) : (closeStep hreal S).Countable := by
  unfold closeStep
  simp only [hS, ↓reduceDIte]
  exact hS.union (exists_reps hreal hS).choose_spec.1

theorem exists_rep_mem_closeStep {S : Set L} (hS : S.Countable) {x : L} (hx : x ∉ S) :
    ∃ r ∈ closeStep hreal S, r ∉ S ∧ ¬ Sep S x r := by
  obtain ⟨r, hr, h⟩ := (exists_reps hreal hS).choose_spec.2 x hx
  refine ⟨r, ?_, h⟩
  unfold closeStep
  simp only [hS, ↓reduceDIte]
  exact Or.inr hr

/-- The closing-off sequence `D a = ⋃_{b < a} closeStep (D b)` along `ω₁`. -/
noncomputable def closeSeq : Omega1.{u} → Set L :=
  (wellFounded_lt (α := Omega1.{u})).fix fun a IH => ⋃ b : Set.Iio a, closeStep hreal (IH b.1 b.2)

theorem closeSeq_eq (a : Omega1.{u}) :
    closeSeq hreal a = ⋃ b : Set.Iio a, closeStep hreal (closeSeq hreal b.1) :=
  (wellFounded_lt (α := Omega1.{u})).fix_eq _ a

theorem closeSeq_countable (a : Omega1.{u}) : (closeSeq hreal a).Countable := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rw [closeSeq_eq]
    have : Countable (Set.Iio a) := (omega1_countable_Iio a).to_subtype
    exact Set.countable_iUnion fun b => closeStep_countable hreal (ih b.1 b.2)

theorem closeStep_subset_closeSeq {a b : Omega1.{u}} (h : a < b) :
    closeStep hreal (closeSeq hreal a) ⊆ closeSeq hreal b := by
  rw [closeSeq_eq hreal b]
  exact Set.subset_iUnion_of_subset ⟨a, h⟩ subset_rfl

theorem closeSeq_mono {a b : Omega1.{u}} (h : a < b) : closeSeq hreal a ⊆ closeSeq hreal b :=
  (subset_closeStep hreal _).trans (closeStep_subset_closeSeq hreal h)

theorem omega1_exists_gt (a : Omega1.{u}) : ∃ b, a < b := by
  obtain ⟨p, -, hp⟩ := omega1_exists_gt_of_not_countable Set.univ
    (fun h => omega1_not_countable (Set.countable_univ_iff.mp h)) a
  exact ⟨p, hp⟩

variable (h1 : ¬ Emb Omega1.{u} L) (h2 : ¬ Emb (Omega1.{u})ᵒᵈ L)
include hreal h1 h2

theorem exists_mem_closeSeq (x : L) : ∃ a, x ∈ closeSeq hreal a := by
  by_contra hx
  push Not at hx
  have hr : ∀ a, ∃ r ∈ closeStep hreal (closeSeq hreal a), r ∉ closeSeq hreal a ∧
      ¬ Sep (closeSeq hreal a) x r := fun a =>
    exists_rep_mem_closeStep hreal (closeSeq_countable hreal a) (hx a)
  choose r hrmem hrnot hrsep using hr
  have hrx : ∀ a, r a ≠ x := by
    intro a h
    obtain ⟨b, hb⟩ := omega1_exists_gt a
    exact hx b (h ▸ closeStep_subset_closeSeq hreal hb (hrmem a))
  -- key monotonicity
  have key : ∀ a b, a < b →
      ¬ ((x ≤ r a ∨ r b ≤ r a) ∧ (r a ≤ x ∨ r a ≤ r b)) := fun a b hab h =>
    hrsep b ⟨r a, closeStep_subset_closeSeq hreal hab (hrmem a), h⟩
  let P : Set Omega1.{u} := {a | r a < x}
  let Q : Set Omega1.{u} := {a | x < r a}
  by_cases hP : P.Countable
  · have hQ : ¬ Q.Countable := by
      intro hQ
      apply omega1_not_countable.{u}
      rw [← Set.countable_univ_iff]
      refine (hP.union hQ).mono fun a _ => ?_
      rcases lt_or_gt_of_ne (hrx a) with h | h
      · exact Or.inl h
      · exact Or.inr h
    apply h2
    refine (emb_omega1_of_not_countable Q hQ).dual.trans (Emb.ofStrictMono
      (fun a : Qᵒᵈ => r (ofDual a).1) fun a b hab => ?_)
    have hab' : (ofDual b).1 < (ofDual a).1 := hab
    have := key _ _ hab'
    have hb : x < r (ofDual b).1 := (ofDual b).2
    by_contra hc
    exact this ⟨Or.inl hb.le, Or.inr (not_lt.mp hc)⟩
  · apply h1
    refine (emb_omega1_of_not_countable P hP).trans (Emb.ofStrictMono
      (fun a : P => r a.1) fun a b hab => ?_)
    have := key a.1 b.1 hab
    have ha : r a.1 < x := a.2
    by_contra hc
    exact this ⟨Or.inr (not_lt.mp hc), Or.inl ha.le⟩

/-- A linear order with no uncountable real type, no `ω₁` and no `ω₁*` has size at most `ℵ₁`. -/
theorem mk_le_aleph_one_of : #L ≤ ℵ₁ := by
  choose a ha using exists_mem_closeSeq hreal h1 h2
  have hinj : ∀ b, ∃ g : L → ℕ, Set.InjOn g (closeSeq hreal b) := fun b =>
    Set.countable_iff_exists_injOn.mp (closeSeq_countable hreal b)
  choose g hg using hinj
  have : Function.Injective (fun x : L => (a x, g (a x) x)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hab, hgg⟩ := hxy
    rw [hab] at hgg
    exact hg (a y) (hab ▸ ha x) (ha y) hgg
  refine (Cardinal.mk_le_of_injective this).trans ?_
  simp only [Cardinal.mk_prod, mk_toType, card_omega, Cardinal.mk_nat,
    Cardinal.lift_aleph0, Cardinal.lift_uzero]
  rw [Cardinal.mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero]

end Card

namespace IsAronszajnLine

variable {A : Type u} [LinearOrder A]

/-- **Aronszajn lines have cardinality `ℵ₁`** (ZFC). -/
theorem mk_eq_aleph_one (hA : IsAronszajnLine A) : #A = ℵ₁ := by
  refine le_antisymm (mk_le_aleph_one_of hA.countable_of_emb_real hA.not_emb_omega1
    hA.not_emb_omega1_dual) ?_
  rw [aleph_one_le_iff, lt_iff_not_ge, Cardinal.mk_le_aleph0_iff]
  exact hA.uncountable

end IsAronszajnLine

end AronszajnLines
