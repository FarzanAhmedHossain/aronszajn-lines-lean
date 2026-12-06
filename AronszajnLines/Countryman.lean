import AronszajnLines.Omega1

/-!
# Countryman lines: ZFC facts (milestone M2)

* `IsCountryman.dual`, `IsCountryman.of_emb`: Countryman lines are closed under reversal and
  under uncountable suborders.
* `IsCountryman.isAronszajnLine`: every Countryman line is an Aronszajn line (ZFC; cf.
  Polymeris–Martinez-Ranero arXiv:2503.13728, Lemma 2.6). The three clauses are proved
  combinatorially:
  - `ω₁ ⋠ C` (`IsCountryman.not_emb_omega1`): along a copy of `ω₁`, each "row" of `C²` has a
    colour class which is cofinal, and two cofinal classes of the same colour in different rows
    produce two incomparable points in one chain;
  - `ω₁* ⋠ C` by reversal;
  - no uncountable real type (`IsCountryman.countable_of_emb_real`): in a chain of `ℝ²`, the
    vertical sections with two or more points are separated by rationals, so only countably many
    columns are "fat"; a thin column is a countable union of subsingletons.
* `IsCountryman.not_emb_both` (`C` and `C*` are *far*): no uncountable order embeds into both
  `C` and `C*`; in particular `C ⋠ C*` and `C* ⋠ C` (`IsCountryman.not_emb_dual`,
  `IsCountryman.not_dual_emb`).
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal Ordinal OrderDual

/-- Countable pigeonhole: a map from an uncountable type to `ℕ` identifies two distinct points. -/
theorem exists_ne_eq_of_not_countable {X : Type v} (hX : ¬ Countable X) (c : X → ℕ) :
    ∃ x y, x ≠ y ∧ c x = c y := by
  by_contra h
  push Not at h
  exact hX (Function.Injective.countable (f := c) fun x y hxy => by
    by_contra hne; exact h x y hne hxy)

/-- A set covered by countably many countable sets is countable; used in the form
"an uncountable type, covered by countably many sets, has an uncountable piece". -/
theorem exists_not_countable_of_cover {X : Type v} {ι : Type w} [Countable ι] (hX : ¬ Countable X)
    (S : ι → Set X)
    (hS : ∀ x, ∃ n, x ∈ S n) : ∃ n, ¬ (S n).Countable := by
  by_contra hcon
  push Not at hcon
  apply hX
  have : (Set.univ : Set X) = ⋃ n, S n := by
    ext a; simpa using hS a
  exact Set.countable_univ_iff.mp (this ▸ Set.countable_iUnion hcon)

namespace IsCountryman

variable {C : Type u} [LinearOrder C]

/-- The reverse of a Countryman line is Countryman. -/
theorem dual (hC : IsCountryman C) : IsCountryman Cᵒᵈ := by
  obtain ⟨K, hcov, hch⟩ := hC.chains
  refine ⟨fun h => hC.uncountable h, fun n => {p | (ofDual p.1, ofDual p.2) ∈ K n},
    fun p => hcov (ofDual p.1, ofDual p.2), fun n p hp q hq hpq => ?_⟩
  have hne : (ofDual p.1, ofDual p.2) ≠ (ofDual q.1, ofDual q.2) := by
    intro h; apply hpq; simp only [Prod.mk.injEq] at h
    exact Prod.ext (ofDual.injective h.1) (ofDual.injective h.2)
  rcases hch n hp hq hne with h | h
  · right; exact ⟨h.1, h.2⟩
  · left; exact ⟨h.1, h.2⟩

/-- An uncountable order embeddable into a Countryman line is Countryman. -/
theorem of_emb {D : Type v} [LinearOrder D] (hC : IsCountryman C) (h : Emb D C)
    (hD : ¬ Countable D) : IsCountryman D := by
  obtain ⟨f⟩ := h
  obtain ⟨K, hcov, hch⟩ := hC.chains
  refine ⟨hD, fun n => {p | (f p.1, f p.2) ∈ K n}, fun p => hcov (f p.1, f p.2),
    fun n p hp q hq hpq => ?_⟩
  have hne : (f p.1, f p.2) ≠ (f q.1, f q.2) := by
    intro h; apply hpq; simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (f.injective h.2)
  rcases hch n hp hq hne with h | h
  · left; exact ⟨f.le_iff_le.mp h.1, f.le_iff_le.mp h.2⟩
  · right; exact ⟨f.le_iff_le.mp h.1, f.le_iff_le.mp h.2⟩

/-- An uncountable subset of a Countryman line is Countryman. -/
theorem subset (hC : IsCountryman C) (S : Set C) (hS : ¬ S.Countable) : IsCountryman S :=
  hC.of_emb ⟨OrderEmbedding.subtype _⟩ (by rwa [Set.countable_coe_iff])

/-- A Countryman line contains no `ω₁`-like order (uncountable, with countable initial
segments). -/
theorem not_emb_of_omega1Like (hC : IsCountryman C) {W : Type v} [LinearOrder W]
    (hW : ¬ Countable W) (hI : ∀ w : W, (Set.Iio w).Countable) : ¬ Emb W C := by
  rintro ⟨f⟩
  obtain ⟨K, hcov, hch⟩ := hC.chains
  let S : ℕ → W → Set W := fun n b => {a | (f a, f b) ∈ K n}
  have hex : ∀ b, ∃ n, ¬ (S n b).Countable := fun b =>
    exists_not_countable_of_cover hW (fun n => S n b) (fun a => hcov (f a, f b))
  choose N hN using hex
  apply hW
  refine Function.Injective.countable (f := N) ?_
  intro b b' hbb'
  by_contra hne
  wlog hlt : b < b' generalizing b b'
  · exact this hbb'.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨a', ha'⟩ : (S (N b') b').Nonempty := by
    by_contra he
    exact hN b' (Set.not_nonempty_iff_eq_empty.mp he ▸ Set.countable_empty)
  obtain ⟨s, hs, has⟩ : ∃ s ∈ S (N b) b, a' < s := by
    by_contra hc
    push Not at hc
    apply hN b
    refine ((hI a').union (Set.countable_singleton a')).mono fun p hp => ?_
    rcases (hc p hp).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  have hp : (f s, f b) ∈ K (N b) := hs
  have hq : (f a', f b') ∈ K (N b) := hbb' ▸ ha'
  have hne' : (f s, f b) ≠ (f a', f b') := by
    intro h; simp only [Prod.mk.injEq] at h; exact hne (f.injective h.2)
  rcases hch (N b) hp hq hne' with h | h
  · exact absurd (f.lt_iff_lt.mpr has) (not_lt.mpr h.1)
  · exact absurd (f.lt_iff_lt.mpr hlt) (not_lt.mpr h.2)

/-- `ω₁ ⋠ C` for a Countryman line `C`. -/
theorem not_emb_omega1 (hC : IsCountryman C) : ¬ Emb Omega1.{v} C :=
  hC.not_emb_of_omega1Like omega1_not_countable omega1_countable_Iio

/-- `ω₁* ⋠ C` for a Countryman line `C`. -/
theorem not_emb_omega1_dual (hC : IsCountryman C) : ¬ Emb (Omega1.{v})ᵒᵈ C := by
  rw [emb_dual_left]; exact hC.dual.not_emb_omega1

/-- A Countryman line is not of real type. -/
theorem not_emb_real (hC : IsCountryman C) : ¬ Emb C ℝ := by
  rintro ⟨g⟩
  obtain ⟨K, hcov, hch⟩ := hC.chains
  -- the "fat" columns of the `n`-th chain
  let E : ℕ → Set C := fun n => {x | ∃ y₁ y₂, y₁ < y₂ ∧ (x, y₁) ∈ K n ∧ (x, y₂) ∈ K n}
  have hE : ∀ n, (E n).Countable := by
    intro n
    have hx : ∀ x : E n, ∃ y₁ y₂, y₁ < y₂ ∧ (x.1, y₁) ∈ K n ∧ (x.1, y₂) ∈ K n := fun x => x.2
    choose y₁ y₂ hy hy₁ hy₂ using hx
    have hq : ∀ x : E n, ∃ q : ℚ, g (y₁ x) < q ∧ (q : ℝ) < g (y₂ x) := fun x =>
      exists_rat_btwn (g.lt_iff_lt.mpr (hy x))
    choose q hq₁ hq₂ using hq
    have hmono : ∀ x x' : E n, x.1 < x'.1 → q x < q x' := by
      intro x x' hxx'
      have hne : (x.1, y₂ x) ≠ (x'.1, y₁ x') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hxx'.ne h.1
      rcases hch n (hy₂ x) (hy₁ x') hne with h | h
      · have h1 : g (y₂ x) ≤ g (y₁ x') := g.le_iff_le.mpr h.2
        have : (q x : ℝ) < q x' := by linarith [hq₂ x, hq₁ x']
        exact_mod_cast this
      · exact absurd h.1 (not_le.mpr hxx')
    rw [← Set.countable_coe_iff]
    refine Function.Injective.countable (f := q) fun x x' hxx' => ?_
    rcases lt_trichotomy x.1 x'.1 with h | h | h
    · exact absurd hxx' (hmono x x' h).ne
    · exact Subtype.ext h
    · exact absurd hxx' (hmono x' x h).ne'
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n, E n := by
    by_contra h
    push Not at h
    exact hC.uncountable (Set.countable_univ_iff.mp
      ((Set.countable_iUnion hE).mono fun y _ => h y))
  apply hC.uncountable
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n => Set.Subsingleton.countable
    (s := {y | (x, y) ∈ K n}) ?_)).mono (fun y _ => Set.mem_iUnion.mpr (hcov (x, y)))
  intro y₁ h₁ y₂ h₂
  by_contra hne
  apply hx
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.mem_iUnion.mpr ⟨n, y₁, y₂, h, h₁, h₂⟩
  · exact Set.mem_iUnion.mpr ⟨n, y₂, y₁, h, h₂, h₁⟩

/-- Every real-type suborder of a Countryman line is countable. -/
theorem countable_of_emb_real (hC : IsCountryman C) (S : Set C) (hS : Emb S ℝ) :
    S.Countable := by
  by_contra h
  exact (hC.subset S h).not_emb_real hS

/-- **Countryman ⇒ Aronszajn** (ZFC). -/
theorem isAronszajnLine (hC : IsCountryman C) : IsAronszajnLine C :=
  ⟨hC.uncountable, hC.not_emb_omega1, hC.not_emb_omega1_dual, hC.countable_of_emb_real⟩

/-- **`C` and `C*` are far**: no uncountable linear order embeds both into a Countryman line `C`
and into its reverse. -/
theorem not_emb_both (hC : IsCountryman C) {X : Type v} [LinearOrder X] (hX : ¬ Countable X)
    (hf : Emb X C) (hg : Emb X Cᵒᵈ) : False := by
  obtain ⟨f⟩ := hf
  obtain ⟨g⟩ := hg
  obtain ⟨K, hcov, hch⟩ := hC.chains
  have hc : ∀ x : X, ∃ n, (f x, ofDual (g x)) ∈ K n := fun x => hcov _
  choose c hc using hc
  obtain ⟨x, y, hne, hxy⟩ := exists_ne_eq_of_not_countable hX c
  wlog hlt : x < y generalizing x y
  · exact this y x hne.symm hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 : f x < f y := f.lt_iff_lt.mpr hlt
  have h2 : ofDual (g y) < ofDual (g x) := g.lt_iff_lt.mpr hlt
  have hne' : (f x, ofDual (g x)) ≠ (f y, ofDual (g y)) := by
    intro h; simp only [Prod.mk.injEq] at h; exact h1.ne h.1
  have hy := hc y
  rw [← hxy] at hy
  rcases hch (c x) (hc x) hy hne' with h | h
  · exact absurd h.2 (not_le.mpr h2)
  · exact absurd h.1 (not_le.mpr h1)

/-- `C ⋠ C*` for a Countryman line `C`. -/
theorem not_emb_dual (hC : IsCountryman C) : ¬ Emb C Cᵒᵈ := fun h =>
  hC.not_emb_both hC.uncountable (Emb.refl C) h

/-- `C* ⋠ C` for a Countryman line `C`. -/
theorem not_dual_emb (hC : IsCountryman C) : ¬ Emb Cᵒᵈ C := by
  rw [emb_dual_left]; exact hC.not_emb_dual

/-- No uncountable suborder of `C` embeds into `C*`. -/
theorem not_emb_dual_of_subset (hC : IsCountryman C) (S : Set C) (hS : ¬ S.Countable) :
    ¬ Emb S Cᵒᵈ := fun h =>
  hC.not_emb_both (by rwa [Set.countable_coe_iff]) ⟨OrderEmbedding.subtype _⟩ h

end IsCountryman

end AronszajnLines
