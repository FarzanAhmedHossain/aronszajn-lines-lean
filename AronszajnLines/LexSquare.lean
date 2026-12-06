import AronszajnLines.Defs

/-!
# The lexicographic square of a Countryman line is Countryman (ZFC)

`IsCountryman.lexSquare : IsCountryman C → IsCountryman (C ×ₗ C)`.

This is the ZFC half of [MR] Fact 3.11 (`C × C ≡ C` under MA_ℵ₁). Together with MA_ℵ₁
minimality of every Countryman line (`MRHyp.minimal`) it yields `C ×ₗ C ≡ C`
(`MRHyp.square`), so [MR] Fact 3.11 is no longer a hypothesis, and [MR]'s route through Fact 3.9
("Countryman lines have no Suslin suborder", whose published proof is by forcing) is avoided.
(Referee fix F1 of stage 2.)

**Proof.** Let `K n` be chains covering `C²` (coordinatewise order). Colour a pair
`((a,b),(c,d))` of `(C ×ₗ C)²` by `(n₁,n₂,n₃,n₄)` with `(a,c) ∈ K n₁`, `(b,d) ∈ K n₂`,
`(a,d) ∈ K n₃`, `(b,c) ∈ K n₄`. Two pairs of one colour are comparable: by symmetry
`a ≤ a'`, `c ≤ c'` (comparability of `(a,c)`, `(a',c')`), and then
* `a < a'`, `c < c'`: both lexicographic coordinates increase;
* `a = a'`, `c < c'`: comparability of `(b,c)`, `(b',c')` forces `b ≤ b'`;
* `a < a'`, `c = c'`: comparability of `(a,d)`, `(a',d')` forces `d ≤ d'`;
* `a = a'`, `c = c'`: comparability of `(b,d)`, `(b',d')` decides.
-/

universe u

namespace AronszajnLines

open LOEmb

/-- Two points of `X × Y` are comparable in the coordinatewise order. -/
def Cmp {X : Type u} [LinearOrder X] (x y x' y' : X) : Prop :=
  (x ≤ x' ∧ y ≤ y') ∨ (x' ≤ x ∧ y' ≤ y)

theorem lexSquare_key {C : Type u} [LinearOrder C] {a b c d a' b' c' d' : C}
    (h2 : Cmp b d b' d') (h3 : Cmp a d a' d') (h4 : Cmp b c b' c')
    (ha : a ≤ a') (hc : c ≤ c') :
    (toLex (a, b) ≤ toLex (a', b') ∧ toLex (c, d) ≤ toLex (c', d')) ∨
      (toLex (a', b') ≤ toLex (a, b) ∧ toLex (c', d') ≤ toLex (c, d)) := by
  simp only [Prod.Lex.toLex_le_toLex]
  rcases ha.lt_or_eq with ha | rfl <;> rcases hc.lt_or_eq with hc | rfl
  · exact Or.inl ⟨Or.inl ha, Or.inl hc⟩
  · rcases h3 with h | h
    · exact Or.inl ⟨Or.inl ha, Or.inr ⟨rfl, h.2⟩⟩
    · exact absurd h.1 (not_le.mpr ha)
  · rcases h4 with h | h
    · exact Or.inl ⟨Or.inr ⟨rfl, h.1⟩, Or.inl hc⟩
    · exact absurd h.2 (not_le.mpr hc)
  · rcases h2 with h | h
    · exact Or.inl ⟨Or.inr ⟨rfl, h.1⟩, Or.inr ⟨rfl, h.2⟩⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, h.1⟩, Or.inr ⟨rfl, h.2⟩⟩

/-- **ZFC: the lexicographic square of a Countryman line is Countryman.** -/
theorem IsCountryman.lexSquare {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    IsCountryman (C ×ₗ C) := by
  obtain ⟨K, hcov, hch⟩ := hC.chains
  have cmp : ∀ n (x y x' y' : C), (x, y) ∈ K n → (x', y') ∈ K n → Cmp x y x' y' := by
    intro n x y x' y' h h'
    by_cases he : (x, y) = (x', y')
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨he.1.le, he.2.le⟩
    · exact hch n h h' he
  refine ⟨fun h => hC.uncountable ?_, ?_⟩
  · exact Function.Injective.countable (f := fun c : C => (toLex (c, c) : C ×ₗ C))
      (fun x y hxy => by simpa using congrArg (fun p => (ofLex p).1) hxy)
  let e : ℕ ≃ ℕ × ℕ × ℕ × ℕ := (Denumerable.eqv _).symm
  let P : ℕ × ℕ × ℕ × ℕ → Set ((C ×ₗ C) × (C ×ₗ C)) := fun m =>
    {p | ((ofLex p.1).1, (ofLex p.2).1) ∈ K m.1 ∧ ((ofLex p.1).2, (ofLex p.2).2) ∈ K m.2.1 ∧
      ((ofLex p.1).1, (ofLex p.2).2) ∈ K m.2.2.1 ∧ ((ofLex p.1).2, (ofLex p.2).1) ∈ K m.2.2.2}
  refine ⟨fun k => P (e k), fun p => ?_, fun k => ?_⟩
  · obtain ⟨n1, h1⟩ := hcov ((ofLex p.1).1, (ofLex p.2).1)
    obtain ⟨n2, h2⟩ := hcov ((ofLex p.1).2, (ofLex p.2).2)
    obtain ⟨n3, h3⟩ := hcov ((ofLex p.1).1, (ofLex p.2).2)
    obtain ⟨n4, h4⟩ := hcov ((ofLex p.1).2, (ofLex p.2).1)
    exact ⟨e.symm (n1, n2, n3, n4), by simp only [Equiv.apply_symm_apply]; exact ⟨h1, h2, h3, h4⟩⟩
  · rintro ⟨p₁, p₂⟩ ⟨h1, h2, h3, h4⟩ ⟨q₁, q₂⟩ ⟨h1', h2', h3', h4'⟩ -
    obtain ⟨a, b⟩ := p₁; obtain ⟨c, d⟩ := p₂; obtain ⟨a', b'⟩ := q₁; obtain ⟨c', d'⟩ := q₂
    change (a, c) ∈ K _ at h1; change (b, d) ∈ K _ at h2
    change (a, d) ∈ K _ at h3; change (b, c) ∈ K _ at h4
    change (a', c') ∈ K _ at h1'; change (b', d') ∈ K _ at h2'
    change (a', d') ∈ K _ at h3'; change (b', c') ∈ K _ at h4'
    show (toLex (a, b) ≤ toLex (a', b') ∧ toLex (c, d) ≤ toLex (c', d')) ∨
      (toLex (a', b') ≤ toLex (a, b) ∧ toLex (c', d') ≤ toLex (c, d))
    rcases cmp _ _ _ _ _ h1 h1' with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact lexSquare_key (cmp _ _ _ _ _ h2 h2') (cmp _ _ _ _ _ h3 h3')
        (cmp _ _ _ _ _ h4 h4') ha hc
    · have sw : ∀ {n x y x' y'}, (x, y) ∈ K n → (x', y') ∈ K n → Cmp x' y' x y :=
        fun hx hy => (cmp _ _ _ _ _ hy hx)
      exact (lexSquare_key (sw h2 h2') (sw h3 h3') (sw h4 h4') ha hc).symm

end AronszajnLines
