import AronszajnLines.Defs

/-!
# Lexicographic products and sums: embedding lemmas

`A ×ₗ B` is [MR]'s `A × B` ("`A` copies of `B`", Def 2.3(1)); `Σₗ i, A i` is [MR]'s
`∑_{i∈I} A_i` (Def 2.3(3)).
-/

universe u v w x

namespace AronszajnLines

open LOEmb OrderDual

section Lex

variable {A : Type u} {B : Type v} {A' : Type w} {B' : Type x}
  [LinearOrder A] [LinearOrder B] [LinearOrder A'] [LinearOrder B']

theorem lex_lt_iff {a a' : A} {b b' : B} :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

/-- Monotonicity of `×ₗ` in both factors. -/
theorem emb_lex (h₁ : Emb A A') (h₂ : Emb B B') : Emb (A ×ₗ B) (A' ×ₗ B') := by
  obtain ⟨f⟩ := h₁; obtain ⟨g⟩ := h₂
  refine Emb.ofStrictMono (fun p => toLex (f (ofLex p).1, g (ofLex p).2)) fun p q hpq => ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [lex_lt_iff] at hpq
  change toLex (f a, g b) < toLex (f a', g b')
  rw [lex_lt_iff]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl (f.lt_iff_lt.mpr h)
  · exact Or.inr ⟨rfl, g.lt_iff_lt.mpr h⟩

theorem equi_lex (h₁ : Equi A A') (h₂ : Equi B B') : Equi (A ×ₗ B) (A' ×ₗ B') :=
  ⟨emb_lex h₁.1 h₂.1, emb_lex h₁.2 h₂.2⟩

theorem emb_lex_left [Nonempty B] : Emb A (A ×ₗ B) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine Emb.ofStrictMono (fun a => toLex (a, b)) fun a a' h => ?_
  rw [lex_lt_iff]; exact Or.inl h

theorem emb_lex_right [Nonempty A] : Emb B (A ×ₗ B) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine Emb.ofStrictMono (fun b => toLex (a, b)) fun b b' h => ?_
  rw [lex_lt_iff]; exact Or.inr ⟨rfl, h⟩

/-- `(A × B)* ≡ A* × B*` (in fact they are isomorphic). -/
theorem emb_lex_dual : Emb (A ×ₗ B)ᵒᵈ (Aᵒᵈ ×ₗ Bᵒᵈ) := by
  refine Emb.ofStrictMono (fun p => toLex (toDual (ofLex (ofDual p)).1, toDual (ofLex (ofDual p)).2))
    fun p q hpq => ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a', b') < toLex (a, b) at hpq
  rw [lex_lt_iff] at hpq
  change toLex (toDual a, toDual b) < toLex (toDual a', toDual b')
  rw [lex_lt_iff]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

theorem emb_dual_lex : Emb (Aᵒᵈ ×ₗ Bᵒᵈ) (A ×ₗ B)ᵒᵈ := by
  refine Emb.ofStrictMono (fun p => toDual (toLex (ofDual (ofLex p).1, ofDual (ofLex p).2)))
    fun p q hpq => ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [lex_lt_iff] at hpq
  change toLex (ofDual a', ofDual b') < toLex (ofDual a, ofDual b)
  rw [lex_lt_iff]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

theorem equi_lex_dual : Equi (A ×ₗ B)ᵒᵈ (Aᵒᵈ ×ₗ Bᵒᵈ) := ⟨emb_lex_dual, emb_dual_lex⟩

end Lex

section Sigma

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
  {B : Type w} [LinearOrder B]

/-- If every summand embeds into `B`, then `∑_{i∈I} A_i ⪯ I × B`. -/
theorem emb_sigma_lex (h : ∀ i, Emb (A i) B) : Emb (Σₗ i, A i) (I ×ₗ B) := by
  have g := fun i => (h i).some
  refine Emb.ofStrictMono (fun p => toLex ((ofLex p).1, g (ofLex p).1 (ofLex p).2)) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact lex_lt_iff.mpr (Or.inl h)
  · exact lex_lt_iff.mpr (Or.inr ⟨rfl, (g _).lt_iff_lt.mpr h⟩)

/-- If `B` embeds into every summand, then `I × B ⪯ ∑_{i∈I} A_i`. -/
theorem emb_lex_sigma (h : ∀ i, Emb B (A i)) : Emb (I ×ₗ B) (Σₗ i, A i) := by
  have g := fun i => (h i).some
  refine Emb.ofStrictMono (fun p => toLex (⟨(ofLex p).1, g (ofLex p).1 (ofLex p).2⟩ : Σ i, A i))
    fun p q hpq => ?_
  obtain ⟨i, b⟩ := p; obtain ⟨i', b'⟩ := q
  change toLex (i, b) < toLex (i', b') at hpq
  rcases lex_lt_iff.mp hpq with h | ⟨rfl, h⟩
  · exact Sigma.Lex.left _ _ h
  · exact Sigma.Lex.right _ _ ((g i).lt_iff_lt.mpr h)

/-- `∑_{i∈I} B ≡ I × B` (constant summands). -/
theorem equi_sigma_const : Equi (Σₗ (_ : I), B) (I ×ₗ B) :=
  ⟨emb_sigma_lex fun _ => Emb.refl B, emb_lex_sigma fun _ => Emb.refl B⟩

end Sigma

end AronszajnLines
