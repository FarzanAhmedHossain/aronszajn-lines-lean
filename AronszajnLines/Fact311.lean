import AronszajnLines.LexProd

/-!
# [MR] Fact 3.11 from minimality and Fact 3.9

**Historical remark.** In stage 1, `MRHyp.square` (`C × C ≡ C`, [MR] Fact 3.11, MA_ℵ₁) was a
field, and this file showed it redundant modulo a ZFC fact: `square_of_disjoint_intervals`
derives it, exactly as in [MR], from

* minimality of `C` (the field `MRHyp.minimal`),
* `ℵ₁`-density of `C`,
* the existence of uncountably many pairwise disjoint nonempty open intervals of `C`.

The last item is the consequence of [MR] Fact 3.9 ("a Countryman line contains no Suslin
suborder") used in [MR]'s proof; it is not formalized. Since stage 2, `MRHyp.square` is a
*theorem* obtained by a different route that avoids Fact 3.9 entirely: the ZFC theorem
`IsCountryman.lexSquare` (`C ×ₗ C` is Countryman) plus minimality of the Countryman line
`C ×ₗ C`. This file is kept only as a formalization of [MR]'s original argument.
-/

universe u

namespace AronszajnLines

open LOEmb Cardinal

theorem lt_of_disjoint_Ioo {C : Type u} [LinearOrder C] {a b a' b' x x' y y' : C}
    (hd : Disjoint (Set.Ioo a b) (Set.Ioo a' b')) (hx : x ∈ Set.Ioo a b)
    (hx' : x' ∈ Set.Ioo a' b') (hxx' : x < x') (hy : y ∈ Set.Ioo a b)
    (hy' : y' ∈ Set.Ioo a' b') : y < y' := by
  by_contra hle
  push Not at hle
  rcases le_or_gt y' x with h | h
  · exact Set.disjoint_left.mp hd hx ⟨lt_of_lt_of_le hy'.1 h, lt_trans hxx' hx'.2⟩
  · exact Set.disjoint_left.mp hd ⟨lt_trans hx.1 h, lt_of_le_of_lt hle hy.2⟩ hy'

/-- **[MR] Fact 3.11 from Fact 3.9**: if `C` is minimal and `ℵ₁`-dense and has uncountably many
pairwise disjoint nonempty open intervals, then `C × C ≡ C`. -/
theorem square_of_disjoint_intervals {C : Type u} [LinearOrder C]
    (hmin : ∀ S : Set C, ¬ S.Countable → Emb C S) (hD : IsAleph1Dense C)
    (hI : ∃ (ι : Type u) (a b : ι → C), ¬ Countable ι ∧ (∀ i, a i < b i) ∧
      ∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    Equi (C ×ₗ C) C := by
  obtain ⟨ι, a, b, hι, hab, hdisj⟩ := hI
  have : Nonempty C := Cardinal.mk_ne_zero_iff.mp (by rw [hD.mk_eq]; exact aleph_pos 1 |>.ne')
  have hunc : ∀ i, ¬ (Set.Ioo (a i) (b i)).Countable := fun i hc => by
    have := hD.mk_Ioo _ _ (hab i)
    rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, this] at hc
    exact absurd hc (not_le.mpr aleph0_lt_aleph_one)
  have hne : ∀ i, (Set.Ioo (a i) (b i)).Nonempty := fun i => by
    by_contra h; exact hunc i (Set.not_nonempty_iff_eq_empty.mp h ▸ Set.countable_empty)
  choose x hx using hne
  have hxinj : Function.Injective x := fun i j hij => by
    by_contra h
    exact Set.disjoint_left.mp (hdisj i j h) (hx i) (hij ▸ hx j)
  have hX : ¬ (Set.range x).Countable := fun hc => hι <| by
    rw [← Set.countable_coe_iff] at hc
    exact Function.Injective.countable (f := fun i => (⟨x i, i, rfl⟩ : Set.range x))
      fun i j h => hxinj (congrArg Subtype.val h)
  obtain ⟨f⟩ := hmin _ hX
  have g : ∀ i, C ↪o Set.Ioo (a i) (b i) := fun i => (hmin _ (hunc i)).some
  have hidx : ∀ c, ∃ i, x i = f c := fun c => (f c).2
  choose idx hidx using hidx
  refine ⟨Emb.ofStrictMono (fun p => (g (idx (ofLex p).1) (ofLex p).2 : C)) ?_,
    emb_lex_left (B := C)⟩
  intro p q hpq
  obtain ⟨c, d⟩ := p; obtain ⟨c', d'⟩ := q
  rcases lex_lt_iff.mp hpq with h | ⟨rfl, h⟩
  · have hfc : x (idx c) < x (idx c') := by
      rw [hidx, hidx]; exact f.lt_iff_lt.mpr h
    have hne : idx c ≠ idx c' := fun e => by rw [e] at hfc; exact lt_irrefl _ hfc
    exact lt_of_disjoint_Ioo (hdisj _ _ hne) (hx _) (hx _) hfc (g (idx c) d).2 (g (idx c') d').2
  · exact (g (idx c)).lt_iff_lt.mpr h

end AronszajnLines
