/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source attribution (new proof of a stated result):
   Statement from: Justin Tatch Moore, "A universal Aronszajn line", Math. Res. Lett. 16 (2009),
   121-131, Proposition 6.1, stated there without proof; cited as Theorem 3.12 in Carlos
   Martinez-Ranero, "Well-quasi-ordering Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1, which is copyright (c) the author(s) and licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). The proof of Proposition 6.1 in this
   unit is new (AI-generated Lean 4 formalization) and is not adapted from either paper; it uses
   [MR] Fact 3.11 and the definitions and theorems of the Martinez-Ranero work package. The
   statement on [MR] p. 205 (Theorem W) is likewise taken from [MR]; its proof here is new. No
   endorsement by the original authors is implied. See README.md.
-/

public import MooreDev.Dichotomy.Interval

/-!
# Moore's dichotomy, part 2: fusion along `ζ_C`

Second file of the proof of Moore's dichotomy (Moore 2009, Proposition 6.1; [MR] Theorem 3.12).
This file is pure ZFC and abstract: it takes any *splitting* operation
`split : PInt A → MooreZeta C → PInt A` on pointed intervals satisfying

* (S1) `(split P z).J ⊆ P.J`,
* (S2) `(split P z).J < (split P z').J` whenever `z < z'`,
* (S3) the centre keeps the point: `(split P 0).x = P.x`,

and builds a strictly increasing map `η_C → A`.

`η_C` (MR `MooreEta C`) is the line of eventually-zero sequences `f : ℕ → ζ_C`, ordered
lexicographically. For such `f`, the *fusion sequence* `seqP split P0 f` starts at `P0` and
applies `split · (f n)` at step `n`. Once `f` is zero from `N` on, the points of the sequence are
constant from `N` on by (S3); `phi split P0 f` is that eventual point. If `f < g` first differ at
`i`, the two sequences agree up to `i` and then enter the pieces `f i < g i` of the same pointed
interval, so (S1) and (S2) give `phi f < phi g`.

The splitting operation itself is constructed in `Mixed.lean` for `C`-mixed lines.

## Main declarations

- `seqP`: the fusion sequence along `f : ℕ → ζ_C`.
- `seqP_congr`, `seqP_anti`, `seqP_x_eq`: it depends only on an initial segment of `f`, its
  intervals decrease, and its points stabilise once `f` is zero.
- `phi`: the map `η_C → A`.
- `phi_eq`, `phi_strictMono`: `phi` is computed at any late enough stage and is strictly
  increasing.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Prop. 6.1.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 3.12 (and §3 for `ζ_C` and `η_C`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

open PaperLib.Order.Laver Set

namespace Dichotomy

section Fusion

variable {A : Type u} [LinearOrder A] {C : Type u}

/-- The *fusion sequence* along `f : ℕ → ζ_C`, starting at the pointed interval `P0`:
`seqP split P0 f 0 = P0` and `seqP split P0 f (n + 1) = split (seqP split P0 f n) (f n)`. -/
def seqP (split : PInt A → MooreZeta C → PInt A) (P0 : PInt A) (f : ℕ → MooreZeta C) :
    ℕ → PInt A
  | 0 => P0
  | n + 1 => split (seqP split P0 f n) (f n)

variable (split : PInt A → MooreZeta C → PInt A) (P0 : PInt A)

/-- The `n`-th term of the fusion sequence depends only on `f 0, …, f (n - 1)`. -/
theorem seqP_congr {f g : ℕ → MooreZeta C} :
    ∀ n, (∀ j < n, f j = g j) → seqP split P0 f n = seqP split P0 g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [seqP]
    rw [seqP_congr n fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)]

/-- If each split piece lies inside the interval it splits (S1), the intervals of the fusion
sequence decrease. -/
theorem seqP_anti (hsub : ∀ P z, (split P z).J ⊆ P.J) (f : ℕ → MooreZeta C) {n : ℕ} :
    ∀ m, n ≤ m → (seqP split P0 f m).J ⊆ (seqP split P0 f n).J
  | m, hm => by
    induction m with
    | zero => rw [Nat.le_zero.mp hm]
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hm with h | h
      · exact (hsub _ _).trans (ih (Nat.lt_succ_iff.mp h))
      · rw [h]

/-- If the centre piece keeps the point (S3) and `f` is zero from `N` on, the points of the
fusion sequence are constant from `N` on. -/
theorem seqP_x_eq (hzero : ∀ P, (split P (MooreZeta.zero C)).x = P.x) (f : ℕ → MooreZeta C)
    {N : ℕ} (hN : ∀ n, N ≤ n → f n = MooreZeta.zero C) :
    ∀ m, N ≤ m → (seqP split P0 f m).x = (seqP split P0 f N).x
  | m, hm => by
    induction m with
    | zero => rw [Nat.le_zero.mp hm]
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hm with h | h
      · have hmN : N ≤ m := Nat.lt_succ_iff.mp h
        change (split (seqP split P0 f m) (f m)).x = _
        rw [hN m hmN, hzero, ih hmN]
      · rw [h]

/-- The fusion map `η_C → A`: `phi split P0 f` is the point of the fusion sequence along `f` at
a stage from which `f` is zero (chosen from the definition of `MooreEta C`). By `phi_eq`, any
such stage gives the same point. -/
noncomputable def phi (f : MooreEta C) : A :=
  (seqP split P0 (ofLex f.1) (Classical.choose f.2)).x

/-- Under (S3), `phi split P0 f` is the point of the fusion sequence at any stage `M` from which
`f` is zero. -/
theorem phi_eq (hzero : ∀ P, (split P (MooreZeta.zero C)).x = P.x) (f : MooreEta C) {M : ℕ}
    (hM : ∀ n, M ≤ n → ofLex f.1 n = MooreZeta.zero C) :
    phi split P0 f = (seqP split P0 (ofLex f.1) M).x := by
  have hN := Classical.choose_spec f.2
  unfold phi
  rw [← seqP_x_eq split P0 hzero _ hN (max (Classical.choose f.2) M) (le_max_left _ _),
    seqP_x_eq split P0 hzero _ hM (max (Classical.choose f.2) M) (le_max_right _ _)]

/-- **Fusion lemma** (ZFC). For a splitting operation with (S1), (S2), (S3), the fusion map
`phi split P0 : η_C → A` is strictly increasing. -/
theorem phi_strictMono [LinearOrder C] (hsub : ∀ P z, (split P z).J ⊆ P.J)
    (hzero : ∀ P, (split P (MooreZeta.zero C)).x = P.x)
    (hord : ∀ P z z', z < z' → ∀ y ∈ (split P z).J, ∀ y' ∈ (split P z').J, y < y') :
    StrictMono (phi split P0) := by
  intro f g hfg
  obtain ⟨i, hi, hlt⟩ := MooreEta.lt_iff.mp hfg
  obtain ⟨Nf, hNf⟩ := f.2
  obtain ⟨Ng, hNg⟩ := g.2
  set M := max (max Nf Ng) (i + 1)
  have hMf : ∀ n, M ≤ n → ofLex f.1 n = MooreZeta.zero C := fun n hn ↦
    hNf n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hMg : ∀ n, M ≤ n → ofLex g.1 n = MooreZeta.zero C := fun n hn ↦
    hNg n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  rw [phi_eq split P0 hzero f hMf, phi_eq split P0 hzero g hMg]
  have hiM : i + 1 ≤ M := le_max_right _ _
  have h1 := seqP_anti split P0 hsub (ofLex f.1) M hiM (seqP split P0 (ofLex f.1) M).mem
  have h2 := seqP_anti split P0 hsub (ofLex g.1) M hiM (seqP split P0 (ofLex g.1) M).mem
  have hc : seqP split P0 (ofLex f.1) i = seqP split P0 (ofLex g.1) i := seqP_congr split P0 i hi
  change _ ∈ (split (seqP split P0 (ofLex f.1) i) (ofLex f.1 i)).J at h1
  change _ ∈ (split (seqP split P0 (ofLex g.1) i) (ofLex g.1 i)).J at h2
  rw [hc] at h1
  exact hord _ _ _ hlt _ h1 _ h2

end Fusion

end Dichotomy

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
