import AronszajnLines.EtaC

/-!
# `η_C` depends only on the equivalence class of `C` up to reversal (ZFC)

* `etaC_emb_of_pair`: a strictly increasing `φ : D(C) → D(C') ×ₗ D(C')` with `φ 0 = (0, 0)`
  induces `η_C ⪯ η_{C'}` (interleave the two coordinates).
* `etaC_mono : C ⪯ C' → η_C ⪯ η_{C'}` (for nonempty `C'`).
* `etaC_dual_emb : η_{C*} ⪯ η_C` and `etaC_emb_dual : η_C ⪯ η_{C*}` (for nonempty `C`).
* `etaC_equi_of_equi`, `etaC_equi_of_equi_dual`: `C ≡ C'` or `C ≡ C'*` implies `η_C ≡ η_{C'}`.

Note that `D(C*) = C + 1 + C*` is in general *not* isomorphic to `D(C) = C* + 1 + C`, so the
reversal invariance needs a genuine construction: a point of the left (resp. right) block of
`D(C)` is sent to the pair `(l, ·)` (resp. `(r, ·)`), where `l < 0 < r` are fixed points of
`D(C')`.

These lemmas justify the remark that, under PFA, the fields of `MRHyp` do not depend on which
Countryman line `C` is fixed (`MRHyp.of_countryman`). (Referee fix R1 / item 3 of stage 2.)
-/

universe u v

namespace AronszajnLines

open LOEmb OrderDual

section Pair

variable {C : Type u} {C' : Type v} [LinearOrder C] [LinearOrder C']

/-- Interleaving: a strictly increasing `φ : D(C) → D(C')²` (lexicographic) fixing zero yields
`η_C ⪯ η_{C'}`. -/
theorem etaC_emb_of_pair (φ : EtaD C → EtaD C' ×ₗ EtaD C') (hφ : StrictMono φ)
    (h0 : φ (etaZero C) = toLex (etaZero C', etaZero C')) : Emb (EtaC C) (EtaC C') := by
  let F : EtaC C → EtaC C' := fun f =>
    ⟨toLex fun m => if m % 2 = 0 then (ofLex (φ (ofLex f.1 (m / 2)))).1
      else (ofLex (φ (ofLex f.1 (m / 2)))).2, by
      obtain ⟨N, hN⟩ := f.2
      refine ⟨2 * N, fun m hm => ?_⟩
      have : ofLex f.1 (m / 2) = etaZero C := hN _ (by omega)
      simp only [ofLex_toLex, this, h0]
      split_ifs <;> rfl⟩
  refine Emb.ofStrictMono F fun f g hfg => ?_
  obtain ⟨i, hi, hlt⟩ := etaC_lt_iff.mp hfg
  have hp := (Prod.Lex.toLex_lt_toLex (x := ofLex (φ (ofLex f.1 i)))
    (y := ofLex (φ (ofLex g.1 i)))).mp (hφ hlt)
  have heq : ∀ m, m / 2 < i → ofLex (F f).1 m = ofLex (F g).1 m := by
    intro m hm
    simp only [F, ofLex_toLex, hi _ hm]
  rcases hp with h1 | ⟨h1, h2⟩
  · refine etaC_lt_iff.mpr ⟨2 * i, fun j hj => heq j (by omega), ?_⟩
    simp only [F, ofLex_toLex, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
      ite_true]
    exact h1
  · refine etaC_lt_iff.mpr ⟨2 * i + 1, fun j hj => ?_, ?_⟩
    · rcases Nat.lt_or_ge (j / 2) i with hj' | hj'
      · exact heq j hj'
      · have : j = 2 * i := by omega
        subst this
        simp only [F, ofLex_toLex, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
          ite_true]
        exact h1
    · simp only [F, ofLex_toLex, show (2 * i + 1) % 2 = 1 by omega,
        show (2 * i + 1) / 2 = i by omega]
      exact h2

/-- Block construction: given `l < 0 < r` in `D(C')` and embeddings of the blocks `C*`, `C` of
`D(C)` into `D(C')`, we get `η_C ⪯ η_{C'}`. -/
theorem etaC_emb_of_blocks (l r : EtaD C') (hl : l < etaZero C') (hr : etaZero C' < r)
    (g₁ : Cᵒᵈ ↪o EtaD C') (g₂ : C ↪o EtaD C') : Emb (EtaC C) (EtaC C') := by
  let φ : EtaD C → EtaD C' ×ₗ EtaD C' := fun x =>
    match ofLex x with
    | Sum.inl a => toLex (l, g₁ a)
    | Sum.inr y => match ofLex y with
      | Sum.inl _ => toLex (etaZero C', etaZero C')
      | Sum.inr c => toLex (r, g₂ c)
  refine etaC_emb_of_pair φ ?_ rfl
  intro x y hxy
  have hlr : l < r := hl.trans hr
  rcases x with a | ⟨_ | c⟩ <;> rcases y with a' | ⟨_ | c'⟩
  all_goals first
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlr)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
    | exact Prod.Lex.toLex_lt_toLex.mpr
        (Or.inr ⟨rfl, g₁.lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hxy)⟩)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, g₂.lt_iff_lt.mpr
        (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy))⟩)
    | exact absurd (Sum.Lex.inr_lt_inr_iff.mp hxy) (lt_irrefl _)
    | exact absurd hxy Sum.Lex.not_inr_lt_inl
    | exact absurd (Sum.Lex.inr_lt_inr_iff.mp hxy) Sum.Lex.not_inr_lt_inl

/-- `D(C')` has points on both sides of zero when `C'` is nonempty. -/
theorem etaD_exists_lt_gt [Nonempty C'] :
    ∃ l r : EtaD C', l < etaZero C' ∧ etaZero C' < r := by
  obtain ⟨c⟩ := ‹Nonempty C'›
  exact ⟨toLex (Sum.inl (toDual c)), toLex (Sum.inr (toLex (Sum.inr c))),
    Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)⟩

/-- **Monotonicity**: `C ⪯ C'` implies `η_C ⪯ η_{C'}` (ZFC). -/
theorem etaC_mono [Nonempty C'] (h : Emb C C') : Emb (EtaC C) (EtaC C') := by
  obtain ⟨f⟩ := h
  obtain ⟨l, r, hl, hr⟩ := etaD_exists_lt_gt (C' := C')
  exact etaC_emb_of_blocks l r hl hr (f.dual.trans (inlEmb _ _))
    ((f.trans (inrEmb PUnit.{v+1} C')).trans (inrEmb C'ᵒᵈ _))

end Pair

section Dual

variable {C : Type u} [LinearOrder C]

/-- `η_{C*} ⪯ η_C` (ZFC, `C` nonempty). -/
theorem etaC_dual_emb [Nonempty C] : Emb (EtaC Cᵒᵈ) (EtaC C) := by
  obtain ⟨l, r, hl, hr⟩ := etaD_exists_lt_gt (C' := C)
  exact etaC_emb_of_blocks l r hl hr
    (((OrderIso.dualDual C).symm.toOrderEmbedding.trans (inrEmb PUnit.{u+1} C)).trans
      (inrEmb Cᵒᵈ _))
    (inlEmb _ _)

/-- `η_C ⪯ η_{C*}` (ZFC, `C` nonempty). -/
theorem etaC_emb_dual [Nonempty C] : Emb (EtaC C) (EtaC Cᵒᵈ) := by
  obtain ⟨l, r, hl, hr⟩ := etaD_exists_lt_gt (C' := Cᵒᵈ)
  exact etaC_emb_of_blocks l r hl hr
    ((inrEmb PUnit.{u+1} Cᵒᵈ).trans (inrEmb Cᵒᵈᵒᵈ _))
    ((OrderIso.dualDual C).toOrderEmbedding.trans (inlEmb _ _))

/-- `η_C ≡ η_{C*}` (ZFC, `C` nonempty). -/
theorem etaC_equi_dual [Nonempty C] : Equi (EtaC C) (EtaC Cᵒᵈ) :=
  ⟨etaC_emb_dual, etaC_dual_emb⟩

end Dual

variable {C : Type u} {C' : Type v} [LinearOrder C] [LinearOrder C']

/-- `C ≡ C'` implies `η_C ≡ η_{C'}` (ZFC, nonempty orders). -/
theorem etaC_equi_of_equi [Nonempty C] [Nonempty C'] (h : Equi C C') :
    Equi (EtaC C) (EtaC C') :=
  ⟨etaC_mono h.1, etaC_mono h.2⟩

/-- `C ≡ C'*` implies `η_C ≡ η_{C'}` (ZFC, nonempty orders). -/
theorem etaC_equi_of_equi_dual [Nonempty C] [Nonempty C'] (h : Equi C C'ᵒᵈ) :
    Equi (EtaC C) (EtaC C') :=
  (etaC_equi_of_equi h).trans etaC_equi_dual.symm

end AronszajnLines
