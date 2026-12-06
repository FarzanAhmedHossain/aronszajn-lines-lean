import AronszajnLines.Countryman

/-!
# Aronszajn lines: closure properties and non-scatteredness (milestone M2)

* `IsAronszajnLine.of_emb`, `.of_equi`, `.dual`: uncountable suborders, bi-embeddable orders and
  reverses of A-lines are A-lines.
* `countable_of_HS`: a scattered order (in Hausdorff's class `HS`, `LOEmb`) without `ω₁` and
  `ω₁*` is countable.
* `IsAronszajnLine.not_scattered`, `IsAronszajnLine.emb_rat`, `IsAronszajnLine.emb_of_countable`:
  `ℚ`, hence every countable linear order, embeds into every A-line (via LOEmb's Hausdorff
  theorem `Laver.hausdorff`).
-/

universe u v w

namespace AronszajnLines

open LOEmb Cardinal Ordinal OrderDual Laver

namespace IsAronszajnLine

variable {A : Type u} [LinearOrder A] {B : Type v} [LinearOrder B]

/-- Countability of real-type suborders transfers along embeddings. -/
theorem countable_of_emb_real_of_emb (hB : ∀ S : Set B, Emb S ℝ → S.Countable) (f : A ↪o B)
    (S : Set A) (hS : Emb S ℝ) : S.Countable := by
  let h : S ↪o B := (OrderEmbedding.subtype (· ∈ S)).trans f
  have hr : (Set.range h).Countable := hB _ (Emb.ofIso h.orderIso.symm |>.trans hS)
  rw [← Set.countable_coe_iff] at hr ⊢
  exact Function.Injective.countable (f := h.orderIso) h.orderIso.injective

/-- An uncountable order embeddable into an A-line is an A-line. -/
theorem of_emb (hB : IsAronszajnLine B) (h : Emb A B) (hA : ¬ Countable A) :
    IsAronszajnLine A := by
  obtain ⟨f⟩ := h
  exact ⟨hA, fun h' => hB.not_emb_omega1 (emb_omega1_iff.mp (h'.trans ⟨f⟩)),
    fun h' => hB.not_emb_omega1_dual (emb_omega1_dual_iff.mp (h'.trans ⟨f⟩)),
    countable_of_emb_real_of_emb hB.countable_of_emb_real f⟩

/-- An order bi-embeddable with an A-line is an A-line. -/
theorem of_equi (hB : IsAronszajnLine B) (h : Equi A B) : IsAronszajnLine A := by
  refine hB.of_emb h.1 fun hA => hB.uncountable ?_
  obtain ⟨g⟩ := h.2
  exact Function.Injective.countable (f := g) g.injective

/-- The reverse of an A-line is an A-line. -/
theorem dual (hA : IsAronszajnLine A) : IsAronszajnLine Aᵒᵈ := by
  refine ⟨hA.uncountable, fun h => hA.not_emb_omega1_dual (emb_dual_right.mp h),
    fun h => hA.not_emb_omega1 ?_, fun S hS => ?_⟩
  · exact emb_dual_iff.mp h
  · obtain ⟨g⟩ := hS
    let T : Set A := {a | toDual a ∈ S}
    have hT : T.Countable := by
      refine hA.countable_of_emb_real T (Emb.ofStrictMono
        (fun a : T => -(g ⟨toDual a.1, a.2⟩)) fun a a' haa' => ?_)
      have : (⟨toDual a'.1, a'.2⟩ : S) < ⟨toDual a.1, a.2⟩ := by
        show toDual a'.1 < toDual a.1
        exact toDual_lt_toDual.mpr haa'
      exact neg_lt_neg (g.lt_iff_lt.mpr this)
    exact (hT.image toDual).mono (fun x (hx : x ∈ S) => (⟨ofDual x, hx, rfl⟩ : x ∈ toDual '' T))

end IsAronszajnLine

/-- A scattered order (in Hausdorff's class `HS`) with no copy of `ω₁` and none of `ω₁*` is
countable. -/
theorem countable_of_HS {L : LinOrd.{u}} (h : HS L) :
    ¬ Emb Omega1.{u} L → ¬ Emb (Omega1.{u})ᵒᵈ L → Countable L := by
  induction h with
  | sub S hS => intro _ _; infer_instance
  | iso e _ ih =>
    intro h1 h2
    have := ih (fun h => h1 (h.trans (Emb.ofIso e))) (fun h => h2 (h.trans (Emb.ofIso e)))
    exact Function.Injective.countable (f := e.symm) e.symm.injective
  | wsum W A _ ih =>
    intro h1 h2
    have hA : ∀ w, Countable (A w) := fun w =>
      ih w (fun h => h1 (h.to_sigma (A := fun w => A w))) (fun h => h2 (h.to_sigma (A := fun w => A w)))
    let W' : Set W := {w | Nonempty (A w)}
    have hW' : Countable W' := by
      by_contra hc
      apply h1
      refine (emb_omega1_of_wellFoundedLT W' hc).trans (Emb.ofStrictMono
        (fun w : W' => toLex (⟨w.1, Classical.choice w.2⟩ : Σ w, A w)) fun w w' hww' => ?_)
      exact Sigma.Lex.left _ _ hww'
    let φ : (Σₗ w, A w) → Σ w : W', (A w.1 : Type u) := fun x =>
      Sigma.mk (β := fun w : W' => (A w.1 : Type u)) (⟨(ofLex x).1, Nonempty.intro (ofLex x).2⟩ : W') (ofLex x).2
    have : Function.Injective φ := by
      intro x y hxy
      simp only [φ, Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1' : (ofLex x).1 = (ofLex y).1 := congrArg Subtype.val h1
      apply ofLex.injective
      exact Sigma.ext h1' (by
        have := h2
        rw [Subtype.mk.injEq] at h1
        exact (heq_iff_eq.mpr rfl).trans (by simpa using h2))
    exact Function.Injective.countable this
  | rsum W A _ ih =>
    intro h1 h2
    have hA : ∀ w, Countable (A w) := fun w =>
      ih w (fun h => h1 (h.to_sigma (A := fun w => A w))) (fun h => h2 (h.to_sigma (A := fun w => A w)))
    let W' : Set W := {w | Nonempty (A w)}
    have hW' : Countable W' := by
      by_contra hc
      apply h2
      have : Emb Omega1.{u} (W'ᵒᵈ) := emb_omega1_of_wellFoundedLT W'ᵒᵈ hc
      refine (emb_dual_right.mp this).trans (Emb.ofStrictMono
        (fun w : W' => toLex (⟨w.1, Classical.choice w.2⟩ : Σ w, A w)) fun w w' hww' => ?_)
      exact Sigma.Lex.left _ _ hww'
    let φ : (Σₗ w, A w) → Σ w : W', (A w.1 : Type u) := fun x =>
      Sigma.mk (β := fun w : W' => (A w.1 : Type u)) (⟨(ofLex x).1, Nonempty.intro (ofLex x).2⟩ : W') (ofLex x).2
    have : Function.Injective φ := by
      intro x y hxy
      simp only [φ, Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1' : (ofLex x).1 = (ofLex y).1 := congrArg Subtype.val h1
      apply ofLex.injective
      exact Sigma.ext h1' (by simpa using h2)
    exact Function.Injective.countable this

namespace IsAronszajnLine

variable {A : Type u} [LinearOrder A]

/-- A-lines are not scattered. -/
theorem not_scattered (hA : IsAronszajnLine A) : ¬ Scattered A := fun hs =>
  hA.uncountable (countable_of_HS (hausdorff A hs) hA.not_emb_omega1 hA.not_emb_omega1_dual)

/-- A-lines are not σ-scattered (each scattered piece of a cover is countable by
`countable_of_HS`). -/
theorem not_sigmaScattered (hA : IsAronszajnLine A) : ¬ SigmaScattered A := by
  rintro ⟨S, hS, hsc⟩
  have hc : ∀ n, (S n).Countable := fun n => by
    rw [← Set.countable_coe_iff]
    exact countable_of_HS (hausdorff _ (hsc n))
      (fun h => hA.not_emb_omega1 (h.trans ⟨OrderEmbedding.subtype _⟩))
      (fun h => hA.not_emb_omega1_dual (h.trans ⟨OrderEmbedding.subtype _⟩))
  exact hA.uncountable (Set.countable_univ_iff.mp (hS ▸ Set.countable_iUnion hc))

/-- `ℚ` embeds into every A-line. -/
theorem emb_rat (hA : IsAronszajnLine A) : Emb ℚ A := by
  by_contra h; exact hA.not_scattered h

/-- Every countable linear order embeds into every A-line. -/
theorem emb_of_countable (hA : IsAronszajnLine A) (L : Type v) [LinearOrder L] [Countable L] :
    Emb L A :=
  (Emb.of (Order.embedding_from_countable_to_dense L ℚ).some).trans hA.emb_rat

end IsAronszajnLine

end AronszajnLines
