/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Bridge
public import Solution

/-!
# Calibration of the hypotheses (non-vacuity checks)

Untrusted, and not part of the comparator check. Using the two-way bridges of `Bridge.lean`, this
module transfers PaperLib's ZFC facts about `PFA(κ)` and `MA(κ)` to the `ChallengeDeps`
definitions that `Challenge.lean` states its theorems with:

* `PFA(ℵ₀)` holds in ZFC, while `PFA(ℵ₂)` and `PFA(𝔠)` are refutable; so `PFA = PFA(ℵ₁)` is the
  only nontrivial value (a different cardinal in `ProperForcingAxiom` would make the `PFA`
  theorems vacuous or trivial);
* `MA(ℵ₀)` holds in ZFC and `MA(𝔠)` is refutable;
* Countryman lines, which are Aronszajn lines, exist in ZFC, and `η_C` is then an Aronszajn line,
  so the line hypotheses of the theorems are satisfiable.
-/

@[expose] public section

universe u

namespace AronszajnPFA.NonVacuity

open AronszajnPFA.Bridge

/-- `PFA(ℵ₀)` holds, while `PFA(ℵ₂)` and `PFA(𝔠)` fail, for the `ChallengeDeps` definitions. -/
theorem properForcingAxiomAt_calibration :
    AronszajnPFA.ProperForcingAxiomAt (Cardinal.aleph0 : Cardinal.{u}) ∧
      ¬ AronszajnPFA.ProperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) ∧
      ¬ AronszajnPFA.ProperForcingAxiomAt (Cardinal.continuum : Cardinal.{u}) :=
  ⟨(properForcingAxiomAt_iff _).2 Forcing.properForcingAxiomAt_aleph0,
    fun h ↦ Forcing.not_properForcingAxiomAt_aleph_two ((properForcingAxiomAt_iff _).1 h),
    fun h ↦ Forcing.not_properForcingAxiomAt_continuum ((properForcingAxiomAt_iff _).1 h)⟩

/-- `MA(ℵ₀)` holds and `MA(𝔠)` fails, for the `ChallengeDeps` definitions. -/
theorem martinsAxiom_calibration :
    AronszajnPFA.MartinsAxiom (Cardinal.aleph0 : Cardinal.{u}) ∧
      ¬ AronszajnPFA.MartinsAxiom (Cardinal.continuum : Cardinal.{u}) :=
  ⟨(martinsAxiom_iff _).2 Cardinal.martinsAxiom_aleph0,
    fun h ↦ Cardinal.not_martinsAxiom_continuum ((martinsAxiom_iff _).1 h)⟩

/-- In ZFC there is a Countryman line `C`; it and `η_C` are Aronszajn lines. -/
theorem exists_countryman_aronszajn : ∃ (C : Type u) (_ : LinearOrder C),
    AronszajnPFA.IsCountryman C ∧ AronszajnPFA.IsAronszajnLine C ∧
      AronszajnPFA.IsAronszajnLine (AronszajnPFA.MooreEta C) := by
  obtain ⟨C, _, hC⟩ := exists_countryman_line.{u}
  exact ⟨C, inferInstance, hC,
    Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman.isAronszajnLine hC,
    Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman.isAronszajnLine_mooreEta hC⟩

end AronszajnPFA.NonVacuity
