/-
Unit M06 (Moore 2006 Props 5.8–5.11, gate G1b), Moore 2009 "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/Moore2006/PROGRESS.md`.
-/
module

public import MooreDev.Moore2006.TreeOps
public import MooreDev.Moore2006.IdealP
public import MooreDev.Moore2006.Rejection
public import MooreDev.Moore2006.Hull
public import MooreDev.Moore2006.Instance
public import MooreDev.Moore2006.Sanity

/-!
# Unit M06: [10] Props 5.8–5.11, the Key Lemma, Lemmas 0/A/L/M (gate G1b, blueprint B3)

[10] = Moore, *A five element basis for the uncountable linear orders*, §5. Gate proof:
`design/univ/gates/G1b/proof.md` (referee round 1: ACCEPT).

* `TreeOps`: Step 1, the tree facts (T1)–(T7) for `diff`, `Δ`, `⊓` and the flips `σ_ξ`.
* `IdealP`: the T-model layer `TModel T c` ((C0)–(C7), (C1) built in), `IdealP` (`I_P(T)`,
  [10] Def 5.7), Props 5.11, 5.8, the Key Lemma, 5.9, 5.10 (a)–(d) and the `Order.Ideal`
  packaging (Steps 2–6).
* `Rejection`: Step 8, Lemmas A, M, L, `K(X)`, rejection, Props 5.15–5.17, and the agreement of
  [KLMV] rejection with [10] rejection (referee N1).
* `Hull`: Step 0, Lemma 0 (`THull.toTModel`): the T-model axioms from the instances of (E1)–(E3)
  that the carrier unit B4Z provides.
* `Instance`: `theorem_G1b` (G1b §1.4) and its instance at `T = cohTree` with the specializing
  map `cohSpec` (under PFA).
* `Sanity`: the interface is not vacuous: hulls closed under `w0`–`w7` (G1b §5.3) exist, so
  T-models exist with arbitrarily large `δ` and any countably many prescribed sets in `P`.
-/
