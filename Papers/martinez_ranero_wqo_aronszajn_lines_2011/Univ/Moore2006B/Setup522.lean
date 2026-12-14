/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) Instytut Matematyczny PAN,
   2011, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied. See README.md.
   This module is part of the proofs of results that [MR] cites from J. T. Moore and
   S. Todorcevic; these proofs are not adapted from [MR] (see README.md for their sources).
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Claim523

/-!
# Setup of Theorem 5.22′ (G3 22.3–22.8)

* `dlt N`: `δ_N` in `ω₁` (junk `⊥` for uncountable `N`).
* `lowM Ns0 Ns`: `N(q)` of G3 22.3, the `∈`-least member of `N_q \ N_{r0}`.
* `Prm`: the parameters `(D, r0, ζ, F, E′)` of 22.3–22.4. The antichains `A_j = c⁻¹{c(Y_r(j))}`
  of 22.3 enter through `F = {(Y_r(j) ↾ ζ, c(Y_r(j))) : j < n}`: clauses (5) and (7) of `D*`
  together say that `t ↦ (t ↾ ζ, c(t))` is a bijection from `Y_q` onto `F` (no enumeration is
  fixed; G3 §1.4).
* `Prm.Dstar` (`D*`, 22.4), `Prm.Dbad` (`D^bad`, 22.5), `Prm.Ebad` (`E^bad_α`, 22.8),
  `Prm.B` (`𝔅`), `Prm.B'` (`𝔅′`, Z6), `Prm.isDense_B'`.
* Witness functions (G3 §5.2, ledger EL-4 and EL-6): `skB` (`π ↦ 𝔅′(π)`) and `skAlpha`
  (`(π, s) ↦` some `α` with no extension of `s` in `E^bad_α`), both bounded at `H(λ)`, with
  `encCode_B'_mem` and `exists_alpha_mem` (elementarity for these two formulas).

The dense set `D` of 22.0 is not needed: `D0` itself is used (the extension `r ∈ D0` of 22.0 keeps
(★) for `D0`), so the witness `s ↦ d` of EL-1 is not needed either.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

/-! ### Heights and `N(q)` -/

/-- `δ_N` as an element of `ω₁` (junk `⊥` if `N` is uncountable). -/
noncomputable def dlt (N : ZFSet.{u}) : Omega1.{u} :=
  open scoped Classical in
  if h : (N : Set ZFSet.{u}).Countable then delta1 N h else ⊥

theorem dlt_eq {N : ZFSet.{u}} (h : (N : Set ZFSet.{u}).Countable) : dlt N = delta1 N h := by
  simp [dlt, h]

theorem dlt_lt_dlt_iff {N N' : ZFSet.{u}} (h : (N : Set ZFSet.{u}).Countable)
    (h' : (N' : Set ZFSet.{u}).Countable) :
    dlt N < dlt N' ↔ delta (N : Set ZFSet.{u}) < delta (N' : Set ZFSet.{u}) := by
  rw [dlt_eq h, dlt_eq h', ← ord1_lt_ord1, ord1_delta1, ord1_delta1]

open scoped Classical in
/-- `N(q)` (G3 22.3): the `∈`-least member of `Ns \ Ns0`, if there is one (junk `∅` otherwise). -/
noncomputable def lowM (Ns0 Ns : Set ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ N ∈ Ns \ Ns0, ∀ N' ∈ Ns \ Ns0, N' ≠ N → N ∈ N' then h.choose else ∅

theorem lowM_spec {Ns0 Ns : Set ZFSet.{u}}
    (h : ∃ N ∈ Ns \ Ns0, ∀ N' ∈ Ns \ Ns0, N' ≠ N → N ∈ N') :
    lowM Ns0 Ns ∈ Ns \ Ns0 ∧ ∀ N' ∈ Ns \ Ns0, N' ≠ lowM Ns0 Ns → lowM Ns0 Ns ∈ N' := by
  unfold lowM
  split_ifs
  exact h.choose_spec

/-- `N(q)` is determined by its defining property (`∈` is well founded). -/
theorem lowM_eq {Ns0 Ns : Set ZFSet.{u}} {N : ZFSet.{u}} (hN : N ∈ Ns \ Ns0)
    (hmin : ∀ N' ∈ Ns \ Ns0, N' ≠ N → N ∈ N') : lowM Ns0 Ns = N := by
  obtain ⟨h1, h2⟩ := lowM_spec ⟨N, hN, hmin⟩
  by_contra hne
  exact ZFSet.mem_asymm (h2 N hN (Ne.symm hne)) (hmin _ h1 hne)

section Cond

variable {tw : Tower.{u}} {adm : Set (Node.{u} Bool) → Prop}
  {passes : Set (Node.{u} Bool) → ZFSet.{u} → Prop}

/-- For a condition `q` with `N_q ⊄ Ns0`, `N(q)` exists (G3 22.3). -/
theorem exists_least_of_not_subset (q : SCond Bool tw.SM adm passes) {Ns0 : Set ZFSet.{u}}
    (h : ¬ q.Ns ⊆ Ns0) : ∃ N ∈ q.Ns \ Ns0, ∀ N' ∈ q.Ns \ Ns0, N' ≠ N → N ∈ N' := by
  obtain ⟨N, hN, hmin⟩ := q.isEpsChain.exists_least tw.L₂.basic_le isRegular_theta1
    aleph0_lt_theta1 (fun N hN ↦ tw.mem_SM.mp (q.mem_SM N hN)) sdiff_subset
    q.finite_Ns.sdiff (sdiff_nonempty.mpr h)
  exact ⟨N, hN, hmin⟩

theorem lowM_mem (q : SCond Bool tw.SM adm passes) {Ns0 : Set ZFSet.{u}} (h : ¬ q.Ns ⊆ Ns0) :
    lowM Ns0 q.Ns ∈ q.Ns \ Ns0 :=
  (lowM_spec (exists_least_of_not_subset q h)).1

theorem lowM_mem_SM (q : SCond Bool tw.SM adm passes) {Ns0 : Set ZFSet.{u}}
    (h : ¬ q.Ns ⊆ Ns0) : lowM Ns0 q.Ns ∈ tw.SM :=
  q.mem_SM _ (lowM_mem q h).1

end Cond

/-! ### Codes of the parameters -/

/-- The code of a natural number: the von Neumann ordinal. -/
noncomputable def natCode (k : ℕ) : ZFSet.{u} :=
  (k : Ordinal.{u}).toZFSet

theorem natCode_injective : Function.Injective (natCode : ℕ → ZFSet.{u}) :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

theorem natCode_mem {M : Set ZFSet.{u}} (hM : IsBasic M) (k : ℕ) : natCode k ∈ M :=
  hM.natCast_toZFSet_mem k

/-- The code of a node-colour pair. -/
noncomputable def npCode (p : Node.{u} Bool × ℕ) : ZFSet.{u} :=
  ZFSet.pair (nodeCode p.1) (natCode p.2)

theorem npCode_injective : Function.Injective (npCode : Node.{u} Bool × ℕ → ZFSet.{u}) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (nodeCode_injective h1) (natCode_injective h2)

/-- The code of a set `F` of node-colour pairs. -/
noncomputable def fCode (F : Set (Node.{u} Bool × ℕ)) : ZFSet.{u} :=
  ZFSet.range fun p : F ↦ npCode p.1

theorem npCode_mem_fCode {F : Set (Node.{u} Bool × ℕ)} {p : Node.{u} Bool × ℕ} :
    npCode p ∈ fCode F ↔ p ∈ F := by
  rw [fCode, ZFSet.mem_range]
  exact ⟨fun ⟨⟨p', hp'⟩, h⟩ ↦ npCode_injective h ▸ hp', fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

theorem fCode_injective : Function.Injective (fCode : Set (Node.{u} Bool × ℕ) → ZFSet.{u}) := by
  intro F F' h
  ext p
  rw [← npCode_mem_fCode, h, npCode_mem_fCode]

theorem fCode_mem {M : Set ZFSet.{u}} (hM : IsBasic M) {F : Set (Node.{u} Bool × ℕ)}
    (hF : F.Finite) (h : ∀ p ∈ F, nodeCode p.1 ∈ M) : fCode F ∈ M := by
  have hcoe : (fCode F : Set ZFSet.{u}) = range fun p : F ↦ npCode p.1 := by
    ext x
    exact ZFSet.mem_range
  have := hF.to_subtype
  rw [hM.mem_iff_subset_of_finite (by rw [hcoe]; exact finite_range _), hcoe]
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  exact hM.pair_mem_iff.mpr ⟨h p hp, natCode_mem hM p.2⟩

/-- `encCode` of an injective coding is injective. -/
theorem encCode_injective {P : Type (u + 1)} [Small.{u} P] {enc : P → ZFSet.{u}}
    (henc : Function.Injective enc) : Function.Injective (encCode enc) := by
  intro D D' h
  ext p
  rw [← mem_encCode henc, h, mem_encCode henc]

/-! ### The parameters and the sets `D*`, `D^bad`, `E^bad_α`, `𝔅`, `𝔅′` -/

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-- The parameters of `D*` (G3 22.3–22.4) over a type `Q` of conditions: the dense set `D0`,
`r0 = (X_r ∩ M, N_r ∩ M)`, `ζ`, `F = {(Y_r(j) ↾ ζ, c(Y_r(j))) : j < n}` (it codes `Y_r ↾ ζ`, `n` and
the antichains `A_j`), and `E′`. -/
@[ext]
structure PrmG (Q : Type (u + 1)) where
  /-- The dense set `D0` of 22.0. -/
  D0 : Set Q
  /-- `r0 = (X_r ∩ M, N_r ∩ M)` (22.3). -/
  r0 : Q
  /-- The level `ζ < ω₁` of 22.3 at which the nodes `Y_r(j)` are truncated in `F`. -/
  ζ : Omega1.{u}
  /-- `{(Y_r(j) ↾ ζ, c(Y_r(j))) : j < n}` (22.3). -/
  F : Set (Node.{u} Bool × ℕ)
  /-- `E′ ∈ 𝓔` (22.1). -/
  E' : ZFSet.{u}

variable (tw T c K) in
/-- The parameters of `D*` for `∂H(K)`. It depends on the tower only through `∂H(K)`, hence only
through its levels `ℵ₂` and `θ₂`: towers built by `Tower.ofLists` with different `λ`-lists have
definitionally equal `Prm` (this allows the `λ`-list to contain `lamWit522` of the tower). -/
abbrev Prm : Type (u + 1) :=
  PrmG.{u} (PHK tw T c K)

namespace Prm

variable (π : Prm tw T c K)

/-- `N(q)` (G3 22.3) for side models `Ns`. -/
noncomputable def N (Ns : Set ZFSet.{u}) : ZFSet.{u} :=
  lowM π.r0.Ns Ns

/-- `Y_q = (X_q \ N(q)) ↾ δ_{N(q)}` (G3 22.3). -/
noncomputable def Y (X : Set (Node.{u} Bool)) (Ns : Set ZFSet.{u}) : Set (Node.{u} Bool) :=
  yOf X (dlt (π.N Ns))

/-- `t ↦ (t ↾ ζ, c(t))`. -/
noncomputable def g (t : Node.{u} Bool) : Node.{u} Bool × ℕ :=
  (t.trunc π.ζ, c t)

/-- **`D*`** (G3 22.4): `q ∈ D0` with `N_q ⊄ N_{r0}` and (4) `X_q ∩ N(q) = X_{r0}`,
(5)+(7) `t ↦ (t ↾ ζ, c(t))` maps `Y_q` bijectively onto `F`, (6) no element of `E′` rejects
`Y_q`. -/
def Dstar : Set (PHK tw T c K) :=
  {q | q ∈ π.D0 ∧ ¬ q.Ns ⊆ π.r0.Ns ∧ {t ∈ q.X | nodeCode t ∈ π.N q.Ns} = π.r0.X ∧
    BijOn π.g (π.Y q.X q.Ns) π.F ∧ ∀ P ∈ π.E', ¬ Rej T c K (π.Y q.X q.Ns) P}

/-- **`D^bad`** (G3 22.5): `q ∈ D*` incompatible in `∂H(K)` with every `q′ ∈ D0 ∩ N(q)`. -/
def Dbad : Set (PHK tw T c K) :=
  {q | q ∈ π.Dstar ∧ ∀ q' ∈ π.D0, q'.code ∈ π.N q.Ns → ¬ Compat q q'}

/-- **`E^bad_α`** (G3 22.8): conditions of `∂(K)` below some `q ∈ D^bad` with `δ_{N(q)} > α`. -/
def Ebad (α : Omega1.{u}) : Set (PK tw T c K) :=
  {s | ∃ q ∈ π.Dbad, s ≤ embedPHK tw T c K q ∧ α < dlt (π.N q.Ns)}

/-- `𝔅` (G3 22.8): conditions with no extension in some `E^bad_α`. -/
def B : Set (PK tw T c K) :=
  {s | ∃ α, ∀ s' ≤ s, s' ∉ π.Ebad α}

/-- `𝔅′ = 𝔅 ∪ {s : no extension of s lies in 𝔅}` (G3 22.8, Z6). -/
def B' : Set (PK tw T c K) :=
  π.B ∪ {s | ∀ s' ≤ s, s' ∉ π.B}

/-- **G3 Z6**: `𝔅′` is dense. -/
theorem isDense_B' : IsDense π.B' := fun s ↦ by
  by_cases h : ∃ s' ≤ s, s' ∈ π.B
  · obtain ⟨s', hs', hB⟩ := h
    exact ⟨s', hs', Or.inl hB⟩
  · exact ⟨s, le_rfl, Or.inr fun s' hs' hB ↦ h ⟨s', hs', hB⟩⟩

theorem Dbad_subset_Dstar : π.Dbad ⊆ π.Dstar := fun _ h ↦ h.1

theorem Dstar_subset_D0 : π.Dstar ⊆ π.D0 := fun _ h ↦ h.1

/-- The code `⌜π⌝` of the parameters. -/
noncomputable def code : ZFSet.{u} :=
  ZFSet.pair (encCode SCond.code π.D0)
    (ZFSet.pair π.r0.code (ZFSet.pair (ordCode π.ζ) (ZFSet.pair (fCode π.F) π.E')))

theorem code_injective : Function.Injective (code : Prm tw T c K → ZFSet.{u}) := by
  intro π π' h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2
  obtain ⟨h3, h4⟩ := ZFSet.pair_inj.mp h3
  obtain ⟨h4, h5⟩ := ZFSet.pair_inj.mp h4
  exact PrmG.ext (encCode_injective SCond.code_injective h1) (SCond.code_injective h2)
    (ordCode_injective h3) (fCode_injective h4) h5

theorem code_mem_iff {M : Set ZFSet.{u}} (hM : IsBasic M) :
    π.code ∈ M ↔ encCode SCond.code π.D0 ∈ M ∧ π.r0.code ∈ M ∧ ordCode π.ζ ∈ M ∧
      fCode π.F ∈ M ∧ π.E' ∈ M := by
  simp only [code, hM.pair_mem_iff]

end Prm

/-! ### Witness functions (G3 ledger EL-4, EL-6) -/

/-- Codes of sets of conditions lie in `H(λ)`. -/
theorem encCode_mem_lam {adm : Set (Node.{u} Bool) → Prop}
    {passes : Set (Node.{u} Bool) → ZFSet.{u} → Prop} (D : Set (SCond Bool tw.SM adm passes)) :
    encCode SCond.code D ∈ H_ lam := by
  refine mem_lam_of_subset_theta2 fun x hx ↦ ?_
  obtain ⟨⟨d, -⟩, rfl⟩ := ZFSet.mem_range.mp hx
  exact ZFSet.hereditarilyLt_mono theta1_le_theta2 (tw.code_mem_theta1 d)

variable (tw T c K) in
/-- The formula of EL-4 for `𝔅′`: `y = ⌜𝔅′(π)⌝` for the parameters `π` coded by the list. -/
def bRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ π : Prm tw T c K, l = [π.code] ∧ y = encCode SCond.code π.B'

variable (tw T c K) in
/-- The witness function of EL-4 for `𝔅′` (G3 22.8: "`𝔅′ ∈ M` (EL-4)"). -/
noncomputable def skB : Skolem.{u} :=
  skWit (H_ lam) (bRel tw T c K)

theorem closed_skB_lam : Closed (skB tw T c K) (H_ lam : Set ZFSet.{u}) :=
  closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2 |>.trans Tower.aleph_two_le_lam) le_rfl

/-- **EL-4 for `𝔅′`**: if `M` is closed under `skB` and `⌜π⌝ ∈ M`, then `⌜𝔅′(π)⌝ ∈ M`. -/
theorem Prm.encCode_B'_mem {M : Set ZFSet.{u}} (hM : Closed (skB tw T c K) M)
    (π : Prm tw T c K) (hπ : π.code ∈ M) : encCode SCond.code π.B' ∈ M := by
  obtain ⟨y, hyM, -, π', hl, rfl⟩ := hM.exists_mem_of_exists (l := [π.code])
    (by simpa using hπ) ⟨_, encCode_mem_lam π.B', π, rfl, rfl⟩
  rwa [← Prm.code_injective (List.singleton_injective hl)] at hyM

variable (tw T c K) in
/-- The formula of EL-6 (`w_α`): `y = ⌜α⌝` for some `α` such that no extension of `s` lies in
`E^bad_α(π)`. -/
def alphaRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (π : Prm tw T c K) (s : PK tw T c K) (α : Omega1.{u}),
    l = [π.code, s.code] ∧ y = ordCode α ∧ ∀ s' ≤ s, s' ∉ π.Ebad α

variable (tw T c K) in
/-- The witness function `w_α` of EL-6 (G3 22.8). -/
noncomputable def skAlpha : Skolem.{u} :=
  skWit (H_ lam) (alphaRel tw T c K)

theorem closed_skAlpha_lam : Closed (skAlpha tw T c K) (H_ lam : Set ZFSet.{u}) :=
  closed_skWit_hereditarilyLt_of_le (aleph0_le_aleph 2 |>.trans Tower.aleph_two_le_lam) le_rfl

/-- **EL-6 (`w_α`)**: if `M` is closed under `skAlpha`, `⌜π⌝, ⌜s⌝ ∈ M` and `s ∈ 𝔅(π)`, then a
witness `α` has its code in `M`. -/
theorem Prm.exists_alpha_mem {M : Set ZFSet.{u}} (hM : Closed (skAlpha tw T c K) M)
    (π : Prm tw T c K) (hπ : π.code ∈ M) {s : PK tw T c K} (hs : s.code ∈ M) (hB : s ∈ π.B) :
    ∃ α, ordCode α ∈ M ∧ ∀ s' ≤ s, s' ∉ π.Ebad α := by
  obtain ⟨α, hα⟩ := hB
  have hl : ∀ x ∈ [π.code, s.code], x ∈ M := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hπ
    · exact hs
  have hlam : ordCode α ∈ H_ (lam : Cardinal.{u}) := ZFSet.hereditarilyLt_mono
    ((aleph_lt_aleph.mpr one_lt_two).le.trans Tower.aleph_two_le_lam) (ordCode_mem_aleph_one α)
  obtain ⟨y, hyM, -, π', s', α', hl', rfl, hα'⟩ :=
    hM.exists_mem_of_exists hl ⟨_, hlam, π, s, α, rfl, rfl, hα⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨h1, h2⟩ := hl'
  rw [← Prm.code_injective h1, ← SCond.code_injective h2] at hα'
  exact ⟨α', hyM, hα'⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
