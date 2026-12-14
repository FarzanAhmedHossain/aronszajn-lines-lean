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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.ReflCond

/-!
# K-gate, part 3: the limit condition `lim((p_n), M)` (K §1.5, §3.3 item 4)

Copied (re-proved) from the private PaperLib template code of MappingReflectionPoset.lean
(`limitTop`, `exists_lt_top_of_lt_limitTop`, `chain_antitone_eq`, `limitCond`, `limitCond_le`),
without the `step_grow` fields.

For a sequence of conditions `p_n` and `M ∈ [X]^{≤ω}` with
* (L0) `p_{n+1} ≤ p_n` and `top_{p_n} < top_{p_{n+1}}`,
* (L1) `M = ⋃_n p̂_n`,
* (L2) `ch_{p_{n+1}}(ξ) ∈ Σ^i(M)` for `top_{p_n} < ξ ≤ top_{p_{n+1}}`,

`lim p hdec hinc M hM hrefl` has top `δ* := sup_n top_{p_n}` (`limitTop`), agrees with every `p_n`
on `[0, top_{p_n}]` and is `M` from `δ*` on (`lim_le`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset

variable {β : Type} {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))}
  {τ : Omega1.{u} → ℕ → Node.{u} β} {i : ℕ}

/-- The tops of a sequence of conditions have an upper bound. -/
theorem limitTop_nonempty (p : ℕ → ReflCond T F τ i) :
    {x : Omega1.{u} | ∀ n, (p n).top ≤ x}.Nonempty := by
  obtain ⟨B, hB⟩ := Omega1.exists_gt_of_countable (countable_range fun n ↦ (p n).top)
  exact ⟨B, fun n ↦ (hB _ ⟨n, rfl⟩).le⟩

/-- `δ*`: the least upper bound of the tops (`limitTop`). -/
noncomputable def limitTop (p : ℕ → ReflCond T F τ i) : Omega1.{u} :=
  sInf {x : Omega1.{u} | ∀ n, (p n).top ≤ x}

theorem le_limitTop (p : ℕ → ReflCond T F τ i) (n : ℕ) : (p n).top ≤ limitTop p :=
  csInf_mem (limitTop_nonempty p) n

theorem lt_limitTop (p : ℕ → ReflCond T F τ i) (hinc : ∀ n, (p n).top < (p (n + 1)).top)
    (n : ℕ) : (p n).top < limitTop p :=
  (hinc n).trans_le (le_limitTop p (n + 1))

/-- Cofinality of the tops below `δ*` (`exists_lt_top_of_lt_limitTop`). -/
theorem exists_lt_top_of_lt_limitTop (p : ℕ → ReflCond T F τ i) {ξ : Omega1.{u}}
    (hξ : ξ < limitTop p) : ∃ n, ξ < (p n).top := by
  by_contra hnot
  push Not at hnot
  exact notMem_of_lt_csInf hξ (OrderBot.bddBelow _) hnot

/-- `δ*` is above every `ξ` that is not below some top. -/
theorem limitTop_le_of_forall (p : ℕ → ReflCond T F τ i) {ξ : Omega1.{u}}
    (h : ¬ ∃ n, ξ ≤ (p n).top) : limitTop p ≤ ξ := by
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p (not_le.mp hlt)
  exact h ⟨n, hn.le⟩

/-- (L0) iterated (`chain_antitone_eq`). -/
theorem chain_antitone {p : ℕ → ReflCond T F τ i} (hdec : ∀ n, p (n + 1) ≤ p n) {m n : ℕ}
    (hmn : m ≤ n) : p n ≤ p m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (hdec _).trans ih

/-- The chain of the limit condition: `ch_{p_n}(ξ)` for any `n` with `ξ ≤ top_{p_n}`, and `M`
otherwise (K §1.5). -/
noncomputable def limCh (p : ℕ → ReflCond T F τ i) (M : CountableSubset (KX.{u} β))
    (ξ : Omega1.{u}) : CountableSubset (KX.{u} β) :=
  open Classical in if h : ∃ n, ξ ≤ (p n).top then (p h.choose).ch ξ else M

/-- `limCh` is well defined (K §3.3 item 4, "Well defined"). -/
theorem limCh_eq {p : ℕ → ReflCond T F τ i} (hdec : ∀ n, p (n + 1) ≤ p n)
    (M : CountableSubset (KX.{u} β)) {n : ℕ} {ξ : Omega1.{u}} (hξ : ξ ≤ (p n).top) :
    limCh p M ξ = (p n).ch ξ := by
  have hex : ∃ k, ξ ≤ (p k).top := ⟨n, hξ⟩
  have hch : limCh p M ξ = (p hex.choose).ch ξ := by
    simp only [limCh, hex, ↓reduceDIte]
  rw [hch]
  rcases le_total hex.choose n with hle | hle
  · exact ((chain_antitone hdec hle).2 ξ hex.choose_spec).symm
  · exact (chain_antitone hdec hle).2 ξ hξ

theorem limCh_of_not {p : ℕ → ReflCond T F τ i} (M : CountableSubset (KX.{u} β))
    {ξ : Omega1.{u}} (h : ¬ ∃ n, ξ ≤ (p n).top) : limCh p M ξ = M := by
  simp only [limCh, h, ↓reduceDIte]

theorem limCh_of_le {p : ℕ → ReflCond T F τ i} (hinc : ∀ n, (p n).top < (p (n + 1)).top)
    (M : CountableSubset (KX.{u} β)) {ξ : Omega1.{u}} (hξ : limitTop p ≤ ξ) :
    limCh p M ξ = M :=
  limCh_of_not M fun ⟨n, hn⟩ ↦ (hξ.trans hn).not_gt (lt_limitTop p hinc n)

/-- **The limit condition** `lim((p_n), M)` (K §1.5, §3.3 item 4; `limitCond`). Under
(L0)–(L2) it is a condition with top `δ*` and `M` at `δ*`. -/
noncomputable def lim (p : ℕ → ReflCond T F τ i) (hdec : ∀ n, p (n + 1) ≤ p n)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top) (M : CountableSubset (KX.{u} β))
    (hM : (M : Set (KX.{u} β)) = ⋃ n, ((p n).ch (p n).top : Set (KX.{u} β)))
    (hrefl : ∀ n ξ, (p n).top < ξ → ξ ≤ (p (n + 1)).top →
      (p (n + 1)).ch ξ ∈ SigmaK T F τ i M) : ReflCond T F τ i where
  top := limitTop p
  ch := limCh p M
  const_above ξ hξ := by
    rw [limCh_of_le hinc M hξ.le, limCh_of_le hinc M le_rfl]
  mono ξ η hξη := by
    have hsub_M : ∀ n, (p n).ch (p n).top ≤ M := fun n x hx ↦ by
      change x ∈ (M : Set (KX.{u} β))
      rw [hM]
      exact mem_iUnion.mpr ⟨n, hx⟩
    by_cases hη : ∃ n, η ≤ (p n).top
    · obtain ⟨n, hn⟩ := hη
      rw [limCh_eq hdec M (hξη.trans hn), limCh_eq hdec M hn]
      exact (p n).mono ξ η hξη
    · rw [limCh_of_not M hη]
      by_cases hξ : ∃ n, ξ ≤ (p n).top
      · obtain ⟨n, hn⟩ := hξ
        rw [limCh_eq hdec M hn]
        exact ((p n).mono ξ (p n).top hn).trans (hsub_M n)
      · rw [limCh_of_not M hξ]
  cont ξ hξ hlim := by
    rcases lt_or_eq_of_le hξ with hlt | rfl
    · obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hlt
      rw [limCh_eq hdec M hn.le, (p n).cont ξ hn.le hlim]
      ext x
      simp only [mem_iUnion]
      refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
      rw [limCh_eq hdec M (hη.le.trans hn.le)]
    · rw [limCh_of_le hinc M le_rfl, hM]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, hx⟩
        refine ⟨(p n).top, lt_limitTop p hinc n, ?_⟩
        rwa [limCh_eq hdec M le_rfl]
      · rintro ⟨η, hη, hx⟩
        obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hη
        rw [limCh_eq hdec M hn.le] at hx
        exact ⟨n, (p n).mono η (p n).top hn.le hx⟩
  refl ξ hξ hlim := by
    rcases lt_or_eq_of_le hξ with hlt | rfl
    · obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hlt
      rw [limCh_eq hdec M hn.le]
      obtain ⟨ν₀, hν₀, hrf⟩ := (p n).refl ξ hn.le hlim
      refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
      rw [limCh_eq hdec M (hν2.le.trans hn.le)]
      exact hrf ν hν1 hν2
    · rw [limCh_of_le hinc M le_rfl]
      refine ⟨(p 0).top, lt_limitTop p hinc 0, fun ν hν0 hνδ ↦ ?_⟩
      have hex : ∃ n, ν ≤ (p (n + 1)).top := by
        obtain ⟨k, hk⟩ := exists_lt_top_of_lt_limitTop p hνδ
        exact ⟨k, hk.le.trans (hinc k).le⟩
      classical
      have hn_le : ν ≤ (p (Nat.find hex + 1)).top := Nat.find_spec hex
      have hn_gt : (p (Nat.find hex)).top < ν := by
        cases hn : Nat.find hex with
        | zero => exact hν0
        | succ k =>
          have hmin : ¬ ν ≤ (p (k + 1)).top := Nat.find_min hex (hn ▸ Nat.lt_succ_self k)
          exact lt_of_not_ge hmin
      rw [limCh_eq hdec M hn_le]
      exact hrefl (Nat.find hex) ν hn_gt hn_le

section lim

variable (p : ℕ → ReflCond T F τ i) (hdec : ∀ n, p (n + 1) ≤ p n)
  (hinc : ∀ n, (p n).top < (p (n + 1)).top) (M : CountableSubset (KX.{u} β))
  (hM : (M : Set (KX.{u} β)) = ⋃ n, ((p n).ch (p n).top : Set (KX.{u} β)))
  (hrefl : ∀ n ξ, (p n).top < ξ → ξ ≤ (p (n + 1)).top →
    (p (n + 1)).ch ξ ∈ SigmaK T F τ i M)

theorem lim_top : (lim p hdec hinc M hM hrefl).top = limitTop p :=
  rfl

/-- **`q* ≤ p_n` for every `n`** (K §3.3 item 4; `limitCond_le`). -/
theorem lim_le (n : ℕ) : lim p hdec hinc M hM hrefl ≤ p n :=
  ⟨le_limitTop p n, fun _ hξ ↦ limCh_eq hdec M hξ⟩

/-- The top set of the limit condition is `M` (K §3.3 item 4, (R2) at `δ*`). -/
theorem lim_ch_top :
    (lim p hdec hinc M hM hrefl).ch (lim p hdec hinc M hM hrefl).top = M :=
  limCh_of_le hinc M le_rfl

end lim

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
