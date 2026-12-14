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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006.IdealP

/-!
# G1b Step 0: Lemma 0, the T-model axioms from elementarity

G1b Lemma 0 (Step 0): if `P` is a countable elementary submodel of
`H(ℵ₂)` with `T, c ∈ P`, then `(P, δ)` with `δ = P ∩ ω₁` is a T-model for `c`. The proof uses `P`
only through three elementarity facts:

* (E1) a countable `x ∈ P` is a subset of `P`;
* (E2) `P ∩ ω₁` is an ordinal, closed under successor, nonzero, and not all of `ω₁`;
* (E3) an existential statement with parameters in `P` that holds in `H(ℵ₂)` has a witness in `P`,
  and objects definable from parameters in `P` lie in `P`.

`THull T c` records exactly the instances of (E1)–(E3) that the proof of Lemma 0 applies, phrased
for the three sorts of objects involved (countable ordinals, nodes, sets of nodes). The carrier
(`Univ/Carrier/THull.lean`) instantiates it for its hull models (via codes), one field per witness
function of G1b §5.3 (`w0`–`w7`). `THull.toTModel` then carries out the verification of
(C0)–(C7) in Lemma 0:

* (C0) from (E2): `THull.isSuccLimit_δ`, with `δ = THull.δ` the least ordinal not in `P` and
  `THull.mem_ords_iff` (`P ∩ ω₁ = δ`);
* (C1) from (E1) for the countable levels and (E3) for `ht v`: `THull.mem_nodes_iff`;
* (C2)–(C4) by definability;
* (C5) from (H2) ("`↓Z` is not a chain", `exists_ne_len_eq_of_not_countable`) and (E3);
* (C6) from the regularity of `ω₁` (`Omega1.exists_gt_of_countable`) and (E3);
* (C7) from (E3).

The choice of `c ∈ P` in Lemma 0 is not part of this file: `c` is a parameter, fixed before the
hull models.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set

/-- **The input of G1b Lemma 0.** The countable ordinals (`ords`), nodes (`nodes`) and sets of
nodes (`sets`) lying in a countable `P ≺ H(ℵ₂)` with `T, c ∈ P`, together with the instances of
(E1)–(E3) used in the proof of Lemma 0 (G1b Step 0; the witness functions `w0`–`w7` of G1b §5.3). -/
structure THull (T : Set (Node.{u} Bool)) (c : Node.{u} Bool → ℕ) : Type u where
  /-- The countable ordinals lying in `P`. -/
  ords : Set Omega1.{u}
  /-- The nodes lying in `P`. -/
  nodes : Set (Node.{u} Bool)
  /-- The sets of nodes lying in `P`. -/
  sets : Set (Set (Node.{u} Bool))
  /-- (E1) for ordinals: a countable ordinal in `P` is a subset of `P`. -/
  ords_lower : ∀ α ∈ ords, ∀ β < α, β ∈ ords
  /-- (E2), `w0`: `α + 1` is definable from `α`. -/
  succ_mem_ords : ∀ α ∈ ords, Order.succ α ∈ ords
  /-- (E2), `w0`: `0 ∈ P`. -/
  bot_mem_ords : ⊥ ∈ ords
  /-- (E2): `P` is countable, so `P ∩ ω₁ ≠ ω₁`. -/
  exists_notMem_ords : ∃ α, α ∉ ords
  /-- (C1) `⊇`, `w1`: for `α ∈ P` the countable level `T_α` is in `P`, hence a subset of `P`
  (E1). -/
  level_subset : ∀ α ∈ ords, level T α ⊆ nodes
  /-- (C1) `⊆`, `w1′`: `ht v = dom v` is definable from `v`. -/
  len_mem_ords : ∀ v ∈ nodes, v ∈ T → v.len ∈ ords
  /-- (C2), `w2`: `cone(v)` is definable from `T` and `v`. -/
  cone_mem : ∀ v ∈ nodes, v ∈ T → cone T v ∈ sets
  /-- (C3), `w3`: `σ_ξ[Z]` is definable from `Z` and `ξ`. -/
  flip_mem : ∀ Z ∈ sets, Z ⊆ T → ∀ ξ ∈ ords, Node.flip ξ '' Z ∈ sets
  /-- (C4), `w4`: `M_c(Z₀,Z₁,n)` is definable from `Z₀`, `Z₁`, `c` and `n`. -/
  meetSpec_mem : ∀ Z₀ ∈ sets, ∀ Z₁ ∈ sets, Z₀ ⊆ T → Z₁ ⊆ T → ∀ n : ℕ, meetSpec c Z₀ Z₁ n ∈ sets
  /-- (C5), `w5`, (E3): "there are `v ≠ w` in `↓Z` of equal height `β`" has a witness with
  `β ∈ P`. (Lemma 0 takes witnesses `v, w ∈ P`; then `ht v ∈ P` by `len_mem_ords`. Only `ht v ∈ P`
  is recorded, which is what the table `w5 : [Z] ↦ {β_Z}` of G1b §5.3 provides.) -/
  split_refl : ∀ Z ∈ sets, Z ⊆ T →
    (∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len) →
    ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len ∧ v.len ∈ ords
  /-- (C6), `w6`, (E3): "some `γ < ω₁` bounds the heights in `Z`" has a witness in `P`. -/
  bound_refl : ∀ Z ∈ sets, Z ⊆ T → (∃ γ : Omega1.{u}, ∀ s ∈ Z, s.len < γ) →
    ∃ γ ∈ ords, ∀ s ∈ Z, s.len < γ
  /-- (C7), `w7`, (E3): "some `s ∈ Z` lies above `v`" has a witness `s ∈ P`. Only `ht s ∈ P` is
  recorded (it follows from `s ∈ P` by `len_mem_ords`). -/
  above_refl : ∀ Z ∈ sets, Z ⊆ T → ∀ v ∈ nodes, (∃ s ∈ Z, v ≤ s) → ∃ s ∈ Z, s.len ∈ ords ∧ v ≤ s

/-- The truth in `V` behind (C5) (G1b Step 0): in an A-tree, an uncountable `Z` is not a chain, so
two incomparable `s, s′ ∈ Z` restrict to two distinct nodes of `↓Z` of the same height. -/
theorem exists_ne_len_eq_of_not_countable {T Z : Set (Node.{u} Bool)} (hT : IsATree T)
    (hZT : Z ⊆ T) (hZ : ¬ Z.Countable) :
    ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len := by
  have hnc : ¬ IsChain (· ≤ ·) Z := fun hc ↦ hZ (hT.countable_of_isChain Z hZT hc)
  simp only [IsChain, Set.Pairwise, not_forall] at hnc
  obtain ⟨s, hs, s', hs', -, hss'⟩ := hnc
  have hinc : IsTreeIncompatible s s' := not_or.mp hss'
  have hle : min s.len s'.len ≤ s.len := min_le_left _ _
  have hle' : min s.len s'.len ≤ s'.len := min_le_right _ _
  have hne : s.trunc (min s.len s'.len) ≠ s'.trunc (min s.len s'.len) := by
    rw [Ne, Node.trunc_eq_trunc_iff hle hle', ← Ne, ← nonempty_iff_ne_empty]
    exact ⟨Node.delta s s', Univ.Node.delta_mem_diff hinc,
      lt_min (Node.delta_lt_len_left hinc) (Node.delta_lt_len_right hinc)⟩
  refine ⟨_, ⟨s, hs, Univ.Node.trunc_le s _⟩, _, ⟨s', hs', Univ.Node.trunc_le s' _⟩, hne, ?_⟩
  rw [Univ.Node.len_trunc_of_le hle, Univ.Node.len_trunc_of_le hle']

namespace THull

variable {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}

/-- `δ = P ∩ ω₁`: the least countable ordinal not in `P`. -/
noncomputable def δ (H : THull T c) : Omega1.{u} :=
  sInf {α | α ∉ H.ords}

theorem δ_notMem (H : THull T c) : H.δ ∉ H.ords :=
  csInf_mem (s := {α | α ∉ H.ords}) H.exists_notMem_ords

/-- (E2): `P ∩ ω₁ = δ`. -/
theorem mem_ords_iff (H : THull T c) {α : Omega1.{u}} : α ∈ H.ords ↔ α < H.δ := by
  constructor
  · intro hα
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · exact H.δ_notMem (H.ords_lower α hα _ hlt)
    · exact H.δ_notMem (heq ▸ hα)
  · intro hα
    by_contra hnot
    exact absurd (csInf_le (OrderBot.bddBelow _) hnot) (not_le.mpr hα)

/-- **(C0)** (G1b Lemma 0, from (E2)): `δ` is a nonzero limit ordinal. -/
theorem isSuccLimit_δ (H : THull T c) : Order.IsSuccLimit H.δ := by
  refine ⟨fun hmin ↦ ?_, isSuccPrelimit_of_succ_lt fun α hα ↦ ?_⟩
  · have h0 : ⊥ < H.δ := H.mem_ords_iff.mp H.bot_mem_ords
    exact absurd (hmin h0.le) (not_le.mpr h0)
  · exact H.mem_ords_iff.mp (H.succ_mem_ords α (H.mem_ords_iff.mpr hα))

/-- **(C1)** (G1b Lemma 0): the nodes of `T` lying in `P` are exactly those of height `< δ`. -/
theorem mem_nodes_iff (H : THull T c) {v : Node.{u} Bool} (hv : v ∈ T) :
    v ∈ H.nodes ↔ v.len < H.δ :=
  ⟨fun h ↦ H.mem_ords_iff.mp (H.len_mem_ords v h hv),
    fun h ↦ H.level_subset v.len (H.mem_ords_iff.mpr h) ⟨hv, rfl⟩⟩

/-- **G1b Lemma 0** (verification of (C0)–(C7)): the hull data of a countable `P ≺ H(ℵ₂)` with
`T, c ∈ P` form a T-model for `c`, for every A-tree `T` ((H1), (H2)). -/
noncomputable def toTModel (hT : IsATree T) (H : THull T c) : TModel T c where
  δ := H.δ
  sets := H.sets
  isSuccLimit_δ := H.isSuccLimit_δ
  cone_mem v hv hlt := H.cone_mem v ((H.mem_nodes_iff hv).mpr hlt) hv
  flip_mem Z hZ hZT ξ hξ := H.flip_mem Z hZ hZT ξ (H.mem_ords_iff.mpr hξ)
  meetSpec_mem := H.meetSpec_mem
  split Z hZ hZT hunc := by
    obtain ⟨v, hv, w, hw, hne, hlen, hvP⟩ :=
      H.split_refl Z hZ hZT (exists_ne_len_eq_of_not_countable hT hZT hunc)
    exact ⟨v, hv, w, hw, hne, hlen, H.mem_ords_iff.mp hvP⟩
  bound Z hZ hZT hcount := by
    obtain ⟨γ, hγ⟩ := Omega1.exists_gt_of_countable (hcount.image fun s : Node.{u} Bool ↦ s.len)
    obtain ⟨γ', hγ', hbound⟩ :=
      H.bound_refl Z hZ hZT ⟨γ, fun s hs ↦ hγ _ (mem_image_of_mem _ hs)⟩
    exact ⟨γ', H.mem_ords_iff.mp hγ', hbound⟩
  above Z hZ hZT v hv hlt hex := by
    obtain ⟨s, hs, hsP, hvs⟩ := H.above_refl Z hZ hZT v ((H.mem_nodes_iff hv).mpr hlt) hex
    exact ⟨s, hs, H.mem_ords_iff.mp hsP, hvs⟩

@[simp] theorem toTModel_δ (hT : IsATree T) (H : THull T c) : (H.toTModel hT).δ = H.δ :=
  rfl

@[simp] theorem toTModel_sets (hT : IsATree T) (H : THull T c) :
    (H.toTModel hT).sets = H.sets :=
  rfl

end THull

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
