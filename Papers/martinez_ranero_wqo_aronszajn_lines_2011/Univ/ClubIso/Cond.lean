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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Basic

/-!
# G1a Definition 4 and Lemma 4: the poset `P(S, T, C₀)`

G1a Step 4 ([Kr22] Def 3.5 with levels in `C₀`).

`ClubIsoCond S T C₀` is the set of pairs `p = (x_p, f_p)` of Definition 4, with `x_p = p.lev` and
`f_p` given by its finite graph `p.graph ⊆ S × T`. The clauses (P1), (P2), (P4) and (P6) are fields;
clauses (P3) and (P5) are represented by the single field `down`, the strong form of (P3) proved in
Lemma 4(a): `(s ↾ γ, f_p(s) ↾ γ) ∈ f_p` for `s ∈ dom f_p`, `γ ∈ x_p`, `γ < len s`. The two
presentations are equivalent: `ClubIsoCond.exists_trunc` is (P3), `ClubIsoCond.mono` is (P5), and
`ClubIsoCond.ofDef4` builds a condition from (P1)–(P6) (the proof of Lemma 4(a)).

* The order (`le_iff`): `q ≤ p` iff `x_p ⊆ x_q` and `f_p ⊆ f_q`.
* Lemma 4: (a) `down`; (b) `lt_of_snd_lt`, `le_iff_le`; (c) `restrictBelow`, `le_restrictBelow`;
  (d) `symm`, `symm_symm`, `symm_le_symm_iff`; (e) `addTop`, `addTop_le`; (f) `countable_lev_lt`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso

open Order Set

variable {β β' : Type}

/-- The conditions of the poset `P = P(S, T, C₀)` of G1a Definition 4. `lev` is `x_p` and `graph`
is the graph of `f_p`. (P3) and (P5) are combined into the strong down-closure `down` (Lemma 4(a));
see `ClubIsoCond.exists_trunc`, `ClubIsoCond.mono` and `ClubIsoCond.ofDef4` for the equivalence
with Definition 4. -/
@[ext]
structure ClubIsoCond (S : Set (Node.{u} β)) (T : Set (Node.{u} β')) (C₀ : Set Omega1.{u}) :
    Type u where
  /-- `x_p`, a finite set of levels. -/
  lev : Finset Omega1.{u}
  /-- The graph of the finite partial function `f_p : S ⇀ T`. -/
  graph : Finset (Node.{u} β × Node.{u} β')
  /-- (P1): `x_p ⊆ C₀`. -/
  lev_sub : ∀ γ ∈ lev, γ ∈ C₀
  /-- (P2) and (P4): `dom f_p ⊆ S ↾ x_p`, `ran f_p ⊆ T`, `len f_p(s) = len s`. -/
  mem : ∀ e ∈ graph, e.1 ∈ S ∧ e.2 ∈ T ∧ e.1.len ∈ lev ∧ e.2.len = e.1.len
  /-- `f_p` is a function. -/
  func : ∀ e ∈ graph, ∀ e' ∈ graph, e.1 = e'.1 → e = e'
  /-- (P6): `f_p` is injective. -/
  inj : ∀ e ∈ graph, ∀ e' ∈ graph, e.2 = e'.2 → e = e'
  /-- (P3) and (P5), in the form of Lemma 4(a): `f_p(s ↾ γ) = f_p(s) ↾ γ` for `γ ∈ x_p`,
  `γ < len s`. -/
  down : ∀ e ∈ graph, ∀ γ ∈ lev, γ < e.1.len → (e.1.trunc γ, e.2.trunc γ) ∈ graph

namespace ClubIsoCond

variable {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} {C₀ : Set Omega1.{u}}

/-! ### The order -/

/-- `q ≤ p` (`q` extends `p`) iff `x_p ⊆ x_q` and `f_p ⊆ f_q` (G1a Definition 4). -/
instance : PartialOrder (ClubIsoCond S T C₀) :=
  PartialOrder.lift (fun p ↦ (OrderDual.toDual p.lev, OrderDual.toDual p.graph)) fun p q h ↦ by
    simp only [Prod.mk.injEq] at h
    exact ClubIsoCond.ext (OrderDual.toDual.injective h.1) (OrderDual.toDual.injective h.2)

theorem le_iff {p q : ClubIsoCond S T C₀} : q ≤ p ↔ p.lev ⊆ q.lev ∧ p.graph ⊆ q.graph :=
  Iff.rfl

theorem lev_subset_of_le {p q : ClubIsoCond S T C₀} (h : q ≤ p) : p.lev ⊆ q.lev :=
  h.1

theorem graph_subset_of_le {p q : ClubIsoCond S T C₀} (h : q ≤ p) : p.graph ⊆ q.graph :=
  h.2

/-- The empty condition `(∅, ∅)`. -/
def empty : ClubIsoCond S T C₀ :=
  ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩

instance : Nonempty (ClubIsoCond S T C₀) :=
  ⟨empty⟩

/-! ### Basic facts -/

variable (p : ClubIsoCond S T C₀)

theorem fst_mem {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) : e.1 ∈ S :=
  (p.mem e he).1

theorem snd_mem {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) : e.2 ∈ T :=
  (p.mem e he).2.1

theorem len_mem {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) : e.1.len ∈ p.lev :=
  (p.mem e he).2.2.1

theorem len_snd {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) : e.2.len = e.1.len :=
  (p.mem e he).2.2.2

theorem len_snd_mem {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) : e.2.len ∈ p.lev :=
  (p.len_snd he).symm ▸ p.len_mem he

theorem lev_mem_C₀ {γ : Omega1.{u}} (hγ : γ ∈ p.lev) : γ ∈ C₀ :=
  p.lev_sub γ hγ

/-- (P3) of Definition 4: `s ↾ γ ∈ dom f_p` for `s ∈ dom f_p`, `γ ∈ x_p`, `γ < len s`. -/
theorem exists_trunc {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) {γ : Omega1.{u}}
    (hγ : γ ∈ p.lev) (hlt : γ < e.1.len) : ∃ e' ∈ p.graph, e'.1 = e.1.trunc γ :=
  ⟨_, p.down e he γ hγ hlt, rfl⟩

/-- If `c ≤ s` in `dom f_p`, then `f_p(c) = f_p(s) ↾ len c`. -/
theorem eq_trunc_of_le {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) (he' : e' ∈ p.graph)
    (h : e.1 ≤ e'.1) : e = (e'.1.trunc e.1.len, e'.2.trunc e.1.len) := by
  rcases h.lt_or_eq with hlt | heq
  · refine p.func e he _ (p.down e' he' _ (p.len_mem he) (Node.len_lt_of_lt hlt)) ?_
    exact (Node.eq_trunc_of_le h).symm
  · have := p.func e he e' he' heq
    subst this
    rw [← p.len_snd he, Node.trunc_len, p.len_snd he, Node.trunc_len]

/-- (P5) of Definition 4: `s < s'` in `dom f_p` implies `f_p(s) < f_p(s')`. -/
theorem mono {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) (he' : e' ∈ p.graph)
    (h : e.1 < e'.1) : e.2 < e'.2 := by
  have heq := p.eq_trunc_of_le he he' h.le
  rw [heq]
  refine Node.trunc_lt ?_
  rw [p.len_snd he']
  exact Node.len_lt_of_lt h

/-- Lemma 4(b): `f_p(s) < f_p(s')` implies `s < s'`. -/
theorem lt_of_snd_lt {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) (he' : e' ∈ p.graph)
    (h : e.2 < e'.2) : e.1 < e'.1 := by
  have hlen : e.1.len < e'.1.len := by
    rw [← p.len_snd he, ← p.len_snd he']
    exact Node.len_lt_of_lt h
  have hmem := p.down e' he' _ (p.len_mem he) hlen
  have heq : e = (e'.1.trunc e.1.len, e'.2.trunc e.1.len) := by
    refine p.inj e he _ hmem ?_
    simp only
    rw [← p.len_snd he]
    exact (Node.eq_trunc_of_le h.le).symm
  rw [heq]
  exact Node.trunc_lt hlen

/-- Lemma 4(b): `f_p` is an order isomorphism of `dom f_p` onto `ran f_p`. -/
theorem le_iff_le {e e' : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) (he' : e' ∈ p.graph) :
    e.1 ≤ e'.1 ↔ e.2 ≤ e'.2 := by
  constructor
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · exact (p.mono he he' hlt).le
    · rw [p.func e he e' he' heq]
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · exact (p.lt_of_snd_lt he he' hlt).le
    · rw [p.inj e he e' he' heq]

/-- Range form of Lemma 4(a): `ran f_p` is `x_p`-downward closed. -/
theorem down_snd {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) {γ : Omega1.{u}}
    (hγ : γ ∈ p.lev) (hlt : γ < e.2.len) : (e.1.trunc γ, e.2.trunc γ) ∈ p.graph :=
  p.down e he γ hγ (p.len_snd he ▸ hlt)

/-- Lemma 4(a), non-strict form: `(s ↾ γ, f_p(s) ↾ γ) ∈ f_p` for `γ ∈ x_p`, `γ ≤ len s`. -/
theorem trunc_mem {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) {γ : Omega1.{u}}
    (hγ : γ ∈ p.lev) (hle : γ ≤ e.1.len) : (e.1.trunc γ, e.2.trunc γ) ∈ p.graph := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact p.down e he γ hγ hlt
  · rw [Node.trunc_len, ← p.len_snd he, Node.trunc_len]
    exact he

/-- Range form of `trunc_mem`. -/
theorem trunc_mem' {e : Node.{u} β × Node.{u} β'} (he : e ∈ p.graph) {γ : Omega1.{u}}
    (hγ : γ ∈ p.lev) (hle : γ ≤ e.2.len) : (e.1.trunc γ, e.2.trunc γ) ∈ p.graph :=
  p.trunc_mem he hγ (p.len_snd he ▸ hle)

/-- Lemma 4(a) from Definition 4: a pair `(x, f)` satisfying (P1)–(P6), with (P3) in its weak form
and (P5), is a condition. -/
def ofDef4 (lev : Finset Omega1.{u}) (graph : Finset (Node.{u} β × Node.{u} β'))
    (hP1 : ∀ γ ∈ lev, γ ∈ C₀)
    (hP24 : ∀ e ∈ graph, e.1 ∈ S ∧ e.2 ∈ T ∧ e.1.len ∈ lev ∧ e.2.len = e.1.len)
    (hfunc : ∀ e ∈ graph, ∀ e' ∈ graph, e.1 = e'.1 → e = e')
    (hP3 : ∀ e ∈ graph, ∀ γ ∈ lev, γ < e.1.len → ∃ e' ∈ graph, e'.1 = e.1.trunc γ)
    (hP5 : ∀ e ∈ graph, ∀ e' ∈ graph, e.1 < e'.1 → e.2 < e'.2)
    (hP6 : ∀ e ∈ graph, ∀ e' ∈ graph, e.2 = e'.2 → e = e') : ClubIsoCond S T C₀ where
  lev := lev
  graph := graph
  lev_sub := hP1
  mem := hP24
  func := hfunc
  inj := hP6
  down e he γ hγ hlt := by
    obtain ⟨e', he', he'1⟩ := hP3 e he γ hγ hlt
    have hlt' : e'.1 < e.1 := by rw [he'1]; exact Node.trunc_lt hlt
    have h2 := hP5 e' he' e he hlt'
    have hlen : e'.2.len = γ := by
      rw [(hP24 e' he').2.2.2, he'1, Node.len_trunc_of_le hlt.le]
    have : e'.2 = e.2.trunc γ := Node.eq_trunc_of_lt_of_len_eq h2.le hlen
    rw [← he'1, ← this]
    exact he'

/-! ### Lemma 4(c): restriction -/

/-- `p ↾ ν = (x_p ∩ ν, f_p restricted to {s : len s < ν})` (Lemma 4(c)). -/
noncomputable def restrictBelow (ν : Omega1.{u}) : ClubIsoCond S T C₀ where
  lev := p.lev.filter (· < ν)
  graph := p.graph.filter (·.1.len < ν)
  lev_sub γ hγ := p.lev_sub γ (Finset.mem_filter.mp hγ).1
  mem e he := by
    obtain ⟨he, hν⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2, h3, h4⟩ := p.mem e he
    exact ⟨h1, h2, Finset.mem_filter.mpr ⟨h3, hν⟩, h4⟩
  func e he e' he' h := p.func e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h
  inj e he e' he' h := p.inj e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h
  down e he γ hγ hlt := by
    obtain ⟨he, -⟩ := Finset.mem_filter.mp he
    obtain ⟨hγ, hγν⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨p.down e he γ hγ hlt, ?_⟩
    rw [Node.len_trunc_of_le hlt.le]
    exact hγν

theorem mem_lev_restrictBelow {ν γ : Omega1.{u}} :
    γ ∈ (p.restrictBelow ν).lev ↔ γ ∈ p.lev ∧ γ < ν :=
  Finset.mem_filter

theorem mem_graph_restrictBelow {ν : Omega1.{u}} {e : Node.{u} β × Node.{u} β'} :
    e ∈ (p.restrictBelow ν).graph ↔ e ∈ p.graph ∧ e.1.len < ν :=
  Finset.mem_filter

/-- Lemma 4(c): `p ≤ p ↾ ν`. -/
theorem le_restrictBelow (ν : Omega1.{u}) : p ≤ p.restrictBelow ν :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

/-! ### Lemma 4(d): symmetry -/

/-- `p⁻¹ = (x_p, f_p⁻¹) ∈ P(T, S, C₀)` (Lemma 4(d)). (P2) for `f_p⁻¹` comes from (P2) and (P4) for
`f_p`; only the down-closure needs Lemma 4(a) (`down_snd`). -/
def symm : ClubIsoCond T S C₀ where
  lev := p.lev
  graph := p.graph.map (Equiv.prodComm _ _).toEmbedding
  lev_sub := p.lev_sub
  mem e he := by
    rw [Finset.mem_map_equiv] at he
    obtain ⟨h1, h2, h3, h4⟩ := p.mem _ he
    exact ⟨h2, h1, h4 ▸ h3, h4.symm⟩
  func e he e' he' h := by
    rw [Finset.mem_map_equiv] at he he'
    have := p.inj _ he _ he' h
    simpa using congrArg Prod.swap this
  inj e he e' he' h := by
    rw [Finset.mem_map_equiv] at he he'
    have := p.func _ he _ he' h
    simpa using congrArg Prod.swap this
  down e he γ hγ hlt := by
    rw [Finset.mem_map_equiv] at he ⊢
    exact p.down_snd he hγ hlt

theorem mem_graph_symm {e : Node.{u} β' × Node.{u} β} : e ∈ p.symm.graph ↔ e.swap ∈ p.graph :=
  Finset.mem_map_equiv

@[simp] theorem lev_symm : p.symm.lev = p.lev :=
  rfl

@[simp] theorem symm_symm : p.symm.symm = p := by
  ext e
  · rfl
  · rw [mem_graph_symm, mem_graph_symm, Prod.swap_swap]

theorem symm_le_symm_iff {p q : ClubIsoCond S T C₀} : q.symm ≤ p.symm ↔ q ≤ p := by
  rw [le_iff, le_iff]
  refine and_congr Iff.rfl ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have := h ((p.mem_graph_symm (e := e.swap)).mpr (by simpa using he))
    simpa using (q.mem_graph_symm).mp this
  · exact (q.mem_graph_symm).mpr (h ((p.mem_graph_symm).mp he))

/-- Lemma 4(d): `p ↦ p⁻¹` is an order isomorphism `P(S, T, C₀) ≃o P(T, S, C₀)`. -/
def symmIso : ClubIsoCond S T C₀ ≃o ClubIsoCond T S C₀ where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm
  map_rel_iff' := symm_le_symm_iff

/-! ### Lemma 4(e): adding a level on top -/

/-- `p⁺γ = (x_p ∪ {γ}, f_p)` for `γ ∈ C₀` above every element of `x_p` (Lemma 4(e)). -/
noncomputable def addTop (γ : Omega1.{u}) (hγ : γ ∈ C₀) (hlt : ∀ ζ ∈ p.lev, ζ < γ) :
    ClubIsoCond S T C₀ where
  lev := insert γ p.lev
  graph := p.graph
  lev_sub ζ hζ := by
    rcases Finset.mem_insert.mp hζ with rfl | hζ
    · exact hγ
    · exact p.lev_sub ζ hζ
  mem e he := by
    obtain ⟨h1, h2, h3, h4⟩ := p.mem e he
    exact ⟨h1, h2, Finset.mem_insert_of_mem h3, h4⟩
  func := p.func
  inj := p.inj
  down e he ζ hζ hζlt := by
    rcases Finset.mem_insert.mp hζ with rfl | hζ
    · exact absurd (hlt _ (p.len_mem he)) (not_lt.mpr hζlt.le)
    · exact p.down e he ζ hζ hζlt

theorem addTop_lev {γ : Omega1.{u}} (hγ : γ ∈ C₀) (hlt : ∀ ζ ∈ p.lev, ζ < γ) :
    (p.addTop γ hγ hlt).lev = insert γ p.lev :=
  rfl

/-- Lemma 4(e): `p⁺γ ≤ p`. -/
theorem addTop_le {γ : Omega1.{u}} (hγ : γ ∈ C₀) (hlt : ∀ ζ ∈ p.lev, ζ < γ) :
    p.addTop γ hγ hlt ≤ p :=
  le_iff.mpr ⟨Finset.subset_insert _ _, Finset.Subset.refl _⟩

/-! ### Lemma 4(f): countably many conditions below a level -/


/-- Lemma 4(f): for every `γ < ω₁`, `P_{<γ} = {p : x_p ⊆ γ}` is countable (levels of `S`, `T` are
countable). -/
theorem countable_lev_lt (hS : ∀ α, (level S α).Countable) (hT : ∀ α, (level T α).Countable)
    (γ : Omega1.{u}) : {p : ClubIsoCond S T C₀ | ∀ ζ ∈ p.lev, ζ < γ}.Countable := by
  set A : Set (Finset Omega1.{u}) := {s | (s : Set Omega1.{u}) ⊆ Iio γ} with hA
  set B : Set (Finset (Node.{u} β × Node.{u} β')) :=
    {s | (s : Set (Node.{u} β × Node.{u} β')) ⊆ {t ∈ S | t.len < γ} ×ˢ {t ∈ T | t.len < γ}}
    with hB
  have hAc : A.Countable := countable_setOf_finset_subset (Omega1.countable_Iio γ)
  have hBc : B.Countable := countable_setOf_finset_subset
    ((countable_setOf_len_lt hS γ).prod (countable_setOf_len_lt hT γ))
  refine MapsTo.countable_of_injOn (f := fun p : ClubIsoCond S T C₀ ↦ (p.lev, p.graph))
    (t := A ×ˢ B) (fun p hp ↦ ⟨fun ζ hζ ↦ hp ζ hζ, fun e he ↦ ?_⟩)
    (fun p _ q _ h ↦ ClubIsoCond.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (hAc.prod hBc)
  have hlen := hp _ (p.len_mem he)
  exact ⟨⟨p.fst_mem he, hlen⟩, ⟨p.snd_mem he, (p.len_snd he).symm ▸ hlen⟩⟩

end ClubIsoCond

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso
