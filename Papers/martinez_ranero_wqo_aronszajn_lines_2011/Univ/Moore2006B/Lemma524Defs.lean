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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B.Lemma531

/-!
# The objects of Lemma 5.24⁺ (G3 §3.5)

* `IsCl`, `pcl`: closed conditions and the closure `p^cl` (G3 R3, 24.0 (★★)).
* `res p N = p ↾ N`, `IsTop p N` (`N` is the top model of `p`), `tc p` (the code of the tilde
  object `p̃ = (X_p, {N ∩ H(ℵ₂) : N ∈ N_p})`, G3 24.2).
* `TTs D0 r0 m`: the derived trees, `TTs D0 r0 m = 𝒯_{k-m}` of G3 24.3. `TTs D0 r0 0` is the set
  of closed conditions `q ≥ r0` (in the sense `X_{r0} ⊆ X_q`, `N_{r0} ⊆ N_q`) below an element of
  `D0`; `p ∈ TTs D0 r0 (m+1)` iff `p` is such a node and
  `Σ(p̃) = {N ∩ H(ℵ₂) : q ∈ TTs D0 r0 m, N top of q, (q ↾ N)~ = p̃}` is stationary in
  `[H(ℵ₂)]^ℵ₀`. The function `Σ` is coded by the ZFSet `yCode (TTs D0 r0 m) ⊆ H(ℵ₂)` of pairs
  `⟨(q ↾ N)~, N ∩ H(ℵ₂)⟩`; it lies in `H(θ₁)` (G3 Z4(e)).
* `Aset`, `qs` (the choice function `c` of G3 24.8, EL-10), `YAf` (`Y(N)`), `Bset` (`S` of 24.12).
* `lamWit524`: the `λ`-level witness functions (EL-7/EL-8 `yRel`, 22.0/24.0 `dRel`, EL-10 `sRel`,
  EL-11/`w_ns2` `stRel`); `skNs`: the `θ₂`-level `w_ns` (24.5).

Deviations from G3 §3.5 (strength-preserving): the levels of the nodes are not
recorded (a node is a closed condition containing `r0`); `𝒯_k` uses "below an element of `D0`"
instead of the open closure `D1` (the same set of conditions); `Σ_j` is coded as a set of pairs,
so the tops of tilde objects and Z4(g) are not needed.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B

open Order Set Cardinal Moore2006 Carrier Forcing
open scoped ZFSet

variable {tw : Tower.{u}} {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ}
  {K : Set (Node.{u} Bool)}

/-! ### Closed conditions (G3 R3) -/

/-- A condition `p` is **closed** (G3 R3, 24.0): `t ↾ δ_N ∈ X_p` for `t ∈ X_p` and `N ∈ N_p`. -/
def IsCl (p : PK tw T c K) : Prop :=
  ∀ t ∈ p.X, ∀ N ∈ p.Ns, t.trunc (dlt N) ∈ p.X

/-- **G3 R3**: the closure `p^cl = (X_p ∪ {t ↾ δ_N : t ∈ X_p, N ∈ N_p}, N_p)` of a condition. -/
noncomputable def pcl (hT : IsATree T) (p : PK tw T c K) : PK tw T c K where
  X := p.X ∪ Set.image2 (fun t N ↦ t.trunc (dlt N)) p.X p.Ns
  Ns := p.Ns
  finite_X := p.finite_X.union (p.finite_X.image2 _ p.finite_Ns)
  finite_Ns := p.finite_Ns
  adm_X := union_subset p.adm_X (by
    rintro _ ⟨t, ht, N, -, rfl⟩
    exact hT.trunc_mem (p.adm_X ht) _)
  mem_SM := p.mem_SM
  isEpsChain := p.isEpsChain
  passes_X N hN := (passes_union_iff (by
    rintro _ ⟨t, ht, N', -, rfl⟩
    exact ⟨t, ht, Univ.Node.trunc_le t _⟩)).mpr (p.passes_X N hN)

theorem pcl_le (hT : IsATree T) (p : PK tw T c K) : pcl hT p ≤ p :=
  ⟨subset_union_left, subset_rfl⟩

/-- **G3 R3**: `p^cl` is closed. -/
theorem isCl_pcl (hT : IsATree T) (p : PK tw T c K) : IsCl (pcl hT p) := by
  rintro t (ht | ⟨s, hs, N', hN', rfl⟩) N hN
  · exact Or.inr ⟨t, ht, N, hN, rfl⟩
  · change (s.trunc (dlt N')).trunc (dlt N) ∈ (pcl hT p).X
    rw [Univ.Node.trunc_trunc]
    rcases le_total (dlt N') (dlt N) with h | h
    · rw [min_eq_left h]
      exact Or.inr ⟨s, hs, N', hN', rfl⟩
    · rw [min_eq_right h]
      exact Or.inr ⟨s, hs, N, hN, rfl⟩

/-! ### Restriction, tops and tilde codes -/

variable (tw T c K) in
/-- `p ↾ N = (X_p ∩ N, N_p ∩ N)` (G3 P1), in `∂(K)`. -/
noncomputable def res (p : PK tw T c K) (N : ZFSet.{u}) : PK tw T c K :=
  p.restrict (hered_PK tw T c K) (N : Set ZFSet.{u})

@[simp]
theorem res_X (p : PK tw T c K) (N : ZFSet.{u}) :
    (res tw T c K p N).X = {t ∈ p.X | nodeCode t ∈ N} :=
  rfl

@[simp]
theorem res_Ns (p : PK tw T c K) (N : ZFSet.{u}) :
    (res tw T c K p N).Ns = {N' ∈ p.Ns | N' ∈ N} :=
  rfl

theorem le_res (p : PK tw T c K) (N : ZFSet.{u}) : p ≤ res tw T c K p N :=
  SCond.le_restrict _ _ _

/-- Restricting twice. -/
theorem res_res (p : PK tw T c K) {N N' : ZFSet.{u}} (h : ∀ x, x ∈ N' → x ∈ N) :
    res tw T c K (res tw T c K p N) N' = res tw T c K p N' := by
  refine SCond.ext ?_ ?_
  · ext t
    simp only [res_X, mem_sep_iff]
    exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun h' ↦ ⟨⟨h'.1, h _ h'.2⟩, h'.2⟩⟩
  · ext N''
    simp only [res_Ns, mem_sep_iff]
    exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun h' ↦ ⟨⟨h'.1, h _ h'.2⟩, h'.2⟩⟩

/-- Restriction to a side model keeps closedness (G3 24.2: heights below `δ_N` stay in `N`). -/
theorem isCl_res (hW : tWit T c ≤ tw.L₀.h) (hT : IsATree T) {p : PK tw T c K} (hp : IsCl p)
    {N : ZFSet.{u}} (hN : N ∈ tw.SM) : IsCl (res tw T c K p N) := by
  rintro t ⟨ht, htN⟩ N' ⟨hN', -⟩
  refine ⟨hp t ht N' hN', ?_⟩
  have hNT := tClosed_of_mem_SM hW hT.countable_level hN
  have hNc := tw.countable_of_mem_SM hN
  change nodeCode (t.trunc (dlt N')) ∈ (N : Set ZFSet.{u})
  rw [hNT.nodeCode_mem_iff hT.countable_level hNc (hT.trunc_mem (p.adm_X ht) _)]
  exact (Univ.Node.len_le_of_le (Univ.Node.trunc_le t _)).trans_lt
    ((hNT.nodeCode_mem_iff hT.countable_level hNc (p.adm_X ht)).mp htN)

/-- `N` is the **top model** of `p`: the `∈`-greatest member of `N_p`. -/
def IsTop (p : PK tw T c K) (N : ZFSet.{u}) : Prop :=
  N ∈ p.Ns ∧ ∀ N' ∈ p.Ns, N' ≠ N → N' ∈ N

/-- The traces `{N ∩ H(ℵ₂) : N ∈ Ns}` (G3 24.2). -/
noncomputable def trs (Ns : Set ZFSet.{u}) : Set ZFSet.{u} :=
  (fun N ↦ N ∩ H_ (aleph 2)) '' Ns

/-- The code of the **tilde object** `p̃ = (X_p, {N ∩ H(ℵ₂) : N ∈ N_p})` (G3 24.2). -/
noncomputable def tc (p : PK tw T c K) : ZFSet.{u} :=
  ZFSet.pair (setCode p.X) (ccode (trs p.Ns) (p.finite_Ns.countable.image _))

theorem trs_finite (p : PK tw T c K) : (trs p.Ns).Finite :=
  p.finite_Ns.image _

/-- Equal tilde codes: equal sets of nodes and equal traces. -/
theorem tc_eq_tc {p p' : PK tw T c K} (h : tc p = tc p') :
    p.X = p'.X ∧ trs p.Ns = trs p'.Ns := by
  obtain ⟨hX, hN⟩ := ZFSet.pair_inj.mp h
  exact ⟨setCode_injective hX, ccode_injective _ _ hN⟩

/-- **G3 24.5**: the tilde object of a condition with nodes and models in a side model `N` is in
`N` (traces by G3 Z4(c)). -/
theorem tc_mem {p : PK tw T c K} {N : ZFSet.{u}} (hN : N ∈ tw.SM)
    (hX : ∀ t ∈ p.X, nodeCode t ∈ N) (hNs : ∀ N' ∈ p.Ns, N' ∈ N) : tc p ∈ N := by
  have hb := tw.isBasic_of_mem_SM hN
  refine hb.pair_mem_iff.mpr ⟨(hb.setCode_mem_iff_of_finite p.finite_X).mpr hX,
    (hb.ccode_mem_iff (trs_finite p)).mpr ?_⟩
  rintro _ ⟨N', hN', rfl⟩
  exact tw.inter_aleph_two_mem_of_mem_SM hN (hNs N' hN')

/-- `(p ↾ N)~ ∈ N`. -/
theorem tc_res_mem (p : PK tw T c K) {N : ZFSet.{u}} (hN : N ∈ tw.SM) :
    tc (res tw T c K p N) ∈ N :=
  tc_mem hN (fun _ ht ↦ ht.2) fun _ hN' ↦ hN'.2

/-- Traces of side models lie in `H(ℵ₂)`. -/
theorem inter_aleph_two_mem_aleph_two {N : ZFSet.{u}} (hN : N ∈ tw.SM) :
    N ∩ H_ (aleph 2) ∈ H_ (aleph 2) :=
  mem_aleph_two_of_mem_E0 (tw.inter_aleph_two_mem_E0 hN)

/-- **G3 Z4(e)**: tilde objects lie in `H(ℵ₂)`. -/
theorem tc_mem_aleph_two (p : PK tw T c K) : tc p ∈ H_ (aleph 2) := by
  refine ZFSet.kuratowskiPair_mem_hereditarilyLt (aleph0_le_aleph 2)
    (setCode_mem_aleph_two_of_finite p.finite_X)
    (ccode_mem_hereditarilyLt isRegular_aleph_two aleph0_lt_aleph_two ?_)
  rintro _ ⟨N, hN, rfl⟩
  exact inter_aleph_two_mem_aleph_two (p.mem_SM N hN)

/-! ### The derived trees `𝒯_j` (G3 24.3) -/

/-- **Nodes** (G3 24.2, without levels): closed conditions `p` with `X_{r0} ⊆ X_p` and
`N_{r0} ⊆ N_p`. -/
def NodeD (r0 p : PK tw T c K) : Prop :=
  IsCl p ∧ r0.X ⊆ p.X ∧ r0.Ns ⊆ p.Ns

/-- The code of `Σ` for a set `S` of conditions (G3 24.3, EL-8): the set of pairs
`⟨(q ↾ N)~, N ∩ H(ℵ₂)⟩` for `q ∈ S` with top model `N`. -/
noncomputable def yCode (S : Set (PK tw T c K)) : ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∃ q ∈ S, ∃ N, IsTop q N ∧
    z = ZFSet.pair (tc (res tw T c K q N)) (N ∩ H_ (aleph 2))) (H_ (aleph 2))

/-- `Σ(α) = {P : ⟨α, P⟩ ∈ y}` for the code `y` of `Σ`. -/
def Sig (y α : ZFSet.{u}) : Set ZFSet.{u} :=
  {P | ZFSet.pair α P ∈ y}

/-- **The derived trees** (G3 24.3): `TTs D0 r0 m` is `𝒯_{k-m}`. -/
def TTs (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) : ℕ → Set (PK tw T c K)
  | 0 => {q | NodeD r0 q ∧ ∃ d ∈ D0, q ≤ d}
  | m + 1 => {p | NodeD r0 p ∧
      IsZFStationary (H_ (aleph 2)) (Sig (yCode (TTs D0 r0 m)) (tc p))}

theorem nodeD_of_mem_TTs {D0 : Set (PK tw T c K)} {r0 p : PK tw T c K} :
    ∀ {m : ℕ}, p ∈ TTs D0 r0 m → NodeD r0 p
  | 0, h => h.1
  | _ + 1, h => h.1

theorem pair_mem_yCode {S : Set (PK tw T c K)} {q : PK tw T c K} (hq : q ∈ S) {N : ZFSet.{u}}
    (htop : IsTop q N) : ZFSet.pair (tc (res tw T c K q N)) (N ∩ H_ (aleph 2)) ∈ yCode S :=
  ZFSet.mem_sep.mpr ⟨ZFSet.kuratowskiPair_mem_hereditarilyLt (aleph0_le_aleph 2)
    (tc_mem_aleph_two _) (inter_aleph_two_mem_aleph_two (q.mem_SM N htop.1)), q, hq, N, htop, rfl⟩

theorem mem_Sig_yCode {S : Set (PK tw T c K)} {α P : ZFSet.{u}} (h : P ∈ Sig (yCode S) α) :
    ∃ q ∈ S, ∃ N, IsTop q N ∧ α = tc (res tw T c K q N) ∧ P = N ∩ H_ (aleph 2) := by
  obtain ⟨-, q, hq, N, htop, h⟩ := ZFSet.mem_sep.mp h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  exact ⟨q, hq, N, htop, h1, h2⟩

/-- **G3 Z4(e)**: the code of `Σ` lies in `H(θ₁)`. -/
theorem yCode_mem_theta1 (S : Set (PK tw T c K)) : yCode S ∈ H_ theta1 :=
  mem_theta1_of_subset_aleph_two fun _ hz ↦ (ZFSet.mem_sep.mp hz).1

/-! ### `w_ns` (G3 24.5) -/

/-- The relation of `w_ns` (G3 24.5): `[y, α]` is related to `C` iff `C` is a club in
`[H(ℵ₂)]^ℵ₀` disjoint from `Σ(α) = {P : ⟨α, P⟩ ∈ y}`. -/
def nsRel (l : List ZFSet.{u}) (C : ZFSet.{u}) : Prop :=
  ∃ y α : ZFSet.{u}, l = [y, α] ∧ IsZFClub (H_ (aleph 2)) C ∧ ∀ P ∈ C, ZFSet.pair α P ∉ y

/-- **`w_ns`** (G3 24.5): a nonstationary `Σ(α)` is sent to a club disjoint from it. It belongs to
the `θ₂`-list; it is bounded at `H(θ₁)`. -/
noncomputable def skNs : Skolem.{u} :=
  skWit (H_ theta1 : Set ZFSet.{u}) nsRel

theorem closed_skNs_theta2 : Closed skNs (H_ theta2 : Set ZFSet.{u}) :=
  closed_skWit_of_subset (fun _ hx ↦ hereditarilyLt_theta1_subset_theta2 hx)
    (ZFSet.empty_mem_hereditarilyLt aleph0_lt_theta2.le)

theorem closed_skNs_lam : Closed skNs (H_ lam : Set ZFSet.{u}) :=
  closed_skWit_of_subset (fun _ hx ↦ hereditarilyLt_theta2_subset_lam
    (hereditarilyLt_theta1_subset_theta2 hx)) (ZFSet.empty_mem_hereditarilyLt aleph0_lt_lam.le)

/-- **G3 24.5 (one step of Claim 5.25′)**: let `q ∈ 𝒯` with top model `N`, such that `q ↾ N` is a
node and the code of `Σ` is in `N`. Then `q ↾ N` lies in the next derived tree: otherwise `w_ns`
gives a club `C` in the `θ₂`-model `M_N` with `N = M_N ∩ H(θ₁)` missing `Σ((q ↾ N)~)`, while
`M_N ∩ H(ℵ₂) = N ∩ H(ℵ₂)` lies in `C` (Z3) and in `Σ((q ↾ N)~)`. -/
theorem mem_TTs_succ (hNs : skNs ≤ tw.L₂.h) {D0 : Set (PK tw T c K)} {r0 q : PK tw T c K}
    {m : ℕ} (hq : q ∈ TTs D0 r0 m) {N : ZFSet.{u}} (htop : IsTop q N)
    (hy : yCode (TTs D0 r0 m) ∈ N) (hnd : NodeD r0 (res tw T c K q N)) :
    res tw T c K q N ∈ TTs D0 r0 (m + 1) := by
  refine ⟨hnd, fun C hC ↦ ?_⟩
  by_contra hno
  have hno' : ∀ P ∈ C, ZFSet.pair (tc (res tw T c K q N)) P ∉ yCode (TTs D0 r0 m) :=
    fun P hP hPy ↦ hno ⟨P, hP, hPy⟩
  have hN : N ∈ tw.SM := q.mem_SM N htop.1
  obtain ⟨M', hM'c, hM'S, hM'cl, hNeq⟩ := tw.mem_SM.mp hN
  have hM' : tw.L₂.IsModel M' := tw.isModel₂_iff.mpr ⟨hM'c, hM'S, hM'cl⟩
  have hsub : ∀ x, x ∈ N → x ∈ M' := fun x hx ↦ by
    rw [hNeq] at hx
    exact (ZFSet.mem_inter.mp hx).1
  have hl : ∀ x ∈ [yCode (TTs D0 r0 m), tc (res tw T c K q N)], x ∈ (M' : Set ZFSet.{u}) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hsub _ hy
    · exact hsub _ (tc_res_mem q hN)
  obtain ⟨C', hC'M, -, y', α', hl', hC', hC'y⟩ := (hM'cl.anti hNs).exists_mem_of_exists hl
    ⟨C, hC.mem_theta1, _, _, rfl, hC, hno'⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  have hmem := hM'.inter_mem_club hC' hC'M
    (Tower.inter_aleph_two_nonempty_of_isBasic hM'.isBasic)
  have heq : M' ∩ H_ (aleph 2) = N ∩ H_ (aleph 2) := by
    ext x
    rw [hNeq, ZFSet.mem_inter, ZFSet.mem_inter, ZFSet.mem_inter]
    exact ⟨fun h ↦ ⟨⟨h.1, hereditarilyLt_aleph_two_subset_theta1 h.2⟩, h.2⟩,
      fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [heq] at hmem
  exact hC'y _ hmem (pair_mem_yCode hq htop)

/-! ### The `λ`-level witness functions (G3 EL-7–EL-12) -/

section Wit

variable (tw T c K)

/-- The relation of the `D0`-witness (G3 22.0, 24.0): `[⌜D0⌝, ⌜q⌝]` is related to `⌜d⌝` iff
`d ∈ D0` and `q ≤ d`. -/
def dRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (D0 : Set (PK tw T c K)) (q d : PK tw T c K),
    l = [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, q.code] ∧ y = d.code ∧ d ∈ D0 ∧
      q ≤ d

/-- The relation of G3 EL-7/EL-8: `[⌜D0⌝, ⌜r0⌝, m]` is related to the code of `Σ` for
`TTs D0 r0 m`. -/
def yRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ),
    l = [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m] ∧
      y = yCode (TTs D0 r0 m)

/-- The relation of the choice function `c` (G3 24.8, EL-10): `[⌜D0⌝, ⌜r0⌝, m, ⌜q⌝, N]` is related
to `⌜q′⌝` iff `q′ ∈ TTs D0 r0 m` has top model `N` and `(q′ ↾ N)~ = q̃` (a tilde-successor). -/
def sRel (l : List ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q q' : PK tw T c K) (N : ZFSet.{u}),
    l = [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m, q.code, N] ∧
      y = q'.code ∧ q' ∈ TTs D0 r0 m ∧ IsTop q' N ∧ tc (res tw T c K q' N) = tc q

/-- The code of `c(N) = q*_N`: the value of the witness function of `sRel` (G3 24.8). -/
noncomputable def succCode (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ)
    (q : PK tw T c K) (N : ZFSet.{u}) : ZFSet.{u} :=
  witIn (H_ lam : Set ZFSet.{u}) (sRel tw T c K)
    [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m, q.code, N]

variable {tw T c K}

open scoped Classical in
/-- **The choice function `c`** of G3 24.8 (EL-10): `q*_N` is the tilde-successor of `q` with top
model `N` whose code is the value of the witness function of `sRel` (`q` itself if there is
none). -/
noncomputable def qs (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q : PK tw T c K)
    (N : ZFSet.{u}) : PK tw T c K :=
  if h : ∃ q' : PK tw T c K, q'.code = succCode tw T c K D0 r0 m q N then h.choose else q

/-- **`A`** (G3 24.8): the top models of the tilde-successors of `q` in `TTs D0 r0 m`. -/
def Aset (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q : PK tw T c K) :
    Set ZFSet.{u} :=
  {N | ∃ q' ∈ TTs D0 r0 m, IsTop q' N ∧ tc (res tw T c K q' N) = tc q}

/-- **`Y(N) = (X_{q*_N} \ N) ↾ δ_N`** (G3 24.8). -/
noncomputable def YAf (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q : PK tw T c K)
    (N : ZFSet.{u}) : Set (Node.{u} Bool) :=
  yOf (qs D0 r0 m q N).X (dlt N)

/-- **`S`** (G3 24.12), the set `B` of Lemma 5.24⁺: the `θ₂`-models `M′` with a finite
`Y ⊆ T_{δ_{M′}}` passing at `M′ ∩ H(θ₁)` such that `Y(N) ∪ Y` fails at every `N ∈ A ∩ M′`. -/
def Bset (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q : PK tw T c K) :
    Set ZFSet.{u} :=
  {M' | tw.L₂.IsModel M' ∧ ∃ Y : Set (Node.{u} Bool), Y.Finite ∧ Y ⊆ T ∧
    (∀ t ∈ Y, t.len = dlt M') ∧ Passes tw T c K Y (M' ∩ H_ theta1) ∧
    ∀ N ∈ Aset D0 r0 m q, N ∈ M' → ¬ Passes tw T c K (YAf D0 r0 m q N ∪ Y) N}

variable (tw T c K)

/-- The relation of `w_ns2` for `S` (G3 24.12, EL-11): `[⌜D0⌝, ⌜r0⌝, m, ⌜q⌝]` is related to `C` iff
`C` is a club in `[H(θ₂)]^ℵ₀` disjoint from `S`. -/
def stRel (l : List ZFSet.{u}) (C : ZFSet.{u}) : Prop :=
  ∃ (D0 : Set (PK tw T c K)) (r0 : PK tw T c K) (m : ℕ) (q : PK tw T c K),
    l = [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m, q.code] ∧
      IsZFClub (H_ theta2) C ∧ ∀ P ∈ C, P ∉ Bset D0 r0 m q

/-- **The `λ`-level witness list of Lemma 5.24⁺** (G3 ledger EL-7–EL-12): the witness functions of
`dRel`, `yRel`, `sRel`, `stRel` in `H(λ)`. -/
noncomputable def lamWit524 : Skolem.{u} :=
  skWit (H_ lam : Set ZFSet.{u}) (dRel tw T c K) ⊔ skWit (H_ lam : Set ZFSet.{u}) (yRel tw T c K) ⊔
    skWit (H_ lam : Set ZFSet.{u}) (sRel tw T c K) ⊔ skWit (H_ lam : Set ZFSet.{u}) (stRel tw T c K)

/-- `lamWit524` is bounded at `H(λ)`. -/
theorem closed_lamWit524_lam : Closed (lamWit524 tw T c K) (H_ lam : Set ZFSet.{u}) :=
  closed_sup.mpr ⟨closed_sup.mpr ⟨closed_sup.mpr ⟨closed_skWit_hereditarilyLt aleph0_lt_lam.le,
    closed_skWit_hereditarilyLt aleph0_lt_lam.le⟩, closed_skWit_hereditarilyLt aleph0_lt_lam.le⟩,
    closed_skWit_hereditarilyLt aleph0_lt_lam.le⟩

end Wit

/-! ### Using the witness functions -/

section WitUse

variable {M : ZFSet.{u}} {h : Skolem.{u}}

theorem code_mem_lam (p : PK tw T c K) : p.code ∈ H_ lam :=
  hereditarilyLt_theta2_subset_lam (hereditarilyLt_theta1_subset_theta2 (tw.code_mem_theta1 p))

theorem closed_dRel (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u})) :
    Closed (skWit (H_ lam : Set ZFSet.{u}) (dRel tw T c K)) (M : Set ZFSet.{u}) :=
  hM.anti ((le_sup_left.trans (le_sup_left.trans le_sup_left)).trans hL)

theorem closed_yRel (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u})) :
    Closed (skWit (H_ lam : Set ZFSet.{u}) (yRel tw T c K)) (M : Set ZFSet.{u}) :=
  hM.anti ((le_sup_right.trans (le_sup_left.trans le_sup_left)).trans hL)

theorem closed_sRel (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u})) :
    Closed (skWit (H_ lam : Set ZFSet.{u}) (sRel tw T c K)) (M : Set ZFSet.{u}) :=
  hM.anti ((le_sup_right.trans le_sup_left).trans hL)

theorem closed_stRel (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u})) :
    Closed (skWit (H_ lam : Set ZFSet.{u}) (stRel tw T c K)) (M : Set ZFSet.{u}) :=
  hM.anti (le_sup_right.trans hL)

/-- **G3 22.0, 24.0**: if `q ∈ M` lies below an element of `D0 ∈ M`, it lies below an element of
`D0 ∩ M`. -/
theorem exists_mem_D0_of_closed (hL : lamWit524 tw T c K ≤ h)
    (hM : Closed h (M : Set ZFSet.{u})) {D0 : Set (PK tw T c K)}
    (hD0 : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M) {q d : PK tw T c K}
    (hq : q.code ∈ M) (hd : d ∈ D0) (hqd : q ≤ d) : ∃ d' ∈ D0, d'.code ∈ M ∧ q ≤ d' := by
  have hl : ∀ x ∈ [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, q.code],
      x ∈ (M : Set ZFSet.{u}) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨y, hyM, -, D0', q', d', hl', rfl, hd', hqd'⟩ :=
    (closed_dRel hL hM).exists_mem_of_exists hl
      ⟨d.code, code_mem_lam d, D0, q, d, rfl, rfl, hd, hqd⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨h1, h2⟩ := hl'
  obtain rfl := encCode_injective SCond.code_injective h1
  obtain rfl := SCond.code_injective h2
  exact ⟨d', hd', hyM, hqd'⟩

/-- **G3 EL-7, EL-8**: the code of `Σ` for `TTs D0 r0 m` lies in `M` if `D0, r0 ∈ M`. -/
theorem yCode_mem (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u}))
    (hMb : IsBasic (M : Set ZFSet.{u})) {D0 : Set (PK tw T c K)}
    (hD0 : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M) {r0 : PK tw T c K}
    (hr0 : r0.code ∈ M) (m : ℕ) : yCode (TTs D0 r0 m) ∈ M := by
  have hl : ∀ x ∈ [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m],
      x ∈ (M : Set ZFSet.{u}) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hD0
    · exact hr0
    · exact natCode_mem hMb m
  obtain ⟨y, hyM, -, D0', r0', m', hl', rfl⟩ := (closed_yRel hL hM).exists_mem_of_exists hl
    ⟨_, hereditarilyLt_theta2_subset_lam (hereditarilyLt_theta1_subset_theta2
      (yCode_mem_theta1 _)), D0, r0, m, rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨h1, h2, h3⟩ := hl'
  obtain rfl := encCode_injective SCond.code_injective h1
  obtain rfl := SCond.code_injective h2
  obtain rfl := natCode_injective h3
  exact hyM

/-- **G3 24.8**: `c(N) = q*_N` is a tilde-successor of `q` with top model `N`, for `N ∈ A`. -/
theorem qs_spec {D0 : Set (PK tw T c K)} {r0 : PK tw T c K} {m : ℕ} {q : PK tw T c K}
    {N : ZFSet.{u}} (hN : N ∈ Aset D0 r0 m q) :
    qs D0 r0 m q N ∈ TTs D0 r0 m ∧ IsTop (qs D0 r0 m q N) N ∧
      tc (res tw T c K (qs D0 r0 m q N) N) = tc q ∧
      (qs D0 r0 m q N).code = succCode tw T c K D0 r0 m q N := by
  obtain ⟨q', hq', htop, htc⟩ := hN
  obtain ⟨-, D0', r0', m', q₁, q₁', N', hl, hy, hq₁', htop₁, htc₁⟩ :=
    witIn_spec (S := (H_ lam : Set ZFSet.{u})) (R := sRel tw T c K)
      (l := [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m, q.code, N])
      ⟨q'.code, code_mem_lam q', D0, r0, m, q, q', N, rfl, rfl, hq', htop, htc⟩
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨h1, h2, h3, h4, rfl⟩ := hl
  obtain rfl := encCode_injective SCond.code_injective h1
  obtain rfl := SCond.code_injective h2
  obtain rfl := natCode_injective h3
  obtain rfl := SCond.code_injective h4
  have hex : ∃ q'' : PK tw T c K, q''.code = succCode tw T c K D0 r0 m q N := ⟨q₁', hy.symm⟩
  have hqs : qs D0 r0 m q N = q₁' := by
    unfold qs
    split
    · rename_i h'
      exact SCond.code_injective (h'.choose_spec.trans hy)
    · exact absurd hex ‹_›
  rw [hqs]
  exact ⟨hq₁', htop₁, htc₁, hy.symm⟩

/-- **G3 24.8, EL-10**: `c(N) ∈ M` for `N ∈ A ∩ M`. -/
theorem qs_code_mem (hL : lamWit524 tw T c K ≤ h) (hM : Closed h (M : Set ZFSet.{u}))
    (hMb : IsBasic (M : Set ZFSet.{u})) {D0 : Set (PK tw T c K)}
    (hD0 : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M) {r0 : PK tw T c K}
    (hr0 : r0.code ∈ M) (m : ℕ) {q : PK tw T c K} (hq : q.code ∈ M) {N : ZFSet.{u}}
    (hNM : N ∈ M) (hN : N ∈ Aset D0 r0 m q) : (qs D0 r0 m q N).code ∈ M := by
  rw [(qs_spec hN).2.2.2]
  refine closed_skList.mp (closed_sRel hL hM) _ fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hD0
  · exact hr0
  · exact natCode_mem hMb m
  · exact hq
  · exact hNM

/-- **G3 24.12, `w_ns2`**: if `S` is not stationary, there is a club in `M` disjoint from it. -/
theorem exists_club_mem_of_not_stationary (hL : lamWit524 tw T c K ≤ h)
    (hM : Closed h (M : Set ZFSet.{u})) (hMb : IsBasic (M : Set ZFSet.{u}))
    {D0 : Set (PK tw T c K)} (hD0 : encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0 ∈ M)
    {r0 : PK tw T c K} (hr0 : r0.code ∈ M) (m : ℕ) {q : PK tw T c K} (hq : q.code ∈ M)
    (hns : ¬ IsZFStationary (H_ theta2) (Bset D0 r0 m q)) :
    ∃ C ∈ M, IsZFClub (H_ theta2) C ∧ ∀ P ∈ C, P ∉ Bset D0 r0 m q := by
  simp only [IsZFStationary, not_forall, not_exists, not_and] at hns
  obtain ⟨C, hC, hCS⟩ := hns
  have hl : ∀ x ∈ [encCode (SCond.code : PK tw T c K → ZFSet.{u}) D0, r0.code, natCode m,
      q.code], x ∈ (M : Set ZFSet.{u}) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hD0
    · exact hr0
    · exact natCode_mem hMb m
    · exact hq
  obtain ⟨C', hC'M, -, D0', r0', m', q', hl', hC', hC'S⟩ :=
    (closed_stRel hL hM).exists_mem_of_exists hl ⟨C, hC.mem_lam, D0, r0, m, q, rfl, hC, hCS⟩
  simp only [List.cons.injEq, and_true] at hl'
  obtain ⟨h1, h2, h3, h4⟩ := hl'
  obtain rfl := encCode_injective SCond.code_injective h1
  obtain rfl := SCond.code_injective h2
  obtain rfl := natCode_injective h3
  obtain rfl := SCond.code_injective h4
  exact ⟨C', hC'M, hC', hC'S⟩

end WitUse

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006B
