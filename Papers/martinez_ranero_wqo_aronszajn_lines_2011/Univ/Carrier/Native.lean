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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.HullProper

/-!
# Carrier B4-Z, part 11: posets defined in Lean, with ZFSet codes

G3's posets ∂(K) and ∂H(K) can be defined as Lean preorders `P`: a condition is a pair of a finite
set of nodes and a finite ∈-chain of side models. Each condition needs a ZFSet code, given by an
injective `enc : P → ZFSet`, so that "`p ∈ M`" makes sense for a model `M`. This file turns such a
preorder into the ZFSet-coded preorder `(encSet enc, encLe enc)` of PaperLib's `ForcingCond`, and
transfers properness and genericity.

* `encSet enc`, `encLe enc`: the codes of the conditions and of the order; `isZFPreorder_enc`.
* `encIso`: the order isomorphism `P ≃o ForcingCond (encSet enc) (encLe enc)`;
  `isProper_iff_enc`.
* `encCode enc D`: the code of a set `D` of conditions.
* `isZFGenericCond_enc`: native genericity gives `ZFSet.IsZFGenericCond`.
* `isProper_of_enc_generic` and `exists_generic_mem_of_enc_generic` give G3 Cor. C (with BR-3) for
  a native poset. Their hypothesis is native. Take a countable `h`-closed `M ⊆ S` and a `p` with
  `⌜p⌝ ∈ M`. Then some `q ≤ p` has the following property: for every dense open `D` with
  `⌜D⌝ ∈ M`, the set `{d ∈ D | ⌜d⌝ ∈ M}` is predense below `q`.
-/

@[expose] public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Forcing ZFSet

variable {P : Type v} [Preorder P] [Small.{u} P]

section Codes

variable (enc : P → ZFSet.{u})

/-- The ZFSet of the codes of the conditions. -/
noncomputable def encSet : ZFSet.{u} :=
  ZFSet.range enc

/-- The ZFSet coding the order: the pairs `⟨⌜q⌝, ⌜p⌝⟩` with `q ≤ p`. -/
noncomputable def encLe : ZFSet.{u} :=
  ZFSet.range fun x : {qp : P × P // qp.1 ≤ qp.2} ↦ pair (enc x.1.1) (enc x.1.2)

/-- The code `{⌜d⌝ | d ∈ D}` of a set of conditions. -/
noncomputable def encCode (D : Set P) : ZFSet.{u} :=
  ZFSet.range fun d : D ↦ enc d.1

variable {enc}

omit [Preorder P] in
@[simp]
theorem mem_encSet {x : ZFSet.{u}} : x ∈ encSet enc ↔ ∃ p, enc p = x :=
  ZFSet.mem_range

omit [Preorder P] in
theorem enc_mem_encSet (p : P) : enc p ∈ encSet enc :=
  ZFSet.mem_range_self p

theorem mem_encLe {z : ZFSet.{u}} :
    z ∈ encLe enc ↔ ∃ q p, q ≤ p ∧ pair (enc q) (enc p) = z := by
  rw [encLe, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨q, p⟩, hqp⟩, rfl⟩
    exact ⟨q, p, hqp, rfl⟩
  · rintro ⟨q, p, hqp, rfl⟩
    exact ⟨⟨(q, p), hqp⟩, rfl⟩

theorem pair_mem_encLe (henc : Function.Injective enc) {q p : P} :
    pair (enc q) (enc p) ∈ encLe enc ↔ q ≤ p := by
  rw [mem_encLe]
  constructor
  · rintro ⟨q', p', hle, heq⟩
    obtain ⟨hq, hp⟩ := ZFSet.pair_inj.mp heq
    rw [← henc hq, ← henc hp]
    exact hle
  · intro hqp
    exact ⟨q, p, hqp, rfl⟩

omit [Preorder P] in
theorem mem_encCode (henc : Function.Injective enc) {D : Set P} {p : P} :
    enc p ∈ encCode enc D ↔ p ∈ D := by
  rw [encCode, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨d, hd⟩, hdp⟩
    rw [← henc hdp]
    exact hd
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

omit [Preorder P] in
theorem encCode_subset (D : Set P) : encCode enc D ⊆ encSet enc := fun _ hx ↦ by
  obtain ⟨⟨d, _⟩, rfl⟩ := ZFSet.mem_range.mp hx
  exact enc_mem_encSet d

/-- The codes form a ZFSet forcing preorder. -/
theorem isZFPreorder_enc (henc : Function.Injective enc) :
    IsZFPreorder (encSet enc) (encLe enc) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx y hy z hz hxy hyz ↦ ?_⟩
  · obtain ⟨q, p, -, rfl⟩ := mem_encLe.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨enc_mem_encSet q, enc_mem_encSet p⟩
  · obtain ⟨p, rfl⟩ := mem_encSet.mp hx
    exact (pair_mem_encLe henc).mpr le_rfl
  · obtain ⟨p, rfl⟩ := mem_encSet.mp hx
    obtain ⟨q, rfl⟩ := mem_encSet.mp hy
    obtain ⟨r, rfl⟩ := mem_encSet.mp hz
    exact (pair_mem_encLe henc).mpr
      (((pair_mem_encLe henc).mp hxy).trans ((pair_mem_encLe henc).mp hyz))

theorem fact_isZFPreorder_enc (henc : Function.Injective enc) :
    Fact (IsZFPreorder (encSet enc) (encLe enc)) :=
  ⟨isZFPreorder_enc henc⟩

/-- **Native genericity gives ZFSet genericity.** Suppose that `{d ∈ D | ⌜d⌝ ∈ M}` is predense
below `q` for every dense open `D` with `⌜D⌝ ∈ M`. Then `⌜q⌝` is `(M, encSet, encLe)`-generic. -/
theorem isZFGenericCond_enc (henc : Function.Injective enc) {M : ZFSet.{u}} {q : P}
    (hq : ∀ D : Set P, IsDense D → IsLowerSet D → encCode enc D ∈ M →
      IsPredenseBelow q {d | d ∈ D ∧ enc d ∈ M}) :
    IsZFGenericCond (encSet enc) (encLe enc) M (enc q) := by
  refine ⟨enc_mem_encSet q, fun D hDM hD ↦ ?_⟩
  have hcode : encCode enc {d | enc d ∈ D} = D := by
    refine ZFSet.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨⟨d, hd⟩, rfl⟩ := ZFSet.mem_range.mp hx
      exact hd
    · obtain ⟨d, rfl⟩ := mem_encSet.mp (hD.1 hx)
      exact (mem_encCode henc).mpr hx
  have hdense : IsDense {d | enc d ∈ D} := fun p ↦ by
    obtain ⟨d, hdD, hdp⟩ := hD.2.1 (enc p) (enc_mem_encSet p)
    obtain ⟨d', rfl⟩ := mem_encSet.mp (hD.1 hdD)
    exact ⟨d', (pair_mem_encLe henc).mp hdp, hdD⟩
  have hopen : IsLowerSet {d | enc d ∈ D} := fun a b hba ha ↦
    hD.2.2 (enc a) ha (enc b) (enc_mem_encSet b) ((pair_mem_encLe henc).mpr hba)
  have hpre := hq _ hdense hopen (by rw [hcode]; exact hDM)
  intro r hr hrq
  obtain ⟨r', rfl⟩ := mem_encSet.mp hr
  obtain ⟨s', ⟨hs'D, hs'M⟩, t', ht'r, ht's⟩ := hpre r' ((pair_mem_encLe henc).mp hrq)
  exact ⟨enc s', ZFSet.mem_inter.mpr ⟨hs'D, hs'M⟩, enc_mem_encSet s', enc t', enc_mem_encSet t',
    (pair_mem_encLe henc).mpr ht'r, (pair_mem_encLe henc).mpr ht's⟩

end Codes

section Iso

variable {enc : P → ZFSet.{u}} [Fact (IsZFPreorder (encSet enc) (encLe enc))]

/-- The order isomorphism between `P` and the ZFSet-coded preorder of its codes. -/
noncomputable def encIso (henc : Function.Injective enc) :
    P ≃o ForcingCond (encSet enc) (encLe enc) where
  toFun p := ⟨enc p, enc_mem_encSet p⟩
  invFun x := (mem_encSet.mp x.mem).choose
  left_inv p := henc (mem_encSet.mp (enc_mem_encSet p)).choose_spec
  right_inv x := ForcingCond.ext (mem_encSet.mp x.mem).choose_spec
  map_rel_iff' := pair_mem_encLe henc

@[simp]
theorem encIso_apply_val (henc : Function.Injective enc) (p : P) : (encIso henc p).val = enc p :=
  rfl

/-- `P` is proper iff the ZFSet-coded preorder of its codes is. -/
theorem isProper_iff_enc (henc : Function.Injective enc) :
    IsProper P ↔ IsProper (ForcingCond (encSet enc) (encLe enc)) :=
  isProper_iff_of_orderIso (encIso henc)

end Iso

section Proper

variable {enc : P → ZFSet.{u}}

/-- **G3 Cor. C for a natively defined poset** (with (C3), BR-3). Let `S` be closed under `h`,
containing the codes of the conditions and every subset of `encSet enc` (for instance `S = H(λ)`).
Suppose: for every countable `h`-closed `M ⊆ S` and every `p` with `⌜p⌝ ∈ M`, some `q ≤ p` makes
`{d ∈ D | ⌜d⌝ ∈ M}` predense below `q` for each dense open `D` with `⌜D⌝ ∈ M`. Then `P` is
proper. -/
theorem isProper_of_enc_generic (henc : Function.Injective enc) (h : Skolem.{u}) {S : ZFSet.{u}}
    (hS : Closed h S) (hPS : encSet enc ⊆ S) (hDS : ∀ D ⊆ encSet enc, D ∈ S)
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p : P, enc p ∈ M → ∃ q ≤ p, ∀ D : Set P, IsDense D → IsLowerSet D →
        encCode enc D ∈ M → IsPredenseBelow q {d | d ∈ D ∧ enc d ∈ M}) :
    IsProper P := by
  have := fact_isZFPreorder_enc henc
  rw [isProper_iff_enc henc]
  refine isProper_of_trace_generic h hS hPS hDS fun M hMc hMS hM x hx hxM ↦ ?_
  obtain ⟨p, rfl⟩ := mem_encSet.mp hx
  obtain ⟨q, hqp, hq⟩ := hgen M hMc hMS hM p hxM
  exact ⟨enc q, (pair_mem_encLe henc).mpr hqp, isZFGenericCond_enc henc hq⟩

/-- **PFA for a natively defined poset**, under the hypothesis of `isProper_of_enc_generic`. -/
theorem exists_generic_mem_of_enc_generic (hpfa : ProperForcingAxiom.{u})
    (henc : Function.Injective enc) (h : Skolem.{u}) {S : ZFSet.{u}} (hS : Closed h S)
    (hPS : encSet enc ⊆ S) (hDS : ∀ D ⊆ encSet enc, D ∈ S)
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p : P, enc p ∈ M → ∃ q ≤ p, ∀ D : Set P, IsDense D → IsLowerSet D →
        encCode enc D ∈ M → IsPredenseBelow q {d | d ∈ D ∧ enc d ∈ M})
    (p₀ : P) (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := isProper_of_enc_generic henc h hS hPS hDS hgen
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

end Proper

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
