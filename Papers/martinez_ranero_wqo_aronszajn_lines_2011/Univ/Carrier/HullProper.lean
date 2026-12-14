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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.Hull
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier.ZFProper

/-!
# Carrier B4-Z, part 4: hull genericity implies `Forcing.IsProper`

G3 Cor. C (§3.3) derives `IsProper` from canonical properness. On the ZFSet carrier with hull
models (G3 §5.1–§5.2), its hypothesis reads: for club many countable `M ⊆ ZFSet` (for instance all
countable `M` closed under a Skolem family `h`), every `p ∈ pSet ∩ M` has an extension `q ≤ p`
that is `(M, pSet, leSet)`-generic in the sense of PaperLib's `ZFSet.IsZFGenericCond` (for every
dense open `D ∈ M`, `D ∩ M` is predense below `q`).

* `isProper_of_club_generic`, `isProper_of_closed_generic`: the bridge. The proof is PaperLib's
  `ZFSet.IsZFProper.isProper` (`ForcingModel.lean`) with the club of elementary submodels of
  `H_λ` replaced by an arbitrary club of countable sets of ZFSets. The hull models over `I ⊕ P` of
  BR-3 (closed under `i ↦ ⌜D i⌝`) are built inside the proof.
* `exists_generic_mem_of_closed_generic`, `exists_generic_of_closed_generic`: the same hypothesis
  under `ProperForcingAxiom.{u}` gives generic filters (through the `Shrink` transport of
  `Univ/Carrier/Transport.lean`), as used by G3 22.10 and G1c Part A.
* `isProper_of_countable`, `exists_generic_of_countable`: an example of the bridge (ZFSet
  preorders with countably many conditions are proper).

No size hypothesis on `pSet` is needed (contrast `IsZFProper`, which quantifies over every large
enough regular `λ`; G3 §5.2 levels `θ₂`, `λ` need not be large enough in that sense).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier

open Cardinal Forcing ZFSet Set.CountableSubset

/-- Lists in the image of `map φ Z` lift to lists in `Z`. Re-proved from the private PaperLib lemma
`exists_list_map_eq_of_forall_mem_map_aux` (`ForcingModel.lean`). -/
theorem exists_list_map_eq_of_forall_mem_map {α β : Type*} {φ : α → β}
    {Z : Set.CountableSubset α} :
    ∀ l : List β, (∀ x ∈ l, x ∈ map φ Z) → ∃ w : List α, (∀ a ∈ w, a ∈ Z) ∧ w.map φ = l
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: xs, hl => by
    obtain ⟨a, haZ, rfl⟩ := mem_map_iff.mp (hl x List.mem_cons_self)
    obtain ⟨w, hwZ, hwmap⟩ :=
      exists_list_map_eq_of_forall_mem_map xs fun y hy ↦ hl y (List.mem_cons_of_mem (φ a) hy)
    exact ⟨a :: w, List.forall_mem_cons.mpr ⟨haZ, hwZ⟩, congrArg (φ a :: ·) hwmap⟩

variable {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]

/-- **Cor. C on the ZFSet carrier (G3 §3.3; BR-3).** If for club many countable `Y ⊆ ZFSet` every
`p ∈ pSet ∩ Y` has a `(Y, pSet, leSet)`-generic extension, then `ForcingCond pSet leSet` is proper.
Adapted from PaperLib `ZFSet.IsZFProper.isProper` (`ForcingModel.lean`). -/
theorem isProper_of_club_generic {𝒞 : Set (Set.CountableSubset ZFSet.{u})} (h𝒞 : IsClub 𝒞)
    (hgen : ∀ Y ∈ 𝒞, ∀ p ∈ pSet, p ∈ Y →
      ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet (code Y) q) :
    Forcing.IsProper (ForcingCond pSet leSet) := by
  constructor
  intro I D hd hlow
  obtain ⟨h, hh𝒞⟩ := exists_skolemClosedSet_subset_of_isClub h𝒞
  let D_set : I → ZFSet.{u} := fun i ↦
    pSet.sep fun x ↦ ∃ hx : x ∈ pSet, (⟨x, hx⟩ : ForcingCond pSet leSet) ∈ D i
  have hD_open : ∀ i : I, IsZFDenseOpen pSet leSet (D_set i) := fun i ↦
    isZFDenseOpen_sep_forcingCond (hd i) (hlow i)
  -- the BR-3 coding of `I ⊕ P` into the carrier: `i ↦ ⌜D i⌝`, `p ↦ p`
  let φ : I ⊕ ForcingCond pSet leSet → ZFSet.{u} := fun
    | Sum.inl i => D_set i
    | Sum.inr p => p.val
  let pullP (Y : Set.CountableSubset ZFSet.{u}) : Set.CountableSubset (ForcingCond pSet leSet) :=
    ⟨{p : ForcingCond pSet leSet | p.val ∈ Y},
      (countable_coe Y).preimage fun _ _ heq ↦ ForcingCond.ext heq⟩
  let g : List (I ⊕ ForcingCond pSet leSet) → Set.CountableSubset (I ⊕ ForcingCond pSet leSet) :=
    fun l ↦ map Sum.inr (pullP (skolemClosure h (map φ (ofList l))))
  refine ⟨skolemClosedSet g, isClub_skolemClosedSet g, fun Z hZ p hpZ ↦ ?_⟩
  let Y : Set.CountableSubset ZFSet.{u} := skolemClosure h (map φ Z)
  have hY_mem : Y ∈ 𝒞 := hh𝒞 (skolemClosure_mem_skolemClosedSet h _)
  have hp_mem_Y : p.val ∈ Y := le_skolemClosure h _ (mem_map_iff.mpr ⟨Sum.inr p, hpZ, rfl⟩)
  obtain ⟨q, hqp, hq_gen⟩ := hgen Y hY_mem p.val p.mem hp_mem_Y
  refine ⟨⟨q, hq_gen.1⟩, hqp, ?_⟩
  rintro _ ⟨i, hiZ, rfl⟩
  have hDi_mem_Y : D_set i ∈ Y :=
    le_skolemClosure h _ (mem_map_iff.mpr ⟨Sum.inl i, hiZ, rfl⟩)
  have hpred : IsZFPredenseBelow pSet leSet q (D_set i ∩ code Y) :=
    hq_gen.2 (D_set i) (mem_code.mpr hDi_mem_Y) (hD_open i)
  rw [Forcing.isMasterFor_def, Forcing.isPredenseBelow_iff]
  intro r hrq
  obtain ⟨s, hs_inter, hsP, t, htP, htr_le, hts_le⟩ := hpred r.val r.mem hrq
  obtain ⟨hsD, hsN⟩ := ZFSet.mem_inter.mp hs_inter
  obtain ⟨_, _, hsDi⟩ := ZFSet.mem_sep.mp hsD
  have hs_in_S : (⟨s, hsP⟩ : ForcingCond pSet leSet) ∈ D i := hsDi
  have hs_in_Y : s ∈ Y := mem_code.mp hsN
  have hs_in_Z : Sum.inr (⟨s, hsP⟩ : ForcingCond pSet leSet) ∈ Z := by
    rcases mem_skolemClosure_iff.mp hs_in_Y with hmap | ⟨l, hl, hsl⟩
    · obtain ⟨a, haZ, haEq⟩ := mem_map_iff.mp hmap
      refine hZ [a] (by simpa using haZ) ?_
      refine mem_map_iff.mpr ⟨⟨s, hsP⟩, ?_, rfl⟩
      change s ∈ skolemClosure h (map φ (ofList [a]))
      rw [← haEq]
      exact le_skolemClosure h _
        (mem_map_iff.mpr ⟨a, mem_ofList_iff.mpr List.mem_cons_self, rfl⟩)
    · obtain ⟨w, hwZ, rfl⟩ := exists_list_map_eq_of_forall_mem_map l hl
      refine hZ w hwZ ?_
      refine mem_map_iff.mpr ⟨⟨s, hsP⟩, ?_, rfl⟩
      change s ∈ skolemClosure h (map φ (ofList w))
      rwa [map_ofList]
  exact ⟨⟨s, hsP⟩, ⟨hs_in_S, hs_in_Z⟩, ForcingCond.compat_iff.mpr ⟨t, htP, htr_le, hts_le⟩⟩

/-- **Cor. C for hull models (G3 §3.3, §5.1).** If every countable `h`-closed `M : ZFSet` gives
`(M, pSet, leSet)`-generic extensions of the conditions in `M`, then `ForcingCond pSet leSet` is
proper. This is the form G3 proves for `∂(K)` and `∂H(K)`, with `h` the `λ`-level witness list. -/
theorem isProper_of_closed_generic (h : Skolem.{u})
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → Closed h M →
      ∀ p ∈ pSet, p ∈ M → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet M q) :
    Forcing.IsProper (ForcingCond pSet leSet) :=
  isProper_of_club_generic (isClub_closed h) fun Y hY p hp hpY ↦
    hgen (code Y) (countable_coe_code Y) (by rw [coe_code]; exact hY) p hp (mem_code.mpr hpY)

/-- **PFA for hull-generic ZFSet posets, pointed form** (G3 22.10; G1c Part A). -/
theorem exists_generic_mem_of_closed_generic (hpfa : ProperForcingAxiom.{u}) (h : Skolem.{u})
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → Closed h M →
      ∀ p ∈ pSet, p ∈ M → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet M q)
    (p₀ : ForcingCond pSet leSet) (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := isProper_of_closed_generic h hgen
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

/-- **PFA for hull-generic ZFSet posets, plain form.** -/
theorem exists_generic_of_closed_generic (hpfa : ProperForcingAxiom.{u}) (h : Skolem.{u})
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → Closed h M →
      ∀ p ∈ pSet, p ∈ M → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet M q)
    [Nonempty (ForcingCond pSet leSet)] (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), G.IsGeneric 𝒟 :=
  have := isProper_of_closed_generic h hgen
  exists_generic_of_small hpfa 𝒟 hdense hcard

/-! ### Genericity at traces (G3 Cor. C, BR-3: the `H(λ)`-traces of hull models lie in `𝔐`) -/

omit [Fact (IsZFPreorder pSet leSet)] in
/-- Genericity passes from the trace `M ∩ S` to `M` when every subset of `pSet` lying in `M` also
lies in `S`: the dense open sets in `M` are then in `M ∩ S`, and `D ∩ (M ∩ S) ⊆ D ∩ M`. -/
theorem IsZFGenericCond.of_inter {M S q : ZFSet.{u}} (hDS : ∀ D ∈ M, D ⊆ pSet → D ∈ S)
    (hq : IsZFGenericCond pSet leSet (M ∩ S) q) : IsZFGenericCond pSet leSet M q := by
  refine ⟨hq.1, fun D hD hDo ↦ ?_⟩
  intro r hr hrq
  obtain ⟨s, hs, hsP, t, ht, htr, hts⟩ :=
    hq.2 D (ZFSet.mem_inter.mpr ⟨hD, hDS D hD hDo.1⟩) hDo r hr hrq
  obtain ⟨hsD, hsMS⟩ := ZFSet.mem_inter.mp hs
  exact ⟨s, ZFSet.mem_inter.mpr ⟨hsD, (ZFSet.mem_inter.mp hsMS).1⟩, hsP, t, ht, htr, hts⟩

/-- **Properness from genericity at traces** (G3 Cor. C with (C3), BR-3). Let `S` be closed under
`h` and contain `pSet` and all its subsets (for instance `S = H(λ)` with `pSet ⊆ H(θ₁)`, by
`mem_theta2_of_subset_theta1`). Then it suffices to find generic extensions for the countable
`M ⊆ S` closed under `h`: for an arbitrary closed `M`, apply this to the trace `M ∩ S`
(`IsZFGenericCond.of_inter`). -/
theorem isProper_of_trace_generic (h : Skolem.{u}) {S : ZFSet.{u}} (hS : Closed h S)
    (hPS : pSet ⊆ S) (hDS : ∀ D ⊆ pSet, D ∈ S)
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p ∈ pSet, p ∈ M → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet M q) :
    Forcing.IsProper (ForcingCond pSet leSet) :=
  isProper_of_closed_generic h fun M hMc hM p hp hpM ↦ by
    obtain ⟨q, hqp, hq⟩ := hgen (M ∩ S)
      (hMc.mono (by rw [coe_inter]; exact Set.inter_subset_left))
      (fun _ hx ↦ (ZFSet.mem_inter.mp hx).2) (by rw [coe_inter]; exact hM.inter hS) p hp
      (ZFSet.mem_inter.mpr ⟨hpM, hPS hp⟩)
    exact ⟨q, hqp, IsZFGenericCond.of_inter (fun D _ hD ↦ hDS D hD) hq⟩

/-- **PFA from genericity at traces**, in the form with a prescribed condition. -/
theorem exists_generic_mem_of_trace_generic (hpfa : ProperForcingAxiom.{u}) (h : Skolem.{u})
    {S : ZFSet.{u}} (hS : Closed h S) (hPS : pSet ⊆ S) (hDS : ∀ D ⊆ pSet, D ∈ S)
    (hgen : ∀ M : ZFSet.{u}, (M : Set ZFSet.{u}).Countable → M ⊆ S → Closed h M →
      ∀ p ∈ pSet, p ∈ M → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet M q)
    (p₀ : ForcingCond pSet leSet) (𝒟 : Set (Set (ForcingCond pSet leSet)))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ aleph 1) :
    ∃ G : Order.PFilter (ForcingCond pSet leSet), p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  have := isProper_of_trace_generic h hS hPS hDS hgen
  exists_generic_mem_of_small hpfa p₀ 𝒟 hdense hcard

/-- **Example of the bridge: countable preorders are proper.** A ZFSet preorder with countably
many conditions is proper: every countable `M` closed under `skConst pSet ⊔ skElems` contains every
condition (G3 Z4(a)), so every condition is `(M, pSet, leSet)`-generic. -/
theorem isProper_of_countable (hc : (pSet : Set ZFSet.{u}).Countable) :
    Forcing.IsProper (ForcingCond pSet leSet) := by
  refine isProper_of_closed_generic (skConst pSet ⊔ skElems) fun M _ hM p hp _ ↦ ?_
  rw [closed_sup, closed_skConst, closed_skElems] at hM
  have hPM : (pSet : Set ZFSet.{u}) ⊆ M := hM.2 pSet hM.1 hc
  have hrefl := (Fact.out : IsZFPreorder pSet leSet).2.1
  refine ⟨p, hrefl p hp, hp, fun D _ hD r hr _ ↦ ?_⟩
  obtain ⟨d, hdD, hdr⟩ := hD.2.1 r hr
  exact ⟨d, ZFSet.mem_inter.mpr ⟨hdD, hPM (hD.1 hdD)⟩, hD.1 hdD, d, hD.1 hdD, hdr,
    hrefl d (hD.1 hdD)⟩

/-- **Example: PFA through the hull bridge.** Under `ProperForcingAxiom.{u}`, a nonempty ZFSet
preorder with countably many conditions has filters meeting `ℵ₁` dense sets. -/
theorem exists_generic_of_countable (hpfa : ProperForcingAxiom.{u})
    (hc : (pSet : Set ZFSet.{u}).Countable) [Nonempty (ForcingCond pSet leSet)]
    (𝒟 : Set (Set (ForcingCond pSet leSet))) (hdense : ∀ D ∈ 𝒟, IsDense D)
    (hcard : #𝒟 ≤ aleph 1) : ∃ G : Order.PFilter (ForcingCond pSet leSet), G.IsGeneric 𝒟 :=
  have := isProper_of_countable (leSet := leSet) hc
  exists_generic_of_small hpfa 𝒟 hdense hcard

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Carrier
