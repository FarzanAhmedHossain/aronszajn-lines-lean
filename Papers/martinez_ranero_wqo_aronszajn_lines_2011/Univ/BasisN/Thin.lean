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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.ThinCCC
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Basic

/-!
# G1c Part B: Lemma B2 and Theorem Th (`BIN_E`-thinning)

* `exists_isDenseBelow_highSet`: **Lemma B2**. Some `p₀ ∈ P_Z` has every
  `D_α = {q ∈ P_Z : ∃ x ∈ q, α < len x}` dense below it. The recursion of G1c's proof is the
  transfinite recursion `exists_rec_omega1` (as in G3's `exists_isDenseBelow`, Moore2006B).
* `thinStmt`: **Theorem Th** (G1c Part B; blueprint B10) under PFA, via
  `ProperForcingAxiomAt.exists_generic_mem_of_hasCCC` with `p₀` and the `ℵ₁` sets `D_α`; the
  read-off is `X = ⋃ G`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set Cardinal Forcing

variable {β : Type}

/-- Transfinite recursion along `ω₁`: for `F : ω₁ → ω₁` there is `g : ω₁ → ω₁` with
`F (g η) < g ξ` for `η < ξ`. (Re-proof of G3's `Moore2006B.Prm.exists_rec`, ReadOff522.lean, to
avoid importing G3's read-off layer.) -/
theorem exists_rec_omega1 (F : Omega1.{u} → Omega1.{u}) :
    ∃ g : Omega1.{u} → Omega1.{u}, ∀ ξ η, η < ξ → F (g η) < g ξ := by
  have hb : ∀ ξ : Omega1.{u}, ∀ IH : (η : Omega1.{u}) → η < ξ → Omega1.{u},
      ∃ α, ∀ η (h : η < ξ), F (IH η h) < α := by
    intro ξ IH
    have := (Omega1.countable_Iio ξ).to_subtype
    obtain ⟨α, hα⟩ := Omega1.exists_gt_of_countable
      (countable_range fun η : Iio ξ ↦ F (IH η.1 η.2))
    exact ⟨α, fun η h ↦ hα _ ⟨⟨η, h⟩, rfl⟩⟩
  let G : (ξ : Omega1.{u}) → ((η : Omega1.{u}) → η < ξ → Omega1.{u}) → Omega1.{u} :=
    fun ξ IH ↦ (hb ξ IH).choose
  refine ⟨wellFounded_lt.fix G, fun ξ η h ↦ ?_⟩
  rw [wellFounded_lt.fix_eq G ξ]
  exact (hb ξ _).choose_spec η h

/-- The condition `{z}` of `P_Z` (a singleton satisfies `BIN_E`). -/
def BinCond.single {E : Set Omega1.{u}} {Z : Set (Node.{u} β)} (z : Node.{u} β) (hz : z ∈ Z) :
    BinCond E Z :=
  ⟨{z}, by simpa using hz, fun _ _ _ _ x hx y hy _ _ _ _ _ ↦ Or.inl (by
    rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
    rw [hx, hy])⟩

theorem BinCond.mem_single {E : Set Omega1.{u}} {Z : Set (Node.{u} β)} (z : Node.{u} β)
    (hz : z ∈ Z) : z ∈ (BinCond.single (E := E) z hz).1 :=
  Finset.mem_singleton_self z

/-- `D_α = {q ∈ P_Z : ∃ x ∈ q, α < len x}` (G1c Lemma B2). -/
def highSet (E : Set Omega1.{u}) (Z : Set (Node.{u} β)) (α : Omega1.{u}) : Set (BinCond E Z) :=
  {q | ∃ x ∈ q.1, α < x.len}

/-- **Lemma B2** (G1c Part B): if `P_Z` is ccc and `Z` has elements of arbitrarily large height,
some `p₀ ∈ P_Z` has every `D_α` dense below it. (Pattern of G3's `Moore2006B.exists_isDenseBelow`,
Lemma531MA.lean.) -/
theorem exists_isDenseBelow_highSet {E : Set Omega1.{u}} {Z : Set (Node.{u} β)}
    (hZ : ∀ γ, ∃ x ∈ Z, γ < x.len) (hccc : HasCCC (BinCond E Z)) :
    ∃ p0 : BinCond E Z, ∀ γ, IsDenseBelow p0 (highSet E Z γ) := by
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  choose x hxZ hx using hZ
  have h1 : ∀ ξ, ∃ γ, ∃ q ≤ BinCond.single (E := E) (x ξ) (hxZ ξ),
      ∀ r ≤ q, ¬ ∃ y ∈ r.1, γ < y.len := by
    intro ξ
    obtain ⟨γ, hγ⟩ := hcon (BinCond.single (x ξ) (hxZ ξ))
    simp only [IsDenseBelow, not_forall, not_exists, not_and] at hγ
    obtain ⟨q, hq, hr⟩ := hγ
    exact ⟨γ, q, hq, fun r hrq hrD ↦ hr r hrq hrD⟩
  choose γ q hq hqr using h1
  obtain ⟨g, hg⟩ := exists_rec_omega1 γ
  have hxq : ∀ ξ, x (g ξ) ∈ (q (g ξ)).1 := fun ξ ↦
    (hq (g ξ)) (BinCond.mem_single _ (hxZ (g ξ)))
  -- for `η < ξ`, no extension of `q (g η)` contains `x (g ξ)`
  have hkey : ∀ η ξ, η < ξ → ∀ r ≤ q (g η), x (g ξ) ∉ r.1 := fun η ξ hηξ r hr hmem ↦
    hqr (g η) r hr ⟨x (g ξ), hmem, (hg ξ η hηξ).trans (hx (g ξ))⟩
  have hinj : Function.Injective fun ξ ↦ q (g ξ) := by
    intro η ξ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h' : x (g ξ) ∈ (q (g η)).1 := by
        have := hxq ξ
        simp only at h
        rwa [← h] at this
      exact hkey η ξ hlt (q (g η)) le_rfl h'
    · have h' : x (g η) ∈ (q (g ξ)).1 := by
        have := hxq η
        simp only at h
        rwa [h] at this
      exact hkey ξ η hlt (q (g ξ)) le_rfl h'
  have hanti : IsAntichain Compat (range fun ξ ↦ q (g ξ)) := by
    rintro _ ⟨η, rfl⟩ _ ⟨ξ, rfl⟩ hne hc
    obtain ⟨r, hr1, hr2⟩ := compat_iff.mp hc
    have hne' : η ≠ ξ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hkey η ξ hlt r hr1 (hr2 (hxq ξ))
    · exact hkey ξ η hlt r hr2 (hr1 (hxq η))
  have hc := hccc.countable_of_isAntichain hanti
  have := hc.to_subtype
  exact Omega1.not_countable_univ (countable_univ_iff.mpr (Function.Injective.countable
    (f := fun ξ ↦ (⟨q (g ξ), mem_range_self ξ⟩ : range fun ξ ↦ q (g ξ)))
    fun a b h ↦ hinj (congrArg Subtype.val h)))

/-- An uncountable subset of an A-tree has elements of arbitrarily large height. -/
theorem exists_len_gt_of_not_countable {R Z : Set (Node.{u} β)} (hR : IsATree R) (hZR : Z ⊆ R)
    (hZ : ¬ Z.Countable) (γ : Omega1.{u}) : ∃ x ∈ Z, γ < x.len := by
  by_contra h
  push Not at h
  refine hZ ((countable_setOf_len_lt hR.countable_level (succ γ)).mono fun x hx ↦ ?_)
  exact ⟨hZR hx, lt_succ_iff.mpr (h x hx)⟩

/-- **Theorem Th** (G1c Part B; blueprint B10, stated under PFA as in G1c §5.1): for an Aronszajn
tree `R`, a club `E` and an uncountable antichain `Z ⊆ R ↾ E`, there is an uncountable `X ⊆ Z`
with `BIN_E(X)`. Proof: Lemma B1 (`hasCCC_binCond`), Lemma B2, the pointed ccc generic filter of
`PFA` (`ProperForcingAxiomAt.exists_generic_mem_of_hasCCC`), and the read-off `X = ⋃ G`. -/
theorem thinStmt (hPFA : Forcing.ProperForcingAxiom.{u}) : ThinStmt.{u} β := by
  intro R hR E hE _ Z hZR _ hZ hZa
  have hccc : HasCCC (BinCond E Z) := hasCCC_binCond hR hE hZR hZa
  obtain ⟨p0, hp0⟩ :=
    exists_isDenseBelow_highSet (exists_len_gt_of_not_countable hR hZR hZ) hccc
  have hcard : #(range (highSet E Z)) ≤ (aleph 1 : Cardinal.{u}) :=
    mk_range_le.trans_eq ClubIso.mk_omega1
  obtain ⟨G, -, hgen⟩ := ProperForcingAxiomAt.exists_generic_mem_of_hasCCC (P := BinCond E Z)
    (hpfa := hPFA) p0 (range (highSet E Z)) (by rintro _ ⟨γ, rfl⟩; exact hp0 γ) hcard
  refine ⟨{x | ∃ q ∈ G, x ∈ q.1}, ?_, ?_, ?_⟩
  · rintro x ⟨q, -, hx⟩
    exact q.2.1 hx
  · intro hc
    obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable (hc.image fun x ↦ x.len)
    obtain ⟨q, ⟨x, hx, hbx⟩, hqG⟩ := hgen (highSet E Z b) ⟨b, rfl⟩
    exact absurd (hb _ ⟨x, ⟨q, hqG, hx⟩, rfl⟩) (not_lt.mpr hbx.le)
  · rintro γ hγ w hw x ⟨q₁, hq₁, hx⟩ y ⟨q₂, hq₂, hy⟩ z ⟨q₃, hq₃, hz⟩ hwx hwy hwz
    obtain ⟨r₁, hr₁G, hr₁1, hr₁2⟩ := G.directed _ hq₁ _ hq₂
    obtain ⟨r, -, hr1, hr2⟩ := G.directed _ hr₁G _ hq₃
    exact r.2.2 γ hγ w hw x (hr1 (hr₁1 hx)) y (hr1 (hr₁2 hy)) z (hr2 hz) hwx hwy hwz

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
