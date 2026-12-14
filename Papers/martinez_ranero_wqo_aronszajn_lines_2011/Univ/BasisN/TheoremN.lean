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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.LemmaW
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.PartE
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Aronszajn
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Countryman
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Club
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main

/-!
# G1c Part D: Theorem N = (N_T)

`nT_of_thin_relCat`: under PFA, Theorem Th (Part B, `ThinStmt Bool`) and RelCAT(`cohTree`)
(Part A) give (N_T) (G1c Part D, steps D1–D8). The proof uses GF6 Lemma F3 (`exists_lineTree`),
G1a Lemma 11 (`prunedPart`), G1a Theorem A (`ClubIso.exists_clubIso`), G1a Theorem B
(`ClubIso.isSpecialTree_of_pfa`), Lemma W (Part C), GB1b Theorems 1, 2 and GF6 Theorem M8.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN

open Order Set Cardinal

variable {β : Type}

/-- In a pruned tree containing the root, the nodes with lengths in a club form an uncountable
set (G1c D3: "`S* ↾ E` is uncountable (pruned, `E` unbounded)"). -/
theorem not_countable_restrict {S : Set (Node.{u} β)} (hSp : IsPruned S)
    (hS : (⊥ : Node.{u} β) ∈ S) {E : Set Omega1.{u}} (hE : IsClub E) :
    ¬ {s ∈ S | s.len ∈ E}.Countable := by
  intro hc
  refine Minimality.IsClub.not_countable hE ((hc.image fun s ↦ s.len).mono fun γ hγ ↦ ?_)
  obtain ⟨t, ht, -, htlen⟩ := hSp ⊥ hS γ bot_le
  refine ⟨t, ⟨ht, ?_⟩, htlen⟩
  rw [htlen]
  exact hγ

/-- `E ∪ {0}` is a club when `E` is (G1c D2). -/
theorem isClub_insert_bot {E : Set Omega1.{u}} (hE : IsClub E) : IsClub (insert ⊥ E) := by
  rw [insert_eq]
  exact ⟨(dirSupClosed_singleton _).union hE.dirSupClosed, hE.isCofinal.mono subset_union_right⟩

/-- **Theorem N** ((N_T); G1c Part D, D1–D8), conditional on Theorem Th (Part B) for `Bool` and
on RelCAT(`cohTree`) (Part A): under PFA, every Aronszajn line embeds `C_T` or `C_Tᵒᵈ`. -/
theorem nT_of_thin_relCat (hPFA : Forcing.ProperForcingAxiom.{u}) (hTh : ThinStmt.{u} Bool)
    (hRel : RelCAT cohTree.{u}) : NT.{u} := by
  intro A _ hA
  have hMA := Forcing.ProperForcingAxiom.martinsAxiom_aleph_one hPFA
  /- D1: the line tree (GF6 Lemma F3). -/
  obtain ⟨ι⟩ : Nonempty (A ≃ Omega1.{u}) :=
    Cardinal.eq.mp ((IsAronszajnLine.mk_eq_aleph_one hA).trans ClubIso.mk_omega1.symm)
  obtain ⟨EA, -, -, hS, hmono⟩ := exists_lineTree ι hA
  have hnode_inj : Function.Injective fun x ↦ (lineNode ι EA x).node :=
    toLexSet.node_injective.comp hmono.injective
  have hA''S : range (fun x ↦ (lineNode ι EA x).node) ⊆ lineTree ι EA := by
    rintro _ ⟨x, rfl⟩
    exact (lineNode ι EA x).node_mem
  have hA''unc : ¬ (range fun x ↦ (lineNode ι EA x).node).Countable := by
    intro hc
    have := hc.to_subtype
    have hAc : Countable A := (Equiv.ofInjective _ hnode_inj).injective.countable
    exact (not_countable_iff.mpr hA.uncountable) hAc
  /- D2: pruning and the club isomorphism (G1a Lemma 11, Theorem A), with `0 ∈ E`. -/
  set Ss := prunedPart (lineTree ι EA) (range fun x ↦ (lineNode ι EA x).node) with hSs_def
  have hSs : IsATree Ss := ClubIso.isATree_prunedPart hS hA''S hA''unc
  have hSsp : IsPruned Ss := ClubIso.isPruned_prunedPart hS hA''S
  obtain ⟨E0, hE0, G, hG⟩ :=
    ClubIso.exists_clubIso hPFA hSs isATree_cohTree hSsp isPruned_cohTree
  obtain ⟨F, hF⟩ : ∃ F, IsClubIso Ss cohTree.{u} (insert ⊥ E0) F :=
    ⟨_, (IsClubIso.ofOrderIso G hG).insertBot (ClubIso.IsATree.bot_mem hSs)
      (ClubIso.IsATree.bot_mem isATree_cohTree)⟩
  set E := insert ⊥ E0 with hE_def
  have hE : IsClub E := isClub_insert_bot hE0
  have h0 : (⊥ : Omega1.{u}) ∈ E := mem_insert _ _
  /- D3: an antichain of `S* ↾ E` (G1a Theorem B) and its image. -/
  obtain ⟨ZS, hZS, hZSunc, hZSa⟩ := exists_antichain_of_isSpecialTree
    (ClubIso.isSpecialTree_of_pfa hPFA hSs) (sep_subset Ss fun s ↦ s.len ∈ E)
    (not_countable_restrict hSsp (ClubIso.IsATree.bot_mem hSs) hE)
  have hZT_sub : F '' ZS ⊆ cohTree.{u} := by
    rintro _ ⟨s, hs, rfl⟩
    exact hF.mem s (hZS hs).1 (hZS hs).2
  have hZT_len : ∀ z ∈ F '' ZS, z.len ∈ E := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hF.len_eq s (hZS hs).1 (hZS hs).2]
    exact (hZS hs).2
  have hZT_unc : ¬ (F '' ZS).Countable := fun hc ↦ hZSunc ((mapsTo_image F ZS).countable_of_injOn
    (fun s hs s' hs' h ↦ hF.injOn (hZS hs).1 (hZS hs).2 (hZS hs').1 (hZS hs').2 h) hc)
  have hZT_a : IsAntichain (· ≤ ·) (F '' ZS) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hne
    have hss' : s ≠ s' := fun h ↦ hne (h ▸ rfl)
    exact ((hF.isTreeIncompatible_iff (hZS hs).1 (hZS hs).2 (hZS hs').1 (hZS hs').2).mp
      ⟨hZSa hs hs' hss', hZSa hs' hs hss'.symm⟩).1
  /- D4: thinning (Theorem Th). -/
  obtain ⟨XT, hXT, hXTunc, hXTbin⟩ :=
    hTh isATree_cohTree hE h0 hZT_sub hZT_len hZT_unc hZT_a
  set X1 := ZS ∩ F ⁻¹' XT with hX1_def
  have hX1img : F '' X1 = XT := by
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨s, hs, rfl⟩ := hXT hy
      exact ⟨s, ⟨hs, hy⟩, rfl⟩
  have hW : WSetting Ss cohTree.{u} E F X1 :=
    { iso := hF
      lower := hSs.isLowerSet
      club := hE
      bot_mem := h0
      sub := fun x hx ↦ (hZS hx.1).1
      len_mem := fun x hx ↦ (hZS hx.1).2
      antichain := hZSa.subset inter_subset_left
      bin := hX1img ▸ hXTbin }
  /- D5, D6: the coloring `K` of Lemma W and RelCAT(T). -/
  obtain ⟨Y, hYXT, hYunc, hYa, hYK⟩ := hRel (kW F X1) XT
    (kW_subset hW isATree_cohTree.isLowerSet) (hXT.trans hZT_sub) hXTunc
  /- D7: the map `g : Y → A`. -/
  have hpre : ∀ y ∈ Y, ∃ x ∈ X1, F x = y := fun y hy ↦ by
    have : y ∈ F '' X1 := hX1img ▸ hYXT hy
    exact this
  choose! xf hxfX1 hxfF using hpre
  have habove : ∀ x ∈ X1, ∃ a : A, x ≤ (lineNode ι EA a).node := by
    intro x hx
    obtain ⟨b, ⟨a, rfl⟩, hxb⟩ := nonempty_of_not_countable (hW.sub hx).2
    exact ⟨a, hxb⟩
  have : Nonempty A := ⟨ι.symm ⊥⟩
  choose! af haf using habove
  have hxne : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → xf y ≠ xf y' := fun y hy y' hy' hne h ↦
    hne (by rw [← hxfF y hy, ← hxfF y' hy', h])
  have key : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      (af (xf y) < af (xf y') ↔ toEndExtensionLex (xf y) < toEndExtensionLex (xf y')) := by
    intro y hy y' hy' hne
    have hinc := hW.incomp (hxfX1 y hy) (hxfX1 y' hy') (hxne y hy y' hy' hne)
    rw [← hmono.lt_iff_lt, toLexSet.lt_iff_lex]
    exact (lex_lt_iff_of_incomparable hinc (haf _ (hxfX1 y hy)) (haf _ (hxfX1 y' hy'))).symm
  have hagr : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      (Node.meet y y' ∈ kW F X1 ↔ Agr F (xf y) (xf y')) := by
    intro y hy y' hy' hne
    rw [← mem_kW_iff hW (hxfX1 y hy) (hxfX1 y' hy') (hxne y hy y' hy' hne), hxfF y hy,
      hxfF y' hy']
  have hmeet : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Node.meet y y' ∈ meets Y := fun y hy y' hy' hne ↦
    ⟨y, hy, y', hy', ⟨hYa hy hy' hne, hYa hy' hy hne.symm⟩, rfl⟩
  /- D8: minimality (GF6 Theorem M8) on `Y ⊆ C_T`. -/
  set Y' : Set (toLexSet cohTree.{u}) := {z | z.node ∈ Y} with hY'_def
  have hY'unc : Uncountable Y' := by
    refine ⟨fun hc ↦ hYunc ((Set.countable_coe_iff.mp hc).image toLexSet.node |>.mono ?_)⟩
    intro y hy
    exact ⟨toLexSet.mk y (hYXT.trans (hXT.trans hZT_sub) hy), hy, rfl⟩
  obtain ⟨h⟩ := mooreMinimality hMA _ isCountryman_cohTree Y' hY'unc
  have hne_of : ∀ z z' : Y', z ≠ z' → z.1.node ≠ z'.1.node := fun z z' hzz' h ↦
    hzz' (Subtype.ext (toLexSet.ext h))
  rcases hYK with hsub | hdisj
  · -- every pair agrees: `g : (Y, lex) ↪o A`
    have hg : StrictMono fun z : Y' ↦ af (xf z.1.node) := by
      intro z z' hzz'
      have hne := hne_of z z' hzz'.ne
      have hA' := (hagr _ z.2 _ z'.2 hne).mp (hsub (hmeet _ z.2 _ z'.2 hne))
      unfold Agr at hA'
      rw [key _ z.2 _ z'.2 hne, hA', hxfF _ z.2, hxfF _ z'.2]
      exact hzz'
    exact Or.inl ⟨h.trans (OrderEmbedding.ofStrictMono _ hg)⟩
  · -- every pair disagrees: `g : (Y, lex)ᵒᵈ ↪o A`
    have hg : StrictMono fun z : Y'ᵒᵈ ↦ af (xf (OrderDual.ofDual z).1.node) := by
      intro z z' hzz'
      have hlt : OrderDual.ofDual z' < OrderDual.ofDual z := hzz'
      have hne := hne_of _ _ hlt.ne'
      have hnA := fun hA' ↦ disjoint_left.mp hdisj (hmeet _ (OrderDual.ofDual z).2 _
        (OrderDual.ofDual z').2 hne) ((hagr _ (OrderDual.ofDual z).2 _ (OrderDual.ofDual z').2
          hne).mpr hA')
      unfold Agr at hnA
      rw [key _ (OrderDual.ofDual z).2 _ (OrderDual.ofDual z').2 hne]
      rw [hxfF _ (OrderDual.ofDual z).2, hxfF _ (OrderDual.ofDual z').2] at hnA
      have hlex : toEndExtensionLex (OrderDual.ofDual z').1.node <
          toEndExtensionLex (OrderDual.ofDual z).1.node := hlt
      by_contra hP
      exact hnA (iff_of_false hP (not_lt.mpr hlex.le))
    exact Or.inr ⟨h.dual.trans (OrderEmbedding.ofStrictMono _ hg)⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN
