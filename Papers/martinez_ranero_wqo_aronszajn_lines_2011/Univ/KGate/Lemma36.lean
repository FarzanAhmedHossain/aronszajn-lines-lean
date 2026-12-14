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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.Carrier

/-!
# K-gate, part 4: Lemma K2.2 ([KLMV] Lemma 3.6, carrier form) and Corollary K2.3 (K §3.5, §3.6)

* Tree facts (T1) `countable_setOf_len_le` and (T4) `trunc_mem_level` (K §3.1); (T3) is
  `IsATree.nonempty_level` (shared `DefsTree`).
* For `H : Set (Node β) → ω₁`: `sTree T F H = S_H`, `wit F H s = Wit_H(s)` and `htBound S = bd(S)`
  (K §1.7).
* **Lemma K2.2** `lemma36`: if `M` satisfies (M-a) `c(S_H) ∈ M`, (M-b) `c(S) ∈ M ∧ α < bd(S) →
  o(α) ∈ M` and (M-c) `o(α) ∈ M ∧ s ∈ T_α → c(Wit_H(s)) ∈ M`, then `Perp(M)` or some `A ∈ F` has
  `c(A) ∈ M`, `H(A) < gap(M)` and `t_M ↾ H(A) ∈ A`. The three elementarity steps of [KLMV]
  (proof of Lemma 3.6) are replaced by (M-a)–(M-c).
* **Corollary K2.3** `lemma36_image`: the image form with `H := gap ∘ Q`.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate

open Order Set Set.CountableSubset

variable {β : Type}

/-! ### Tree facts (K §3.1) -/

/-- (T1) (K §3.1): `T_{≤α}` is countable if every level is. -/
theorem countable_setOf_len_le {T : Set (Node.{u} β)} (hT : ∀ α, (level T α).Countable)
    (α : Omega1.{u}) : {t ∈ T | t.len ≤ α}.Countable := by
  refine (countable_setOf_len_lt hT (Order.succ α)).mono ?_
  rintro t ⟨htT, hle⟩
  exact ⟨htT, Order.lt_succ_of_le hle⟩

/-- (T4) (K §3.1): if `t ∈ T`, `T` is a lower set and `γ ≤ len t`, then `t ↾ γ ∈ T_γ`. -/
theorem trunc_mem_level {T : Set (Node.{u} β)} (hT : IsLowerSet T) {t : Node.{u} β} (ht : t ∈ T)
    {γ : Omega1.{u}} (hγ : γ ≤ t.len) : t.trunc γ ∈ level T γ :=
  ⟨hT (Node.trunc_le t γ) ht, Node.len_trunc_of_le hγ⟩

/-! ### `S_H`, `Wit_H`, `bd` (K §1.7, §5.2) -/

variable (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β)))

/-- `S_H := {s ∈ T : ¬∃ A ∈ F (H(A) < len s ∧ s ↾ H(A) ∈ A)}` (K §1.7). -/
def sTree (H : Set (Node.{u} β) → Omega1.{u}) : Set (Node.{u} β) :=
  {s ∈ T | ¬ ∃ A ∈ F, H A < s.len ∧ s.trunc (H A) ∈ A}

/-- `Wit_H(s)`: some `A ∈ F` with `H(A) = len s` and `s ∈ A` if one exists, and `∅` otherwise
(K §1.7). -/
noncomputable def wit (H : Set (Node.{u} β) → Omega1.{u}) (s : Node.{u} β) : Set (Node.{u} β) :=
  open Classical in if h : ∃ A ∈ F, H A = s.len ∧ s ∈ A then h.choose else ∅

/-- `bd(S)`: an ordinal `> len s` for every `s ∈ S` if `S` is countable, and `0` otherwise
(K §1.7). -/
noncomputable def htBound (S : Set (Node.{u} β)) : Omega1.{u} :=
  open Classical in
  if h : S.Countable then
    (Omega1.exists_gt_of_countable (h.image fun s : Node.{u} β ↦ s.len)).choose
  else ⊥

variable {T F}

theorem len_lt_htBound {S : Set (Node.{u} β)} (hS : S.Countable) {s : Node.{u} β} (hs : s ∈ S) :
    s.len < htBound S := by
  simp only [htBound, hS, ↓reduceDIte]
  exact (Omega1.exists_gt_of_countable (hS.image fun s : Node.{u} β ↦ s.len)).choose_spec _
    (mem_image_of_mem _ hs)

theorem wit_spec {H : Set (Node.{u} β) → Omega1.{u}} {s : Node.{u} β}
    (h : ∃ A ∈ F, H A = s.len ∧ s ∈ A) :
    wit F H s ∈ F ∧ H (wit F H s) = s.len ∧ s ∈ wit F H s := by
  simp only [wit, h, ↓reduceDIte]
  exact h.choose_spec

/-- K2.2 Step 1 (K §3.5): `S_H` is a lower set. -/
theorem isLowerSet_sTree (hT : IsLowerSet T) (H : Set (Node.{u} β) → Omega1.{u}) :
    IsLowerSet (sTree T F H) := by
  rintro s s' hs's ⟨hsT, hs⟩
  refine ⟨hT hs's hsT, fun ⟨A, hA, hlt, hmem⟩ ↦ hs ⟨A, hA, ?_, ?_⟩⟩
  · exact hlt.trans_le (Node.len_le_of_le hs's)
  · rwa [← Node.trunc_eq_trunc_of_le hs's hlt.le]

/-- K2.2 Step 2 (K §3.5): if `S_H` is uncountable, then `S_H ∈ F^⊥`. Here the bound `H(V)` replaces
[KLMV]'s elementarity step (proof of Lemma 3.6). -/
theorem sTree_mem_perp (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A)
    (H : Set (Node.{u} β) → Omega1.{u}) (hS : ¬ (sTree T F H).Countable) :
    sTree T F H ∈ perp T F := by
  refine ⟨⟨fun s hs ↦ hs.1, isLowerSet_sTree hT.isLowerSet H, hS⟩, fun V hV ↦ ?_⟩
  refine (countable_setOf_len_le hT.countable_level (H V)).mono ?_
  rintro s ⟨⟨hsT, hs⟩, hsV⟩
  refine ⟨hsT, not_lt.mp fun hlt ↦ hs ⟨V, hV, hlt, hFl V hV (Node.trunc_le s (H V)) hsV⟩⟩

variable {τ : Omega1.{u} → ℕ → Node.{u} β} {i : ℕ}

/-- **Lemma K2.2** ([KLMV] Lemma 3.6, carrier form; K §1.7, §3.5). Let `T` be an A-tree, `F` a
family of lower sets, `τ` a level enumeration, `H : Set (Node β) → ω₁` arbitrary, and let `M`
satisfy (M-a) `ha`, (M-b) `hb`, (M-c) `hc`. Then `Perp(M)`, or some `A ∈ F` has `c(A) ∈ M`,
`H(A) < gap(M)` and `t_M ↾ H(A) ∈ A`. -/
theorem lemma36 (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A) (hτ : IsLevelEnum T τ)
    (H : Set (Node.{u} β) → Omega1.{u}) (M : CountableSubset (KX.{u} β))
    (ha : (Sum.inr (sTree T F H) : KX.{u} β) ∈ M)
    (hb : ∀ S, (Sum.inr S : KX.{u} β) ∈ M → ∀ α < htBound S, (Sum.inl α : KX.{u} β) ∈ M)
    (hc : ∀ α, (Sum.inl α : KX.{u} β) ∈ M → ∀ s ∈ T, s.len = α →
      (Sum.inr (wit F H s) : KX.{u} β) ∈ M) :
    Perp T F τ i M ∨ ∃ A ∈ F, (Sum.inr A : KX.{u} β) ∈ M ∧ H A < gap M ∧
      (τ (gap M) i).trunc (H A) ∈ A := by
  set δ := gap M with hδ
  set t := τ δ i with ht
  have htT : t ∈ T := (hτ.1 δ i).1
  have htlen : t.len = δ := (hτ.1 δ i).2
  by_cases htS : t ∈ sTree T F H
  · -- Step 3: `t ∈ S_H` gives `Perp(M)`.
    left
    have hunc : ¬ (sTree T F H).Countable := by
      intro hcount
      have hlt : t.len < htBound (sTree T F H) := len_lt_htBound hcount htS
      rw [htlen] at hlt
      exact inl_gap_notMem M (hb _ ha δ hlt)
    exact ⟨sTree T F H, sTree_mem_perp hT hFl H hunc, ha, htS⟩
  · -- Step 4: `t ∉ S_H` gives the second alternative.
    right
    have hex : ∃ A ∈ F, H A < t.len ∧ t.trunc (H A) ∈ A := by
      by_contra hno
      exact htS ⟨htT, hno⟩
    obtain ⟨A, hA, hlt, hmem⟩ := hex
    set α := H A with hα
    have hαδ : α < δ := htlen ▸ hlt
    have hαM : (Sum.inl α : KX.{u} β) ∈ M := inl_mem_of_lt_gap hαδ
    set s := t.trunc α with hs
    have hsT : s ∈ T := hT.isLowerSet (Node.trunc_le t α) htT
    have hslen : s.len = α := Node.len_trunc_of_le hlt.le
    have hwitM := hc α hαM s hsT hslen
    obtain ⟨hA'F, hA'H, hsA'⟩ := wit_spec (F := F) (H := H) (s := s) ⟨A, hA, hslen.symm, hmem⟩
    refine ⟨wit F H s, hA'F, hwitM, ?_, ?_⟩
    · rw [hA'H, hslen]
      exact hαδ
    · rw [hA'H, hslen]
      exact hsA'

/-- **Corollary K2.3** (image form; K §1.7, §3.6). Let `Q : Set (Node β) → [X]^{≤ω}` and let `M`
satisfy (M-a)–(M-c) for `H := gap ∘ Q` and `¬Perp(M)`. Then some `A ∈ F` with `c(A) ∈ M` witnesses
`P' ∈ Σ^i(M)` for every `P'` with `c(A) ∈ P' ⊆ Q(A)`. The paper's hypothesis `c(A) ∈ Q(A)` is not
needed for this conclusion; it only makes the interval `[{c(A)}, Q(A)]` nonempty
(`lemma36_image_mem`). -/
theorem lemma36_image (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A) (hτ : IsLevelEnum T τ)
    (Q : Set (Node.{u} β) → CountableSubset (KX.{u} β)) (M : CountableSubset (KX.{u} β))
    (ha : (Sum.inr (sTree T F (fun A ↦ gap (Q A))) : KX.{u} β) ∈ M)
    (hb : ∀ S, (Sum.inr S : KX.{u} β) ∈ M → ∀ α < htBound S, (Sum.inl α : KX.{u} β) ∈ M)
    (hc : ∀ α, (Sum.inl α : KX.{u} β) ∈ M → ∀ s ∈ T, s.len = α →
      (Sum.inr (wit F (fun A ↦ gap (Q A)) s) : KX.{u} β) ∈ M)
    (hnp : ¬ Perp T F τ i M) :
    ∃ A ∈ F, (Sum.inr A : KX.{u} β) ∈ M ∧
      ∀ P' : CountableSubset (KX.{u} β), (Sum.inr A : KX.{u} β) ∈ P' → P' ≤ Q A →
        P' ∈ SigmaK T F τ i M := by
  rcases lemma36 (i := i) hT hFl hτ (fun A ↦ gap (Q A)) M ha hb hc with hP | ⟨A, hA, hAM, -, hw⟩
  · exact (hnp hP).elim
  · exact ⟨A, hA, hAM, fun P' hAP' hP' ↦ sigmaK_of_witness hFl hA hAP' hP' hw⟩

/-- Corollary K2.3, "in particular" (K §1.7): with `c(A) ∈ Q(A)` for every `A`, the witness `A`
gives `Q(A) ∈ Σ^i(M)`, i.e. `[{c(A)}, Q(A)] ⊆ Σ^i(M)` is nonempty. -/
theorem lemma36_image_mem (hT : IsATree T) (hFl : ∀ A ∈ F, IsLowerSet A) (hτ : IsLevelEnum T τ)
    (Q : Set (Node.{u} β) → CountableSubset (KX.{u} β))
    (hQ : ∀ A, (Sum.inr A : KX.{u} β) ∈ Q A) (M : CountableSubset (KX.{u} β))
    (ha : (Sum.inr (sTree T F (fun A ↦ gap (Q A))) : KX.{u} β) ∈ M)
    (hb : ∀ S, (Sum.inr S : KX.{u} β) ∈ M → ∀ α < htBound S, (Sum.inl α : KX.{u} β) ∈ M)
    (hc : ∀ α, (Sum.inl α : KX.{u} β) ∈ M → ∀ s ∈ T, s.len = α →
      (Sum.inr (wit F (fun A ↦ gap (Q A)) s) : KX.{u} β) ∈ M)
    (hnp : ¬ Perp T F τ i M) :
    ∃ A ∈ F, (Sum.inr A : KX.{u} β) ∈ M ∧ Q A ∈ SigmaK T F τ i M := by
  obtain ⟨A, hA, hAM, hall⟩ := lemma36_image hT hFl hτ Q M ha hb hc hnp
  exact ⟨A, hA, hAM, hall (Q A) (hQ A) le_rfl⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate
