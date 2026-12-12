/-
Unit M06 (Moore 2006 Props 5.8–5.11, gate G1b), Moore 2009 "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/Moore2006/PROGRESS.md`.
-/
module

public import MooreDev.Moore2006.Instance
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub

/-!
# Sanity check: T-models exist

The T-model interface of G1b (§1.4; `TModel`, `THull`) is not vacuous. For every tree `T` with
countable levels, every map `c` and all countable sets `A` of countable ordinals and `𝒵` of sets of
nodes, there is a `THull T c` whose ordinals contain `A` and whose sets contain `𝒵`
(`THull.exists_of_countable`). For an A-tree this gives T-models with arbitrarily large `δ` and with
any prescribed countably many sets of nodes in `P` (`TModel.exists_of_countable`), in particular for
`cohTree` and `cohSpec` (`nonempty_tModel_cohTree`).

The hull is the closure of `A ∪ 𝒵` under the witness functions `w0`–`w7` of G1b §5.3, joined
into one Skolem function `witness`, on the carrier `Obj = Omega1 ⊕ Node Bool ⊕ Set (Node Bool)`
(G1b only uses objects of rank `≤ 1`: ordinals, nodes and sets of nodes). The closure is
PaperLib's `Set.CountableSubset.skolemClosure`.

This file only checks the interface. The `THull` instances used downstream come from the carrier
unit B4Z, whose models are also closed under the witness functions of the other gates.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set Set.CountableSubset

namespace HullExists

/-- The carrier: countable ordinals, nodes, and sets of nodes. -/
abbrev Obj : Type u := Omega1.{u} ⊕ Node.{u} Bool ⊕ Set (Node.{u} Bool)

open Classical in
/-- `w5` of G1b §5.3: the common height of two distinct nodes of `↓Z`, if there are such nodes. -/
noncomputable def w5 (Z : Set (Node.{u} Bool)) : CountableSubset Obj.{u} :=
  if h : ∃ v ∈ lowerClosure Z, ∃ w ∈ lowerClosure Z, v ≠ w ∧ v.len = w.len then
    singleton (.inl h.choose.len)
  else ⊥

open Classical in
/-- `w6` of G1b §5.3: a bound for the heights of the nodes of `Z`, if there is one. -/
noncomputable def w6 (Z : Set (Node.{u} Bool)) : CountableSubset Obj.{u} :=
  if h : ∃ γ : Omega1.{u}, ∀ s ∈ Z, s.len < γ then singleton (.inl h.choose) else ⊥

open Classical in
/-- `w7` of G1b §5.3: the height of some node of `Z` above `v`, if there is one. -/
noncomputable def w7 (Z : Set (Node.{u} Bool)) (v : Node.{u} Bool) : CountableSubset Obj.{u} :=
  if h : ∃ s ∈ Z, v ≤ s then singleton (.inl h.choose.len) else ⊥

/-- The witness functions `w0`–`w7` of G1b §5.3, joined into one finitary Skolem function. -/
noncomputable def witness (T : Set (Node.{u} Bool)) (hT : ∀ α, (level T α).Countable)
    (c : Node.{u} Bool → ℕ) : List Obj.{u} → CountableSubset Obj.{u}
  | [] => singleton (.inl ⊥)
  | [.inl α] => ⟨.inl '' Iic (succ α) ∪ (fun v ↦ .inr (.inl v)) '' level T α,
      ((Omega1.countable_Iic _).image _).union ((hT α).image _)⟩
  | [.inr (.inl v)] => ⟨{.inl v.len, .inr (.inr (cone T v))},
      (countable_singleton _).insert _⟩
  | [.inr (.inr Z)] => w5 Z ⊔ w6 Z
  | [.inr (.inr Z), .inl ξ] => singleton (.inr (.inr (Node.flip ξ '' Z)))
  | [.inr (.inr Z₀), .inr (.inr Z₁)] => ⟨range fun n ↦ .inr (.inr (meetSpec c Z₀ Z₁ n)),
      countable_range _⟩
  | [.inr (.inr Z), .inr (.inl v)] => w7 Z v
  | _ => ⊥

variable {T : Set (Node.{u} Bool)} {hT : ∀ α, (level T α).Countable} {c : Node.{u} Bool → ℕ}
  {S : CountableSubset Obj.{u}}

/-- Membership transfer from a closed set: if all entries of `l` lie in `S`, so does `witness l`. -/
theorem witness_le (hS : S ∈ skolemClosedSet (witness T hT c)) {l : List Obj.{u}}
    (hl : ∀ x ∈ l, x ∈ S) : witness T hT c l ≤ S :=
  hS l hl

end HullExists

open HullExists in
/-- **Sanity check of G1b Lemma 0's interface**: hulls exist. For every tree `T` with countable
levels, every `c`, and all countable `A ⊆ ω₁` and countable families `𝒵` of sets of nodes, the
closure of `A ∪ 𝒵` under the witness functions `w0`–`w7` (G1b §5.3) is a `THull T c` containing
`A` and `𝒵`. -/
theorem THull.exists_of_countable {T : Set (Node.{u} Bool)} (hT : ∀ α, (level T α).Countable)
    (c : Node.{u} Bool → ℕ) {A : Set Omega1.{u}} (hA : A.Countable)
    {𝒵 : Set (Set (Node.{u} Bool))} (h𝒵 : 𝒵.Countable) :
    ∃ H : THull T c, A ⊆ H.ords ∧ 𝒵 ⊆ H.sets := by
  let seed : CountableSubset Obj.{u} :=
    ⟨Sum.inl '' A ∪ (fun Z ↦ .inr (.inr Z)) '' 𝒵, (hA.image _).union (h𝒵.image _)⟩
  let S := skolemClosure (witness T hT c) seed
  have hS : S ∈ skolemClosedSet (witness T hT c) := skolemClosure_mem_skolemClosedSet _ _
  have hseed : seed ≤ S := le_skolemClosure _ _
  have h1 : ∀ {x y : Obj.{u}}, x ∈ S → y ∈ witness T hT c [x] → y ∈ S := fun hx hy ↦
    witness_le hS (fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hx) hy
  have h2 : ∀ {x x' y : Obj.{u}}, x ∈ S → x' ∈ S → y ∈ witness T hT c [x, x'] → y ∈ S :=
    fun hx hx' hy ↦ witness_le hS (fun z hz ↦ by
      rcases List.mem_pair.mp hz with rfl | rfl
      · exact hx
      · exact hx') hy
  refine ⟨{
    ords := {α | Sum.inl α ∈ S}
    nodes := {v | Sum.inr (Sum.inl v) ∈ S}
    sets := {Z | Sum.inr (Sum.inr Z) ∈ S}
    ords_lower := fun α hα β hβ ↦ h1 (y := .inl β) hα
      (mem_union_left _ (mem_image_of_mem _ (mem_Iic.mpr (hβ.le.trans (le_succ α)))))
    succ_mem_ords := fun α hα ↦ h1 (y := .inl (succ α)) hα
      (mem_union_left _ (mem_image_of_mem _ (mem_Iic.mpr le_rfl)))
    bot_mem_ords := witness_le hS (l := []) (by simp)
      (CountableSubset.mem_singleton_iff.mpr rfl)
    exists_notMem_ords := by
      by_contra! hall
      exact Omega1.not_countable_univ
        (((countable_coe S).preimage Sum.inl_injective).mono fun α _ ↦ hall α)
    level_subset := fun α hα v hv ↦ h1 (y := .inr (.inl v)) hα
      (mem_union_right _ (mem_image_of_mem _ hv))
    len_mem_ords := fun v hv _ ↦ h1 (y := .inl v.len) hv (mem_insert _ _)
    cone_mem := fun v hv _ ↦ h1 (y := .inr (.inr (cone T v))) hv
      (mem_insert_of_mem _ (mem_singleton _))
    flip_mem := fun Z hZ _ ξ hξ ↦ h2 (y := .inr (.inr (Node.flip ξ '' Z))) hZ hξ
      (CountableSubset.mem_singleton_iff.mpr rfl)
    meetSpec_mem := fun Z₀ hZ₀ Z₁ hZ₁ _ _ n ↦ h2 (y := .inr (.inr (meetSpec c Z₀ Z₁ n))) hZ₀ hZ₁
      (mem_range_self n)
    split_refl := fun Z hZ _ hex ↦ by
      obtain ⟨hv, w, hw, hne, hlen⟩ := hex.choose_spec
      refine ⟨hex.choose, hv, w, hw, hne, hlen, h1 (y := .inl hex.choose.len) hZ ?_⟩
      change _ ∈ w5 Z ⊔ w6 Z
      rw [mem_sup_iff, w5, dite_eq_left hex]
      exact Or.inl (CountableSubset.mem_singleton_iff.mpr rfl)
    bound_refl := fun Z hZ _ hex ↦ by
      refine ⟨hex.choose, h1 (y := .inl hex.choose) hZ ?_, hex.choose_spec⟩
      change _ ∈ w5 Z ⊔ w6 Z
      rw [mem_sup_iff, w6, dite_eq_left hex]
      exact Or.inr (CountableSubset.mem_singleton_iff.mpr rfl)
    above_refl := fun Z hZ _ v hv hex ↦ by
      obtain ⟨hs, hvs⟩ := hex.choose_spec
      refine ⟨hex.choose, hs, h2 (y := .inl hex.choose.len) hZ hv ?_, hvs⟩
      change _ ∈ w7 Z v
      rw [w7, dite_eq_left hex]
      exact CountableSubset.mem_singleton_iff.mpr rfl },
    fun α hα ↦ hseed (mem_union_left _ (mem_image_of_mem _ hα)),
    fun Z hZ ↦ hseed (mem_union_right _ (mem_image_of_mem _ hZ))⟩

/-- **Sanity check: T-models exist** (G1b §1.4, Lemma 0). For every A-tree `T` and every `c`, there
are T-models for `c` with `δ` above any countably many prescribed ordinals and with any countably
many prescribed sets of nodes in `P`. -/
theorem TModel.exists_of_countable {T : Set (Node.{u} Bool)} (hT : IsATree T)
    (c : Node.{u} Bool → ℕ) {A : Set Omega1.{u}} (hA : A.Countable)
    {𝒵 : Set (Set (Node.{u} Bool))} (h𝒵 : 𝒵.Countable) :
    ∃ M : TModel T c, (∀ α ∈ A, α < M.δ) ∧ 𝒵 ⊆ M.sets := by
  obtain ⟨H, hAH, h𝒵H⟩ := THull.exists_of_countable hT.countable_level c hA h𝒵
  exact ⟨H.toTModel hT, fun α hα ↦ H.mem_ords_iff.mp (hAH hα), h𝒵H⟩

/-- T-models exist for every A-tree `T` and every `c`. -/
theorem nonempty_tModel {T : Set (Node.{u} Bool)} (hT : IsATree T) (c : Node.{u} Bool → ℕ) :
    Nonempty (TModel T c) :=
  let ⟨M, _⟩ := TModel.exists_of_countable hT c countable_empty countable_empty
  ⟨M⟩

/-- T-models for `cohTree` and `cohSpec` exist (in ZFC; `cohSpec` is specializing under PFA,
`isSpecializing_cohSpec`). -/
theorem nonempty_tModel_cohTree : Nonempty (TModel cohTree.{u} cohSpec.{u}) :=
  nonempty_tModel isATree_cohTree cohSpec

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
