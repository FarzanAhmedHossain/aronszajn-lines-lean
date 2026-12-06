import AronszajnLines.Setup
import AronszajnLines.SumTools
import AronszajnLines.Hierarchy

/-!
# The lines `D^±_α` and [MR] Lemma 4.7 (milestone M5)

Throughout, `C` satisfies the abstract hypotheses `HypC C` (`Setup.lean`), which follow from
`MRHyp C` (`MRHyp.hypC`). The base lines are `Bse C true = C` and `Bse C false = C*`; we write
`D^+_α = DD C α true` and `D^-_α = DD C α false`.

## Definition of `D^±_α` (deviation from [MR], justified)

[MR] defines `D^+_0 = C`, `D^-_0 = C*`, `D^+_{β+1} = C × D^-_β`, `D^-_{β+1} = C* × D^+_β`, and at
limits `D^+_α = ∑_{x∈C} A_x` with `A_x = D^+_{α_j}` for a cofinal sequence `(α_j)` such that each
`{x | A_x = D^+_{α_j}}` is dense in `C` (the existence of such a dense partition of `C` into
`cf(α)`-many pieces, and the use of Fact 3.9, are left implicit). We use one uniform definition:

  `D^σ_α = ∑_{m ∈ B×(B×ℕ)} P_α(λ(m))`,  `B = C` for `σ = +`, `B = C*` for `σ = -`,

where the *labels* are `Lab α = {⋆} ∪ ({+,-} × α)`, the pieces are `P_α(⋆) = 1`,
`P_α(σ', ξ) = D^{σ'}_ξ`, and the labelling `λ(b, (b', n)) = g(s(b'), n)` uses an injection
`s : B → ω₁` and a map `g : ω₁ × ℕ → Lab α` in which every label occurs in every late enough
column (`EventuallySurj`; exists since `|α| ≤ ℵ₁`, i.e. `α < ω₂`). Consequences:

* every block `{b} × (B × ℕ)` carries every label (`block_hit`), which gives the universality of
  `D^σ_α` for `B`-indexed sums of lines of rank `< α`, and Lemma 4.7(1), (2);
* every **uncountable convex** subset of the index `B × (B × ℕ)` carries every label
  (`convex_hit`), which is what the incomparability of `D^+_α` and `D^-_α` needs (this is our
  substitute for [MR]'s dense partitions).

Up to `≡` this agrees with [MR] at `0` and at successors (`D^+_{β+1} ≡ C × D^-_β`,
`DD_succ_equi`). At limits our `D^σ_α` is the `⪯`-least upper bound of the `B`-indexed sums of
lines of rank `< α` (`emb_DD_of_sum`); that [MR]'s limit construction also has this property
(and hence agrees with ours up to `≡`) is plausible but **not formalized** (and not needed).

That `D^±_α` are A-lines ([MR]: "two incomparable A-lines of rank `α`") is proved in
`LvlALine.lean` (`DD_isAronszajnLine`).

## Lemma 4.7, repaired

For `α < ω₂` (`α.card ≤ ℵ₁`), `Good C α` holds (`good`): `D^±_α ∈ 𝒜^α`; every `A ∈ 𝒜^α` is
`≡ D^+_α`, or `≡ D^-_α`, or is `⪯` a countable sum of lines of rank `< α` (`CS`); lines of the
last kind are **strictly** below both `D^+_α` and `D^-_α` (`lemma47_three`; [MR] states strict
`≺` but proves only `⪯`); `D^+_α`, `D^-_α` are incomparable; and every line of rank exactly `α`
contains `D^±_ξ` for all `ξ < α` (hence every line of smaller rank: `emb_of_rank_lt`).
-/

universe u

namespace AronszajnLines

open LOEmb Cardinal Ordinal OrderDual

instance : Nonempty Omega1.{u} := by
  by_contra h
  exact omega1_not_countable (by rw [not_nonempty_iff] at h; infer_instance)

/-! ### Consequences of `IsBase` -/

namespace IsBase

variable {B : Type u} [LinearOrder B] (hB : IsBase B)
include hB

theorem lex_nat : Emb (B ×ₗ ℕ) B := (emb_lex (Emb.refl B) hB.nat).trans hB.square

theorem idx : Emb (B ×ₗ (B ×ₗ ℕ)) B := (emb_lex (Emb.refl B) hB.lex_nat).trans hB.square

theorem lex_bool : Emb (B ×ₗ Bool) B := by
  refine (emb_lex (Emb.refl B) (Emb.ofStrictMono (fun b : Bool => cond b 1 0) ?_)).trans
    hB.lex_nat
  intro a b hab
  cases a <;> cases b <;> first | exact absurd hab (by decide) | simp

/-- `B × (B × Y) ⪯ B × Y`. -/
theorem lex_lex {Y : Type*} [LinearOrder Y] : Emb (B ×ₗ (B ×ₗ Y)) (B ×ₗ Y) := by
  obtain ⟨φ⟩ := hB.square
  refine Emb.ofStrictMono (fun p => toLex (φ (toLex ((ofLex p).1, (ofLex (ofLex p).2).1)),
    (ofLex (ofLex p).2).2)) ?_
  rintro ⟨b, ⟨c, y⟩⟩ ⟨b', ⟨c', y'⟩⟩ h
  rcases lex_lt_iff.mp h with h1 | ⟨rfl, h2⟩
  · exact lex_lt_iff.mpr (Or.inl (φ.strictMono (lex_lt_iff.mpr (Or.inl h1))))
  · have h3 : toLex (c, y) < toLex (c', y') := h2
    rcases lex_lt_iff.mp h3 with h4 | ⟨rfl, h5⟩
    · exact lex_lt_iff.mpr (Or.inl (φ.strictMono (lex_lt_iff.mpr (Or.inr ⟨rfl, h4⟩))))
    · exact lex_lt_iff.mpr (Or.inr ⟨rfl, h5⟩)

omit hB in
theorem real_of_emb {I : Type u} [LinearOrder I] (hreal : ∀ S : Set B, Emb S ℝ → S.Countable)
    (f : I ↪o B) : ∀ S : Set I, Emb S ℝ → S.Countable := by
  intro S ⟨g⟩
  have hT : (f '' S).Countable := by
    refine hreal _ (Emb.ofStrictMono (fun t : f '' S => g ⟨Classical.choose t.2,
      (Classical.choose_spec t.2).1⟩) fun t t' htt' => g.strictMono ?_)
    show Classical.choose t.2 < Classical.choose t'.2
    have h1 := (Classical.choose_spec t.2).2
    have h2 := (Classical.choose_spec t'.2).2
    rw [← f.lt_iff_lt, h1, h2]
    exact htt'
  exact (hT.preimage f.injective).mono (Set.subset_preimage_image f S)

theorem real' {I : Type u} [LinearOrder I] (h : Emb I B) : ∀ S : Set I, Emb S ℝ → S.Countable :=
  real_of_emb hB.real h.some

theorem not_emb_omega1' {I : Type u} [LinearOrder I] (h : Emb I B) : ¬ Emb Omega1.{u} I :=
  fun h' => hB.not_emb_omega1 (h'.trans h)

theorem not_emb_omega1_dual' {I : Type u} [LinearOrder I] (h : Emb I B) :
    ¬ Emb (Omega1.{u})ᵒᵈ I :=
  fun h' => hB.not_emb_omega1_dual (h'.trans h)

/-- Minimality, for uncountable subsets of an order embeddable into `B`. -/
theorem minimal_set {I : Type u} [LinearOrder I] (h : Emb I B) (Z : Set I) (hZ : ¬ Z.Countable) :
    Emb B Z :=
  hB.minimal Z (by rwa [Set.countable_coe_iff]) (Emb.trans ⟨OrderEmbedding.subtype (· ∈ Z)⟩ h)

theorem idx_uncountable : ¬ Countable (B ×ₗ (B ×ₗ ℕ)) := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_injective_nat
  exact hB.uncountable ⟨fun b => f (toLex (b, toLex (b, 0))), fun a b hab => by
    have := hf hab
    exact congrArg (fun p => (ofLex p).1) this⟩

end IsBase

/-! ### The two base lines `C` and `C*` -/

/-- `Bse C true = C`, `Bse C false = C*`. -/
def Bse (C : Type u) [LinearOrder C] (b : Bool) : LinOrd.{u} :=
  cond b (LinOrd.of C) (LinOrd.of Cᵒᵈ)

variable {C : Type u} [LinearOrder C]

theorem HypC.isBase (h : HypC C) : ∀ b, IsBase (Bse C b)
  | true => h.base
  | false => h.base_dual

theorem HypC.not_emb_bse (h : HypC C) : ∀ b, ¬ Emb (Bse C b) (Bse C !b)
  | true => h.not_emb_dual
  | false => h.not_dual_emb

theorem emb_C_or_dual_iff {I : Type u} [LinearOrder I] :
    (Emb I C ∨ Emb I Cᵒᵈ) ↔ ∃ b, Emb I (Bse C b) :=
  ⟨fun h => h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩,
    fun ⟨b, h⟩ => by cases b; exacts [Or.inr h, Or.inl h]⟩

instance (b : Bool) [Nonempty C] : Nonempty (Bse C b) := by
  cases b
  · exact inferInstanceAs (Nonempty Cᵒᵈ)
  · exact inferInstanceAs (Nonempty C)

/-! ### Labels -/

/-- The labels at level `α`: `none` (the one-point line) or `some (σ, ξ)` (the line `D^σ_ξ`,
`ξ < α`). -/
abbrev Lab (α : Ordinal.{u}) : Type u := Option (Bool × α.ToType)

/-- The ordinal `< α` coded by `x : α.ToType`. -/
noncomputable def ordOf {α : Ordinal.{u}} (x : α.ToType) : Ordinal.{u} := (ToType.mk.symm x).1

theorem ordOf_lt {α : Ordinal.{u}} (x : α.ToType) : ordOf x < α := (ToType.mk.symm x).2

/-- The code of `ξ < α` in `α.ToType`. -/
noncomputable def toLab {α : Ordinal.{u}} (ξ : Ordinal.{u}) (h : ξ < α) : α.ToType :=
  ToType.mk ⟨ξ, h⟩

@[simp] theorem ordOf_toLab {α ξ : Ordinal.{u}} (h : ξ < α) : ordOf (toLab ξ h) = ξ := by
  simp [ordOf, toLab]

theorem mk_lab_le {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) : #(Lab α) ≤ ℵ₁ := by
  rw [mk_option, mk_prod, mk_toType, Cardinal.lift_uzero]
  have h2 : lift.{u} #Bool ≤ ℵ₁ :=
    (lift_lt_aleph0.mpr (lt_aleph0_of_finite Bool)).le.trans aleph0_lt_aleph_one.le
  calc _ ≤ max (max (lift.{u} #Bool * α.card) 1) ℵ₀ := add_le_max _ _
    _ ≤ ℵ₁ := by
      refine max_le (max_le ((mul_le_max _ _).trans (max_le (max_le h2 hα)
        aleph0_lt_aleph_one.le)) (one_le_aleph0.trans aleph0_lt_aleph_one.le)) aleph0_lt_aleph_one.le

theorem exists_eventuallySurj {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) :
    ∃ g : Omega1.{u} × ℕ → Lab α, EventuallySurj g := by
  have hmk : #(Lab α) ≤ #Omega1.{u} := by
    rw [mk_toType, card_omega]; exact mk_lab_le hα
  obtain ⟨j⟩ := hmk
  let r : Omega1.{u} → Lab α := Function.invFun j
  have hr : Function.Surjective r := Function.invFun_surjective j.injective
  have hIic : ∀ ν : Omega1.{u}, (Set.Iic ν).Countable := fun ν => by
    rw [← Set.Iio_union_right]
    exact (omega1_countable_Iio ν).union (Set.countable_singleton ν)
  choose e he using fun ν : Omega1.{u} => (hIic ν).exists_eq_range Set.nonempty_Iic
  refine ⟨fun p => r (e p.1 p.2), fun k => ?_⟩
  obtain ⟨ν₀, rfl⟩ := hr k
  refine ⟨ν₀, fun ν hν => ?_⟩
  have : ν₀ ∈ Set.range (e ν) := he ν ▸ hν
  obtain ⟨n, hn⟩ := this
  exact ⟨n, by simp [hn]⟩

open Classical in
/-- The labelling `ω₁ × ℕ → Lab α` used to define `D^±_α` (chosen; `EventuallySurj` for
`α < ω₂`). -/
noncomputable def gLab (α : Ordinal.{u}) : Omega1.{u} × ℕ → Lab α :=
  if h : ∃ g : Omega1.{u} × ℕ → Lab α, EventuallySurj g then h.choose else fun _ => none

theorem gLab_spec {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) : EventuallySurj (gLab α) := by
  have h := exists_eventuallySurj hα
  simp only [gLab, h, ↓reduceDIte]
  exact h.choose_spec

open Classical in
/-- A chosen injection `B → ω₁` (when one exists). -/
noncomputable def sInj (B : Type u) : B → Omega1.{u} :=
  if h : ∃ s : B → Omega1.{u}, Function.Injective s then h.choose
  else fun _ => Classical.arbitrary _

theorem sInj_injective {B : Type u} [LinearOrder B] (hB : IsBase B) :
    Function.Injective (sInj B) := by
  simp only [sInj, hB.inj, ↓reduceDIte]
  exact hB.inj.choose_spec

/-! ### The lines `D^±_α` -/

/-- The pieces at level `α`, given the lines `D^±_ξ` for `ξ < α`. -/
noncomputable def piece (α : Ordinal.{u}) (IH : ∀ ξ < α, Bool → LinOrd.{u}) :
    Lab α → LinOrd.{u}
  | none => LinOrd.of PUnit.{u+1}
  | some (b, x) => IH (ordOf x) (ordOf_lt x) b

/-- The index set `B × (B × ℕ)` of `D^σ_α`. -/
abbrev Idx (C : Type u) [LinearOrder C] (b : Bool) : Type u := (Bse C b) ×ₗ ((Bse C b) ×ₗ ℕ)

/-- The label of an index. -/
noncomputable def labD (C : Type u) [LinearOrder C] (α : Ordinal.{u}) (b : Bool) :
    Idx C b → Lab α :=
  lab (sInj (Bse C b)) (gLab α)

/-- One step of the recursion. -/
noncomputable def Dbody (C : Type u) [LinearOrder C] (α : Ordinal.{u})
    (IH : ∀ ξ < α, Bool → LinOrd.{u}) (b : Bool) : LinOrd.{u} :=
  LinOrd.of (Σₗ m : Idx C b, piece α IH (labD C α b m))

/-- **The lines `D^+_α = DD C α true` and `D^-_α = DD C α false`** (see the module docstring). -/
noncomputable def DD (C : Type u) [LinearOrder C] : Ordinal.{u} → Bool → LinOrd.{u} :=
  fun α => WellFounded.fix (C := fun _ => Bool → LinOrd.{u}) wellFounded_lt
    (fun α IH => Dbody C α IH) α

/-- The pieces of `D^±_α`. -/
noncomputable def P (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Lab α → LinOrd.{u} :=
  piece α (fun ξ _ => DD C ξ)

theorem DD_eq (α : Ordinal.{u}) (b : Bool) :
    DD C α b = LinOrd.of (Σₗ m : Idx C b, P C α (labD C α b m)) := by
  unfold DD
  rw [WellFounded.fix_eq]
  rfl

@[simp] theorem P_none (α : Ordinal.{u}) : P C α none = LinOrd.of PUnit.{u+1} := rfl

@[simp] theorem P_some (α : Ordinal.{u}) (b : Bool) (x : α.ToType) :
    P C α (some (b, x)) = DD C (ordOf x) b := rfl

theorem P_toLab {α ξ : Ordinal.{u}} (h : ξ < α) (b : Bool) :
    P C α (some (b, toLab ξ h)) = DD C ξ b := by
  rw [P_some, ordOf_toLab]

/-! ### Generic properties of `D^±_α` (no induction hypothesis needed) -/

section Generic

variable {α : Ordinal.{u}}

theorem DD_equi (b : Bool) :
    Equi (DD C α b) (Σₗ m : Idx C b, P C α (labD C α b m)) := by
  rw [DD_eq]

theorem not_emb_punit_of_not_countable {X : Type*} [LinearOrder X] (h : ¬ Countable X) :
    ¬ Emb X PUnit.{v+1} := fun ⟨f⟩ =>
  h (Function.Injective.countable (f := f) f.injective)

theorem labD_hit (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) (c : Bse C b) (k : Lab α) :
    ∃ x : (Bse C b) ×ₗ ℕ, labD C α b (toLex (c, x)) = k :=
  block_hit (hC.isBase b).uncountable (sInj_injective (hC.isBase b)) (gLab_spec hα) c k

/-- **Universality of `D^σ_α`**: a `B_σ`-indexed sum of lines each of which embeds into a
piece embeds into `D^σ_α`. -/
theorem emb_DD_of_sum (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) {I : Type u}
    [LinearOrder I] (hI : Emb I (Bse C b)) (A : I → LinOrd.{u})
    (hA : ∀ i, ∃ k, Emb (A i) (P C α k)) : Emb (Σₗ i, A i) (DD C α b) := by
  obtain ⟨φ⟩ := hI
  choose k hk using hA
  choose x hx using fun i => labD_hit hC hα b (φ i) (k i)
  let ι : I ↪o Idx C b := OrderEmbedding.ofStrictMono (fun i => toLex (φ i, x i))
    fun i j hij => lex_lt_iff.mpr (Or.inl (φ.strictMono hij))
  refine Emb.trans (Emb.sigma_map ι fun i => ?_) (DD_equi b).2
  show Emb (A i) (P C α (labD C α b (toLex (φ i, x i))))
  rw [hx i]; exact hk i

/-- Every piece embeds into `D^±_α`. -/
theorem piece_emb (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) (k : Lab α) :
    Emb (P C α k) (DD C α b) :=
  (emb_block (A := fun _ : PUnit.{u+1} => (P C α k : Type u)) PUnit.unit).trans
    (emb_DD_of_sum hC hα b ((hC.isBase b).countable PUnit) (fun _ => P C α k)
      fun _ => ⟨k, Emb.refl _⟩)

theorem DD_nonempty (hC : HypC C) : ∀ (α : Ordinal.{u}) (b : Bool), Nonempty (DD C α b) := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro b
    obtain ⟨c⟩ := (hC.isBase b).nonempty
    let m : Idx C b := toLex (c, toLex (c, 0))
    have hm : Nonempty (P C α (labD C α b m)) := by
      rcases labD C α b m with _ | ⟨b', x⟩
      · exact ⟨PUnit.unit⟩
      · exact ih _ (ordOf_lt x) b'
    obtain ⟨p⟩ := hm
    obtain ⟨f⟩ := (DD_equi (C := C) (α := α) b).2
    exact ⟨f (toLex ⟨m, p⟩)⟩

theorem P_nonempty (hC : HypC C) (α : Ordinal.{u}) : ∀ k : Lab α, Nonempty (P C α k)
  | none => ⟨PUnit.unit⟩
  | some (b', x) => DD_nonempty hC (ordOf x) b'

/-- `B_σ ⪯ D^σ_α`. -/
theorem bse_emb_DD (hC : HypC C) (α : Ordinal.{u}) (b : Bool) : Emb (Bse C b) (DD C α b) := by
  have hP := P_nonempty hC α
  refine Emb.trans ?_ (DD_equi b).2
  exact Emb.ofStrictMono (fun c => toLex (⟨toLex (c, toLex (c, 0)), Classical.choice (hP _)⟩ :
    Σ m : Idx C b, P C α (labD C α b m))) fun c c' h => Sigma.Lex.left _ _
      (lex_lt_iff.mpr (Or.inl h))

theorem DD_not_emb_punit (hC : HypC C) (α : Ordinal.{u}) (b : Bool) :
    ¬ Emb (DD C α b) PUnit.{u+1} := fun h =>
  not_emb_punit_of_not_countable (hC.isBase b).uncountable ((bse_emb_DD hC α b).trans h)

/-- `D^σ_α ⪯ B_σ × Y` whenever every piece embeds into `Y`. -/
theorem DD_emb_lex (hC : HypC C) (b : Bool) {Y : Type u} [LinearOrder Y]
    (h : ∀ k, Emb (P C α k) Y) : Emb (DD C α b) ((Bse C b) ×ₗ Y) :=
  (DD_equi b).1.trans ((emb_sigma_lex fun _ => h _).trans
    (emb_lex (hC.isBase b).idx (Emb.refl Y)))

/-- **[MR] Lemma 4.7(2)** (in our form): `D^σ_α ⪯ B_σ × D^{-σ}_α`. -/
theorem DD_emb_lex_neg (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Emb (DD C α b) ((Bse C b) ×ₗ DD C α (!b)) :=
  DD_emb_lex hC b fun k => piece_emb hC hα (!b) k

/-- **[MR] Lemma 4.7(1)**, the nontrivial half: `B_σ × D^σ_α ⪯ D^σ_α`. -/
theorem lex_DD_emb (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Emb ((Bse C b) ×ₗ DD C α b) (DD C α b) := by
  refine (emb_lex (Emb.refl _) (DD_equi b).1).trans (emb_lex_sigma_assoc.trans ?_)
  have hI : Emb ((Bse C b) ×ₗ Idx C b) (Bse C b) :=
    (hC.isBase b).lex_lex.trans (hC.isBase b).idx
  exact emb_DD_of_sum hC hα b hI (fun q => P C α (labD C α b (ofLex q).2))
    fun q => ⟨_, Emb.refl _⟩

theorem lex_DD_equi (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Equi ((Bse C b) ×ₗ DD C α b) (DD C α b) := by
  have := (hC.isBase b).nonempty
  exact ⟨lex_DD_emb hC hα b, emb_lex_right⟩

/-- Pieces are `Low C α` (given that `D^±_ξ ∈ 𝒜^ξ` for `ξ < α`). -/
theorem piece_low (hmem : ∀ ξ < α, ∀ b, Lvl C ξ (DD C ξ b)) : ∀ k : Lab α, Low C α (P C α k)
  | none => Or.inl (Emb.refl _)
  | some (b', x) => Low.of_lvl (hmem _ (ordOf_lt x) b') (ordOf_lt x)

/-- `D^σ_α ∈ 𝒜^α` (given the same for `ξ < α`). -/
theorem DD_lvl (hC : HypC C) (hmem : ∀ ξ < α, ∀ b, Lvl C ξ (DD C ξ b)) (b : Bool) :
    Lvl C α (DD C α b) := by
  have := hC.base.nonempty
  refine Lvl.of_sum_low (Idx C b) ?_ (fun m => P C α (labD C α b m))
    (fun m => piece_low hmem _) (DD_equi b).1
  rw [emb_C_or_dual_iff]; exact ⟨b, (hC.isBase b).idx⟩

/-- Universality: every `Low C α` line embeds into some piece (given that every line of
`𝒜^ξ`, `ξ < α`, embeds into `D^+_ξ` or `D^-_ξ`). -/
theorem piece_univ (hemb : ∀ ξ < α, ∀ X : LinOrd.{u}, Lvl C ξ X → ∃ b, Emb X (DD C ξ b))
    {X : LinOrd.{u}} (hX : Low C α X) : ∃ k, Emb X (P C α k) := by
  rcases hX with h | ⟨ξ, hξ, h⟩
  · exact ⟨none, h⟩
  · obtain ⟨b, hb⟩ := hemb ξ hξ X h
    exact ⟨some (b, toLab ξ hξ), by rw [P_toLab]; exact hb⟩

/-- Countable sums of `Low C α` lines embed into both `D^±_α`. -/
theorem cs_emb (hC : HypC C) (hα : α.card ≤ ℵ₁)
    (hemb : ∀ ξ < α, ∀ X : LinOrd.{u}, Lvl C ξ X → ∃ b, Emb X (DD C ξ b))
    {A : LinOrd.{u}} (hA : CS C α A) (b : Bool) : Emb A (DD C α b) := by
  obtain ⟨L, hL, F, hF, hAF⟩ := hA
  have := hL
  exact hAF.trans (emb_DD_of_sum hC hα b ((hC.isBase b).countable L) F
    fun l => piece_univ hemb (hF l))

end Generic

/-! ### A criterion for being a countable sum of lower-rank lines -/

section CSCrit

variable {α : Ordinal.{u}}

theorem CS.of_countable {A L : LinOrd.{u}} (hL : Countable L) (h : Emb A L) : CS C α A :=
  ⟨L, hL, fun _ => LinOrd.of PUnit.{u+1}, fun _ => Or.inl (Emb.refl _),
    h.trans (Emb.ofStrictMono (fun l => toLex (⟨l, PUnit.unit⟩ : Σ _ : L, PUnit.{u+1}))
      fun _ _ hl => Sigma.Lex.left _ _ hl)⟩

theorem ordConnected_fiber {I J : Type*} [LinearOrder I] [PartialOrder J] {π : I → J}
    (hπ : Monotone π) (j : J) : ({i | π i = j} : Set I).OrdConnected := by
  refine ⟨fun a ha c hc x hx => ?_⟩
  have ha' : π a = j := ha
  have hc' : π c = j := hc
  exact le_antisymm (hc' ▸ hπ hx.2) (ha' ▸ hπ hx.1)

theorem eq_of_emb_punit {X : Type*} [LinearOrder X] (h : Emb X PUnit.{v+1}) (a a' : X) :
    a = a' :=
  let ⟨f⟩ := h; f.injective (Subsingleton.elim _ _)

/-- **Regrouping criterion.** Let `I` have only countable real-type suborders, let `Y ⊆ I` be
countable with `A_y` of rank `< α` for `y ∈ Y`, and suppose that for every convex `S ⊆ I`
missing `Y` the partial sum `∑_{i∈S} A_i` has rank `< α`. Then `∑_{i∈I} A_i` is `⪯` a countable
sum of lines of rank `< α`. (Group `I` along a monotone `π : I → ℝ` with countable range that
separates the points of `Y`.) -/
theorem cs_of_regroup {I : Type u} [LinearOrder I] (hreal : ∀ S : Set I, Emb S ℝ → S.Countable)
    (A : I → LinOrd.{u}) (Y : Set I) (hY : Y.Countable) (hYlow : ∀ y ∈ Y, Low C α (A y))
    (hS : ∀ S : Set I, S.OrdConnected → (∀ y ∈ Y, y ∉ S) →
      Low C α (LinOrd.of (Σₗ i : S, A i))) :
    CS C α (LinOrd.of (Σₗ i, A i)) := by
  obtain ⟨π, hπ, hrange, hinj⟩ := exists_regroup hreal Y hY
  let π' : I → ULift.{u} (Set.range π) := fun i => ULift.up (Set.rangeFactorization π i)
  have hπ' : Monotone π' := fun a b h => hπ h
  have : Countable (Set.range π) := hrange.to_subtype
  refine ⟨LinOrd.of (ULift.{u} (Set.range π)), inferInstance,
    fun r => LinOrd.of (Σₗ i : {i // π' i = r}, A i.1), fun r => ?_, emb_regroup π' hπ' _⟩
  by_cases hr : ∃ y ∈ Y, π' y = r
  · obtain ⟨y, hy, rfl⟩ := hr
    refine (hYlow y hy).of_emb ?_
    exact emb_sigma_of_subsingleton (A := fun i : {i // π' i = π' y} => (A i.1 : Type u))
      ⟨y, rfl⟩ fun i => Subtype.ext (hinj y hy i.1 (congrArg (fun r => r.down.1) i.2))
  · push Not at hr
    exact hS {i | π' i = r} (ordConnected_fiber hπ' r) fun y hy hyS => hr y hy hyS

end CSCrit

/-! ### The induction: `Good C α` for all `α < ω₂` -/

/-- The statement of the main induction ([MR] Lemma 4.7 at level `α`, repaired and
strengthened):
* `mem`: `D^±_α ∈ 𝒜^α`;
* `tri`: every `A ∈ 𝒜^α` is `≡ D^+_α`, `≡ D^-_α`, or `⪯` a countable sum of lines of rank `< α`;
* `cs_le`: lines of the last kind embed into both `D^±_α`;
* `incomp`: `D^+_α`, `D^-_α` are incomparable;
* `big`: a line of rank exactly `α` contains `D^±_ξ` for every `ξ < α`
  (this extra clause drives the limit step). -/
structure Good (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Prop where
  mem : ∀ b, Lvl C α (DD C α b)
  tri : ∀ A : LinOrd.{u}, Lvl C α A → (∃ b, Equi A (DD C α b)) ∨ CS C α A
  cs_le : ∀ A : LinOrd.{u}, CS C α A → ∀ b, Emb A (DD C α b)
  incomp : ∀ b, ¬ Emb (DD C α b) (DD C α (!b))
  big : ∀ A : LinOrd.{u}, Lvl C α A → ¬ Low C α A → ∀ ξ < α, ∀ b, Emb (DD C ξ b) A

namespace Good

variable {α : Ordinal.{u}} (G : Good C α)
include G

theorem emb {X : LinOrd.{u}} (hX : Lvl C α X) : ∃ b, Emb X (DD C α b) := by
  rcases G.tri X hX with ⟨b, hb⟩ | hcs
  · exact ⟨b, hb.1⟩
  · exact ⟨true, G.cs_le X hcs true⟩

theorem not_cs_D (b : Bool) : ¬ CS C α (DD C α b) := fun h => G.incomp b (G.cs_le _ h (!b))

theorem not_low_D (b : Bool) : ¬ Low C α (DD C α b) := fun h => G.not_cs_D b (CS.of_low h)

end Good

section Step

variable {α : Ordinal.{u}}

/-- The structural core at `α = 0`. -/
theorem core_zero (hC : HypC C) (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C 0 (A i)) :
    Emb (DD C 0 b) (Σₗ i, A i) ∨ CS C 0 (LinOrd.of (Σₗ i, A i)) := by
  have hA1 : ∀ i, Emb (A i) PUnit.{u+1} := fun i =>
    (hA i).resolve_right fun ⟨_, hξ, _⟩ => not_lt_bot hξ
  let X : Set I := {i | Nonempty (A i)}
  have e1 : Emb (Σₗ i, A i) X := by
    refine Emb.ofStrictMono (fun p => ⟨(ofLex p).1, ⟨(ofLex p).2⟩⟩) ?_
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, a2, h⟩)
    · exact h
    · exact absurd h (by rw [eq_of_emb_punit (hA1 _) a a2]; exact lt_irrefl _)
  by_cases hX : X.Countable
  · exact Or.inr (CS.of_countable (L := LinOrd.of X) hX.to_subtype e1)
  · left
    have e2 : Emb (Bse C b) X := (hC.isBase b).minimal_set hI X hX
    have e3 : Emb X (Σₗ i, A i) := Emb.ofStrictMono
      (fun x => toLex (⟨x.1, Classical.choice x.2⟩ : Σ i, A i)) fun _ _ h => Sigma.Lex.left _ _ h
    have e0 : Emb (DD C 0 b) (Bse C b) := by
      refine (DD_emb_lex hC b (Y := PUnit.{u+1}) fun k => ?_).trans emb_lex_punit
      rcases k with _ | ⟨b', x⟩
      · exact Emb.refl _
      · exact absurd (ordOf_lt x) not_lt_bot
    exact e0.trans (e2.trans e3)

theorem card_le_of_lt {ξ α : Ordinal.{u}} (h : ξ < α) (hα : α.card ≤ ℵ₁) : ξ.card ≤ ℵ₁ :=
  (Ordinal.card_le_card h.le).trans hα

theorem low_succ {β : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C (Order.succ β) X) :
    Emb X PUnit.{u+1} ∨ Lvl C β X :=
  h.imp id fun ⟨_, hξ, h⟩ => h.mono (Order.lt_succ_iff.mp hξ)

theorem punit_emb_DD (hC : HypC C) (α : Ordinal.{u}) (b : Bool) :
    Emb PUnit.{u+1} (DD C α b) := by
  obtain ⟨d⟩ := DD_nonempty hC α b
  exact Emb.ofStrictMono (fun _ => d) fun a b h => absurd h (by simp)

/-- `D^σ_{β+1} ⪯ B_σ × D^{-σ}_β` (one half of `DD_succ_equi`). -/
theorem DD_succ_emb (hC : HypC C) {β : Ordinal.{u}} (hβ : β.card ≤ ℵ₁) (b : Bool) :
    Emb (DD C (Order.succ β) b) ((Bse C b) ×ₗ DD C β (!b)) := by
  have hc : ∀ c, Emb (DD C β c) ((Bse C b) ×ₗ DD C β (!b)) := fun c => by
    have := (hC.isBase b).nonempty
    by_cases hcb : c = b
    · exact hcb ▸ DD_emb_lex_neg hC hβ b
    · have : c = !b := by cases b <;> cases c <;> simp_all
      exact this ▸ emb_lex_right
  refine (DD_emb_lex hC b fun k => ?_).trans (hC.isBase b).lex_lex
  rcases k with _ | ⟨b', x⟩
  · exact (punit_emb_DD hC β (!b)).trans (hc (!b))
  · rw [P_some]
    rcases (Order.lt_succ_iff.mp (ordOf_lt x)).lt_or_eq with hlt | heq
    · have := piece_emb hC hβ (!b) (some (b', toLab _ hlt))
      rw [P_toLab] at this
      exact this.trans (hc (!b))
    · rw [heq]; exact hc b'

/-- At successors our `D^±` agree with [MR]'s up to `≡`: `D^σ_{β+1} ≡ B_σ × D^{-σ}_β`. -/
theorem DD_succ_equi (hC : HypC C) {β : Ordinal.{u}} (hα : (Order.succ β).card ≤ ℵ₁)
    (b : Bool) : Equi (DD C (Order.succ β) b) ((Bse C b) ×ₗ DD C β (!b)) := by
  refine ⟨DD_succ_emb hC (card_le_of_lt (Order.lt_succ β) hα) b, ?_⟩
  refine equi_sigma_const.2.trans (emb_DD_of_sum hC hα b (Emb.refl _) (fun _ => DD C β (!b))
    fun _ => ⟨some (!b, toLab β (Order.lt_succ β)), ?_⟩)
  rw [P_toLab]

/-- The structural core at successors. -/
theorem core_succ (hC : HypC C) {β : Ordinal.{u}} (hα : (Order.succ β).card ≤ ℵ₁)
    (Gβ : Good C β) (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C (Order.succ β) (A i)) :
    Emb (DD C (Order.succ β) b) (Σₗ i, A i) ∨ CS C (Order.succ β) (LinOrd.of (Σₗ i, A i)) := by
  have hβ : β.card ≤ ℵ₁ := card_le_of_lt (Order.lt_succ β) hα
  let X : Set I := {i | Emb (DD C β (!b)) (A i)}
  by_cases hX : X.Countable
  · right
    refine cs_of_regroup ((hC.isBase b).real' hI) A X hX (fun y _ => hA y) fun S _ hSY => ?_
    have hAi : ∀ i : S, Emb (A i) (DD C β b) := fun i => by
      have hiX : i.1 ∉ X := fun h => hSY _ h i.2
      rcases low_succ (hA i) with h1 | h
      · exact h1.trans (punit_emb_DD hC β b)
      · rcases Gβ.tri _ h with ⟨b', hb'⟩ | hcs
        · by_cases hbb : b' = b
          · exact hbb ▸ hb'.1
          · have : b' = !b := by cases b <;> cases b' <;> simp_all
            exact absurd (show Emb (DD C β (!b)) (A i) by rw [← this]; exact hb'.2) hiX
        · exact Gβ.cs_le _ hcs b
    have hS : Emb S (Bse C b) := (Emb.of (OrderEmbedding.subtype _)).trans hI
    refine Low.of_lvl (ξ := β) ((Gβ.mem b).of_emb ?_) (Order.lt_succ β)
    exact (emb_sigma_lex hAi).trans ((emb_lex hS (Emb.refl _)).trans (lex_DD_emb hC hβ b))
  · left
    have e1 : Emb (Bse C b) X := (hC.isBase b).minimal_set hI X hX
    have e2 : Emb ((Bse C b) ×ₗ DD C β (!b)) (Σₗ i, A i) :=
      (emb_lex e1 (Emb.refl _)).trans ((emb_lex_sigma (A := fun x : X => (A x.1 : Type u))
        fun x => x.2).trans (emb_sigma_comp (OrderEmbedding.subtype (· ∈ X)) fun i => A i))
    exact (DD_succ_emb hC hβ b).trans e2

/-- The structural core at limits. -/
theorem core_limit (hC : HypC C) (hlim : Order.IsSuccLimit α) (IH : ∀ ξ < α, Good C ξ)
    (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C α (A i)) :
    Emb (DD C α b) (Σₗ i, A i) ∨ CS C α (LinOrd.of (Σₗ i, A i)) := by
  have hC0 : Nonempty C := hC.base.nonempty
  have hα0 : 0 < α := hlim.pos
  have hlv : ∀ i, ∃ ζ < α, Lvl C ζ (A i) := fun i => (hA i).exists_lvl hα0
  -- `i ~ j` iff all summands between `i` and `j` have rank bounded below `α`
  let rel : I → I → Prop := fun i j => ∃ ζ < α, ∀ k ∈ Set.uIcc i j, Lvl C ζ (A k)
  have rrefl : ∀ i, rel i i := fun i => by
    obtain ⟨ζ, hζ, h⟩ := hlv i
    refine ⟨ζ, hζ, fun k hk => ?_⟩
    rw [Set.uIcc_self, Set.mem_singleton_iff] at hk
    exact hk ▸ h
  have rsymm : ∀ i j, rel i j → rel j i := fun i j ⟨ζ, hζ, h⟩ =>
    ⟨ζ, hζ, fun k hk => h k (Set.uIcc_comm i j ▸ hk)⟩
  have rtrans : ∀ i j k, rel i j → rel j k → rel i k := fun i j k ⟨ζ, hζ, h⟩ ⟨ζ', hζ', h'⟩ =>
    ⟨max ζ ζ', max_lt hζ hζ', fun l hl => (Set.uIcc_subset_uIcc_union_uIcc hl).elim
      (fun hl => (h l hl).mono (le_max_left _ _)) fun hl => (h' l hl).mono (le_max_right _ _)⟩
  let rep : I → I := fun i => @Classical.epsilon I ⟨i⟩ (rel i)
  have hrep : ∀ i, rel i (rep i) := fun i => Classical.epsilon_spec ⟨i, rrefl i⟩
  have rep_eq : ∀ i j, rel i j → rep i = rep j := fun i j h => by
    have : rel i = rel j := funext fun k => propext
      ⟨fun h' => rtrans _ _ _ (rsymm _ _ h) h', fun h' => rtrans _ _ _ h h'⟩
    show @Classical.epsilon I ⟨i⟩ (rel i) = @Classical.epsilon I ⟨j⟩ (rel j)
    rw [this]
  have rel_of_rep : ∀ i j, rep i = rep j → rel i j := fun i j h =>
    rtrans _ _ _ (hrep i) (h ▸ rsymm _ _ (hrep j))
  let Z : Set I := Set.range rep
  by_cases hZ : Z.Countable
  · -- countably many classes: regroup
    right
    have h1 := (hC.isBase b).not_emb_omega1' hI
    have h2 := (hC.isBase b).not_emb_omega1_dual' hI
    choose Tp hTp1 hTp2 hTp3 using fun z : I => exists_countable_cofinal h1 {i | rep i = z}
    choose Tm hTm1 hTm2 hTm3 using fun z : I => exists_countable_coinitial h2 {i | rep i = z}
    let Y : Set I := ⋃ z ∈ Z, (Tp z ∪ Tm z)
    have hY : Y.Countable := hZ.biUnion fun z _ => (hTp2 z).union (hTm2 z)
    refine cs_of_regroup ((hC.isBase b).real' hI) A Y hY (fun y _ => hA y) fun S hS hSY => ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact Or.inl (Emb.ofStrictMono (fun p => absurd (ofLex p).1.2 (Set.notMem_empty _))
        fun p => absurd (ofLex p).1.2 (Set.notMem_empty _))
    obtain ⟨y2, hy2, hsy2⟩ := hTp3 (rep s) s rfl
    obtain ⟨y1, hy1, hy1s⟩ := hTm3 (rep s) s rfl
    have hy2Y : y2 ∈ Y := Set.mem_biUnion (x := rep s) ⟨s, rfl⟩ (Or.inl hy2)
    have hy1Y : y1 ∈ Y := Set.mem_biUnion (x := rep s) ⟨s, rfl⟩ (Or.inr hy1)
    have hsub : S ⊆ Set.Icc y1 y2 := fun t ht => by
      constructor
      · by_contra hlt
        exact hSY y1 hy1Y (hS.out ht hs ⟨(not_le.mp hlt).le, hy1s⟩)
      · by_contra hlt
        exact hSY y2 hy2Y (hS.out hs ht ⟨hsy2, (not_le.mp hlt).le⟩)
    have hr1 : rep y1 = rep s := hTm1 _ hy1
    have hr2 : rep y2 = rep s := hTp1 _ hy2
    obtain ⟨ζ, hζ, hlvl⟩ := rel_of_rep y1 y2 (hr1.trans hr2.symm)
    refine Low.of_lvl (ξ := Order.succ ζ) ?_ (hlim.succ_lt hζ)
    exact Lvl.sum S (emb_C_or_dual_iff.mpr ⟨b, (Emb.of (OrderEmbedding.subtype _)).trans hI⟩)
      (fun i => A i) (fun _ => ζ) (fun _ => Order.lt_succ ζ)
      (fun i => hlvl i (Set.Icc_subset_uIcc (hsub i.2))) (Emb.refl _)
  · -- uncountably many classes: `D^σ_α` embeds via the gaps between classes
    left
    obtain ⟨ψ⟩ : Emb ((Bse C b) ×ₗ Bool) Z :=
      (hC.isBase b).lex_bool.trans ((hC.isBase b).minimal_set hI Z hZ)
    obtain ⟨k⟩ := (hC.isBase b).idx
    refine (DD_equi b).1.trans (emb_sigma_of_gaps k Z ψ ?_)
    intro z z' hz hz' hzz' m
    obtain ⟨i, rfl⟩ := hz
    obtain ⟨i', rfl⟩ := hz'
    have hrr : ∀ j, rep (rep j) = rep j := fun j => (rep_eq _ _ (hrep j)).symm
    have hnrel : ¬ rel (rep i) (rep i') := fun h =>
      hzz'.ne ((hrr i).symm.trans ((rep_eq _ _ h).trans (hrr i')))
    have key : ∀ ζ < α, ∃ j, rep i ≤ j ∧ j ≤ rep i' ∧ ¬ Lvl C ζ (A j) := by
      intro ζ hζ
      by_contra hcon
      push Not at hcon
      exact hnrel ⟨ζ, hζ, fun j hj => by
        rw [Set.uIcc_of_le hzz'.le] at hj; exact hcon j hj.1 hj.2⟩
    show ∃ j, rep i ≤ j ∧ j ≤ rep i' ∧ Emb (P C α (labD C α b m)) (A j)
    rcases labD C α b m with _ | ⟨b', x⟩
    · obtain ⟨j, h1, h2, hj⟩ := key 0 hα0
      refine ⟨j, h1, h2, ?_⟩
      have : Nonempty (A j) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hj (Lvl.base (Or.inl Emb.of_isEmpty))
      rw [P_none]
      exact Emb.ofStrictMono (fun _ : PUnit.{u+1} => Classical.choice this)
        fun a b h => absurd h (by simp)
    · obtain ⟨j, h1, h2, hj⟩ := key (Order.succ (ordOf x)) (hlim.succ_lt (ordOf_lt x))
      refine ⟨j, h1, h2, ?_⟩
      obtain ⟨ζ, hζ, hlvj⟩ := hlv j
      have hρ : rank C (A j) < α := (rank_le hlvj).trans_lt hζ
      have hρξ : Order.succ (ordOf x) < rank C (A j) :=
        lt_of_not_ge fun h => hj ((lvl_rank hlvj).mono h)
      have hn1 : ¬ Emb (A j) PUnit.{u+1} := fun h => hj (Low.lvl (Or.inl h))
      rw [P_some]
      exact (IH _ hρ).big (A j) (lvl_rank hlvj) (not_low_rank hn1) (ordOf x)
        ((Order.lt_succ _).trans hρξ) b'

/-- The structural core of the induction: a `B_σ`-indexed sum of lines of rank `< α` either
contains `D^σ_α`, or is `⪯` a countable sum of lines of rank `< α`. -/
theorem core (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C α (A i)) :
    Emb (DD C α b) (Σₗ i, A i) ∨ CS C α (LinOrd.of (Σₗ i, A i)) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact core_zero hC b hI A hA
  · exact core_succ hC hα (IH β (Order.lt_succ β)) b hI A hA
  · exact core_limit hC hlim IH b hI A hA

/-- Every `A ∈ 𝒜^α` embeds into a `B_σ`-indexed sum of lines of rank `< α`. -/
theorem Lvl.exists_sum {A : LinOrd.{u}} (hA : Lvl C α A) :
    ∃ b, ∃ I : LinOrd.{u}, Emb I (Bse C b) ∧ ∃ F : I → LinOrd.{u}, (∀ i, Low C α (F i)) ∧
      Emb A (Σₗ i, F i) := by
  cases hA with
  | base h =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp h
    exact ⟨b, A, hb, fun _ => LinOrd.of PUnit.{u+1}, fun _ => Or.inl (Emb.refl _),
      Emb.ofStrictMono (fun a => toLex (⟨a, PUnit.unit⟩ : Σ _ : A, PUnit.{u+1}))
        fun _ _ h => Sigma.Lex.left _ _ h⟩
  | sum I hI F ξ hξ hF hA =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp hI
    exact ⟨b, LinOrd.of I, hb, F, fun i => Low.of_lvl (hF i) (hξ i), hA⟩

/-- **Normal form**: every `A ∈ 𝒜^α` is *equimorphic* to a `B_σ`-indexed sum of lines of rank
`< α`, each of which embeds into `A`. -/
theorem Lvl.exists_sum_equi {A : LinOrd.{u}} (hA : Lvl C α A) :
    ∃ b, ∃ I : LinOrd.{u}, Emb I (Bse C b) ∧ ∃ G : I → LinOrd.{u}, (∀ i, Low C α (G i)) ∧
      (∀ i, Emb (G i) A) ∧ Equi A (Σₗ i, G i) := by
  obtain ⟨b, I, hI, F, hF, ⟨f⟩⟩ := hA.exists_sum
  obtain ⟨hG, hAG⟩ := sigma_normalize f
  exact ⟨b, I, hI, fun i => LinOrd.of {a : A // (ofLex (f a)).1 = i},
    fun i => (hF i).of_emb (hG i), fun _ => Emb.of (OrderEmbedding.subtype _), hAG⟩

/-- Normal form for countable sums. -/
theorem CS.exists_sum_equi {A : LinOrd.{u}} (hA : CS C α A) :
    ∃ L : LinOrd.{u}, Countable L ∧ ∃ G : L → LinOrd.{u}, (∀ l, Low C α (G l)) ∧
      (∀ l, Emb (G l) A) ∧ Equi A (Σₗ l, G l) := by
  obtain ⟨L, hL, F, hF, ⟨f⟩⟩ := hA
  obtain ⟨hG, hAG⟩ := sigma_normalize f
  exact ⟨L, hL, fun l => LinOrd.of {a : A // (ofLex (f a)).1 = l},
    fun l => (hF l).of_emb (hG l), fun _ => Emb.of (OrderEmbedding.subtype _), hAG⟩

theorem tri_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (A : LinOrd.{u}) (hA : Lvl C α A) : (∃ b, Equi A (DD C α b)) ∨ CS C α A := by
  obtain ⟨b, I, hI, G, hGlow, -, hAG⟩ := hA.exists_sum_equi
  rcases core hC hα IH b hI G hGlow with h | h
  · refine Or.inl ⟨b, hAG.1.trans (emb_DD_of_sum hC hα b hI G fun i =>
      piece_univ (fun ξ hξ X hX => (IH ξ hξ).emb hX) (hGlow i)), h.trans hAG.2⟩
  · exact Or.inr (h.of_emb hAG.1)

theorem incomp_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ) (b : Bool) :
    ¬ Emb (DD C α b) (DD C α (!b)) := by
  intro h
  obtain ⟨f⟩ := (DD_equi b).2.trans (h.trans (DD_equi (!b)).1)
  have : ∀ m, Nonempty (P C α (labD C α b m)) := fun m => P_nonempty hC α _
  have hMN : ∀ S : Set (Idx C (!b)), ¬ S.Countable → Emb S (Idx C b) → False :=
    fun S hS hSM => by
      have h1 := ((hC.isBase (!b)).minimal_set (hC.isBase (!b)).idx S hS).trans
        (hSM.trans (hC.isBase b).idx)
      have h2 := hC.not_emb_bse (!b)
      rw [Bool.not_not] at h2
      exact h2 h1
  obtain ⟨F, hFc, hFconv, n, hFn⟩ := exists_fiber_of_emb (hC.isBase b).idx_uncountable hMN f
  have hden := (hC.isBase b).dense
  have hit : ∀ k : Lab α, Emb (P C α k) (P C α (labD C α (!b) n)) := fun k => by
    obtain ⟨m, hmF, hm⟩ := convex_hit (hC.isBase b).uncountable (sInj_injective (hC.isBase b))
      (gLab_spec hα) F hFconv hFc k
    have hm' : labD C α b m = k := hm
    have e : Emb (P C α (labD C α b m)) (Σₗ m : F, P C α (labD C α b m.1)) :=
      emb_block (A := fun m : F => (P C α (labD C α b m.1) : Type u)) ⟨m, hmF⟩
    rw [hm'] at e
    exact e.trans hFn
  have hFn' := hFn
  revert hit hFn'
  rcases labD C α (!b) n with _ | ⟨b', x⟩
  · -- the target piece is a point, but `F` has at least two points
    intro _ hFn'
    have hF2 : Emb F (Σₗ m : F, P C α (labD C α b m.1)) := Emb.ofStrictMono
      (fun m => toLex (⟨m, Classical.choice (this m.1)⟩ : Σ m : F, P C α (labD C α b m.1)))
      fun _ _ h => Sigma.Lex.left _ _ h
    exact not_emb_punit_of_not_countable (by rwa [Set.countable_coe_iff]) (hF2.trans hFn')
  · -- the target piece is `D^{b'}_γ`, `γ < α`; but `D^{-b'}_γ` also embeds into it
    intro hit _
    have e := hit (some (!b', x))
    rw [P_some, P_some] at e
    exact (IH _ (ordOf_lt x)).incomp (!b') (by rw [Bool.not_not]; exact e)

theorem big_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (tri : ∀ A : LinOrd.{u}, Lvl C α A → (∃ b, Equi A (DD C α b)) ∨ CS C α A)
    (A : LinOrd.{u}) (hA : Lvl C α A) (hnl : ¬ Low C α A) (ξ : Ordinal.{u}) (hξ : ξ < α)
    (b : Bool) : Emb (DD C ξ b) A := by
  have hC0 : Nonempty C := hC.base.nonempty
  rcases tri A hA with ⟨b', hb'⟩ | hcs
  · have := piece_emb hC hα b' (some (b, toLab ξ hξ))
    rw [P_toLab] at this
    exact this.trans hb'.2
  obtain ⟨L, hL, G, hGlow, hGA, hAG⟩ := hcs.exists_sum_equi
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact absurd hξ not_lt_bot
  · have hβ : β.card ≤ ℵ₁ := card_le_of_lt (Order.lt_succ β) hα
    have Gβ := IH β (Order.lt_succ β)
    suffices hall : ∀ c, Emb (DD C β c) A by
      rcases (Order.lt_succ_iff.mp hξ).lt_or_eq with hlt | rfl
      · exact (Gβ.cs_le _ (CS.of_low (Low.of_lvl ((IH ξ (hlt.trans (Order.lt_succ β))).mem b)
          hlt)) b).trans (hall b)
      · exact hall b
    intro c
    by_contra hc
    apply hnl
    have hGl : ∀ l, Emb (G l) (DD C β (!c)) := fun l => by
      rcases low_succ (hGlow l) with h1 | h
      · exact h1.trans (punit_emb_DD hC β _)
      · rcases Gβ.tri _ h with ⟨c', hc'⟩ | hcs'
        · by_cases hcc : c' = c
          · exact absurd ((hcc ▸ hc'.2).trans (hGA l)) hc
          · have : c' = !c := by cases c <;> cases c' <;> simp_all
            exact this ▸ hc'.1
        · exact Gβ.cs_le _ hcs' _
    have := hL
    refine Low.of_lvl ((Gβ.mem (!c)).of_emb ?_) (Order.lt_succ β)
    exact hAG.1.trans ((emb_sigma_lex hGl).trans ((emb_lex ((hC.isBase (!c)).countable L)
      (Emb.refl _)).trans (lex_DD_emb hC hβ (!c))))
  · by_cases hall : ∀ l, Lvl C (Order.succ ξ) (G l)
    · exfalso
      apply hnl
      have := hL
      exact Low.of_lvl (Lvl.sum L (Or.inl (hC.base.countable L)) G (fun _ => Order.succ ξ)
        (fun _ => Order.lt_succ _) hall hAG.1) (hlim.succ_lt (hlim.succ_lt hξ))
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      obtain ⟨ζ, hζ, hlv⟩ := (hGlow l).exists_lvl hlim.pos
      have hρ : rank C (G l) < α := (rank_le hlv).trans_lt hζ
      have hρξ : Order.succ ξ < rank C (G l) :=
        lt_of_not_ge fun h => hl ((lvl_rank hlv).mono h)
      have hn1 : ¬ Emb (G l) PUnit.{u+1} := fun h => hl (Low.lvl (Or.inl h))
      exact ((IH _ hρ).big _ (lvl_rank hlv) (not_low_rank hn1) ξ
        ((Order.lt_succ ξ).trans hρξ) b).trans (hGA l)

end Step

/-- **The main induction** ([MR] Lemma 4.7, repaired): `Good C α` for every `α < ω₂`. -/
theorem good (hC : HypC C) : ∀ α : Ordinal.{u}, α.card ≤ ℵ₁ → Good C α := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hα
    have IH : ∀ ξ < α, Good C ξ := fun ξ hξ => ih ξ hξ (card_le_of_lt hξ hα)
    have tri := tri_step hC hα IH
    exact ⟨DD_lvl hC (fun ξ hξ => (IH ξ hξ).mem), tri,
      fun A hA b => cs_emb hC hα (fun ξ hξ X hX => (IH ξ hξ).emb hX) hA b,
      incomp_step hC hα IH, big_step hC hα IH tri⟩


/-! ### [MR] Lemma 4.7 and its consequences -/

/-- `α < ω₂` in the form used throughout (`α.card ≤ ℵ₁`). -/
theorem card_le_aleph_one_iff_lt_omega2 {α : Ordinal.{u}} : α.card ≤ ℵ₁ ↔ α < ω_ 2 := by
  rw [← ord_aleph, Cardinal.lt_ord, show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm,
    ← succ_aleph, Order.lt_succ_iff]

section Main

variable (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁)
include hC hα

/-- `D^±_α ∈ 𝒜^α`. -/
theorem DD_mem (b : Bool) : Lvl C α (DD C α b) := (good hC α hα).mem b

/-- **[MR] Lemma 4.7(1)**: `C × D^+_α ≡ D^+_α` and `C* × D^-_α ≡ D^-_α`. -/
theorem lemma47_one (b : Bool) : Equi ((Bse C b) ×ₗ DD C α b) (DD C α b) :=
  lex_DD_equi hC hα b

/-- **[MR] Lemma 4.7(2)**: `D^+_α ⪯ C × D^-_α` and `D^-_α ⪯ C* × D^+_α`. -/
theorem lemma47_two (b : Bool) : Emb (DD C α b) ((Bse C b) ×ₗ DD C α (!b)) :=
  DD_emb_lex_neg hC hα b

/-- **Incomparability** of `D^+_α` and `D^-_α`. -/
theorem DD_incomparable (b : Bool) : ¬ Emb (DD C α b) (DD C α (!b)) :=
  (good hC α hα).incomp b

/-- `D^±_α` has rank exactly `α`. -/
theorem DD_rank (b : Bool) : rank C (DD C α b) = α :=
  le_antisymm (rank_le (DD_mem hC hα b)) (not_lt.mp fun h =>
    (good hC α hα).not_low_D b (Low.of_lvl (lvl_rank (DD_mem hC hα b)) h))

/-- Lines `⪯` a countable sum of lines of rank `< α` are **strictly** below both `D^±_α`. -/
theorem lt_DD_of_cs {A : LinOrd.{u}} (hA : CS C α A) (b : Bool) :
    Emb A (DD C α b) ∧ ¬ Emb (DD C α b) A :=
  ⟨(good hC α hα).cs_le A hA b, fun h => (good hC α hα).not_cs_D b (hA.of_emb h)⟩

/-- **[MR] Lemma 4.7(3)**, with the strict inequalities that [MR] states (and the extra
information that the third alternative means "`⪯` a countable sum of lines of rank `< α`"):
every `A ∈ 𝒜^α` satisfies `A ≡ D^+_α`, or `A ≡ D^-_α`, or `A ≺ D^+_α` and `A ≺ D^-_α`. -/
theorem lemma47_three {A : LinOrd.{u}} (hA : Lvl C α A) :
    Equi A (DD C α true) ∨ Equi A (DD C α false) ∨
      (CS C α A ∧ ∀ b, Emb A (DD C α b) ∧ ¬ Emb (DD C α b) A) := by
  rcases (good hC α hα).tri A hA with ⟨b, hb⟩ | hcs
  · cases b
    · exact Or.inr (Or.inl hb)
    · exact Or.inl hb
  · exact Or.inr (Or.inr ⟨hcs, lt_DD_of_cs hC hα hcs⟩)

/-- **Decomposition** (the form used by the bqo induction): every `A ∈ 𝒜^α` is equimorphic to
`D^+_α`, to `D^-_α`, or to a countable sum of lines of rank `< α`, each embeddable into `A`. -/
theorem decomp {A : LinOrd.{u}} (hA : Lvl C α A) :
    (∃ b, Equi A (DD C α b)) ∨
      ∃ L : LinOrd.{u}, Countable L ∧ ∃ G : L → LinOrd.{u}, (∀ l, Low C α (G l)) ∧
        (∀ l, Emb (G l) A) ∧ Equi A (Σₗ l, G l) :=
  ((good hC α hα).tri A hA).imp id CS.exists_sum_equi

/-- Every line of `𝒜^α` embeds into `D^+_α` or into `D^-_α`. -/
theorem emb_DD_of_lvl {A : LinOrd.{u}} (hA : Lvl C α A) : ∃ b, Emb A (DD C α b) :=
  (good hC α hα).emb hA

/-- A line of rank exactly `α` contains `D^±_ξ` for every `ξ < α`. -/
theorem DD_emb_of_rank {X : LinOrd.{u}} (hX : Lvl C α X) (hXα : ¬ Low C α X)
    {ξ : Ordinal.{u}} (hξ : ξ < α) (b : Bool) : Emb (DD C ξ b) X :=
  (good hC α hα).big X hX hXα ξ hξ b

end Main

/-- **Lines of smaller rank embed**: if `X ∈ 𝒜` has rank `ρ < ω₂` and `A ∈ 𝒜^ξ` with `ξ < ρ`,
then `A ⪯ X`. -/
theorem emb_of_lvl_of_lt_rank (hC : HypC C) {X A : LinOrd.{u}} {β ξ : Ordinal.{u}}
    (hX : Lvl C β X) (hρ : (rank C X).card ≤ ℵ₁) (hA : Lvl C ξ A) (hξ : ξ < rank C X) :
    Emb A X := by
  have : Nonempty C := hC.base.nonempty
  have hpos : 0 < rank C X := (eq_zero_or_pos ξ).elim (fun h => h ▸ hξ) fun h => h.trans hξ
  have hn1 : ¬ Emb X PUnit.{u+1} := fun h => not_lvl_of_lt_rank hpos (Low.lvl (Or.inl h))
  obtain ⟨b, hAb⟩ := emb_DD_of_lvl hC (card_le_of_lt hξ hρ) hA
  exact hAb.trans (DD_emb_of_rank hC hρ (lvl_rank hX) (not_low_rank hn1) hξ b)

/-- Rank comparison: lines of `𝒜` of rank `< ω₂` with `rank A < rank X` satisfy `A ⪯ X`. -/
theorem emb_of_rank_lt (hC : HypC C) {X A : LinOrd.{u}} {β γ : Ordinal.{u}}
    (hX : Lvl C β X) (hA : Lvl C γ A) (hρ : (rank C X).card ≤ ℵ₁)
    (hlt : rank C A < rank C X) : Emb A X :=
  emb_of_lvl_of_lt_rank hC hX hρ (lvl_rank hA) hlt

end AronszajnLines
