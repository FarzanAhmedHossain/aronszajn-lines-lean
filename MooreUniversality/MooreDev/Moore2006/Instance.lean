/-
Unit M06 (Moore 2006 Props 5.8–5.11, gate G1b), Moore 2009 "A universal Aronszajn line".
Development harness only (MooreDev); see `MooreDev/Moore2006/PROGRESS.md`.
-/
module

public import MooreDev.Moore2006.Rejection
public import MooreDev.Moore2006.Hull
public import MooreDev.CohTree.Countryman
public import MooreDev.ClubIso.Special

/-!
# Theorem G1b, and its instance `T = cohTree`

* `theorem_G1b`: **Theorem G1b** (G1b §1.4). Assume (H1)–(H5), and let `M` be a T-model for a
  specializing map `c`. Then [10] Props 5.8, 5.9, 5.10 (a)–(d) and 5.11 hold for `M`.
* The standing tree `T = cohTree` (unit CTREE, GB1b Theorem 1: (H1)–(H4) in ZFC) with the
  specializing map `cohSpec`. `cohSpec` is a fixed choice (`Classical.epsilon`) made without PFA, so
  hull models closed under `M_cohSpec` can be fixed in ZFC (referee N6). Under PFA it is
  specializing (`isSpecializing_cohSpec`, from GB1b Corollary 4 with G1a Theorem B,
  `ClubIso.isSpecialTree_of_pfa`).
* `theorem_G1b_cohTree`, `idealP_cohTree` (with `IsProper`), `THull.toTModelCoh` (Lemma 0 for
  `cohTree`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006

open Order Set

/-! ### Theorem G1b -/

/-- **Theorem G1b** (G1b §1.4). Assume (H1)–(H4) (`IsStandingTree T`) and (H5) (`c` is a
specializing map for `T`), and let `M` be a T-model for `c`. Then [10] Props 5.8, 5.9, 5.10 and 5.11
hold for `M`:
* **5.8**: if `I ∈ I_P(T)` and `t ∈ T_δ`, then some `Z ⊆ T` in `P` has `t ∈ ↓Z` and
  `Δ(Z,t) ∩ I = ∅`;
* **5.9**: if `I ∈ I_P(T)`, `Z₀ ⊆ T` is in `P` and `t ∈ ↓Z₀ ∩ T_δ`, then some `Z ⊆ Z₀` in `P` has
  `t ∈ ↓Z` and `Δ(Z,t) ∩ I = ∅`;
* **5.10**: `I_P(T)` is a proper ideal on `ω₁` containing every `I` with `I ∩ δ` bounded in `δ`;
* **5.11**: if `Z ⊆ T` is in `P` and some `t ∈ ↓Z` has height `δ`, then `Z` is uncountable. -/
theorem theorem_G1b {T : Set (Node.{u} Bool)} {c : Node.{u} Bool → ℕ} (hT : IsStandingTree T)
    (hc : IsSpecializing T c) (M : TModel T c) :
    (∀ I ∈ IdealP M, ∀ t ∈ T, t.len = M.δ →
      ∃ Z ∈ M.sets, Z ⊆ T ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I) ∧
    (∀ I ∈ IdealP M, ∀ Z₀ ∈ M.sets, Z₀ ⊆ T → ∀ t ∈ T, t.len = M.δ → t ∈ lowerClosure Z₀ →
      ∃ Z ∈ M.sets, Z ⊆ Z₀ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I) ∧
    (Order.IsIdeal (IdealP M) ∧ (univ : Set Omega1.{u}) ∉ IdealP M ∧
      ∀ I : Set Omega1.{u}, (∃ β < M.δ, I ∩ Iio M.δ ⊆ Iio β) → I ∈ IdealP M) ∧
    (∀ Z ∈ M.sets, Z ⊆ T → ∀ t : Node.{u} Bool, t.len = M.δ → t ∈ lowerClosure Z →
      ¬ Z.Countable) :=
  ⟨fun _ hI _ htT ht ↦ prop_5_8 hT M hI htT ht,
    fun _ hI _ hZ₀ hZ₀T _ htT ht htZ₀ ↦ prop_5_9 hT hc M hI hZ₀ hZ₀T htT ht htZ₀,
    prop_5_10 hT hc M,
    fun _ hZ hZT _ ht htZ ↦ prop_5_11 M hZ hZT ht htZ⟩

/-! ### The instance `T = cohTree` -/

/-- A specializing map for `cohTree`, chosen once and for all (without PFA) by `Classical.epsilon`.
Under PFA it is specializing (`isSpecializing_cohSpec`). Fixing it before the hull models is
referee N6 of G1b. -/
noncomputable def cohSpec : Node.{u} Bool → ℕ :=
  Classical.epsilon (IsSpecializing cohTree.{u})

/-- (H5) for `cohTree` (GB1b Corollary 4 with G1a Theorem B, under PFA): `cohSpec` is a
specializing map for `cohTree`. -/
theorem isSpecializing_cohSpec (hPFA : Forcing.ProperForcingAxiom.{u}) :
    IsSpecializing cohTree.{u} cohSpec.{u} :=
  Classical.epsilon_spec
    (exists_isSpecializing_cohTree (ClubIso.isSpecialTree_of_pfa (β := Bool)) hPFA)

/-- **Theorem G1b for `T = cohTree`** (under PFA, which gives (H5)). -/
theorem theorem_G1b_cohTree (hPFA : Forcing.ProperForcingAxiom.{u})
    (M : TModel cohTree.{u} cohSpec.{u}) :
    (∀ I ∈ IdealP M, ∀ t ∈ cohTree.{u}, t.len = M.δ →
      ∃ Z ∈ M.sets, Z ⊆ cohTree ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I) ∧
    (∀ I ∈ IdealP M, ∀ Z₀ ∈ M.sets, Z₀ ⊆ cohTree.{u} → ∀ t ∈ cohTree.{u}, t.len = M.δ →
      t ∈ lowerClosure Z₀ →
      ∃ Z ∈ M.sets, Z ⊆ Z₀ ∧ t ∈ lowerClosure Z ∧ Disjoint (deltaSet Z t) I) ∧
    (Order.IsIdeal (IdealP M) ∧ (univ : Set Omega1.{u}) ∉ IdealP M ∧
      ∀ I : Set Omega1.{u}, (∃ β < M.δ, I ∩ Iio M.δ ⊆ Iio β) → I ∈ IdealP M) ∧
    (∀ Z ∈ M.sets, Z ⊆ cohTree.{u} → ∀ t : Node.{u} Bool, t.len = M.δ → t ∈ lowerClosure Z →
      ¬ Z.Countable) :=
  theorem_G1b isStandingTree_cohTree (isSpecializing_cohSpec hPFA) M

/-- `I_P(cohTree)` as a Mathlib order ideal (under PFA). -/
noncomputable def idealP_cohTree (hPFA : Forcing.ProperForcingAxiom.{u})
    (M : TModel cohTree.{u} cohSpec.{u}) : Order.Ideal (Set Omega1.{u}) :=
  idealP isStandingTree_cohTree (isSpecializing_cohSpec hPFA) M

instance isProper_idealP_cohTree (hPFA : Forcing.ProperForcingAxiom.{u})
    (M : TModel cohTree.{u} cohSpec.{u}) : (idealP_cohTree hPFA M).IsProper :=
  isProper_idealP isStandingTree_cohTree (isSpecializing_cohSpec hPFA) M

/-- **G1b Lemma 0 for `T = cohTree`** (ZFC): hull data with the closure properties of a countable
`P ≺ H(ℵ₂)` with `cohTree, cohSpec ∈ P` form a T-model for `cohSpec`. -/
noncomputable def THull.toTModelCoh (H : THull cohTree.{u} cohSpec.{u}) :
    TModel cohTree.{u} cohSpec.{u} :=
  H.toTModel isATree_cohTree

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Moore2006
