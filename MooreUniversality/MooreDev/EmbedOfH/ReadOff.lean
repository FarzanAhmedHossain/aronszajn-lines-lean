/-
G2 unit (`embedOfH`), file E11a: applying PFA to `P` and reading off the embedding.
Development harness only (MooreDev); see `MooreDev/EmbedOfH/PROGRESS.md`.
-/
module

public import MooreDev.EmbedOfH.Poset

/-!
# G2 E11a: applying PFA and reading off the embedding (G2 §3.7)

* `nonempty_orderEmbedding_of_generic`: if a filter `G ⊆ P` meets every `D_a`, then
  `f = ⋃ {q_p : p ∈ G}` is an order embedding `A ↪o D` (directedness of `Order.PFilter`).
* `nonempty_orderEmbedding_of_pfa`: under PFA, if `P` is proper and every `D_a` is dense, then
  `A ↪o D` (the family `{D_a : a ∈ A}` has size `≤ #A = ℵ₁`).
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2

open Order Set Cardinal

variable {A D : Type u} [LinearOrder A] [LinearOrder D]

/-- **Read-off** (G2 §3.7): a filter meeting every `D_a` yields `A ↪o D`. For `a <_A a'` a common
extension `r ∈ G` of the witnesses for `a` and `a'` contains both pairs, and `q_r` is
order-preserving. -/
theorem nonempty_orderEmbedding_of_generic (𝔡 : Data A D) (G : Order.PFilter (Cond 𝔡))
    (hG : ∀ a, ∃ p ∈ G, p ∈ 𝔡.denseSet a) : Nonempty (A ↪o D) := by
  choose p hpG d hd using hG
  refine ⟨OrderEmbedding.ofStrictMono d fun a a' haa' ↦ ?_⟩
  obtain ⟨r, -, hr1, hr2⟩ := G.directed (p a) (hpG a) (p a') (hpG a')
  have h1 : (a, d a) ∈ r.q := hr1.2 (hd a)
  have h2 : (a', d a') ∈ r.q := hr2.2 (hd a')
  exact (r.isCond.iso _ h1 _ h2).mp haa'

/-- **PFA application** (G2 §3.7): under PFA, if `P` is proper and every `D_a` is dense, then
`A ↪o D`. -/
theorem nonempty_orderEmbedding_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (𝔡 : Data A D)
    [Forcing.IsProper (Cond 𝔡)] (hdense : ∀ a, Forcing.IsDense (𝔡.denseSet a))
    (hA : #A ≤ ℵ₁) : Nonempty (A ↪o D) := by
  obtain ⟨G, hG⟩ := hPFA (Cond 𝔡) (range 𝔡.denseSet) (by rintro _ ⟨a, rfl⟩; exact hdense a)
    (mk_range_le.trans hA)
  refine nonempty_orderEmbedding_of_generic 𝔡 G fun a ↦ ?_
  obtain ⟨p, hpD, hpG⟩ := hG (𝔡.denseSet a) (mem_range_self a)
  exact ⟨p, hpG, hpD⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.G2
