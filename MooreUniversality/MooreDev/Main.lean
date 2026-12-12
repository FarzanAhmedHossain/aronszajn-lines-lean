/-
Development harness only (MooreDev): the two headline theorems of the Moore project, assembled from
the units MIN (`mooreMinimality`), EMB (`embedOfH`), G1C (`BasisN.basisN`), KG (`phiPFA`) and ASM
(`mooreUniversality_of`). See `MooreDev/Universality/PROGRESS.md`.
-/
module

public import MooreDev.Universality.Main
public import MooreDev.EmbedOfH.Main
public import MooreDev.BasisN.Main
public import MooreDev.KGate.PhiPFA
public import MooreDev.Minimality.Main

/-!
# The headline theorems (blueprint; GF6 §5.1)

* `mooreUniversality : MooreUniversality.{u}` (Moore 2009, Thm 1.2; GF6 §1.3 Corollary U6): under
  PFA, for every Countryman line `C`, every Aronszajn line embeds into `η_C = MooreEta C`. It is
  `mooreUniversality_of embedOfH BasisN.basisN phiPFA`.
* `mooreMinimality : MooreMinimality.{u}` (Moore 2006 / Todorčević; GF6 §1.3 Theorem M8) is
  proved in `MooreDev.Minimality.Main` and re-exported here by the public import.
-/

@[expose] public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- **Moore's universal Aronszajn line** (J. T. Moore, *A universal Aronszajn line*, Math. Res.
Lett. 16 (2009), Thm 1.2; GF6 §1.3 Corollary U6, §5.1): under PFA, for every Countryman line `C`,
every Aronszajn line embeds into `η_C`. Assembled from `mooreUniversality_of` (GF6 §3.9–§3.12)
and the proved hypotheses `embedOfH` (`EmbedOfH`), `BasisN.basisN` (`BasisN`) and `phiPFA` (K5). -/
theorem mooreUniversality : MooreUniversality.{u} :=
  mooreUniversality_of embedOfH BasisN.basisN phiPFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
