module

public import CoreLean.DivergenceFactorCut
public import CoreLean.WS1
public import CoreLean.LocalUnitsFinal
public import CoreLean.WalkProdIdx

@[expose] public section

/-! # The families of `lem:projection-walks`, as explicit objects

BALABAN_CORE.tex, proof of `lem:projection-walks` (l. 10075–10079): the terms of the factors `G' = G_aπ`, `C` followed by
`P_𝐁`, `Q'h²_□`, `Q'^*h²_□`, `D_𝐔h²_□`, `D^*_𝐔h²_□`, and the walks and terms of the products `P = G'Q'^*CQ'G'` and
`D_𝐔PD^*_𝐔` (`prodW`, `prodK`).
* `pwG`, `pwC`, `pwQ`, `pwQs`, `pwD`, `pwDs`, `pwPW`, `pwPK`, `pwDW`, `pwDK`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
  {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap

/-- The terms of `G' = G_aπ`. -/
abbrev pwG {I : Type*} (KG : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  fun ι Φ => (KG ι Φ).comp (piL hG S)

/-- The terms of `C` followed by `P_𝐁`. -/
abbrev pwC {I : Type*} (KC : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  fun ι Φ => (PB S N).comp (KC ι Φ)

/-- The terms `Q'h²_□`. -/
abbrev pwQ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  fun q Φ => cl (Qd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- The terms `Q'^*h²_□`. -/
abbrev pwQs {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  fun q Φ => cl (Qsd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- The terms `D_𝐔h²_□`. -/
abbrev pwD {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → (Fine → Mat) →L[ℂ] F1 :=
  fun q Φ => cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- The terms `1_{Ω_D}h²_□D^*_𝐔`. -/
abbrev pwDs {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → F1 →L[ℂ] (Fine → Mat) :=
  fun q Φ => cl (hmulL (h2c hD q.1) ∘ₗ Ds1L (PairConcrete.aC S) Φ.U)

/-- **The walks of the family of `P`**: the composed walks of `G'`, `Q'^*h²`, `C`, `Q'h²`, `G'`. -/
abbrev pwPW {IG IC : Type} (ωG : IG → RWalk hD RW) (ωC : IC → RWalk hD RW) :=
  prodW ωG (prodW (walkZ hD RW) (prodW ωC (prodW (walkZ hD RW) ωG)))

/-- **The terms of the family of `P`.** -/
abbrev pwPK {IG IC : Type} {ωG : IG → RWalk hD RW} {ωC : IC → RWalk hD RW}
    (KG : IG → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) (KC : IC → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    ProdIdx ωG (prodW (walkZ hD RW) (prodW ωC (prodW (walkZ hD RW) ωG))) → Quad S N →
      (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  prodK (pwG hG KG) (prodK (pwQs hD) (prodK (pwC KC) (prodK (pwQ hD) (pwG hG KG))))

/-- **The walks of the family of `D_𝐔PD^*_𝐔`.** -/
abbrev pwDW {IG IC : Type} (ωG : IG → RWalk hD RW) (ωC : IC → RWalk hD RW) :=
  prodW (walkZ hD RW) (prodW (pwPW ωG ωC) (walkZ hD RW))

/-- **The terms of the family of `D_𝐔PD^*_𝐔`.** -/
abbrev pwDK {IG IC : Type} {ωG : IG → RWalk hD RW} {ωC : IC → RWalk hD RW}
    (KG : IG → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) (KC : IC → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    ProdIdx (walkZ hD RW) (prodW (pwPW ωG ωC) (walkZ hD RW)) → Quad S N → F1 →L[ℂ] F1 :=
  prodK (pwD hD) (prodK (pwPK hG KG KC) (pwDs hD))

end WalkFamilies
end CoreLean
