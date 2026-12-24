module

public import CoreLean.CubeIdentityComplex

@[expose] public section

/-! # `prop:cube-gauge`, CG6f-1: orbits of the data, and the gauge of contours at real points

* `orbit_layerData`: an orbit of the moved data `e^{iB}D(U)`, `B` the deviation of `𝐕`, is an orbit of the data of `𝐕`
  (they agree on the layer bonds of the support, `exp_deviation`, `orbit_congr`).
* `cubeU_mem`: at a real `A'` the bonds of `e^{ia₀A'}U` are in `G`, and so is the gauge of contours (products of bonds
  and their inverses, `treeGauge_mem_sub`).
* `orbit_layerData`, `pair_bond_mem`, `cubeU_mem`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

section Orbit

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **An orbit of the moved data is an orbit of the data of `𝐕`.** -/
theorem orbit_layerData {U V : SupportedConfig T Yf N} (hdef : SupportDeviationDefined hG Q P hm Y U V) {a α : ℝ}
    (hO : RetainedSupportedMinimalOrbitAt hG T Yf
      (retainedBackgroundMovedData (supportData hG Q P hm Y U) (supportDeviation hG Q P hm Y U V)) a α) :
    RetainedSupportedMinimalOrbitAt hG T Yf (layerData T (supportedConfigValue T Yf V)) a α := by
  refine orbit_congr (fun c hc => ?_) hO
  refine Units.ext ?_
  rw [← exp_deviation hdef c hc]
  simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]

end Orbit

variable {S : SeqDom}

/-- At a real `A'` the bonds of `(e^{ia₀A'}U, 𝐉)` are in `G`. -/
theorem pair_bond_mem (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    (hU : ∀ b, U b ∈ G.carrier) (J : XBonds S (cube0 S n k) → Mat) {A' : XBonds S (cube0 S n k) → Mat}
    (hA : ∀ b, A' b ∈ G.lie) (κ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    pairConfig S (cubeMkPair n k A' U J) κ y ∈ G.carrier := by
  simp only [pairConfig, supportedConfigValue, cubeMkPair]
  split_ifs
  · exact G.carrier.mul_mem ((hA _).2 (a0 S)) (hU _)
  · exact G.carrier.one_mem

/-- **At a real `A'` the gauge of contours has its values in `G`.** -/
theorem cubeU_mem (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    (hU : ∀ b, U b ∈ G.carrier) (J : XBonds S (cube0 S n k) → Mat) {A' : XBonds S (cube0 S n k) → Mat}
    (hA : ∀ b, A' b ∈ G.lie) (x : Site (SequenceAverages.N0 S)) :
    cubeU S n k (cubeMkPair n k A' U J) x ∈ G.carrier := by
  have hV := pair_bond_mem n k hU J hA
  exact G.carrier.mul_mem (G.carrier.inv_mem (treeGauge_mem_sub _ hV _ _)) (treeGauge_mem_sub _ hV _ _)

end RetainedSmallField
end CoreLean

end
