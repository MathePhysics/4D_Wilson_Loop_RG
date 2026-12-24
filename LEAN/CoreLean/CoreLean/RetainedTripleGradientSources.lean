module

public import CoreLean.RetainedTripleOperators
public import CoreLean.RetainedTripleLinearisingTranspose

@[expose] public section

/-! The three actual divergence sources of the supported triple gradient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

/-- The sources obtained by inserting the triple's Hessian decomposition
in the physical gradient formula. -/
def retainedTripleGradientSource (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD]) (F : Rows[ΩD] →ₗ[ℂ] Source)
    (A' : Forms) : Source :=
  let H := retainedTripleLift hG ΩD op
  let Ht := retainedDivergenceLiftTranspose ΩD H
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let ν := D A'
  let A := A' - H ν
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'
  let n := N0 (aC S) hG V A
  let μ₁ := Ht (n + Δ A)
  let μ₂ := Ht J
  let s := F ν
  (-s.1, -s.2.1, piF1 hG (S.ef ⁻¹' ΩD)
    (n - s.2.2 - retainedConstraintTranspose ΩD d.toLinearMap μ₁ -
      retainedConstraintTranspose ΩD d₃.toLinearMap μ₂))

/-- The physical gradient is the compressed divergence combination of
the exact three sources, and those sources are complex Lie-valued. -/
theorem retainedTripleGradientSource_spec (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D : Forms → Rows[ΩD]) (F : Rows[ΩD] →ₗ[ℂ] Source) (A' : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A'.val) (hν : ∀ c, D A'.val c ∈ G.lieC)
    (hF : RetainedTripleLieSource G (F (D A'.val)) ∧
      retainedTripleCompress hG ΩD (hessLin (aC S) hG (aC_ne S) V (op.H (D A'.val)).val) =
        retainedTripleCompress hG ΩD (retainedTripleSource V (F (D A'.val)))) :
    RetainedTripleLieSource G (retainedTripleGradientSource hG ΩD V J op D F A'.val) ∧
    retainedTripleCompress hG ΩD (retainedTripleSource V (retainedTripleGradientSource hG ΩD V J op D F A'.val)) =
      retainedTripleGradient hG ΩD V J op D A' := by
  let P := retainedTripleCompress hG ΩD
  let H := retainedTripleLift hG ΩD op
  let Ht := retainedDivergenceLiftTranspose ΩD H
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let ν := D A'.val
  let A := A'.val - H ν
  let s := F ν
  let n := N0 (aC S) hG V A
  let μ₁ := Ht (n + Δ A)
  let μ₂ := Ht J
  let u := retainedConstraintTranspose ΩD (fderiv ℂ D A'.val).toLinearMap μ₁
  let v := retainedConstraintTranspose ΩD
    (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'.val).toLinearMap μ₂
  let g := n - s.2.2 - u - v
  have hg : retainedTripleGradientSource hG ΩD V J op D F A'.val = (-s.1, -s.2.1, piF1 hG (S.ef ⁻¹' ΩD) g) := rfl
  rw [hg]
  obtain ⟨hK, hAnti, hψ, _⟩ := hF.1
  refine ⟨⟨fun i j x => (G.lieCSubmodule hG).neg_mem (hK i j x), ?_,
    fun x => (G.lieCSubmodule hG).neg_mem (hψ x), QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) g⟩, ?_⟩
  · intro i j x
    change -s.1 i j x = -(-s.1 j i x)
    exact congrArg Neg.neg (hAnti i j x)
  have hΔ : P (Δ (H ν)) = P (retainedTripleSource V s) := by
    rw [retainedTripleLift_eq hG ΩD op ν hν]
    exact hF.2
  have hGrad := retainedTripleGradient_formula hG ΩD V hV J op D A' hD
  change retainedTripleGradient hG ΩD V J op D A' = P (n - Δ (H ν) - u - v) at hGrad
  rw [hGrad]
  let D₀ := D0L (aC S) V
  let D₁ := Ds2 (aC S) V
  have h0 : D₁ (0 : Tensors) = 0 := by
    funext i x
    simp [D₁, Ds2, Dbw, Ad]
  have hNeg : D₁ (-s.1) = -D₁ s.1 := by
    simpa only [D₁, zero_add, neg_one_smul, show Ds2 (aC S) V (0 : Tensors) = 0 from h0] using
      Ds2_add_smul (aC S) V (0 : Tensors) s.1 (-1 : ℂ)
  change P (D₁ (-s.1) + D₀ (-s.2.1) + piF1 hG (S.ef ⁻¹' ΩD) g) = P (n - Δ (H ν) - u - v)
  rw [hNeg]
  simp only [map_add, map_sub, map_neg]
  have hProj : P (piF1 hG (S.ef ⁻¹' ΩD) g) = P g := retainedTripleCompress_self hG ΩD (P g)
  rw [hProj, hΔ]
  change -(P (D₁ s.1)) + -(P (D₀ s.2.1)) + P (n - s.2.2 - u - v) =
    P n - P (D₁ s.1 + D₀ s.2.1 + s.2.2) - P u - P v
  simp only [map_add, map_sub]
  abel

end

end CoreLean.WalkLocal
