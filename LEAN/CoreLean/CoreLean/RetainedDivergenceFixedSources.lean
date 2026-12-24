module

public import CoreLean.RetainedDivergenceFixedCubicTranspose

@[expose] public section

/-! The two concrete source decompositions of the retained potential gradients. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet SmallFieldBlocks SFBounds WalkGSeries
open scoped Classical Matrix.Norms.L2Operator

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
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The undifferentiated part common to the two gradients. The cubic
action gradient is read on the retained fine space. -/
def retainedDivergenceFixedValueSource (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (Δ : Module.End ℂ Forms) (A' : Forms) : Forms :=
  let H := retainedLinearisingHpi hG ΩD V J
  let v := H (D A')
  let A := A' - v
  let F := dirichletGpi S hG (retainedFunctionalData ΩD V J)
  let μ := retainedLayerInverseL hG ΩD V F (retainedLayerExtendL ΩD (D A'))
  let Ht := retainedLinearisingHpiTranspose hG ΩD V J
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'
  piF1 hG (S.ef ⁻¹' ΩD) (N0 (aC S) hG V A) - QseqStar S (fun _ => True) LogU V μ +
    constraintOp S (fun _ => True) LogU V 1 v -
    retainedConstraintTranspose ΩD d.toLinearMap (Ht (N0 (aC S) hG V A + Δ A)) -
    retainedConstraintTranspose ΩD d₃.toLinearMap (Ht J)

/-- The three actual sources for the potential V. -/
def retainedDivergenceFixedSourcesZero (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD]) (A' : Forms) : Source :=
  let d := retainedFunctionalData ΩD V J
  let v := retainedLinearisingHpi hG ΩD V J (D A')
  let Δ := hessLin (aC S) hG (aC_ne S) V
  (-retainedDivergenceVertexTensorL hG d K v,
    retainedFunctionalGauge hG ΩD V v - retainedDivergenceVertexScalarL hG d K ψ p v,
    retainedDivergenceFixedValueSource hG ΩD V J D Δ A' - retainedDivergenceVertexValueL hG d K ψ p v)

/-- The gauge correction cancels in the leading Hessian term for Vπ. -/
def retainedDivergenceFixedSourcesOne (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (A' : Forms) : Source :=
  let v := retainedLinearisingHpi hG ΩD V J (D A')
  let Δπ := hessLin (aC S) hG (aC_ne S) V - dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
  (0, retainedFunctionalGauge hG ΩD V v, retainedDivergenceFixedValueSource hG ΩD V J D Δπ A')

/-- Both actual gradients have the three displayed divergence sources on
the supported fine space. -/
theorem retainedDivergence_fixed_gradient_sources (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD]) (A' : Lie[hG]) :
    let J := landauDivergenceCurrent V K ψ p
    let d := retainedFunctionalData ΩD V J
    let P := piF1 hG d.ΩD
    let S₀ := retainedDivergenceFixedSourcesZero hG ΩD V J K ψ p D A'.val
    let S₁ := retainedDivergenceFixedSourcesOne hG ΩD V J D A'.val
    RetainedPotentialGradientFormulas hG ΩD V J D A' →
    RetainedPotentialHessianMinimiser hG ΩD V J →
    (∀ v, dirichletDeltaPi S hG d v = landauDivergenceCurrent V
      (retainedDivergenceVertexTensorL hG d K v)
      (retainedDivergenceVertexScalarL hG d K ψ p v) (retainedDivergenceVertexValueL hG d K ψ p v)) →
    P (landauDivergenceCurrent V S₀.1 S₀.2.1 S₀.2.2) =
      P (retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotential hG ΩD V J D A.val) A') ∧
    P (landauDivergenceCurrent V S₁.1 S₁.2.1 S₁.2.2) =
      P (retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG ΩD V J D A.val) A') := by
  intro J d P S₀ S₁ hGrad hHess hVertex
  let v := retainedLinearisingHpi hG ΩD V J (D A'.val)
  let T := A'.val - v
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Cπ := dirichletDeltaPi S hG d
  let F := dirichletGpi S hG d
  let μ := retainedLayerInverseL hG ΩD V F (retainedLayerExtendL ΩD (D A'.val))
  let Q := QseqStar S (fun _ => True) LogU V μ
  let Qv := constraintOp S (fun _ => True) LogU V 1 v
  let Rv := retainedFunctionalGauge hG ΩD V v
  let Y := N0 (aC S) hG V T
  let Lt := retainedLinearisingHpiTranspose hG ΩD V J
  let δt := retainedConstraintTranspose ΩD (fderiv ℂ D A'.val).toLinearMap
  let δ₃t := retainedConstraintTranspose ΩD
    (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'.val).toLinearMap
  have hH : P (Δ v) = P (Q + Cπ v - D0 (aC S) V Rv - Qv) := hHess (D A'.val)
  have hLP (W : Forms) : P (piF1 hG Set.univ W) = P W := piF1_D_univ hG d.ΩD W
  have hP : P (P Y) = P Y := piF1_idem hG d.ΩD Y
  let k := retainedDivergenceVertexTensorL hG d K v
  let s := retainedDivergenceVertexScalarL hG d K ψ p v
  let m := retainedDivergenceVertexValueL hG d K ψ p v
  have hv := hVertex v
  change Cπ v = Ds2 (aC S) V k + D0L (aC S) V s + m at hv
  let Δπ := Δ - Cπ
  have hS₀ : S₀ = (-k,Rv - s,retainedDivergenceFixedValueSource hG ΩD V J D Δ A'.val - m) := by
    unfold S₀ retainedDivergenceFixedSourcesZero k s m Rv Δ d v
    rfl
  have hS₁ : S₁ = (0,Rv,retainedDivergenceFixedValueSource hG ΩD V J D Δπ A'.val) := rfl
  have hVal (Δs : Module.End ℂ Forms) : retainedDivergenceFixedValueSource hG ΩD V J D Δs A'.val =
      P Y - Q + Qv - δt (Lt (Y + Δs T)) - δ₃t (Lt J) := rfl
  have hG' (Δs : Module.End ℂ Forms) : retainedPotentialGradientExpression hG ΩD V J D Δs A'.val =
      Y - Δs v - δt (Lt (Y + Δs T)) - δ₃t (Lt J) := rfl
  constructor
  · rw [hS₀,hGrad.1,hLP,hG' Δ]
    dsimp only [landauDivergenceCurrent,Prod.fst,Prod.snd]
    rw [hVal Δ]
    have hNeg : Ds2 (aC S) V (-k) = -Ds2 (aC S) V k := by
      rw [← neg_one_smul ℂ k,Ds2_smul,neg_one_smul]
    have hD : D0 (aC S) V (Rv - s) = D0 (aC S) V Rv - D0L (aC S) V s := map_sub (D0L (aC S) V) _ _
    rw [hNeg,hD]
    simp only [map_add,map_sub,map_neg,hP]
    rw [hH,hv]
    simp only [map_add,map_sub]
    abel
  · rw [hS₁,hGrad.2,hLP,hG' Δπ]
    dsimp only [landauDivergenceCurrent,Prod.fst,Prod.snd]
    rw [hVal Δπ]
    have hZero : Ds2 (aC S) V 0 = 0 := by
      simpa only [zero_smul] using Ds2_smul (aC S) V (0 : ℂ) K
    rw [hZero,zero_add]
    simp only [show Δπ v = Δ v - Cπ v from rfl,map_add,map_sub,hP]
    rw [hH]
    simp only [map_add,map_sub]
    abel

end

end CoreLean.WalkLocal
