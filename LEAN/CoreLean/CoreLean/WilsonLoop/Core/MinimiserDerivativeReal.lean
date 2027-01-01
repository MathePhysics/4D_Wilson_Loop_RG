module

public import CoreLean.RetainedAdmissiblePrincipalHolomorphy
public import CoreLean.RetainedVariationalTangent
public import CoreLean.WilsonLoop.Core.BackgroundFieldLift
public import CoreLean.WilsonLoop.Core.GaugedMoveDerivative
public import CoreLean.WilsonLoop.Core.RetainedLayerInverse

/-!
# The derivative of a minimiser along real data

Core, `eq:flow-derivative`, at a real critical base `U`: along a line `tδ` of the data the gauged
move `𝒢(φ(tδ); U)` of the background field has the derivative `ia₀(H₁μ - D_Uκ)U`.  Here `μ` is the
derivative of the constraint field, and `iκ` is the derivative at zero, in the direction `H₁μ`, of
the gauge transformation of a gauged move of `U`.

## Main definitions

* `CoreLean.RetainedVariational.moveGaugeDeriv`: the linear map `A ↦ κ`.

## Main statements

* `CoreLean.RetainedVariational.retainedLinearisingHpi_eq_zero`: a field in the range of `H_π`
  whose averages vanish is zero.
* `CoreLean.RetainedVariational.DataActionSlice.hasDerivAt_constraintChartMove`: the derivative.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`, `eq:localised-minimiser-move`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter WalkLocal
  RetainedUnit RetainedGauge WilsonLoop
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))
local notation "J₀" => current (aC S) hG U

/-- **A field in the range of `H_π` whose averages vanish is zero**, since `QH_π = 1` on the
functions with values in `𝔤^c` and `H_π` reads the projection of its argument only. -/
theorem retainedLinearisingHpi_eq_zero {J : Forms} (hQ : SupportedAveragesLieC hG Ω U)
    (hπ : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U
        (dirichletGpi S hG (⟨fun _ ↦ True, logM, U, J, 1, S.ef ⁻¹' Ω⟩ : Data S N)))))
    {ν : retainedLayerBonds S Ω → Mat}
    (h : ∀ c ∈ retainedLayerBonds S Ω,
      Qseq S (fun _ ↦ True) logM U (retainedLinearisingHpi hG Ω U J ν) c = 0) :
    retainedLinearisingHpi hG Ω U J ν = 0 := by
  obtain ⟨F, hF⟩ : ∃ F, F =
    dirichletGpi S hG (⟨fun _ ↦ True, logM, U, J, 1, S.ef ⁻¹' Ω⟩ : Data S N) := ⟨_, rfl⟩
  rw [← hF] at hπ
  let ν' : retainedLayerBonds S Ω → Mat := fun c ↦ piProj hG (ν c)
  have hH (η : retainedLayerBonds S Ω → Mat) : retainedLinearisingHpi hG Ω U J η =
      F (QseqStar S (fun _ ↦ True) logM U
        (retainedLayerInverseL hG Ω U F (retainedLayerExtendL Ω η))) := by
    rw [hF]; rfl
  have he : retainedLayerExtendL Ω ν' =
      piFunOn hG (retainedLayerBonds S Ω) (retainedLayerExtendL Ω ν) := by
    funext c
    rw [retainedLayerExtendL_eq, retainedLayerExtendL_eq]
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · rw [piFunOn_apply_of_mem _ hc]
      simp [extendLayerData, hc, ν']
    · rw [piFunOn_apply_of_notMem _ hc]
      simp [extendLayerData, hc]
  have hν : retainedLinearisingHpi hG Ω U J ν' = retainedLinearisingHpi hG Ω U J ν := by
    rw [hH, hH, he, retainedLayerInverseL_eq_cinv, cinv_P (piFunOn_idem _)]
  have hzero : ν' = 0 := by
    funext c
    have h₁ := retained_landau_layer_rightInverse hG Ω U F hπ
      (fun A ↦ by rw [hF]; exact P_cinv (piF1_idem hG _) A) hQ ν'
      (fun c ↦ proj_mem hG (ν c)) c
    rw [← retainedLayerExtendL_eq, ← hH, hν, h c.val c.property] at h₁
    exact h₁.symm
  rw [← hν, hzero, map_zero]

/-- **The derivative `κ` of the transformation of a gauged move of `U`** at zero, in the direction
`A`: the transformation of `𝒢(tA; U)` is `1 + itκ + O(t²)`. -/
def moveGaugeDeriv (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    Matrix (Fin N) (Fin N) ℂ :=
  -Complex.I • fderiv ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦
    (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) x :
      Matrix (Fin N) (Fin N) ℂ)) 0 A

/-- The transformation of a gauged move is holomorphic at the form zero, where the averages and the
transports of `U` are in their charts. -/
theorem analyticAt_principalAdmissibleTransformation_zero
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U U p)
    (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun A : Forms ↦ (principalAdmissibleTransformation S .mean U
      (AverageHolo.moveC U (aC S • A)) x : Mat)) 0 := by
  have hp := (determiningBlockOfFine S x).val.1.le_refl
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block S .mean
    (determiningBlockOfFine S x) (fun j hj ↦ hSize j (hj.trans_le ?_)) (fun _ ↦ U) (fun A ↦ A) 0
    (fun _ _ _ _ ↦ analyticAt_const)
    (fun μ z _ _ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦
      Mat) z ∘L ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) μ).analyticAt 0) ?_ x
    (mem_determiningBlockOfFine S x)
  · exact (determiningBlockOfFine S x).property.1
  · rw [smul_zero, RelativeAverage.moveC_zero]
    exact hchart _

/-- **The derivative of a minimiser along real data** (Core, `eq:flow-derivative`, at a real critical
base): if the background field `φ` vanishes at the zero data and is differentiable there, and has
the averages `μ` to the first order along the line `tδ`, then the gauged move `𝒢(φ(tδ); U)` has the
derivative `ia₀(H₁μ - D_Uκ)U` at `t = 0`, with `κ = moveGaugeDeriv S U (H₁μ)`. -/
theorem DataActionSlice.hasDerivAt_constraintChartMove {φ : Rows → Forms} {δ μ : Rows}
    {b : ℝ → Rows} (h : DataActionSlice hG Ω U φ δ b) (hb : HasDerivAt b μ 0)
    (hμ : ∀ c, μ c ∈ G.lieC) (hφ₀ : φ 0 = 0) (hφ : DifferentiableAt ℂ φ 0)
    (hK : ∀ c ∈ retainedLayerBonds S Ω, Qseq S (fun _ ↦ True) logM U (fderiv ℂ φ 0 δ) c = μ c)
    (hπ : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U
        (dirichletGpi S hG (⟨fun _ ↦ True, logM, U, J₀, 1, S.ef ⁻¹' Ω⟩ : Data S N)))))
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U U p)
    (ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    HasDerivAt (fun t : ℂ ↦ (constraintChartMove S U (φ (t • δ)) ν x : Mat))
      ((Complex.I * aC S) • (dirichletH1 hG Ω U J₀ μ ν x -
        D0 (aC S) U (moveGaugeDeriv S U (dirichletH1 hG Ω U J₀ μ)) ν x) * (U ν x : Mat)) 0 := by
  -- the background field along the line
  have hline : HasDerivAt (fun t : ℂ ↦ φ (t • δ)) (fderiv ℂ φ 0 δ) 0 := by
    have h₁ : HasDerivAt (fun t : ℂ ↦ t • δ) δ 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const δ).congr_deriv (one_smul ℂ δ)
    exact hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h₁ (zero_smul ℂ δ).symm
  have hreal : HasDerivAt (fun t : ℝ ↦ φ (t • δ)) (fderiv ℂ φ 0 δ) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h₂ := (hline.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) h₁
      Complex.ofReal_zero.symm
    refine (h₂.congr_deriv (one_smul ℂ _)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact congrArg φ (Complex.coe_smul t δ).symm
  have hlift : fderiv ℂ φ 0 δ = dirichletH1 hG Ω U J₀ μ :=
    h.eq_dirichletH1 hb hμ hreal hK fun ν hν ↦ retainedLinearisingHpi_eq_zero h.average hπ hν
  rw [hlift] at hline
  -- the transformation of the move along the line
  have hg (y : Site (SequenceAverages.N0 S)) :
      HasDerivAt (fun t : ℂ ↦ (principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • φ (t • δ))) y : Mat))
        (Complex.I • moveGaugeDeriv S U (dirichletH1 hG Ω U J₀ μ) y) 0 := by
    have h₁ := (analyticAt_principalAdmissibleTransformation_zero hSize hchart y).differentiableAt.hasFDerivAt
    have h₂ := h₁.comp_hasDerivAt_of_eq (0 : ℂ) hline (by rw [zero_smul, hφ₀])
    refine h₂.congr_deriv ?_
    rw [moveGaugeDeriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have ha : aC S ≠ 0 := aC_ne S
  exact hasDerivAt_gauge_moveC ha U (A := fun t ↦ φ (t • δ))
    (g := fun t ↦ principalAdmissibleTransformation S .mean U
      (AverageHolo.moveC U (aC S • φ (t • δ))))
    (κ := moveGaugeDeriv S U (dirichletH1 hG Ω U J₀ μ)) (by rw [zero_smul, hφ₀])
    (by
      rw [zero_smul, hφ₀, smul_zero, RelativeAverage.moveC_zero,
        principalAdmissibleTransformation_self]
      rfl)
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hline ν) x) fun y _ ↦ hg y

end CoreLean.RetainedVariational
