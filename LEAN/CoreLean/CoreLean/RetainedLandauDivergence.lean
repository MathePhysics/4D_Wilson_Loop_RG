module

public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.BlockFormDirichletProjection
public import CoreLean.CubicGradient

@[expose] public section

/-! The scalar identities and analyticity for a retained divergence-form pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds
  PairConcrete ConcretePairing CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

/-- The gauge function takes values in the retained scalar space. -/
theorem dirichletGaugeFunction_supported {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (A : Forms) :
    piF0 hG d.ΩD (dirichletGaugeFunction S hG d A) = dirichletGaugeFunction S hG d A :=
  (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log _).1
/-- The supported scalar Laplacian of the gauge function equals its
remainder-projected divergence. -/
theorem dirichletGaugeFunction_compressed_lap {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hQ : ∀ f : Scalars, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f)
    (A : Forms) :
    piF0 hG d.ΩD (Lap (aC S) d.U (dirichletGaugeFunction S hG d A)) =
      RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U A) := by
  let P := piF0 hG d.ΩD
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let lam := dirichletGaugeFunction S hG d A
  let f := Ds1L (aC S) d.U A
  have hSup : P lam = lam := dirichletGaugeFunction_supported hG d A
  have hAvg : Qpseq S d.inN d.log d.U lam = 0 :=
    (hQ lam hSup).symm.trans (dirichletGaugeFunction_average S hG d hKD A)
  have hFres (z : Scalars) : P (F z) = F z := (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log z).1
  have hRres : P (R f) = R f := by
    change P (P f - Xop (piB S hG d.ΩD) F (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U) f) = _
    rw [map_sub, piF0_idem, Xop_apply, hFres]
    rfl
  have hInv : P (DeltaP S d.inN d.log d.U d.aa lam) = R f :=
    (P_T_cinv (piF0_idem hG d.ΩD) hK0 (R f)).trans hRres
  have hDelta : DeltaP S d.inN d.log d.U d.aa lam = Lap (aC S) d.U lam := by
    simp only [DeltaP, LinearMap.add_apply, constraintOp0, LinearMap.comp_apply,
      hAvg, map_zero, add_zero]
    rfl
  exact hDelta ▸ hInv

/-- The divergence-form current is a complex-linear function of its three inputs. -/
def landauDivergenceCurrentL (V : Config N (SequenceAverages.N0 S)) :
    (TwoForms × Scalars × Forms) →ₗ[ℂ] Forms where
  toFun q := landauDivergenceCurrent V q.1 q.2.1 q.2.2
  map_add' q q' := by
    change Ds2 (aC S) V (q.1 + q'.1) + D0L (aC S) V (q.2.1 + q'.2.1) + (q.2.2 + q'.2.2) = _
    have h := Ds2_add_smul (aC S) V q.1 q'.1 1
    rw [one_smul, one_smul] at h
    rw [h, map_add]
    change _ = (Ds2 (aC S) V q.1 + D0L (aC S) V q.2.1 + q.2.2) +
      (Ds2 (aC S) V q'.1 + D0L (aC S) V q'.2.1 + q'.2.2)
    abel
  map_smul' c q := by
    change Ds2 (aC S) V (c • q.1) + D0L (aC S) V (c • q.2.1) + c • q.2.2 =
      c • (Ds2 (aC S) V q.1 + D0L (aC S) V q.2.1 + q.2.2)
    rw [Ds2_smul, map_smul, smul_add, smul_add]

/-- Holomorphy in the divergence-form second entry at each invertible pair. -/
theorem dirichletGpi_analyticAt_divergence_current {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hK : IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) -
        dirichletDeltaPi S hG {d with J := landauDivergenceCurrent d.U K ψ p})))
    (f : Forms) :
    AnalyticAt ℂ (fun q : TwoForms × Scalars × Forms =>
      dirichletGpi S hG {d with J := landauDivergenceCurrent d.U q.1 q.2.1 q.2.2} f) (K, ψ, p) := by
  have hJ : AnalyticAt ℂ (fun q : TwoForms × Scalars × Forms =>
      landauDivergenceCurrent d.U q.1 q.2.1 q.2.2) (K, ψ, p) :=
    (landauDivergenceCurrentL d.U).toContinuousLinearMap.analyticAt _
  exact dirichletGpi_analyticAt_current S hG d hJ hK f

end

end CoreLean.WalkLocal
