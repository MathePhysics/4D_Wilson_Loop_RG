import CoreLean.PairDirichletLayerPerturbation
import CoreLean.PropagatorsCorWeighted
import CoreLean.PairOperators

/-! The background variation of the unperturbed layer block. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFAnalytic
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "Green[" hG "," U "," ΩD "]" =>
  GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

set_option maxRecDepth 4096 in
/-- Analyticity of a scaled layer entry along a family with analytic
averages and vector Green operator. -/
theorem scaledLayerAverageGreenEntry_analyticAt
    {U : ℂ → Config N (SequenceAverages.N0 S)} {F : ℂ → Module.End ℂ Forms} {z₀ : ℂ}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun z => Q[U z] A) z₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun z => F z A) z₀)
    (b p : LBond S) (Z : Mat) :
    AnalyticAt ℂ (fun z => scaledLayerAverageGreenEntry S (U z) (F z) b p Z) z₀ := by
  classical
  let μ : LBond S → Mat := Pi.single p Z
  have hs : AnalyticAt ℂ (fun z => Qs[U z] μ) z₀ := by
    unfold SequenceAverages.QseqStar pairLB
    exact transpose_analyticAt _ _ _ hQ analyticAt_const
  let A (z : ℂ) := F z (Qs[U z] μ)
  have hA : AnalyticAt ℂ A z₀ := clm_apply_analyticAt (eclm_analyticAt hF) hs
  let basis := Module.finBasis ℂ Forms
  have he (z : ℂ) : Q[U z] (A z) b =
      ∑ i, basis.repr (A z) i • Q[U z] (basis i) b := by
    calc
      _ = Q[U z] (∑ i, basis.repr (A z) i • basis i) b :=
        congrArg (fun a : Forms => Q[U z] a b) (basis.sum_repr (A z)).symm
      _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  have hEval : AnalyticAt ℂ (fun z => Q[U z] (A z) b) z₀ := by
    simp only [he]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have hCoeff : AnalyticAt ℂ (fun z => basis.repr (A z) i) z₀ :=
      ((basis.coord i).toContinuousLinearMap.analyticAt _).comp_of_eq hA rfl
    exact hCoeff.smul (analyticAt_pi_iff.1 (hQ (basis i)) b)
  exact hEval.fun_const_smul

/-- The change in a retained scaled layer entry from the center of a
complex background disc to parameter one, using the uniform Green bound
on the disc. -/
theorem retained_scaled_layer_green_entry_move_sub_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ : Config N (SequenceAverages.N0 S)}
    (U : ℂ → Config N (SequenceAverages.N0 S))
    {R r β₀ ε B₀ Bβ B'₀ B'β K : ℝ} (hR : 1 < R) (hr : 0 < r)
    (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K) (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hSpacing : 3 * (Real.log S.L / RM) ≤ r / 2)
    (hSum : S.toContSeq.r1 1 (r / 4) ≤ RM)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) R,
      VectorPhysicalPropagatorClaims hG ΩD U₀ (U z) r β₀ ε B₀ Bβ B'₀ B'β)
    (hRow : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S (U z) A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hQ : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms, AnalyticAt ℂ (fun z => Q[U z] A) z₀)
    (hF : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms,
      AnalyticAt ℂ (fun z => Green[hG,U z,ΩD] A) z₀)
    (b p : LBond S) (Z : Mat) :
    let B := B₀ * (S.L : ℝ)^3 * S.toContSeq.c1 1 (r / 4)
    let E := 192 * (N : ℝ) * K^2 * averagingWeightLoss S (r / 8)^2 * B
    ‖scaledLayerAverageGreenEntry S (U 1) Green[hG,U 1,ΩD] b p Z -
      scaledLayerAverageGreenEntry S (U 0) Green[hG,U 0,ΩD] b p Z‖ ≤
      (2 * E / R) * Real.exp (-(r / 8 * dB S (layerInitialCenter b) (layerInitialCenter p))) *
        ‖Z‖ := by
  intro B E
  let f (z : ℂ) := scaledLayerAverageGreenEntry S (U z) Green[hG,U z,ΩD] b p Z
  have hAnalytic : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) :=
    fun z hz => (scaledLayerAverageGreenEntry_analyticAt (hQ z hz) (hF z hz) b p Z).differentiableAt.differentiableWithinAt
  let e := Real.exp (-(r / 8 * dB S (layerInitialCenter b) (layerInitialCenter p)))
  have hBound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ E * e * ‖Z‖ :=
    retained_scaled_layer_green_entry_le hG hr hB₀ hK hRM hSpacing hSum
      (hP z hz) (hRow z hz) b p Z
  change ‖f 1 - f 0‖ ≤ (2 * E / R) * e * ‖Z‖
  exact (PairOperators.schwarz_difference hR hAnalytic hBound).trans_eq (by ring)

open scoped Classical in
set_option maxRecDepth 4096 in
/-- Invert a perturbed layer block at the end of the background disc.
Both the background change and current correction enter the same
smallness condition. -/
theorem retainedLayerGreenInverse_of_disc {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : ℂ → Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {R r δ γ β₀ ε B₀ Bβ B'₀ B'β K Cπ : ℝ}
    (hR : 1 < R) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 8)
    (hγ : 0 < γ) (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K) (hCπ : 0 ≤ Cπ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hSpacing : 3 * (Real.log S.L / RM) ≤ r / 2)
    (hSum : S.toContSeq.r1 1 (r / 4) ≤ RM)
    (hSumδ : S.toContSeq.r1 1 (δ / 4) ≤ RM)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) R,
      VectorPhysicalPropagatorClaims hG ΩD (U 0) (U z) r β₀ ε B₀ Bβ B'₀ B'β)
    (hRow : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S (U z) A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hQ : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms, AnalyticAt ℂ (fun z => Q[U z] A) z₀)
    (hF : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms,
      AnalyticAt ℂ (fun z => Green[hG,U z,ΩD] A) z₀)
    (hReal : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD,
        Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))) c.val ∈ G.lie)
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν)
          (Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))))).re) :
    let B := B₀ * (S.L : ℝ)^3 * S.toContSeq.c1 1 (r / 4)
    let E := 192 * (N : ℝ) * K^2 * averagingWeightLoss S (r / 8)^2 * B
    (∀ (b p : retainedLayerBonds S ΩD) (Z : Mat),
      ‖scaledLayerAverageGreenEntry S (U 1) F b.val p.val Z -
        scaledLayerAverageGreenEntry S (U 1) Green[hG,U 1,ΩD] b.val p.val Z‖ ≤
        Cπ * Real.exp (-δ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    Real.sqrt N * (Cπ + 2 * E / R) * layerKernelSummationConstant S δ ≤ γ / 4 →
    let H := retainedLayerGreenKernel hG (U 1) F (ΩD := ΩD)
    IsUnit (kerLin H) ∧
    ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse (kerLin H) (single p Z)).ofLp b‖ ≤
        2 / γ * Real.exp (-(min (δ / 2)
          (γ * δ / (6 * (Real.sqrt N * (E + 1)) * layerKernelSummationConstant S δ))) *
          dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  intro B E hCurrent hSmall H
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have h₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR₀
  have hE : 0 ≤ E := by
    dsimp only [E, B, Summation.ContSeq.c1]
    positivity
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 18) (Nat.cast_nonneg S.L)).trans hRM
  have hRate (b p : LBond S) :
      Real.exp (-(r / 8 * dB S (layerInitialCenter b) (layerInitialCenter p))) ≤
      Real.exp (-δ * dB S (layerInitialCenter b) (layerInitialCenter p)) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hδr (dB_nonneg S _ _)))
  refine retainedLayerGreenKernel_inverse hG (U 0) (U 1) Green[hG,U 0,ΩD]
    F hδ hγ (by positivity : 0 < E + 1)
    (by positivity : 0 ≤ Cπ + 2 * E / R) hRM₂ hSumδ hReal hPos ?_ ?_ hSmall
  · intro b p Z
    refine (retained_scaled_layer_green_entry_le hG hr hB₀ hK hRM hSpacing hSum
        (hP 0 h₀) (hRow 0 h₀) b.val p.val Z).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hE] : E ≤ E + 1)
      (hRate b.val p.val) (Real.exp_pos _).le (by positivity)) (norm_nonneg Z)
  · intro b p Z
    let a := scaledLayerAverageGreenEntry S (U 1) F b.val p.val Z
    let v := scaledLayerAverageGreenEntry S (U 1) Green[hG,U 1,ΩD] b.val p.val Z
    let u := scaledLayerAverageGreenEntry S (U 0) Green[hG,U 0,ΩD] b.val p.val Z
    let w := Real.exp (-δ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val))
    change ‖a - u‖ ≤ (Cπ + 2 * E / R) * w * ‖Z‖
    have he : a - u = (a - v) + (v - u) := by abel
    have hMove : ‖v - u‖ ≤ (2 * E / R) * w * ‖Z‖ :=
      (retained_scaled_layer_green_entry_move_sub_le hG U hR hr hB₀ hK hRM
        hSpacing hSum hP hRow hQ hF b.val p.val Z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRate b.val p.val)
          (by positivity)) (norm_nonneg Z))
    rw [he]
    calc
      _ ≤ ‖a - v‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ Cπ * w * ‖Z‖ + (2 * E / R) * w * ‖Z‖ := add_le_add (hCurrent b p Z) hMove
      _ = _ := by ring

open scoped Classical in
set_option maxRecDepth 4096 in
/-- Invert the actual first-order layer block at the end of the disc.
Both the background change and current correction enter the same
smallness condition. -/
theorem retained_dirichlet_Gpi_layer_inverse_of_disc {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : ℂ → Config N (SequenceAverages.N0 S))
    (J : Forms) {R r δ γ β₀ ε B₀ Bβ B'₀ B'β K Cπ : ℝ}
    (hR : 1 < R) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 8)
    (hγ : 0 < γ) (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K) (hCπ : 0 ≤ Cπ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hSpacing : 3 * (Real.log S.L / RM) ≤ r / 2)
    (hSum : S.toContSeq.r1 1 (r / 4) ≤ RM)
    (hSumδ : S.toContSeq.r1 1 (δ / 4) ≤ RM)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) R,
      VectorPhysicalPropagatorClaims hG ΩD (U 0) (U z) r β₀ ε B₀ Bβ B'₀ B'β)
    (hRow : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S (U z) A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hQ : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms, AnalyticAt ℂ (fun z => Q[U z] A) z₀)
    (hF : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms,
      AnalyticAt ℂ (fun z => Green[hG,U z,ΩD] A) z₀)
    (hReal : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD,
        Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))) c.val ∈ G.lie)
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν)
          (Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))))).re) :
    let d : PairConcrete.Data S N := ⟨fun _ => True, logM, U 1, J, 1, S.ef ⁻¹' ΩD⟩
    let B := B₀ * (S.L : ℝ)^3 * S.toContSeq.c1 1 (r / 4)
    let E := 192 * (N : ℝ) * K^2 * averagingWeightLoss S (r / 8)^2 * B
    (∀ (b p : retainedLayerBonds S ΩD) (Z : Mat),
      ‖scaledLayerAverageGreenEntry S (U 1) (PairConcrete.dirichletGpi S hG d) b.val p.val Z -
        scaledLayerAverageGreenEntry S (U 1) Green[hG,U 1,ΩD] b.val p.val Z‖ ≤
        Cπ * Real.exp (-δ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    Real.sqrt N * (Cπ + 2 * E / R) * layerKernelSummationConstant S δ ≤ γ / 4 →
    let H := retainedLayerGreenKernel hG (U 1) (PairConcrete.dirichletGpi S hG d) (ΩD := ΩD)
    IsUnit (kerLin H) ∧
    ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse (kerLin H) (single p Z)).ofLp b‖ ≤
        2 / γ * Real.exp (-(min (δ / 2)
          (γ * δ / (6 * (Real.sqrt N * (E + 1)) * layerKernelSummationConstant S δ))) *
          dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  intro d B E hCurrent hSmall H
  exact retainedLayerGreenInverse_of_disc hG U (PairConcrete.dirichletGpi S hG d)
    hR hr hδ hδr hγ hB₀ hK hCπ hRM hSpacing hSum hSumδ hP hRow hQ hF hReal hPos
    hCurrent hSmall

end

end CoreLean.WalkLocal
