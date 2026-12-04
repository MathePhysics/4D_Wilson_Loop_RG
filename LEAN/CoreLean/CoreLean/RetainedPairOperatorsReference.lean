import CoreLean.RetainedPairOperatorsStatement
import CoreLean.PairDirichletReferenceLayer

/-! The reference block form at the unperturbed physical propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  SmallFieldBlocks SFBounds ConcretePairing BlockFormDirichlet BlockHolonomies
  BlockFormDirichlet.LayerBump PairConcrete CompressedInverse MultiscaleAverages SequenceSymmetry
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4500 in
/-- The existing Dirichlet variational proof applies at the scalar, block,
and vector inverses supplied by the common propagator theorem. -/
theorem retained_pair_reference_physical (hG : G.LieInput) (hGc : IsClosed G.mats)
    {ΩD : Set Torus} (hWide : S.IsWide ΩD) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hUnit : RetainedPropagatorInvertible hG ΩD U) (hPos : RetainedPropagatorPositivity hG ΩD U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    {CQ εp : ℝ} (hCQ : 3 ≤ CQ) (hε : 0 ≤ εp)
    (hεb : εp ≤ LayerBump.blockFormPlaquetteThreshold S hG hGc)
    (hPlaq : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) :
    let Q := Qseq S (fun _ => True) logM U
    let Qs := QseqStar S (fun _ => True) logM U
    let F := GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let Y (ν : Layer[ΩD] → Mat) := Q (F (Qs (extendLayerData S ν)))
    (∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) → ∀ c : Layer[ΩD], Y ν c.val ∈ G.lie) ∧
    (∀ ν μ : Layer[ΩD] → Mat,
      pairLB S N (extendLayerData S ν) (Y μ) = pairLB S N (extendLayerData S μ) (Y ν)) ∧
    (∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) →
      (4 * torusBlockEnergyCoefficient N CQ)⁻¹ * (∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Y ν)).re) := by
  intro Q Qs F Y
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, D⟩
  let P := piF1 hG D
  let Δ := DeltaAD S hG d.inN d.log U 1 D (aC_ne S)
  have hK : UnitG' S hG d := hUnit.1
  have hM : UnitMD S hG d := hUnit.2.1
  have hF : IsUnit (ckern P Δ) := hUnit.2.2
  have hMargin (z) (hz : z ∈ S.Ω 1) (x) (hx : dist x z ≤ 2 * sp S.L S.k 1) : x ∈ ΩD := by
    rcases hWide with rfl | hWide
    · trivial
    · exact hWide x ⟨z, hz, hx.trans (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1])⟩
  have hEnergy := retained_vector_energy_real S hG d rfl rfl hU hK hM hW hQ
  have hGreen := GsD_mem_lie_of_pair_real S hG d hF hEnergy
  have hFpos (A : Forms) (hA : P A = A) (hAR : ∀ i x, A i x ∈ G.lie) :
      0 ≤ (pairForm1 (aC S) A (Δ A)).re := by
    rw [pairForm1_symm]
    by_cases hA₀ : A = 0
    · simp [hA₀]
    · exact (hPos.2.2.2.2.2 A hA hAR hA₀).2.le
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν c
    have hSol := block_solution_mem_lie S hG d (fun A _ => hQ A) hGreen
      (extendLayerData S ν) (extendLayerData_mem_lie S ν hν)
    exact hQ _ hSol c.val
  · intro ν μ
    let v := extendLayerData S ν
    let m := extendLayerData S μ
    calc
      _ = pairForm1 (aC S) (Qs v) (F (Qs m)) := (QseqStar_spec S _ _ _ _ _).symm
      _ = pairForm1 (aC S) (F (Qs v)) (Qs m) := (GsD_symm S hG d hK hM hF _ _).symm
      _ = pairForm1 (aC S) (Qs m) (F (Qs v)) := pairForm1_symm _ _ _
      _ = _ := QseqStar_spec S _ _ _ _ _
  · intro ν hν
    let C₃ := torusBlockEnergyCoefficient N 3
    let C := torusBlockEnergyCoefficient N CQ
    let mass := ∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun c _ =>
      mul_nonneg (pow_nonneg c.val.ac_pos.le _) (hs2_nonneg _)
    have hC₃ : 0 < C₃ := by unfold C₃ torusBlockEnergyCoefficient functionFieldC1; positivity
    have hC : C₃ ≤ C := by
      have hC₁ : 0 ≤ functionFieldC1 N 3 := by unfold functionFieldC1; positivity
      have hm : functionFieldC1 N 3 ≤ functionFieldC1 N CQ := by
        unfold functionFieldC1
        gcongr
      unfold C C₃ torusBlockEnergyCoefficient
      gcongr
    have hLower := LayerBump.block_form_dirichlet_from_real_operators_at_threshold S hG d hGc
      rfl rfl rfl hMargin hRM hn hU le_rfl hK hM hF hFpos hW hε hεb hPlaq ν hν
    change mass / (4 * C₃) ≤ _ at hLower
    calc
      (4 * C)⁻¹ * mass = mass / (4 * C) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ mass / (4 * C₃) := div_le_div_of_nonneg_left hmass (by positivity) (by gcongr)
      _ ≤ _ := hLower

omit [NeZero N] in
private theorem retainedPairReference_unscale {ΩD : Set Torus} (hG : G.LieInput)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD]) :
    retainedKernelValue (μ.ofLp c) = ((c.val.ac ^ 3 : ℝ) : ℂ) • retainedLayerUnscale hG μ c := by
  have ha : c.val.ac ^ 3 ≠ 0 := pow_ne_zero _ c.val.ac_pos.ne'
  dsimp only [retainedLayerUnscale, retainedKernelValue]
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_smul]

private theorem retainedPairReference_output {ΩD : Set Torus} (hG : G.LieInput)
    (U : Cfg) (F : Module.End ℂ Forms)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD])
    (hY : Qseq S (fun _ => True) logM U
      (F (QseqStar S (fun _ => True) logM U (extendLayerData S (retainedLayerUnscale hG μ)))) c.val ∈ G.lie) :
    retainedKernelValue ((kerApply (retainedLayerGreenKernel hG U F) μ).ofLp c) =
      (c.val.ac : ℂ) • Qseq S (fun _ => True) logM U
        (F (QseqStar S (fun _ => True) logM U (extendLayerData S (retainedLayerUnscale hG μ)))) c.val := by
  rw [retainedLayerGreenKernel_apply]
  change flat.symm (flat (piProj hG _)) = _
  rw [LinearEquiv.symm_apply_apply,
    RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (G.smul_mem_lie hY c.val.ac))]

private theorem retainedPairReference_hs2 {ΩD : Set Torus} (hG : G.LieInput)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD]) :
    hs2 (retainedKernelValue (μ.ofLp c)) = c.val.ac ^ 6 * hs2 (retainedLayerUnscale hG μ c) := by
  rw [retainedPairReference_unscale hG μ c, RegularAverages.hs2_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg c.val.ac_pos.le _)]
  ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2800000 in
/-- Convert the real Dirichlet block form to the normalized trace pairing
of the physical kernel inverse, leaving the analytic difference as a separate input. -/
theorem retained_pair_reference_block_of_physical (hG : G.LieInput) {ΩD : Set Torus}
    (U V : Cfg) (F₀ F : Module.End ℂ Forms) {δ₀ CQ γb CT α₁ : ℝ}
    (hA : RetainedAverageWeighted S hG U δ₀ CQ)
    {Bg : ℝ} (hG₀ : RetainedAverageGreenBound S δ₀ F₀ Bg)
    (hReal : ∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) → ∀ c : Layer[ΩD],
      Qseq S (fun _ => True) logM U (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν))) c.val ∈ G.lie)
    (hSymm : ∀ ν μ : Layer[ΩD] → Mat,
      let Y (v : Layer[ΩD] → Mat) :=
        Qseq S (fun _ => True) logM U (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S v)))
      pairLB S N (extendLayerData S ν) (Y μ) = pairLB S N (extendLayerData S μ) (Y ν))
    (hLower : ∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) →
      γb * (∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Qseq S (fun _ => True) logM U
          (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν))))).re)
    (hCQ : 0 ≤ CQ)
    (hDiff : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
        (fun c : Layer[ΩD] => dB S (layerInitialCenter c.val) y)
        (retainedLayerGreenKernel hG V F - retainedLayerGreenKernel hG U F₀)) (CT * α₁)) :
    RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀
      (Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ CQ * Bg) γb CT α₁ := by
  let R := Layer[ΩD]
  let K := retainedLayerGreenKernel hG U F₀ (ΩD := ΩD)
  let Y (ν : R → Mat) := Qseq S (fun _ => True) logM U
    (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν)))
  let unscale : L2 R (lieCE hG) → R → Mat := retainedLayerUnscale hG
  have hUnscale (μ : L2 R (lieCE hG)) (hμ : ∀ c, μ.ofLp c ∈ lieW hG) (c : R) :
      unscale μ c ∈ G.lie := G.smul_mem_lie (hμ c) _
  have hOut (μ : L2 R (lieCE hG)) (hμ : ∀ c, μ.ofLp c ∈ lieW hG) (c : R) :
      retainedKernelValue ((kerApply K μ).ofLp c) = (c.val.ac : ℂ) • Y (unscale μ) c.val :=
    retainedPairReference_output hG U F₀ μ c (hReal _ (hUnscale μ hμ) c)
  have hTrace (μ ν : L2 R (lieCE hG)) (hν : ∀ c, ν.ofLp c ∈ lieW hG) :
      (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K ν).ofLp c))) =
        pairLB S N (extendLayerData S (unscale μ)) (Y (unscale ν)) := by
    rw [extendLayerData_pair]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hOut ν hν c, retainedPairReference_unscale hG μ c, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ntr_smul, ← Complex.ofReal_mul, ← pow_succ]
  refine ⟨?_, ?_, ?_, ?_, hDiff⟩
  · intro c p
    let E := retainedAverageEntryConstant (N := N) S δ₀ CQ
    let e := Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)))
    have hE : 0 ≤ E := by dsimp only [E, retainedAverageEntryConstant]; positivity
    have hBg := hG₀.1
    have hb : 0 ≤ E * Bg * e := by positivity
    exact (retainedLayerGreenKernel_norm_le hG U F₀ c p hb (hA.scaled_entry F₀ Bg hG₀ c.val p.val)).trans_eq
      (by dsimp only [E, e]; ring)
  · intro μ hμ c
    have hY := G.smul_mem_lie (hReal _ (hUnscale μ hμ) c) c.val.ac
    rw [← hOut μ hμ c] at hY
    exact hY
  · intro μ ν hμ hν
    rw [hTrace μ ν hν, hTrace ν μ hμ]
    exact hSymm _ _
  · intro μ hμ
    change γb * (∑ c : R, hs2 (retainedKernelValue (μ.ofLp c))) ≤
      (∑ c : R, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K μ).ofLp c))).re
    simp only [hTrace μ μ hμ, retainedPairReference_hs2 hG μ]
    exact hLower (unscale μ) (hUnscale μ hμ)

end

end CoreLean.WalkLocal
