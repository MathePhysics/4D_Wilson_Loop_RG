module

public import CoreLean.ParamOneCritical
public import CoreLean.RemSmallRows
public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.StepSettingChart
public import CoreLean.RetainedDivergenceOperators

/-!
# The localisation field at parameters one

## Main statements

* `LocalisationChart.AtBackground.field_one` identifies the field of a chart at a background with
  the critical solution throughout the common ball, on complex Lie-valued inputs; on a step
  (`StepLocalisationChart.AtBackground`) the background is that of the step.

## Implementation notes

The smallness conditions for comparing fixed points are local to the given step.
Continue along each complex line using the two uniform analytic radii.

## References

* Core `thm:critical`(iii), `lem:remainder-local`, `eq:parameter-step-field`.
* [WL] `sec:localisation-expansion` (a′).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages RetainedUnit RetainedVariational PairConcrete

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N}
  {S : Scales} {e n : ℕ} {hn : n ≤ S.k} {g : CubeGrid S.size}
  {E : Finset (Fin 4 × Site (S.cellNum n))} {hG : G.LieInput} {κ a₀ a : ℝ}
  {W : LocalisationWalkConstants L} {U : Config N S.size} {D : LocalisationChart S e hn g hG κ E}

local notation "Φ" => Quad.move (S := D.T) D.U D.v
local notation "rows" => D.T.localisationRows hG D.layer_eq E
local notation "Coarse" => Form1 N (S.cellNum n)
local notation "Z" => ZSigma D.hD e n ∅ D.cells

namespace LocalisationChart

/-- The entry and fixed point radii are positive by admissibility at `r = 0`
and Core `prop:parameter-field`(ix). -/
private theorem radii_pos (D : LocalisationChart S e hn g hG κ E) (hΩ : D.ΩD = Set.univ)
    (hκ : 0 < κ) :
    0 < D.γ ∧ 0 < D.a₃ ∧ 0 < D.a₅ := by
  obtain ⟨q, hq, -⟩ := exists_inD_enl0 D.hD 0 (hΩ ▸ Set.mem_univ _)
  have hv := (D.adm q 0 hq (Nat.zero_le _) (Set.subset_univ _)).2
  rw [QvT, ite_eq_left rfl] at hv
  have hγ := (vx_parts hv.2).1
  obtain ⟨-, -, -, -, -, -, -, -, ⟨_, _, _, _, _, -, h5, h4, -⟩, -⟩ :=
    D.pf ∅ D.cells D.centres.subset D.U (fun _ ↦ 1) D.v D.lie D.skew
      (D.adm.mono (Set.subset_univ _)) (fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ)
  exact ⟨lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (supIn_nonneg _ _)) hγ,
    lt_of_lt_of_le (by positivity) h4, h5⟩

/-- Equality of the germs in Core `lem:remainder-local`, at the quadruple
`(U,0,0,J(U))`. The radius of this comparison may depend on the step. The solution is formed on a
set `Ω` which equals the Dirichlet domain of the chart. -/
private theorem AtBackground.eventually_solution_one (hD : D.AtBackground W U)
    (hκ : 0 < κ) {Ω : Set (Tor (ellT D.T.L D.T.mT))} (hΩ : D.ΩD = Ω) [Fact (D.T.IsWide Ω)]
    {α a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (Φ).U α a₄ B_H C₆ Ω) (ha₄ : 0 < a₄)
    (hproj : retainedSecondProjectedGreen hG Ω (Φ).U (current (aC D.T) hG (Φ).U)
      (current (aC D.T) hG (Φ).U) = 0) :
    ∀ᶠ B : Coarse in 𝓝 0, (D.solution D.cells 1 B).val =
      retainedCriticalSolution d (fun c ↦ rows B c.val) := by
  subst hΩ
  have hJ : (Φ).J = current (aC D.T) hG (Φ).U := by
    rw [hD.quad]
    exact WalkLocal.retained_divergence_value_only_current _ _
  have hsrc : retainedTripleSource (Φ).U D.v.2 = current (aC D.T) hG (Φ).U := by
    change landauDivergenceCurrent (Φ).U (Φ).K (Φ).ψ (Φ).p = _
    rw [hD.quad]
    exact WalkLocal.retained_divergence_value_only_current _ _
  obtain ⟨hγ, h3, h5⟩ := D.radii_pos hD.domain hκ
  have hc : 0 < D.c₁₂ := hD.radius.symm ▸ W.c₁₂_pos
  have hRd : 0 < retainedLinearisingRadius D.T.L d.c₄ d.κ d.κ' d.B :=
    lt_trans (mul_pos (by norm_num) ha₄) d.argument_small
  obtain ⟨η, hη, hsmall⟩ := pf_small_eta (C := D.C₁₉) (E16 := Real.exp (16 * κ))
    (E112 := Real.exp (112 * κ)) (Γ := 5 * (D.T.L : ℝ)^4 * (D.T.L : ℝ)^(2 * D.β) * D.γ)
    hc h3 ha₄ h5 hRd
  have hev : ∀ᶠ B : Coarse in 𝓝 0, Real.sqrt N * ‖B‖ < η :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hη)
  filter_upwards [hev] with B hB
  have hb : retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z (rows B)) ≤
      Real.sqrt N * ‖B‖ := by
    refine (retainedTripleSetLayerNorm_le _ _ _ (by positivity)).2 fun c ↦ ?_
    simpa only [rowsOf, retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul] using
      SeqDom.ac_mul_norm_localisationRows_le hG D.layer_eq E B c.val
  obtain ⟨-, hb₅, hb₄, hbr⟩ := hsmall _ (layerNorm_nonneg' _ _) (hb.trans_lt hB)
  obtain ⟨hH, hHid, ⟨I, h₀, hid⟩, hT, hTid⟩ := hD.expands
  have hRM : 2 * D.T.L ≤ D.T.R * D.T.L ^ D.T.mM :=
    le_trans (by have := D.hR; omega) (Nat.le_mul_of_pos_right D.T.R (pow_pos D.T.Lpos D.T.mM))
  exact paramField_one_eq_critical hG (D.pf ∅) hκ D.hmn hRM
    (WalkLocal.nn_ge_of D.T D.T.three_le_L hD.two_le_mT) D.cells D.centres D.U D.v D.lie D.skew
    (D.adm.mono (Set.subset_univ _)) hH hHid I h₀ hid hT hTid hJ hsrc hproj d
    (rowsOf Z (rows B)) (fun c ↦ SeqDom.localisationRows_mem _ _ _ B c.val) hb₅ hb₄ hbr hγ.le

variable (D) in
/-- The change of units cancels in the layer norm on complex Lie-valued inputs,
as in Core `prop:action-fluctuation`. -/
theorem layerNorm_rows_le
    {B : Coarse} (hb : ∀ μ x, B μ x ∈ G.lieC) :
    nearbyCriticalLayerNorm D.T (rows B) ≤ ‖B‖ := by
  apply Real.sSup_le _ (norm_nonneg _)
  rintro _ ⟨c, rfl⟩
  exact SeqDom.ac_mul_norm_localisationRows_le_of_mem_lieC hb c

/-- **Identification on the common ball** of Core `eq:parameter-step-field` and
`thm:critical`, for any chart at a background `U` (`LocalisationChart.AtBackground`) and a
critical ball at it, on any grid and with any selection of bonds. At parameters one the
subtraction of the value at zero disappears. Holomorphy along the complex line through each input
extends the germ comparison. -/
theorem AtBackground.field_one (hD : D.AtBackground W U) (hκ : 0 < κ)
    (A : CriticalBall D.T hG (Φ).U a₀ a) {ε : ℝ}
    (hr : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
    {B : Coarse} (hb : ∀ μ x, B μ x ∈ G.lieC) (hB : ‖B‖ < min ε a) :
    D.field 1 B = Form1.cast D.size_eq.symm ((sp D.T.L D.T.k n : ℂ) •
      retainedCriticalSolution A.d (fun c ↦ rows B c.val)) := by
  let i := ContinuousLinearMap.toSpanSingleton ℂ B
  let U := i ⁻¹' Metric.ball 0 (min ε a)
  have ho : IsOpen U := Metric.isOpen_ball.preimage i.continuous
  have h0 : (0 : ℂ) ∈ U := by
    change i 0 ∈ Metric.ball 0 (min ε a)
    rw [map_zero]
    exact Metric.mem_ball_self ((norm_nonneg _).trans_lt hB)
  have h1 : (1 : ℂ) ∈ U := by simpa [U, i, Metric.mem_ball] using hB
  have hc : IsPreconnected U :=
    ((convex_ball (0 : Coarse) (min ε a)).linear_preimage
      (i.restrictScalars ℝ).toLinearMap).isPreconnected
  have hsmall {z : ℂ} (hz : z ∈ U) : ‖i z‖ < ε ∧ ‖i z‖ < a :=
    lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  let f := fun z ↦ D.field 1 (i z)
  let j : ℂ →L[ℂ] (BlockFormDirichlet.retainedLayerBonds D.T Set.univ →
      Matrix (Fin N) (Fin N) ℂ) :=
    ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj c.val).comp ((rows).comp i)
  let castF := (Form1.castₗ (N := N) D.size_eq.symm).toContinuousLinearMap
  let φ := castF ∘ ((sp D.T.L D.T.k n : ℂ) • (retainedCriticalSolution A.d ∘ j))
  have hg_apply (z : ℂ) : φ z = Form1.cast D.size_eq.symm ((sp D.T.L D.T.k n : ℂ) •
      retainedCriticalSolution A.d (fun c ↦ rows (i z) c.val)) := by
    have hj : j z = fun c ↦ rows (i z) c.val := by funext c; rfl
    dsimp only [φ, Function.comp_apply, Pi.smul_apply]
    rw [hj]
    rfl
  have hf : AnalyticOnNhd ℂ f U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) ho
    have hd := D.differentiableAt_field (s := 1) hr
      (by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ)
      (hsmall hz).1
    have hi : DifferentiableAt ℂ (fun z ↦ ((1 : g.Idx → ℂ), i z)) z :=
      (differentiableAt_const _).prodMk i.differentiableAt
    have hv := hd.comp z hi
    exact hv.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ φ U := by
    intro z hz
    have hi : ∀ μ x, i z μ x ∈ G.lieC :=
      fun μ x ↦ (G.lieCSubmodule hG).smul_mem z (hb μ x)
    have ha := A.analytic (rows (i z)) (SeqDom.localisationRows_mem _ _ _ _)
      ((D.layerNorm_rows_le hi).trans (hsmall hz).2.le)
    change AnalyticAt ℂ (retainedCriticalSolution A.d) (j z) at ha
    have hv := (ha.comp (j.analyticAt z)).const_smul (c := (sp D.T.L D.T.k n : ℂ))
    have hcast := (castF.analyticAt _).comp hv
    exact hcast
  have he := hD.eventually_solution_one hκ hD.domain A.d A.a₄_pos A.projected
  have hnear : f =ᶠ[𝓝 0] φ := by
    have hzero := he.self_of_nhds
    rw [map_zero] at hzero
    have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
    filter_upwards [hi.eventually he] with z hz
    rw [hg_apply]
    dsimp only [f, LocalisationChart.field]
    rw [hz, hzero]
    simp only [Pi.zero_apply, show (fun _ : BlockFormDirichlet.retainedLayerBonds D.T Set.univ ↦
      (0 : Matrix (Fin N) (Fin N) ℂ)) = 0 from rfl, A.zero, sub_zero]
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hc h0 hnear h1
  rw [hg_apply] at heq
  simpa only [f, i, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using heq

end LocalisationChart
end CoreLean.WilsonLoop
