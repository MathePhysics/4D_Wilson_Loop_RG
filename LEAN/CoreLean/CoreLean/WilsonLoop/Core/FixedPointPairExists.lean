module

public import CoreLean.WilsonLoop.Core.DataActionFixedChart
public import CoreLean.WilsonLoop.Core.FixedPointPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# The fixed point for a general source — `prop:triple-fixed-points`(ii)

At a base `U` with its current `J`, upstream's chart of `thm:critical`
(`RetainedSupportedBackgroundFixedChart`) has the linearising map `C` and the fixed point of the
map `Φ₀(A) = -f + G̃Δ''B - G̃∇𝖵(A + B)` for the one source `f = G̃J`.  The function `𝓗(μ; f)` of
`def:operator-triple` has a general source, and a comparison of two sources, as in
`lem:cut-source`, needs its fixed point.  The Core has it in `prop:triple-fixed-points`(ii), for
every triple of operators.  This file proves it for the operators `H`, `H₀`, `G̃` of a chart: the
pair of a chart exists for all small sources (`IsFixedPointPair`), and the solution of the chart is
`𝓗(μ; G̃J)`.

## Main statements

* `RetainedSupportedBackgroundFixedChart.exists_isFixedPointPair`: the fixed points for all sources
  `‖f‖_{∞,*} ≤ a / 4`.
* `retainedDivergenceFixedSolution_eq_retainedNestedDirichletSolution`: the solution of the chart is
  the function `𝓗` at the source `G̃J`.
* `RetainedCriticalSupportedBackgroundAt.landauFieldNorm_dirichletH0_le`,
  `RetainedCriticalSupportedBackgroundAt.landauFieldNorm_projectedGreen_current_le`,
  `RetainedCriticalSupportedBackgroundAt.landauFieldNorm_projectedGreen_delta2_le`:
  the bounds of `H₀`, `G̃J` and `G̃Δ''` which the two theorems ask for.

## Implementation notes

* **The proof.**  The Core bounds `∇𝖵` by `prop:potential`.  Here the bound of `G̃∇𝖵` is read off
  the chart: for `B = 0` its map contracts by `1/2` on a ball, so `G̃∇𝖵` is bounded there, and with
  `G̃∇𝖵(0) = 0` and `D(G̃∇𝖵)(0) = 0` it is of the second order by the estimate of the Taylor
  remainder (`landauFieldNorm_greenPotentialGradient_le`).  Upstream's fixed point theorem for such
  a map (`retainedDivergence_fixed_on_field_ball`) then has the source as a parameter.
* **Upstream's fixed point with a source.**  Upstream proves `prop:triple-fixed-points` for a triple
  of operators (`WalkLocal.retained_triple_fixed_points`), and
  `WalkLocal.retained_nested_fixed_point_data_from_point25` reads from it the fixed point for all
  small sources, for the operators `H`, `H₀`, `G̃` of a pair.  It gives more than we need, the
  holomorphy, the bounds and the decay in the source.  It asks for the bounds (T1)–(T3) of these
  operators, which upstream has for the whole torus as the Dirichlet domain only
  (`retained_background_triple_operator_bounds`), and it gives a linearising map of its own.  With
  these bounds for a general domain that route would be shorter.  We start from the chart of
  `thm:critical`, which upstream has for the domains used here.  The pair then has the linearising
  map of the chart, so that the solution of the chart is `𝓗(μ; G̃J)` for the pair.
* **The radius.**  The ball of the general source is smaller than that of the chart, by a factor
  `32`.

## References

* Core, `prop:triple-fixed-points`(ii), `prop:fixed-points`, `eq:fixed-point-maps`,
  `prop:potential`, `def:operator-triple`, `def:background-field`, `prop:divergence-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing SFBounds WalkLocal LatticePaths
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "J₀" => current (aC S) hG U

/-! ### The nonlinear term of the second map -/

variable (hG Ω U J) in
/-- **The nonlinear term** `G̃∇𝖵` of the second map `Φ₀` (Core, `eq:fixed-point-maps`), on the forms
with values in `𝔤ᶜ`. -/
def greenPotentialGradient (C : Forms → retainedLayerBonds S Ω → Mat) (A : Lie) : Lie :=
  ⟨retainedSecondProjectedGreen hG Ω U J (retainedPotentialGradient hG
    (fun X : Lie ↦ retainedPotential hG Ω U J C X.val) A), by
    rw [← (retainedDivergence_projected_green_support hG Ω U J _).1]
    exact QLieC.piF1_mem hG _ _⟩

@[deprecated (since := "2026-12-27")]
alias greenGradient := greenPotentialGradient

/-- The map `Φ₀` of a pair, for any source `f` (Core, `eq:fixed-point-maps`). -/
theorem retainedNestedDirichletFixedMap_eq (C : Forms → retainedLayerBonds S Ω → Mat) (A B : Lie)
    (f : Forms) :
    retainedNestedDirichletFixedMap hG Ω U J C B.val f A.val =
      -f + retainedSecondProjectedGreen hG Ω U J (dirichletDelta2 hG Ω U J B.val) -
        (greenPotentialGradient hG Ω U J C (A + B)).val := by
  unfold retainedNestedDirichletFixedMap retainedNestedDirichletGradient greenPotentialGradient
  dsimp only
  rw [(retainedDivergence_projected_green_support hG Ω U J _).2.1]
  exact congrArg (fun X : Lie ↦ -f + retainedSecondProjectedGreen hG Ω U J
    (dirichletDelta2 hG Ω U J B.val) - retainedSecondProjectedGreen hG Ω U J
      (retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J C X.val) X))
    (retainedLieProjection_self hG (A + B))

/-- Upstream's map `Φ₀` is the one with the source `G̃J`. -/
theorem retainedNestedDirichletFixedMap_eq_fixedMapZero
    (C : Forms → retainedLayerBonds S Ω → Mat) (A B : Lie) :
    retainedNestedDirichletFixedMap hG Ω U J C B.val (retainedSecondProjectedGreen hG Ω U J J)
      A.val = retainedDivergenceFixedMapZero hG Ω U J C B A :=
  retainedNestedDirichletFixedMap_eq C A B _

/-- The nonlinear term is analytic where the gradient of the potential is. -/
theorem analyticAt_greenPotentialGradient {C : Forms → retainedLayerBonds S Ω → Mat} {A : Lie}
    (h : AnalyticAt ℂ (retainedPotentialGradient hG
      fun X : Lie ↦ retainedPotential hG Ω U J C X.val) A) :
    AnalyticAt ℂ (greenPotentialGradient hG Ω U J C) A := by
  have h₀ : greenPotentialGradient hG Ω U J C = fun A ↦ retainedLieProjection hG
      (LinearMap.toContinuousLinearMap (retainedSecondProjectedGreen hG Ω U J)
        (retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J C X.val) A)) :=
    funext fun A ↦ (retainedLieProjection_self hG (greenPotentialGradient hG Ω U J C A)).symm
  rw [h₀]
  exact ((retainedLieProjection hG).analyticAt _).comp
    ((ContinuousLinearMap.analyticAt _ _).comp h)

@[deprecated (since := "2026-12-27")]
alias analyticAt_greenGradient := analyticAt_greenPotentialGradient

/-- **The nonlinear term is of the second order** (Core, `prop:potential`, the proof of
`prop:fixed-points`), with a constant from the contraction of the second map on a ball: if `Φ₀`
with the source `G̃J` contracts by `1/2` on `‖A‖_{∞,*} ≤ a₄`, then `‖G̃∇𝖵(A)‖ ≤ ‖A‖² / ρ` for
`‖A‖ ≤ ρ / 2`, where `ρ` is at most `a₄` and the radius of `𝖵`. -/
theorem landauFieldNorm_greenPotentialGradient_le {C : Forms → retainedLayerBonds S Ω → Mat}
    {a₄ r ρ : ℝ} {W : Forms} (hρ : 0 < ρ) (hρ₄ : ρ ≤ a₄) (hr : ρ ≤ r)
    (hP : RetainedPotentialProperties hG r fun X : Lie ↦ retainedPotential hG Ω U J C X.val)
    (hΦ : RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG Ω U J C 0) W)
    {A : Lie} (hA : landauFieldNorm U (fun _ ↦ 1) A.val ≤ ρ / 2) :
    landauFieldNorm U (fun _ ↦ 1) (greenPotentialGradient hG Ω U J C A).val ≤
      1 / ρ * landauFieldNorm U (fun _ ↦ 1) A.val ^ 2 := by
  set g := greenPotentialGradient hG Ω U J C with hg
  let T := retainedDivergenceFixedFieldEquiv hG U
  have hT (X : Lie) : ‖T X‖ = landauFieldNorm U (fun _ ↦ 1) X.val :=
    retainedDivergenceFixedFieldEquiv_norm hG U X
  have hTs (x) : landauFieldNorm U (fun _ ↦ 1) (T.symm x).val = ‖x‖ := by
    rw [← hT, T.apply_symm_apply]
  have hball {X : Lie} (hX : landauFieldNorm U (fun _ ↦ 1) X.val < ρ) :
      landauValueNorm (fun _ ↦ 1) (-1) X.val < r := (le_max_left _ _).trans_lt (hX.trans_le hr)
  have hgA {X : Lie} (hX : landauFieldNorm U (fun _ ↦ 1) X.val < ρ) : AnalyticAt ℂ g X :=
    analyticAt_greenPotentialGradient (hP.2.1 X (hball hX))
  have h0 : landauFieldNorm U (fun _ ↦ 1) (0 : Lie).val = 0 := by
    rw [← hT, map_zero, norm_zero]
  have hg0 : g 0 = 0 := Subtype.ext (by
    simp only [hg, greenPotentialGradient, hP.2.2.2.1, map_zero, ZeroMemClass.coe_zero])
  have hgM {X : Lie} (hX : landauFieldNorm U (fun _ ↦ 1) X.val < ρ) :
      landauFieldNorm U (fun _ ↦ 1) (g X).val ≤ ρ / 2 := by
    have h := hΦ.2.1 0 X (h0.trans_le (hρ.le.trans hρ₄)) (hX.le.trans hρ₄)
    have e : retainedDivergenceFixedMapZero hG Ω U J C 0 0 -
        retainedDivergenceFixedMapZero hG Ω U J C 0 X = (g X).val := by
      rw [← retainedNestedDirichletFixedMap_eq_fixedMapZero,
        ← retainedNestedDirichletFixedMap_eq_fixedMapZero, retainedNestedDirichletFixedMap_eq,
        retainedNestedDirichletFixedMap_eq, ← hg, add_zero, add_zero, hg0]
      simp
    rw [e, ZeroMemClass.coe_zero, zero_sub, landauFieldNorm_neg] at h
    linarith
  -- the map in the coordinates of the norm
  let f := fun x ↦ T (g (T.symm x))
  have hfA : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := fun x hx ↦
    (T.toContinuousLinearMap.analyticAt _).comp ((hgA (X := T.symm x) (by
      rw [hTs]
      exact mem_ball_zero_iff.1 hx)).comp (T.symm.toContinuousLinearMap.analyticAt x))
  have hfM : ∀ x ∈ Metric.ball 0 ρ, ‖f x‖ ≤ ρ / 2 := fun x hx ↦ by
    rw [hT]
    exact hgM (by rw [hTs]; exact mem_ball_zero_iff.1 hx)
  have hf0 : f 0 = 0 := by
    simp only [f, map_zero, hg0]
  have hf1 : fderiv ℂ f 0 = 0 := by
    have hgd : HasFDerivAt g (0 : Lie →L[ℂ] Lie) 0 := by
      have h₁ := (hP.2.1 0 (hball (h0.trans_lt hρ))).differentiableAt.hasFDerivAt
      rw [hP.2.2.2.2.1] at h₁
      let P : Forms →L[ℂ] Lie := (retainedLieProjection hG).comp
        (LinearMap.toContinuousLinearMap (retainedSecondProjectedGreen hG Ω U J))
      have h₂ := P.hasFDerivAt.comp (0 : Lie) h₁
      rw [ContinuousLinearMap.comp_zero] at h₂
      exact h₂.congr_of_eventuallyEq (.of_forall fun X ↦ (retainedLieProjection_self hG (g X)).symm)
    have h₁ : HasFDerivAt g (0 : Lie →L[ℂ] Lie) (T.symm 0) := by rwa [map_zero]
    have h := (T.toContinuousLinearMap.hasFDerivAt.comp _ h₁).comp 0
      T.symm.toContinuousLinearMap.hasFDerivAt
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at h
    exact h.fderiv
  have h := hfA.norm_sub_taylor_le_of_half_radius hρ hfM (v := T A) (by rwa [hT]) 2
  have e : f (0 + T A) = T (g A) := by simp only [f, zero_add, T.symm_apply_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedFDeriv_zero_apply, hf0,
    iteratedFDeriv_one_apply, hf1, zero_apply, smul_zero, smul_zero, add_zero,
    sub_zero, e, hT, hT] at h
  refine h.trans_eq ?_
  field_simp

@[deprecated (since := "2026-12-27")]
alias landauFieldNorm_greenGradient_le := landauFieldNorm_greenPotentialGradient_le

/-! ### The bounds of the operators -/

section Operators

variable {L : ℕ} {P : RetainedPropagatorCorollaryParameters L}
  {α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t : ℝ}

/-- **The lift `H₀` is bounded at the background** (Core, `prop:divergence-operators`), for the
constant `Bd` of the critical background. -/
theorem RetainedCriticalSupportedBackgroundAt.landauFieldNorm_dirichletH0_le
    (h : RetainedCriticalSupportedBackgroundAt hG P Ω U α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t)
    (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) (hθ : 0 ≤ θ)
    (hBd : 1 ≤ Bd) (ν : LBond S → Mat) :
    landauFieldNorm U (fun _ ↦ 1) (dirichletH0 hG Ω U ν) ≤
      Bd * retainedLinearisingLayerNorm Ω (fun _ ↦ 1) (retainedLayerRestrictL Ω ν) := by
  obtain ⟨_, _, _, _, hOp⟩ := h.operators
  rw [← dirichletH0_extend_restrict]
  exact ((retained_critical_supported_lift_bounds hG Ω U _
    (retainedFluctuation_wideDom_of_isWide hΩ) hm (by exact_mod_cast hsep)
    (fun μ x hx ↦ (truncD_of_mem hx).symm) hθ hBd hOp).2 _).1

/-- Replacing the current `J` by its truncation to the points near `Ω` does not change `G̃` and
`Δ''`. -/
private theorem green_eq_truncD (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM)
    (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) :
    retainedSecondProjectedGreen hG Ω U J₀ =
        retainedSecondProjectedGreen hG Ω U (truncD S (S.ef ⁻¹' Ω) J₀) ∧
      dirichletDelta2 hG Ω U J₀ = dirichletDelta2 hG Ω U (truncD S (S.ef ⁻¹' Ω) J₀) := by
  have hloc := retained_pair_operator_locality hG Ω U U J₀ (truncD S (S.ef ⁻¹' Ω) J₀)
    (retainedFluctuation_wideDom_of_isWide hΩ) hm (by exact_mod_cast hsep) (fun _ _ _ ↦ rfl)
      fun μ x hx ↦ (truncD_of_mem hx).symm
  exact ⟨hloc.2.2.2.2.2.2.2.2.2.2.2.2, hloc.2.2.2.2.2.2.1⟩

/-- **The source `G̃J` at the background** (Core, `prop:divergence-operators`) is at most a constant
times the size `L³α` of the current, where `α` is the bound of the rows of the background and `J`
its current. -/
theorem RetainedCriticalSupportedBackgroundAt.landauFieldNorm_projectedGreen_current_le
    (h : RetainedCriticalSupportedBackgroundAt hG P Ω U α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t)
    (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) :
    landauFieldNorm U (fun _ ↦ 1) (retainedSecondProjectedGreen hG Ω U J₀ J₀) ≤
      6 * Bd * ((S.L : ℝ) ^ 3 * α) := by
  obtain ⟨_, _, _, _, hOp⟩ := h.operators
  have h := hOp.2.2.2.1.2.1
  simp only [retained_critical_supported_moved_zero,
    retained_divergence_value_only_current] at h
  rw [← (retainedDivergence_projected_green_support hG Ω U J₀ J₀).2.1,
    piF1_congr_of_nearD fun μ x hx ↦ (truncD_of_mem (X := J₀) hx).symm,
    (green_eq_truncD hΩ hm hsep).1, (retainedDivergence_projected_green_support hG Ω U _ _).2.1]
  exact (le_add_of_nonneg_right (landauFieldNorm_nonneg U _ (fun _ ↦ zero_le_one) _)).trans h

/-- **The map `G̃Δ''` at the background** (Core, `prop:divergence-operators`) is small with the size
`L³α` of the current. -/
theorem RetainedCriticalSupportedBackgroundAt.landauFieldNorm_projectedGreen_delta2_le
    (h : RetainedCriticalSupportedBackgroundAt hG P Ω U α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t)
    (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) (hα : 0 ≤ α)
    (hrate : 0 ≤ P.rate) (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd) (B : Forms) :
    landauFieldNorm U (fun _ ↦ 1)
        (retainedSecondProjectedGreen hG Ω U J₀ (dirichletDelta2 hG Ω U J₀ B)) ≤
      Bd * (Bd * retainedAverageWeightLoss S P.rate ^ 2 * ((S.L : ℝ) ^ 3 * α) *
        landauFieldNorm U (fun _ ↦ 1) B) := by
  obtain ⟨_, _, _, _, hOp⟩ := h.operators
  set p := truncD S (S.ef ⁻¹' Ω) J₀
  have h₁ := hOp.1.1.2.2.2.2 (fun _ ↦ 1) (retainedLinearisingWeight_one _ (by positivity)) B
  have h₂ := hOp.2.2.2.1.1 _ (.head _) (fun _ ↦ 1) (θ / 2) (by positivity) le_rfl
    (retainedLinearisingWeight_one _ (by positivity)) 0 0 (dirichletDelta2 hG Ω U p B)
  simp only [retained_critical_supported_moved_zero,
    retained_divergence_value_only_current] at h₁ h₂
  rw [(green_eq_truncD hΩ hm hsep).1, (green_eq_truncD hΩ hm hsep).2]
  refine (le_add_of_nonneg_right ?_).trans (h₂.trans (mul_le_mul_of_nonneg_left ?_ hBd))
  · exact solution_holder_local_norm_nonneg U _ (fun _ ↦ zero_lt_one) β (-2) _
      ⟨SmallFieldBlocks.bc S.toDomSeq 0, SFBounds.bc_mem_detB S 0⟩
  · refine le_trans (le_of_eq ?_) (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ?_))
    · change landauLocalHolderNorm U _ β (-2) (0 : Fin 4 × Fin 4 → _) +
        landauLocalHolderNorm U _ β (-2) (0 : Unit → _) + _ = _
      rw [retainedFixed_holder_zero, retainedFixed_holder_zero, zero_add, zero_add]
    · positivity

end Operators

/-! ### The fixed point and the function `𝓗` -/

/-- **The fixed point for every source** (Core, `prop:triple-fixed-points`(ii), for the operators
`H`, `H₀`, `G̃` of the pair, for which `eq:triple-map` is `Φ₀` with a general source): from
upstream's chart, which has the fixed point for the source `G̃J` on the ball of radius `a₄`, the
fixed points for all sources `‖f‖_{∞,*} ≤ a / 4` on a smaller ball, if the form `G̃Δ''` is at most
`1/8`. -/
theorem RetainedSupportedBackgroundFixedChart.exists_isFixedPointPair
    {Bd θ c κ κ' a₄ a : ℝ} {C : Forms → retainedLayerBonds S Ω → Mat} {F₀ : Lie → Forms}
    (h : RetainedSupportedBackgroundFixedChart hG Ω U Bd θ c κ κ' a₄ C F₀)
    (hP : RetainedPotentialProperties hG (retainedLinearisingRadius S.L c κ κ' Bd)
      fun X : Lie ↦ retainedPotential hG Ω U J₀ C X.val)
    (ha : 0 < a) (haa : 32 * a ≤ a₄) (har : 32 * a ≤ retainedLinearisingRadius S.L c κ κ' Bd)
    (hΔ : ∀ B : Forms, piF1 hG (S.ef ⁻¹' Ω) B = B →
      landauFieldNorm U (fun _ ↦ 1)
        (retainedSecondProjectedGreen hG Ω U J₀ (dirichletDelta2 hG Ω U J₀ B)) ≤
          landauFieldNorm U (fun _ ↦ 1) B / 8) :
    ∃ F, IsFixedPointPair hG Ω U J₀ a C F := by
  classical
  have ha₄ : 0 < a₄ := by linarith
  have h1 (p) : (0 : ℝ) ≤ (fun _ : Bp S ↦ (1 : ℝ)) p := zero_le_one
  have h0 : landauFieldNorm U (fun _ ↦ 1) (0 : Forms) = 0 := landauFieldNorm_zero U _ h1
  have hΦ := h.fixed 0 (h0.trans_le ha₄.le)
  have key (B f : Forms) (hB : piF1 hG (S.ef ⁻¹' Ω) B = B) (hf : piF1 hG (S.ef ⁻¹' Ω) f = f)
      (hBa : landauFieldNorm U (fun _ ↦ 1) B ≤ a) (hfa : landauFieldNorm U (fun _ ↦ 1) f ≤ a / 4) :
      ∃ W : Forms, piF1 hG (S.ef ⁻¹' Ω) W = W ∧ landauFieldNorm U (fun _ ↦ 1) W ≤ a ∧
        retainedNestedDirichletFixedMap hG Ω U J₀ C B f W = W ∧
          ∀ A, piF1 hG (S.ef ⁻¹' Ω) A = A → landauFieldNorm U (fun _ ↦ 1) A ≤ a →
            retainedNestedDirichletFixedMap hG Ω U J₀ C B f A = A → A = W := by
    have hlie {A : Forms} (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) : A ∈ lieForms hG :=
      hA ▸ QLieC.piF1_mem hG _ A
    set R := -f + retainedSecondProjectedGreen hG Ω U J₀ (dirichletDelta2 hG Ω U J₀ B) with hR
    have hRs : piF1 hG (S.ef ⁻¹' Ω) R = R := by
      rw [hR, map_add, map_neg, hf, (retainedDivergence_projected_green_support hG Ω U J₀ _).1]
    have hRa : landauFieldNorm U (fun _ ↦ 1) R ≤ a / 4 + a / 8 := by
      refine (landauFieldNorm_add_le U _ h1 _ _).trans (add_le_add ?_ ((hΔ B hB).trans ?_))
      · rwa [landauFieldNorm_neg]
      · linarith
    obtain ⟨W, hW, hWn⟩ := retainedDivergence_fixed_on_field_ball hG U
      (greenPotentialGradient hG Ω U J₀ C) ⟨R, hlie hRs⟩ ⟨B, hlie hB⟩
      (a := 2 * a) (C := 1 / (32 * a)) (by positivity) (by positivity)
      (by rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith)
      (fun A hA ↦ analyticAt_greenPotentialGradient (hP.2.1 A ((le_max_left _ _).trans_lt
        ((show landauFieldNorm U (fun _ ↦ 1) A.val ≤ 4 * (2 * a) from hA).trans_lt
          (by linarith)))))
      (fun A hA ↦ landauFieldNorm_greenPotentialGradient_le (by positivity) haa har hP hΦ
        (hA.trans (by linarith)))
      (hRa.trans (by linarith)) (hBa.trans (by linarith))
    have hmap (A : Lie) : retainedNestedDirichletFixedMap hG Ω U J₀ C B f A.val =
        ((⟨R, hlie hRs⟩ : Lie) - greenPotentialGradient hG Ω U J₀ C (A + ⟨B, hlie hB⟩)).val :=
      retainedNestedDirichletFixedMap_eq C A ⟨B, hlie hB⟩ f
    have hWfix : retainedNestedDirichletFixedMap hG Ω U J₀ C B f W.val = W.val := by
      rw [hmap]
      have h₅ := hW.2.2.2.2.2
      rwa [retainedLieProjection_self hG W] at h₅
    refine ⟨W.val, ?_, hWn.trans ?_, hWfix, fun A hA hAa hAfix ↦ ?_⟩
    · rw [← hWfix, hmap, AddSubgroupClass.coe_sub, map_sub, hRs]
      exact congrArg _ (retainedDivergence_projected_green_support hG Ω U J₀ _).1
    · have hBa' : landauFieldNorm U (fun _ ↦ 1) B ^ 2 ≤ a * a := by
        rw [sq]
        exact mul_le_mul hBa hBa (landauFieldNorm_nonneg U _ h1 _) ha.le
      have h₆ : 1 / (32 * a) * landauFieldNorm U (fun _ ↦ 1) B ^ 2 ≤ a / 32 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith
      change 2 * (landauFieldNorm U (fun _ ↦ 1) R +
        1 / (32 * a) * landauFieldNorm U (fun _ ↦ 1) B ^ 2) ≤ a
      linarith
    · exact hW.2.2.2.2.1 ⟨A, hlie hA⟩ (hAa.trans (by linarith))
        ((hmap ⟨A, hlie hA⟩).symm.trans hAfix)
  choose! F hF using key
  exact ⟨F, ⟨_, by linarith, h.linearising.isLinearisingOn⟩, fun B f hB hf hBa hfa ↦
    hF B f hB hf hBa hfa⟩

/-- **The solution of the chart of `thm:critical` is the function `𝓗(𝔟; f)`** at `f = G̃J` (Core,
`def:background-field`, `def:operator-triple`), where `‖H₀𝔟‖_{∞,*} ≤ a` and `‖G̃J‖_{∞,*} ≤ a / 4`.
-/
theorem retainedDivergenceFixedSolution_eq_retainedNestedDirichletSolution
    {Bd θ c κ κ' a₄ a : ℝ} {C : Forms → retainedLayerBonds S Ω → Mat} {F₀ : Lie → Forms}
    {F : Forms → Forms → Forms}
    (h : RetainedSupportedBackgroundFixedChart hG Ω U Bd θ c κ κ' a₄ C F₀)
    (hF : RetainedNestedDirichletFixedPointData hG Ω U J₀ a C F) (ha : a ≤ a₄)
    {ν : LBond S → Mat} (hν : landauFieldNorm U (fun _ ↦ 1) (dirichletH0 hG Ω U ν) ≤ a)
    (hJ : landauFieldNorm U (fun _ ↦ 1) (retainedSecondProjectedGreen hG Ω U J₀ J₀) ≤ a / 4) :
    retainedDivergenceFixedSolution hG Ω U J₀ C F₀
        (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLayerRestrictL Ω ν) =
      retainedNestedDirichletSolution hG Ω U J₀ C F ν
        (retainedSecondProjectedGreen hG Ω U J₀ J₀) := by
  set B := dirichletH0 hG Ω U ν with hB
  have hBs : piF1 hG (S.ef ⁻¹' Ω) B = B := piF1_idem hG _ _
  obtain ⟨h₁, h₂, h₃, -⟩ := hF B _ hBs (retainedDivergence_projected_green_support hG Ω U J₀ _).1
    hν hJ
  have hlie {A : Forms} (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) : A ∈ lieForms hG :=
    hA ▸ QLieC.piF1_mem hG _ A
  have hFF := (h.fixed ⟨B, hlie hBs⟩ (hν.trans ha)).2.2.2.2.1 ⟨_, hlie h₁⟩ (h₂.trans ha)
    ((retainedNestedDirichletFixedMap_eq_fixedMapZero C ⟨_, hlie h₁⟩ ⟨B, hlie hBs⟩).symm.trans h₃)
  unfold retainedDivergenceFixedSolution retainedNestedDirichletSolution
    retainedNestedDirichletTransform
  simp only [LinearMap.comp_apply, dirichletH0_extend_restrict, ← hB]
  rw [retainedLieProjection_self hG ⟨B, hlie hBs⟩, ← hFF]

end CoreLean.RetainedVariational
