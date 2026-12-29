module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Invertible
public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Zeros by contractive chord iteration

## Main statements

* `ChordIteration.exists_differentiableOn_eq_zero_of_mapsTo` selects a unique zero on a closed
  ball for each parameter. The selection is differentiable on the parameter set and
  satisfies the bound of Core `prop:free-data`.
* `ChordIteration.norm_fderiv_le` bounds the derivative in terms of the error in the
  linear approximation. `ChordIteration.norm_fderiv_le_half` gives the bound of the Core.
* `ChordIteration.mapsTo_closedBall_of_norm_le` gives the self-map condition from a bound at zero.
* `ChordIteration.mem_of_eq_zero_of_mapsTo` gives reality at each real parameter.

## Implementation notes

The chord method uses a fixed linear approximation `Q` in the iteration
`x ↦ x - Q.symm (G (x, y))`. Core bounds its image directly by
`σ / 4 + σ / 16` in the scaled norm on the ball of radius `σ / 2`. We also allow equality
at the boundary. We apply `ContractingWith.exists_fixedPoint'` on the closed ball and
`LipschitzOnWith.dist_le_of_isFixedPt` for uniqueness and the factor-two estimate.

Upstream's `CoreLean.WalkLocal.retainedDivergence_selected_fixed_analytic` uses compactness
of the ball in finite dimension and a strict self-map. Here we differentiate the equation
on the graph of the continuous fixed point. This works for arbitrary parameter sets,
including closed balls, even in an incomplete parameter space. Over `ℂ` the differentiability
hypothesis follows pointwise from `AnalyticAt.differentiableAt`.

## References

Core `prop:free-data`, “The second derivative” and “The contraction”, after
`eq:free-remainder` and `eq:free-data-room`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace ChordIteration

section FixedPoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous family of fixed points is differentiable within its parameter set
when the partial derivative in the fixed point variable has norm less than one.
This is the boundary case of the holomorphic dependence in Core `prop:free-data`,
“The contraction”. Only the fixed point space needs to be complete. -/
theorem differentiableWithinAt_of_isFixedPt [CompleteSpace X] {T : X × Y → X}
    {f : Y → X} {s : Set Y} {y : Y} (hy : y ∈ s) (hf : ContinuousWithinAt f s y)
    (hfix : ∀ p ∈ s, IsFixedPt (fun x ↦ T (x, p)) (f p))
    (hT : DifferentiableAt 𝕜 T (f y, y))
    (hD : ‖fderiv 𝕜 (fun x ↦ T (x, y)) (f y)‖ < 1) :
    DifferentiableWithinAt 𝕜 f s y := by
  let D := fderiv 𝕜 T (f y, y)
  let A := ContinuousLinearMap.id 𝕜 X - D.comp (ContinuousLinearMap.inl 𝕜 X Y)
  have hA : A.IsInvertible := by
    apply ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one
    have hd : fderiv 𝕜 (fun x ↦ T (x, y)) (f y) = D.comp (ContinuousLinearMap.inl 𝕜 X Y) :=
      (hT.hasFDerivAt.comp (f := fun x ↦ (x, y)) (f y) (hasFDerivAt_prodMk_left _ _)).fderiv
    rwa [← hd]
  -- On the graph of f, H is the inclusion of the second factor.
  let H (p : X × Y) := (p.1 - T p, p.2)
  let P := ContinuousLinearMap.fst 𝕜 X Y
  let S := ContinuousLinearMap.snd 𝕜 X Y
  let J := ContinuousLinearMap.inr 𝕜 X Y
  let L := (A.inverse.comp (P + (D.comp J).comp S)).prod S
  have hL : LeftInverse L ((P - D).prod S) := by
    rintro ⟨x, p⟩
    refine Prod.ext ?_ rfl
    change A.inverse (x - D (x, p) + D (0, p)) = x
    rw [sub_add, ← map_sub, show (x, p) - (0, p) = (x, 0) by simp]
    exact hA.inverse_apply_self x
  have hH : HasFDerivAt H ((P - D).prod S) (f y, y) :=
    (hasFDerivAt_fst.sub hT.hasFDerivAt).prodMk hasFDerivAt_snd
  let g (p : Y) := (f p, p)
  have hg : Tendsto g (𝓝[s] y) (𝓝[univ] (g y)) := by
    rw [nhdsWithin_univ]
    exact hf.prodMk continuousWithinAt_id
  have heq : H ∘ g =ᶠ[𝓝[s] y] J := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Prod.ext (sub_eq_zero.mpr (hfix p hp).eq.symm) rfl
  exact (HasFDerivWithinAt.of_comp_of_leftInverse hg hH.hasFDerivWithinAt
    J.hasFDerivAt.hasFDerivWithinAt heq hL hy).differentiableWithinAt.fst

/-- The derivative of the chord iteration is controlled by the error in the fixed linear
approximation `Q`. This is the general estimate behind Core `prop:free-data`,
“The contraction”. -/
theorem norm_fderiv_le {G : X → X} {x : X} (Q : X ≃L[𝕜] X) (hG : DifferentiableAt 𝕜 G x) :
    ‖fderiv 𝕜 (fun z ↦ z - Q.symm (G z)) x‖ ≤
      ‖(Q.symm : X →L[𝕜] X)‖ * ‖fderiv 𝕜 G x - (Q : X →L[𝕜] X)‖ := by
  let L : X →L[𝕜] X := Q.symm
  have hd : HasFDerivAt (fun z ↦ z - Q.symm (G z))
      (ContinuousLinearMap.id 𝕜 X - L.comp (fderiv 𝕜 G x)) x :=
    (hasFDerivAt_id x).sub (L.hasFDerivAt.comp x hG.hasFDerivAt)
  have he : ContinuousLinearMap.id 𝕜 X - L.comp (fderiv 𝕜 G x) =
      L.comp ((Q : X →L[𝕜] X) - fderiv 𝕜 G x) := by
    ext z
    simp [L]
  rw [hd.fderiv, he, norm_sub_rev (fderiv 𝕜 G x)]
  exact L.opNorm_comp_le _

/-- The derivative estimate for the iteration of Core `prop:free-data`,
“The second derivative” and “The contraction”. -/
theorem norm_fderiv_le_half {G : X → X} {x : X}
    {Q : X ≃L[𝕜] X} {κ : ℝ} (hG : DifferentiableAt 𝕜 G x) (hκ : 0 < κ)
    (hQ : ‖(Q.symm : X →L[𝕜] X)‖ ≤ κ⁻¹)
    (hD : ‖fderiv 𝕜 G x - (Q : X →L[𝕜] X)‖ ≤ κ / 2) :
    ‖fderiv 𝕜 (fun z ↦ z - Q.symm (G z)) x‖ ≤ 1 / 2 := by
  refine (norm_fderiv_le Q hG).trans ?_
  calc
    _ ≤ κ⁻¹ * (κ / 2) := mul_le_mul hQ hD (norm_nonneg _) (by positivity)
    _ = 1 / 2 := by rw [← mul_div_assoc, inv_mul_cancel₀ hκ.ne']

end FixedPoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {a κ : ℝ} {Q : X ≃L[𝕜] X} {G : X → X}

/-- The contraction estimate of Core `prop:free-data`, “The contraction”, on a closed ball. -/
theorem lipschitzOnWith_half (hκ : 0 < κ) (hQ : ‖(Q.symm : X →L[𝕜] X)‖ ≤ κ⁻¹)
    (hG : ∀ x ∈ closedBall (0 : X) a, DifferentiableAt 𝕜 G x)
    (hD : ∀ x ∈ closedBall (0 : X) a, ‖fderiv 𝕜 G x - (Q : X →L[𝕜] X)‖ ≤ κ / 2) :
    LipschitzOnWith (1 / 2) (fun x ↦ x - Q.symm (G x)) (closedBall 0 a) := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  apply (convex_closedBall (0 : X) a).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := 𝕜)
  · exact fun x hx ↦ differentiableAt_id.sub (Q.symm.differentiableAt.comp x (hG x hx))
  · intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact norm_fderiv_le_half (hG x hx) hκ hQ (hD x hx)

/-- An alternative to the direct image estimate in Core `prop:free-data`, “The contraction”.
A bound by half the radius at zero suffices. -/
theorem mapsTo_closedBall_of_norm_le (hκ : 0 < κ) (hQ : ‖(Q.symm : X →L[𝕜] X)‖ ≤ κ⁻¹)
    (hG : ∀ x ∈ closedBall (0 : X) a, DifferentiableAt 𝕜 G x)
    (hD : ∀ x ∈ closedBall (0 : X) a, ‖fderiv 𝕜 G x - (Q : X →L[𝕜] X)‖ ≤ κ / 2)
    (h0 : ‖Q.symm (G 0)‖ ≤ a / 2) :
    MapsTo (fun x ↦ x - Q.symm (G x)) (closedBall 0 a) (closedBall 0 a) := by
  intro x hx
  have ha : 0 ≤ a := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp hx)
  let T (z : X) := z - Q.symm (G z)
  have h : dist (T x) (T 0) ≤ 1 / 2 * dist x 0 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      (lipschitzOnWith_half hκ hQ hG hD).dist_le_mul x hx 0
        (mem_closedBall_self ha)
  have hT : dist (T 0) 0 ≤ a / 2 := by simpa [T] using h0
  exact (dist_triangle (T x) (T 0) 0).trans (by linarith [mem_closedBall.mp hx])

/-- Reality in Core `prop:free-data`, “The contraction”. At a real parameter, take `R` to be
the real subspace. Any closed set meeting the ball and preserved there by the iteration
works, with no condition on the set of real parameters. -/
theorem mem_of_eq_zero_of_mapsTo (hκ : 0 < κ) (hQ : ‖(Q.symm : X →L[𝕜] X)‖ ≤ κ⁻¹)
    (hG : ∀ x ∈ closedBall (0 : X) a, DifferentiableAt 𝕜 G x)
    (hD : ∀ x ∈ closedBall (0 : X) a, ‖fderiv 𝕜 G x - (Q : X →L[𝕜] X)‖ ≤ κ / 2)
    (hmap : MapsTo (fun x ↦ x - Q.symm (G x)) (closedBall 0 a) (closedBall 0 a))
    {R : Set X} (hR : IsClosed R) (hne : (R ∩ closedBall 0 a).Nonempty)
    (hreal : MapsTo (fun x ↦ x - Q.symm (G x)) (R ∩ closedBall 0 a) R)
    {x : X} (hx : x ∈ closedBall 0 a) (hz : G x = 0) : x ∈ R := by
  have hlip := lipschitzOnWith_half hκ hQ hG hD
  exact (hlip.mem_of_isFixedPt (by norm_num) (hR.inter isClosed_closedBall) inter_subset_right
    (fun z h ↦ ⟨hreal h, hmap h.2⟩) hne hx (by simp [IsFixedPt, hz])).1

/-- Core `prop:free-data`, “The second derivative” and “The contraction”. Given the inverse
bound and the derivative estimate around `Q`, the self-map condition gives a differentiable
family of zeros on any parameter set `s`. Uniqueness holds throughout the original ball,
independently of the sharper bound on the selected point. For part (iii) take `𝕜 = ℂ` and
`s = closedBall 0 ε`. -/
theorem exists_differentiableOn_eq_zero_of_mapsTo [CompleteSpace X] {s : Set Y}
    {F : X × Y → X} (ha : 0 ≤ a) (hκ : 0 < κ) (hQ : ‖(Q.symm : X →L[𝕜] X)‖ ≤ κ⁻¹)
    (hF : ∀ p ∈ closedBall (0 : X) a ×ˢ s, DifferentiableAt 𝕜 F p)
    (hD : ∀ y ∈ s, ∀ x ∈ closedBall (0 : X) a,
      ‖fderiv 𝕜 (fun z ↦ F (z, y)) x - (Q : X →L[𝕜] X)‖ ≤ κ / 2)
    (hmap : ∀ y ∈ s, MapsTo (fun x ↦ x - Q.symm (F (x, y))) (closedBall 0 a) (closedBall 0 a)) :
    ∃ f : Y → X, DifferentiableOn 𝕜 f s ∧ ∀ y ∈ s,
      ‖f y‖ ≤ a ∧ F (f y, y) = 0 ∧ (∀ x, ‖x‖ ≤ a → F (x, y) = 0 → x = f y) ∧
      ‖f y‖ ≤ 2 * ‖Q.symm (F (0, y))‖ := by
  let T (p : X × Y) := p.1 - Q.symm (F p)
  have hs (y : Y) (hy : y ∈ s) (x : X) (hx : x ∈ closedBall 0 a) :
      DifferentiableAt 𝕜 (fun z ↦ F (z, y)) x :=
    ((hF (x, y) ⟨hx, hy⟩).hasFDerivAt.comp (f := fun z ↦ (z, y)) x
      (hasFDerivAt_prodMk_left x y)).differentiableAt
  have hlip (y : Y) (hy : y ∈ s) :
      LipschitzOnWith (1 / 2) (fun x ↦ T (x, y)) (closedBall 0 a) :=
    lipschitzOnWith_half hκ hQ (hs y hy) (hD y hy)
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hex (y : Y) (hy : y ∈ s) :
      ∃ x ∈ closedBall 0 a, IsFixedPt (fun z ↦ T (z, y)) x := by
    obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      (hmap y hy) ⟨hhalf, (hlip y hy).mapsToRestrict (hmap y hy)⟩
      (mem_closedBall_self ha) (edist_ne_top _ _)
    exact ⟨x, hx, hfix⟩
  choose! f hmem hfix using hex
  have hT (y : Y) (hy : y ∈ s) : DifferentiableAt 𝕜 T (f y, y) :=
    differentiableAt_fst.sub (Q.symm.differentiableAt.comp _ (hF _ ⟨hmem y hy, hy⟩))
  have hc : ContinuousOn f s := by
    refine continuousOn_of_isFixedPt_of_lipschitzOnWith (Φ := fun y x ↦ T (x, y))
      hhalf ?_ hlip hfix hmem
    intro y hy
    exact ((hT y hy).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  refine ⟨f, ?_, ?_⟩
  · intro y hy
    refine differentiableWithinAt_of_isFixedPt hy (hc y hy) hfix (hT y hy) ?_
    exact (norm_fderiv_le_half (hs y hy _ (hmem y hy)) hκ hQ
      (hD y hy _ (hmem y hy))).trans_lt (by norm_num)
  · intro y hy
    have hzero (x : X) : T (x, y) = x ↔ F (x, y) = 0 := by simp [T]
    have hbound {x : X} (hx : x ∈ closedBall 0 a) :=
      (hlip y hy).dist_le_of_isFixedPt hhalf hx (hmem y hy) (hfix y hy)
    refine ⟨mem_closedBall_zero_iff.mp (hmem y hy), (hzero _).mp (hfix y hy).eq, ?_, ?_⟩
    · intro x hx hz
      simpa only [(hzero x).mpr hz, dist_self, zero_div, dist_le_zero] using
        hbound (mem_closedBall_zero_iff.mpr hx)
    · have hb := hbound (mem_closedBall_self ha)
      norm_num [T] at hb
      simpa [div_eq_mul_inv, mul_comm] using hb

end ChordIteration
