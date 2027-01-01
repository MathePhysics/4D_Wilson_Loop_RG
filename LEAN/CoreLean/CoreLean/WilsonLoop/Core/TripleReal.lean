module

public import CoreLean.ParamCanonical
public import CoreLean.ParamFinalE
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.RemainderReal
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.TrivialCoordinates

/-!
# The functions of an operator triple are real at real data

At a gauge field `V` with real averages on the rows of `Z`, for operators `H`, `H₀`, `G̃` which
preserve the fields with values in `𝔤` and a current with values in `𝔤`, the linearising step, the
gradient of the potential, the fixed point and the reconstructed solution of Core
`prop:triple-fixed-points` have values in `𝔤` at data with values in `𝔤`.

## Main definitions

* `IsRealOperators op`: the operators of a triple preserve the fields with values in `𝔤`.

## Main statements

* `mem_lie_of_linearising_ray`: the solutions of the linearising equation along a real ray.
* `linearise_mem_lie`: the linearising step.
* `retainedTripleSetGradient_mem_lie`: the gradient of the potential.
* `tripleFcan_mem_lie`: the fixed point.
* `tripleSolCan_mem_lie`: the reconstructed solution.

## Implementation notes

* The linearising step `D(A)` is self-adjoint for small `A`, because its adjoint solves the same
  equation and the solution is unique; then on the segment from `0` to `A`, by analyticity.  The
  remainder is compared with its adjoint near `0` only.
* The fixed point is the limit of the iterates of the contraction at `0`.  They have values in `𝔤`,
  so the limit is self-adjoint, and it has values in `𝔤ᶜ`.  The group is not assumed closed.

## References

Core `prop:triple-fixed-points`, `lem:real-walk-families`(ii); Supplement
`prop:two-run-parameter-fields`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex PairConcrete ConcretePairing WalkLocal WalkFamilies
  SequenceOperators RetainedUnit

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {op : RetainedTripleSetOperators hG Z}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The operators of a triple are real** (Core `lem:real-walk-families`(ii)): they map data and
forms with values in `𝔤` to forms with values in `𝔤`. -/
structure IsRealOperators (op : RetainedTripleSetOperators hG Z) : Prop where
  /-- `H` preserves the values in `𝔤`. -/
  lift : ∀ η, (∀ c, η c ∈ G.lie) → ∀ μ x, (op.H η).val μ x ∈ G.lie
  /-- `H₀` preserves the values in `𝔤`. -/
  lift₀ : ∀ η, (∀ c, η c ∈ G.lie) → ∀ μ x, (op.H₀ η).val μ x ∈ G.lie
  /-- `G̃` preserves the values in `𝔤`. -/
  green : ∀ g, (∀ μ x, g.val μ x ∈ G.lie) → ∀ μ x, (op.green g).val μ x ∈ G.lie

/-! ### The linearising step -/

omit [NeZero N] in
/-- The operator `H` commutes with the adjoint on the data with values in `𝔤ᶜ`. -/
theorem IsRealOperators.lift_star (hop : IsRealOperators op) {ν : retainedTripleSetRows Z → Mat}
    (hν : ∀ c, ν c ∈ G.lieC) : (op.H (star ν)).val = star (op.H ν).val := by
  choose A hA B hB hAB using hν
  obtain rfl : ν = A + Complex.I • B := funext fun c ↦ (hAB c)
  have hs {η : retainedTripleSetRows Z → Mat} (hη : ∀ c, η c ∈ G.lie) :
      star η = η ∧ star (op.H η).val = (op.H η).val :=
    ⟨funext fun c ↦ (hη c).1, funext₂ fun μ x ↦ (hop.lift η hη μ x).1⟩
  simp [star_smul, hs hA, hs hB]

omit [NeZero N] in
/-- The norm of the data is invariant under the adjoint. -/
theorem retainedTripleSetLayerNorm_star (ν : retainedTripleSetRows Z → Mat) (w : Bp S → ℝ) :
    retainedTripleSetLayerNorm Z w (star ν) = retainedTripleSetLayerNorm Z w ν := by
  simp only [retainedTripleSetLayerNorm, Pi.star_apply, norm_star]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E}
  {Vq : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)}
  {opq : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

local notation "a₃" => retainedLinearisingRadius S.L c₄ κ κ' B

/-- The norm `‖·‖_{∞,(-1)}` does not increase under a real factor at most `1`. -/
theorem landauValueNorm_ofReal_smul_le {t : ℝ} (ht : |t| ≤ 1) (A : Forms) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-1) ((t : ℂ) • A) ≤
      landauValueNorm (S := S) (fun _ ↦ 1) (-1) A := by
  rw [← retainedLinearisingFineScale_norm, ← retainedLinearisingFineScale_norm, map_smul,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

/-- **The solutions of the linearising equation on a real ray are real** (Core
`prop:triple-fixed-points`, uniqueness): let `f t`, for `|t| ≤ 1`, be the only solution with values
in `𝔤ᶜ` and norm at most `a` of `ν = 𝖢(tA - Hν)`, where `A` has values in `𝔤`, and let `f` be
analytic on `[0, 1]`.  Then `f 1` has values in `𝔤`.  The support of `A` is free. -/
theorem mem_lie_of_linearising_ray {a : ℝ}
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S V c.val) (hop : IsRealOperators op)
    {A : Forms} (hA : ∀ μ x, A μ x ∈ G.lie) {f : ℝ → retainedTripleSetRows Z → Mat}
    (han : AnalyticOnNhd ℝ f (Set.Icc 0 1))
    (hf : ∀ t : ℝ, |t| ≤ 1 → (∀ c, f t c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm Z (fun _ ↦ 1) (f t) ≤ a ∧
      f t = retainedTripleSetRemainder Z V ((t : ℂ) • A - (op.H (f t)).val))
    (huni : ∀ t : ℝ, |t| ≤ 1 → ∀ ν : retainedTripleSetRows Z → Mat, (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetLayerNorm Z (fun _ ↦ 1) ν ≤ a →
      ν = retainedTripleSetRemainder Z V ((t : ℂ) • A - (op.H ν).val) → ν = f t) (c) :
    f 1 c ∈ G.lie := by
  have h₀ : f 0 = 0 := by
    have hb := (hf 0 (by simp)).2.1
    refine (huni 0 (by simp) 0 (fun _ ↦ G.lie_subset_lieC G.zero_mem_lie) ?_ ?_).symm
    · exact (layerNorm_zero' _ _).trans_le
        ((retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _).trans hb)
    · funext c
      simp [retainedTripleSetRemainder, RemainderLink.Cseq_zero]
  let X : ℝ → Forms := fun t ↦ (t : ℂ) • A - (op.H (f t)).val
  have hX : Tendsto X (𝓝 0) (𝓝 0) := by
    have hfc := (han 0 (by simp)).continuousAt
    have hH : Continuous op.H := LinearMap.continuous_of_finiteDimensional _
    have : ContinuousAt X 0 :=
      ((Complex.continuous_ofReal.smul continuous_const).continuousAt).sub
        (continuous_subtype_val.continuousAt.comp (hH.continuousAt.comp hfc))
    simpa [ContinuousAt, X, h₀] using this
  have hstar : ∀ᶠ t in 𝓝 (0 : ℝ),
      f t ∈ selfAdjoint.submodule ℝ (retainedTripleSetRows Z → Mat) := by
    filter_upwards [hX.eventually (eventually_all.2 fun c ↦ (hV c).remainder_star),
      Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht'
    have ht₁ : |t| ≤ 1 := by simpa using (Metric.mem_ball.1 ht').le
    obtain ⟨hL, hb, he⟩ := hf t ht₁
    refine huni t ht₁ _ (fun c ↦ G.conjTranspose_mem_lieC (hL c))
      ((retainedTripleSetLayerNorm_star _ _).trans_le hb) ?_
    have hsX : (t : ℂ) • A - (op.H (star (f t))).val = star (X t) := by
      have hsA : star A = A := funext₂ fun μ x ↦ (hA μ x).1
      simp only [X, star_sub, star_smul, hsA, hop.lift_star hL, Complex.star_def,
        Complex.conj_ofReal]
    rw [hsX]
    funext c
    have he' : f t c = _ := congrFun he c
    rw [Pi.star_apply, he']
    simp only [retainedTripleSetRemainder, star_smul, ht c, X]
    simp
  have hmem := han.mapsTo_of_eventually_mem isPreconnected_Icc (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (isClosed_eq continuous_star continuous_id) hstar (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  exact GaugeGroup.mem_lie_iff.2 ⟨(hf 1 (by simp)).1 c, congrFun hmem c⟩

/-- **The linearising step is real** (Core `prop:triple-fixed-points`, uniqueness). -/
theorem linearise_mem_lie
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ Vq s opq β B θ γ c₄ κ κ' a₅ C₇ D)
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S (Vq q₀) c.val)
    (hop : IsRealOperators (opq q₀)) {A : retainedTripleFineSpace hG Z}
    (hA : ∀ μ x, A.val μ x ∈ G.lie) (hAu : landauValueNorm (fun _ ↦ 1) (-1) A.val ≤ a₃) (c) :
    D (q₀, A) c ∈ G.lie := by
  obtain ⟨hcl, -⟩ := hFP
  have hu {t : ℝ} (ht : |t| ≤ 1) : landauValueNorm (fun _ ↦ 1) (-1) ((t : ℂ) • A).val ≤ a₃ := by
    rw [Submodule.coe_smul]
    exact (landauValueNorm_ofReal_smul_le ht _).trans hAu
  have han : AnalyticOnNhd ℝ (fun t : ℝ ↦ D (q₀, (t : ℂ) • A)) (Set.Icc 0 1) := fun t ht ↦ by
    have h₁ := (hcl _ (hu (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))).1.restrictScalars (𝕜 := ℝ)
    have h₂ : AnalyticAt ℝ (fun t : ℝ ↦ (q₀, (t : ℂ) • A)) t :=
      analyticAt_const.prod ((Complex.ofRealCLM.analyticAt t).smul analyticAt_const)
    exact AnalyticAt.comp (g := D) (f := fun t : ℝ ↦ (q₀, (t : ℂ) • A)) h₁ h₂
  have h := mem_lie_of_linearising_ray hV hop hA han
    (fun t ht ↦ by
      obtain ⟨-, he, hL, hb, -⟩ := hcl _ (hu ht)
      exact ⟨hL, hb, he.self_of_nhds⟩)
    (fun t ht ν hν hb he ↦ (hcl _ (hu ht)).2.2.2.2 ν hν hb he) c
  simpa using h

/-! ### The gradient of the potential -/

omit [NeZero N] in
/-- The compression to the forms on `Z` maps Hermitian forms to forms with values in `𝔤`. -/
theorem retainedTripleCompress_mem_lie {A : Forms} (hA : star A = A) (μ x) :
    (retainedTripleCompress hG Z A).val μ x ∈ G.lie := by
  change Set.indicator (bondsOf (S.ef ⁻¹' Z) μ) (fun x ↦ piProj hG (A μ x)) x ∈ G.lie
  classical
  rw [Set.indicator_apply]
  split_ifs
  · exact proj_mem_lie hG (congrFun₂ hA μ x)
  · exact G.zero_mem_lie

omit [NeZero N] in
/-- The lift maps Hermitian data to forms with values in `𝔤`. -/
theorem retainedTripleSetLift_mem_lie (hop : IsRealOperators op)
    {ν : retainedTripleSetRows Z → Mat} (hν : star ν = ν) (μ x) :
    retainedTripleSetLift hG Z op ν μ x ∈ G.lie :=
  hop.lift _ (fun c ↦ proj_mem_lie hG (congrFun hν c)) μ x

/-- **The potential is real at real forms.** -/
theorem im_retainedTripleSetPotential (hVG : LatticeKappa.IsGField G V)
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S V c.val) (hop : IsRealOperators op)
    {J : Forms} (hJ : star J = J) {D₁ : Forms → retainedTripleSetRows Z → Mat} {A : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lie) (hD : star (D₁ A) = D₁ A) :
    (retainedTripleSetPotential hG Z V J op D₁ A).im = 0 := by
  have hs {X : Forms} (hX : ∀ μ x, X μ x ∈ G.lie) : star X = X := funext₂ fun μ x ↦ (hX μ x).1
  have hv := retainedTripleSetLift_mem_lie hop hD
  have hw := retainedTripleSetLift_mem_lie hop
    (ν := D₁ A - retainedTripleSetQuadratic Z V A A) (by
      rw [star_sub, hD]
      exact congrArg _ (funext fun c ↦ (hV c).quadratic_star A A (hs hA) (hs hA)))
  have hT (μ x) : (A - retainedTripleSetLift hG Z op (D₁ A)) μ x ∈ G.lie :=
    hG.sub_mem (hA μ x) (hv μ x)
  have hp {X Y : Forms} (hX : star X = X) (hY : star Y = Y) : (pair1 (aC S) X Y).im = 0 := by
    rw [← pairForm1_apply]
    exact retained_pair_hermitian_im X Y (congrFun₂ hX) (congrFun₂ hY)
  have hh {X Y : Forms} (hX : ∀ μ x, X μ x ∈ G.lie) (hY : ∀ μ x, Y μ x ∈ G.lie) :
      (pair1 (aC S) X (hessOp (aC S) hG V Y)).im = 0 := im_pair1_hessOp hG hVG (a0 S) hX hY
  have half {z : ℂ} (hz : z.im = 0) : ((1 / 2 : ℂ) * z).im = 0 := by simp [Complex.mul_im, hz]
  have hact := RetainedVariational.action_im_zero_of_real S G
    (U := expMul (aC S) (A - retainedTripleSetLift hG Z op (D₁ A)) V)
    (expMul_mem_carrier (a0 S) hT hVG)
  have hcur := hp (hs hT) (hs (current_mem_lie_of_isGField hG (Complex.ofReal_im (a0 S)) hVG))
  simp only [retainedTripleSetPotential, Vpot, V0, Complex.add_im, Complex.sub_im, Complex.neg_im,
    hp (hs hw) hJ, hh hA hv, half (hh hv hv), half (hh hT hT), hact,
    RetainedVariational.action_im_zero_of_real S G hVG, neg_zero, sub_zero, add_zero]
  simpa using hcur

/-- **The gradient of the potential is real** at a real form near which the linearising step is
analytic and real. -/
theorem retainedTripleSetGradient_mem_lie (hVG : LatticeKappa.IsGField G V)
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S V c.val) (hop : IsRealOperators op)
    {J : Forms} (hJ : star J = J) {D₁ : Forms → retainedTripleSetRows Z → Mat}
    {A : retainedTripleFineSpace hG Z} (hA : ∀ μ x, A.val μ x ∈ G.lie)
    (hDan : AnalyticAt ℂ D₁ A.val)
    (hD : ∀ᶠ X in 𝓝 A.val, (∀ μ x, X μ x ∈ G.lie) → star (D₁ X) = D₁ X) (μ x) :
    (retainedTripleSetGradient hG Z V J op D₁ A).val μ x ∈ G.lie := by
  let A' : lieForms (n := SequenceAverages.N0 S) hG :=
    ⟨A.val, retainedTripleFineSpace_mem_lie hG Z A⟩
  have e : retainedLieProjection hG A.val = A' := retainedLieProjection_self hG A'
  refine retainedTripleCompress_mem_lie (funext₂ fun μ x ↦ ?_) μ x
  rw [e]
  refine (retainedPotentialGradient_real_of_lines hG
    (retainedTripleSet_potential_analytic hG Z V J op D₁ A' hDan) (fun B hB ↦ ?_) μ x).1
  have hc : Tendsto (fun t : ℝ ↦ A.val + (t : ℂ) • B.val) (𝓝 0) (𝓝 A.val) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hc.eventually hD] with t ht
  have hr (μ x) : (A.val + (t : ℂ) • B.val) μ x ∈ G.lie :=
    hG.add_mem _ (hA μ x) _ (G.smul_mem_lie (hB μ x) t)
  exact im_retainedTripleSetPotential hVG hV hop hJ hr (ht hr)

omit [NeZero N] in
/-- The defining identity of the operator of the quadratic part of the averages. -/
theorem pairForm1_quadraticOperator (J A X : Forms) :
    pairForm1 (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) X =
      pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A X)) J +
        pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V X A))
          J := by
  rw [retainedTripleSetQuadraticOperator, symOp_spec]
  simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    smul_eq_mul]
  rw [← mul_add, inv_mul_cancel_left₀ two_ne_zero]
  rfl

/-- **The operator of the quadratic part of the averages maps Hermitian forms to Hermitian
forms.** -/
theorem star_retainedTripleSetQuadraticOperator
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S V c.val) (hop : IsRealOperators op)
    {J : Forms} (hJ : star J = J) {A : Forms} (hA : star A = A) :
    star (retainedTripleSetQuadraticOperator hG Z V J op A) =
      retainedTripleSetQuadraticOperator hG Z V J op A := by
  have hU := GaugeGroup.lieInput_of_isClosed (unitaryGauge_isClosed (N := N))
  refine funext₂ fun μ x ↦ mem_lie_unitaryGauge_iff.1 ?_
  refine SFBounds.lie_of_pair_real S hU (fun _ _ ↦ lieC_unitaryGauge _) (fun X hX ↦ ?_) μ x
  have hXs : star X = X := funext₂ fun μ x ↦ (hX μ x).1
  have h {A₁ A₂ : Forms} (h₁ : star A₁ = A₁) (h₂ : star A₂ = A₂) :
      (pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A₁ A₂))
        J).im = 0 :=
    retained_pair_hermitian_im _ J (fun μ x ↦ (retainedTripleSetLift_mem_lie hop
      (funext fun c ↦ (hV c).quadratic_star A₁ A₂ h₁ h₂) μ x).1) (congrFun₂ hJ)
  change (pairForm1 (aC S) _ X).im = 0
  rw [pairForm1_quadraticOperator, Complex.add_im, h hA hXs, h hXs hA, add_zero]

/-! ### The fixed point and the solution -/

/-- The sum of two forms of the ball of radius `a₅` lies in the open ball of the linearising
step. -/
theorem landauValueNorm_add_lt {A A' : retainedTripleFineSpace hG Z} {a r : ℝ}
    (hA : landauFieldNorm V (fun _ ↦ 1) A.val ≤ a) (hA' : landauFieldNorm V (fun _ ↦ 1) A'.val ≤ a)
    (ha : 0 < a) (hr : 4 * a ≤ r) : landauValueNorm (fun _ ↦ 1) (-1) (A + A').val < r := by
  have h₁ := u_le_landauFieldNorm V (A + A').val
  have h₂ := landauFieldNorm_add_le V (fun _ ↦ 1) (fun _ ↦ zero_le_one) A.val A'.val
  rw [Submodule.coe_add] at h₁ ⊢
  linarith

/-- **The fixed point is real** (Core `prop:triple-fixed-points`, uniqueness). -/
theorem tripleFcan_mem_lie
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ Vq s opq β B θ γ c₄ κ κ' a₅ C₇ D)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃) (hVG : LatticeKappa.IsGField G (Vq q₀))
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S (Vq q₀) c.val)
    (hop : IsRealOperators (opq q₀))
    (hJ : star (retainedTripleSource (Vq q₀) (s q₀)) = retainedTripleSource (Vq q₀) (s q₀))
    {Abar f : retainedTripleFineSpace hG Z} (hAr : ∀ μ x, Abar.val μ x ∈ G.lie)
    (hfr : ∀ μ x, f.val μ x ∈ G.lie)
    (hAbar : landauFieldNorm (Vq q₀) (fun _ ↦ 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (Vq q₀) (fun _ ↦ 1) f.val ≤ a₅ / 4) :
    (∀ μ x, (tripleFcan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ Abar f).val μ x ∈ G.lie) ∧
      landauFieldNorm (Vq q₀) (fun _ ↦ 1)
        (tripleFcan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ Abar f).val ≤ a₅ := by
  obtain ⟨hcl, g, -, F, hF, -⟩ := id hFP
  obtain ⟨hball, hcontr, hFb, hFfix, -⟩ := hF Abar f hAbar hf
  set Φ : retainedTripleFineSpace hG Z → retainedTripleFineSpace hG Z := fun A ↦
    -f + (opq q₀).green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z
      (Vq q₀) (retainedTripleSource (Vq q₀) (s q₀)) (opq q₀) Abar.val)) -
    (opq q₀).green (retainedTripleSetGradient hG Z (Vq q₀) (retainedTripleSource (Vq q₀) (s q₀))
      (opq q₀) (fun X ↦ D (q₀, retainedTripleCompress hG Z X)) (A + Abar))
  change ∀ A : retainedTripleFineSpace hG Z, _ → landauFieldNorm _ _ (Φ A).val ≤ _ at hball
  change ∀ A A' : retainedTripleFineSpace hG Z, _ → _ →
    landauFieldNorm _ _ (Φ A - Φ A').val ≤ _ at hcontr
  change Φ _ = _ at hFfix
  set F₀ := F (q₀, Abar, f)
  have hFeq : tripleFcan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ Abar f = F₀ := by
    refine tripleFcan_eq_of hFP ha₅ h4 hAbar hf F₀ hFb (Eq.trans ?_ hFfix)
    refine (tripleFixedMapCan_eq_of_germ (tripleDcan_germ_base hFP ?_)).symm
    rw [retainedTripleCompress_self]
    exact landauValueNorm_add_lt hFb hAbar ha₅ h4
  have hreal {A : retainedTripleFineSpace hG Z} (hA : ∀ μ x, A.val μ x ∈ G.lie)
      (hAb : landauFieldNorm (Vq q₀) (fun _ ↦ 1) A.val ≤ a₅) (μ x) : (Φ A).val μ x ∈ G.lie := by
    have hu := landauValueNorm_add_lt hAb hAbar ha₅ h4
    have hc := continuous_retainedTripleCompress (S := S) (hG := hG) (Z := Z)
    have hAA (μ x) : (A + Abar).val μ x ∈ G.lie := hG.add_mem _ (hA μ x) _ (hAr μ x)
    refine hG.sub_mem (hG.add_mem _ (G.neg_mem_lie (hfr μ x)) _ (hop.green _
      (retainedTripleCompress_mem_lie (star_retainedTripleSetQuadraticOperator hV hop hJ
        (funext₂ fun μ x ↦ (hAr μ x).1))) μ x))
      (hop.green _ (retainedTripleSetGradient_mem_lie hVG hV hop hJ hAA ?_ ?_) μ x)
    · have h₁ := (hcl _ hu.le).1
      have h₂ : AnalyticAt ℂ (fun X : Forms ↦ (q₀, retainedTripleCompress hG Z X)) (A + Abar).val :=
        analyticAt_const.prod ((LinearMap.toContinuousLinearMap _).analyticAt _)
      exact h₁.comp_of_eq h₂ (by rw [retainedTripleCompress_self])
    · have hc' : ContinuousAt (fun X : Forms ↦ landauValueNorm (S := S) (fun _ ↦ 1) (-1)
          (retainedTripleCompress hG Z X).val) (A + Abar).val :=
        ((continuous_landauValueNorm (fun _ ↦ 1) (-1)).comp hc).continuousAt
      filter_upwards [hc'.eventually_lt continuousAt_const
        (by simpa [retainedTripleCompress_self] using hu)] with X hX hXr
      exact funext fun c ↦ (linearise_mem_lie hFP hV hop
        (retainedTripleCompress_mem_lie (funext₂ fun μ x ↦ (hXr μ x).1)) hX.le c).1
  have hiter (k : ℕ) : (∀ μ x, (Φ^[k] 0).val μ x ∈ G.lie) ∧
      landauFieldNorm (Vq q₀) (fun _ ↦ 1) (Φ^[k] 0).val ≤ a₅ ∧
      landauFieldNorm (Vq q₀) (fun _ ↦ 1) (Φ^[k] 0 - F₀).val ≤ (1 / 2) ^ k * a₅ := by
    induction k with
    | zero =>
      refine ⟨fun _ _ ↦ G.zero_mem_lie, (landauFieldNorm_zero' _).trans_le ha₅.le, ?_⟩
      simpa [landauFieldNorm_neg] using hFb
    | succ k ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hreal h₁ h₂, hball _ h₂, ?_⟩
      have := hcontr _ _ h₂ hFb
      rw [hFfix] at this
      refine this.trans ?_
      rw [pow_succ']
      linarith
  rw [hFeq]
  refine ⟨fun μ x ↦ GaugeGroup.mem_lie_iff.2 ⟨retainedTripleFineSpace_mem_lie hG Z F₀ μ x, ?_⟩, hFb⟩
  have hlim : Tendsto (fun k ↦ (Φ^[k] 0).val μ x) atTop (𝓝 (F₀.val μ x)) := by
    have hp := vectorBlockSpacing_pos S x
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k ↦ (vectorBlockSpacing S x)⁻¹ * ((1 / 2) ^ k * a₅)) (fun k ↦ ?_) ?_)
    · rw [← div_eq_inv_mul, le_div_iff₀' hp]
      exact (vectorBlockSpacing_mul_norm_le_landauFieldNorm (Vq q₀) (Φ^[k] 0 - F₀).val μ x).trans
        (hiter k).2.2
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const a₅).const_mul (vectorBlockSpacing S x)⁻¹
  exact (isClosed_eq (continuous_star (R := Mat)) continuous_id).mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ ((hiter k).1 μ x).1)

/-- **The reconstructed solution is real** (Core `prop:triple-fixed-points`). -/
theorem tripleSolCan_mem_lie
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ Vq s opq β B θ γ c₄ κ κ' a₅ C₇ D)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃) (hVG : LatticeKappa.IsGField G (Vq q₀))
    (hV : ∀ c : retainedTripleSetRows Z, IsRealRemainderAt S (Vq q₀) c.val)
    (hop : IsRealOperators (opq q₀))
    (hJ : star (retainedTripleSource (Vq q₀) (s q₀)) = retainedTripleSource (Vq q₀) (s q₀))
    {ν : retainedTripleSetRows Z → Mat} {f : retainedTripleFineSpace hG Z}
    (hν : ∀ c, ν c ∈ G.lie) (hfr : ∀ μ x, f.val μ x ∈ G.lie)
    (hAbar : landauFieldNorm (Vq q₀) (fun _ ↦ 1) ((opq q₀).H₀ ν).val ≤ a₅)
    (hf : landauFieldNorm (Vq q₀) (fun _ ↦ 1) f.val ≤ a₅ / 4) (μ x) :
    (tripleSolCan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ ν f).val μ x ∈ G.lie := by
  have hB := hop.lift₀ ν hν
  obtain ⟨hF, hFb⟩ := tripleFcan_mem_lie hFP ha₅ h4 hVG hV hop hJ hB hfr hAbar hf
  set A := tripleFcan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ ((opq q₀).H₀ ν) f +
    (opq q₀).H₀ ν with hAdef
  have hA (μ x) : A.val μ x ∈ G.lie := hG.add_mem _ (hF μ x) _ (hB μ x)
  have hAu := (landauValueNorm_add_lt hFb hAbar ha₅ h4).le
  have hsol : tripleSolCan hG Z (Vq q₀) (s q₀) (opq q₀) a₃ a₅ ν f = A - (opq q₀).H (D (q₀, A)) := by
    rw [← tripleDcan_eq_base hFP hAu, ← retainedTripleCompress_self hG Z A]
    simp only [tripleSolCan, ← hAdef, retainedTripleCompress_self]
  rw [hsol]
  exact hG.sub_mem (hA μ x) (hop.lift _ (linearise_mem_lie hFP hV hop hA hAu) μ x)

end CoreLean.WilsonLoop
