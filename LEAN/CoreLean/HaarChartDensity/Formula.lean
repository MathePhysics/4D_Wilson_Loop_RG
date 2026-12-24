module

public import HaarChartDensity.Density

@[expose] public section

/-!
# The density through the derivative of the group law

`density_mul_det`: `σ(W) |det D(W, 0)| = σ(0)` for `W ∈ B`. Left translation by `φ(W)` is `X ↦ Ψ(W, X)` in the
chart, the Haar measure is left invariant, and the change of variables `Z = Ψ(W, X)` turns the density `σ` into
`|det D(W, X)| σ(Ψ(W, X))`; two continuous densities agree, and at `X = 0`, `Ψ(W, 0) = W`.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace HaarChartDensity

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

/-- The closed support of a lift lies in the image of the closed ball of its support. -/
lemma tsupport_lift_sub {r : ℝ} (hr : r < c.R) {f : E → ℝ} (hf : ∀ X, f X ≠ 0 → ‖X‖ ≤ r) :
    tsupport (c.lift f) ⊆ c.φ '' closedBall 0 r := by
  classical
  have hSc : IsClosed (c.φ '' closedBall 0 r) := ((isCompact_closedBall _ _).image c.continuous_φ).isClosed
  refine closure_minimal (fun V hV => ?_) hSc
  simp only [Function.mem_support, lift] at hV
  split_ifs at hV with hVU
  · exact ⟨c.log V, by rw [mem_closedBall, dist_zero_right]; exact hf _ hV, (c.φ_log hVU).1⟩
  · exact absurd rfl hV

/-- **`σ(W) |det D(W, 0)| = σ(0)`** for `W ∈ B`. -/
theorem density_mul_det {W : E} (hW : ‖W‖ < c.R) :
    c.density μ vol W * |(c.D W 0).det| = c.density μ vol 0 := by
  classical
  have hR := c.R_pos
  -- a radius `r₀` with `(W, X) ∈ O` for `‖X‖ ≤ r₀`
  have hW0 : (W, (0 : E)) ∈ c.O := (c.Ψ_zero_right hW).1
  obtain ⟨r₀, hr₀, hr₀O⟩ : ∃ r₀ > 0, r₀ < c.R ∧ ∀ X : E, ‖X‖ ≤ r₀ → (W, X) ∈ c.O := by
    have hopen : IsOpen {X : E | (W, X) ∈ c.O} :=
      c.isOpen_O.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 hW0
    refine ⟨min (ε / 2) (c.R / 2), lt_min (by linarith) (by linarith), by
      linarith [min_le_right (ε / 2) (c.R / 2)], fun X hX => hball ?_⟩
    rw [mem_ball, dist_zero_right]; linarith [min_le_left (ε / 2) (c.R / 2)]
  -- the two functions to compare, continuous on `‖X‖ < r₀`
  set g₁ : E → ℝ := c.density μ vol
  set g₂ : E → ℝ := fun X => |(c.D W X).det| * c.density μ vol (c.Ψ W X)
  have hball : ∀ X : E, ‖X‖ < r₀ → (W, X) ∈ c.O := fun X hX => hr₀O.2 X hX.le
  have hg₁c : ContinuousOn g₁ (ball 0 r₀) :=
    (c.continuousOn_density μ vol).mono (ball_subset_ball hr₀O.1.le)
  have hg₂c : ContinuousOn g₂ (ball 0 r₀) := by
    have hemb : Continuous fun X : E => ((W, X) : E × E) := continuous_const.prodMk continuous_id
    have hdom : ∀ X ∈ ball (0 : E) r₀, (W, X) ∈ c.O := fun X hX => hball X (by
      rwa [mem_ball, dist_zero_right] at hX)
    have h1 : ContinuousOn (fun X : E => c.D W X) (ball 0 r₀) :=
      c.continuousOn_D.comp hemb.continuousOn fun X hX => hdom X hX
    have h2 : ContinuousOn (fun X : E => c.Ψ W X) (ball 0 r₀) :=
      c.continuousOn_Ψ.comp hemb.continuousOn fun X hX => hdom X hX
    have h3 : ContinuousOn (fun X : E => c.density μ vol (c.Ψ W X)) (ball 0 r₀) :=
      (c.continuousOn_density μ vol).comp h2 fun X hX => by
        rw [mem_ball, dist_zero_right]; exact (c.Ψ_spec (hdom X hX)).1
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn h1).abs.mul h3
  -- the identity for test functions supported in `‖X‖ ≤ r` with `r < r₀`
  have key : ∀ f : E → ℝ, Continuous f → ∀ r, r < r₀ → (∀ X, f X ≠ 0 → ‖X‖ ≤ r) →
      ∫ X, f X * g₁ X ∂vol = ∫ X, f X * g₂ X ∂vol := by
    intro f hfc r hr hf
    have hrR : r < c.R := by linarith [hr₀O.1]
    obtain ⟨hFc, hFs⟩ := c.lift_spec (η := c.R - r) (by linarith) hfc (fun X hX => by linarith [hf X hX])
    have hFsub := c.tsupport_lift_sub hrR hf
    set F := c.lift f
    have hFφ : ∀ X : E, ‖X‖ < c.R → F (c.φ X) = f X := fun X hX => c.lift_φ f hX
    -- `∫ F dμ = ∫ f σ`
    have hF1 := c.integral_eq μ vol F hFc hFs
    have hFF : ∀ X, (ball (0 : E) c.R).indicator (fun X => F (c.φ X) * c.density μ vol X) X = f X * g₁ X :=
      fun X => by
      by_cases hX : X ∈ ball (0 : E) c.R
      · rw [Set.indicator_of_mem hX, hFφ X (by rwa [mem_ball, dist_zero_right] at hX)]
      · rw [Set.indicator_of_notMem hX]
        have : f X = 0 := by
          by_contra hne
          have := hf X hne
          exact hX (by rw [mem_ball, dist_zero_right]; linarith)
        rw [this, zero_mul]
    simp only [hFF] at hF1
    -- the left translate
    set F' : K → ℝ := fun V => F ((c.φ W)⁻¹ * V)
    have hF'c : Continuous F' := hFc.comp (continuous_const.mul continuous_id)
    have hF's : tsupport F' ⊆ c.U := by
      have h1 : tsupport F' ⊆ (fun V => c.φ W * V) '' tsupport F := by
        refine closure_minimal (fun V hV => ⟨(c.φ W)⁻¹ * V, subset_tsupport F hV, mul_inv_cancel_left _ _⟩)
          ((isClosed_tsupport F).isCompact.image (continuous_const.mul continuous_id)).isClosed
      refine h1.trans ?_
      rintro _ ⟨V, hV, rfl⟩
      obtain ⟨X, hX, rfl⟩ := hFsub hV
      rw [mem_closedBall, dist_zero_right] at hX
      have hO := hr₀O.2 X (by linarith)
      show c.φ W * c.φ X ∈ c.U
      rw [← (c.Ψ_spec hO).2]
      exact c.φ_mem_U (c.Ψ_spec hO).1
    have hleft : ∫ V, F V ∂μ = ∫ V, F' V ∂μ := (integral_mul_left_eq_self F (c.φ W)⁻¹).symm
    have hF2 := c.integral_eq μ vol F' hF'c hF's
    -- the change of variables `Z = Ψ(W, X)` on the ball `‖X‖ < r₀`
    set s : Set E := ball 0 r₀
    set u := c.Ψ W
    have hderiv : ∀ X ∈ s, HasFDerivWithinAt u (c.D W X) s X := fun X hX => by
      have hO := hball X (by rwa [mem_ball, dist_zero_right] at hX)
      exact (c.hasFDerivAt W X hO.1 hO.2.1 hO.2.2).hasFDerivWithinAt
    have hinj : Set.InjOn u s := fun X₁ h₁ X₂ h₂ he => by
      have e₁ := (c.Ψ_neg_Ψ (hball X₁ (by rwa [mem_ball, dist_zero_right] at h₁))).2
      have e₂ := (c.Ψ_neg_Ψ (hball X₂ (by rwa [mem_ball, dist_zero_right] at h₂))).2
      rw [← e₁, ← e₂]; exact congrArg _ he
    -- the integrand of `hF2` vanishes off `u '' s`
    set G : E → ℝ := fun Z => (ball (0 : E) c.R).indicator (fun Z => F' (c.φ Z) * c.density μ vol Z) Z
    have hGu : ∀ X ∈ s, G (u X) = f X * c.density μ vol (c.Ψ W X) := fun X hX => by
      have hX' : ‖X‖ < r₀ := by rwa [mem_ball, dist_zero_right] at hX
      have hO := hball X hX'
      obtain ⟨hΨb, hΨφ⟩ := c.Ψ_spec hO
      have hmem : u X ∈ ball (0 : E) c.R := by rw [mem_ball, dist_zero_right]; exact hΨb
      simp only [G, Set.indicator_of_mem hmem, F', u]
      rw [hΨφ, inv_mul_cancel_left, hFφ X (by linarith [hr₀O.1])]
    have hG0 : ∀ Z, Z ∉ u '' s → G Z = 0 := fun Z hZ => by
      simp only [G]
      by_cases hZb : Z ∈ ball (0 : E) c.R
      · rw [Set.indicator_of_mem hZb]
        by_contra hne
        have hF'ne : F' (c.φ Z) ≠ 0 := fun h => hne (by rw [h, zero_mul])
        obtain ⟨X, hX, hXe⟩ := hFsub (subset_tsupport F hF'ne)
        rw [mem_closedBall, dist_zero_right] at hX
        have hO := hr₀O.2 X (by linarith)
        obtain ⟨hΨb, hΨφ⟩ := c.Ψ_spec hO
        have hZe : c.φ Z = c.φ (c.Ψ W X) := by rw [hΨφ, hXe, mul_inv_cancel_left]
        have hZΨ : Z = c.Ψ W X := c.injOn hZb (by rw [mem_ball, dist_zero_right]; exact hΨb) hZe
        exact hZ ⟨X, by rw [mem_ball, dist_zero_right]; linarith, hZΨ.symm⟩
      · rw [Set.indicator_of_notMem hZb]
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul vol isOpen_ball.measurableSet hderiv hinj G
    have hL : ∫ Z in u '' s, G Z ∂vol = ∫ Z, G Z ∂vol := setIntegral_eq_integral_of_forall_compl_eq_zero hG0
    have hR : ∫ X in s, |(c.D W X).det| • G (u X) ∂vol = ∫ X, f X * g₂ X ∂vol := by
      have h1 : ∫ X in s, |(c.D W X).det| • G (u X) ∂vol = ∫ X in s, f X * g₂ X ∂vol :=
        setIntegral_congr_fun isOpen_ball.measurableSet fun X hX => by
          rw [hGu X hX, smul_eq_mul]; simp only [g₂]; ring
      rw [h1]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_
      have : f X = 0 := by
        by_contra hne
        exact hX (by rw [mem_ball, dist_zero_right]; linarith [hf X hne])
      rw [this, zero_mul]
    rw [← hF1, hleft, hF2, ← hL, hcv, hR]
  -- uniqueness at `0`
  set r := r₀ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrr : r < r₀ := by rw [hr]; linarith
  set g : E → ℝ := fun X => g₁ X - g₂ X
  have hgc : ContinuousOn g (ball 0 r₀) := hg₁c.sub hg₂c
  set φt : E → ℝ := fun X => max 0 (r - ‖X‖)
  have hφc : Continuous φt := continuous_const.max (continuous_const.sub continuous_norm)
  set S : Set E := closedBall 0 r
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSU : S ⊆ ball 0 r₀ := fun X hX => by
    rw [mem_closedBall, dist_zero_right] at hX; rw [mem_ball, dist_zero_right]; linarith
  have hout : ∀ X, X ∉ S → φt X = 0 := fun X hX => by
    rw [mem_closedBall, dist_zero_right, not_le] at hX
    exact max_eq_left (by linarith)
  set f : E → ℝ := fun X => g X * φt X
  have hfc : Continuous f := continuous_of_continuousOn_compact isOpen_ball (hgc.mul hφc.continuousOn) hSc hSU
    fun X hX => by simp only [f, hout X hX, mul_zero]
  have hfs : ∀ X, f X ≠ 0 → ‖X‖ ≤ r := fun X hX => by
    by_contra hlt
    exact hX (by simp only [f, hout X (by rw [mem_closedBall, dist_zero_right]; exact hlt), mul_zero])
  have hint : ∀ u : E → ℝ, ContinuousOn u (ball 0 r₀) → Integrable (fun X => f X * u X) vol := fun u hu =>
    (continuous_of_continuousOn_compact isOpen_ball (hfc.continuousOn.mul hu) hSc hSU
      fun X hX => by simp only [f, Pi.mul_apply, hout X hX, mul_zero, zero_mul]).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hSc fun X hX => by simp only [f, Pi.mul_apply, hout X hX, mul_zero, zero_mul])
  have hzero : ∫ X, f X * g X ∂vol = 0 := by
    have : (fun X => f X * g X) = fun X => f X * g₁ X - f X * g₂ X := by funext X; simp only [g]; ring
    rw [this, integral_sub (hint g₁ hg₁c) (hint g₂ hg₂c), key f hfc r hrr hfs, sub_self]
  have hcont : Continuous fun X => f X * g X :=
    continuous_of_continuousOn_compact isOpen_ball (hfc.continuousOn.mul hgc) hSc hSU
      fun X hX => by simp only [f, hout X hX, mul_zero, zero_mul]
  have hnn : 0 ≤ fun X => f X * g X := fun X => by
    simp only [f]
    have : g X * φt X * g X = g X ^ 2 * φt X := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (le_max_left _ _)
  have hcs : HasCompactSupport fun X => f X * g X :=
    HasCompactSupport.intro hSc fun X hX => by simp only [f, hout X hX, mul_zero, zero_mul]
  have hae := (integral_eq_zero_iff_of_nonneg hnn (hcont.integrable_of_hasCompactSupport hcs)).1 hzero
  have hall := (hcont.ae_eq_iff_eq vol continuous_const).1 hae
  have h0 : f 0 * g 0 = 0 := congrFun hall 0
  have hφZ : φt 0 = r := by simp only [φt, norm_zero, sub_zero]; exact max_eq_right hr0.le
  have hsq : g 0 ^ 2 * r = 0 := by rw [← hφZ, ← h0]; simp only [f]; ring
  have hg0 : g 0 = 0 := by
    rcases mul_eq_zero.1 hsq with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · exact absurd h hr0.ne'
  have : g₁ 0 = g₂ 0 := sub_eq_zero.1 hg0
  simp only [g₁, g₂, (c.Ψ_zero_right hW).2] at this
  show c.density μ vol W * |(c.D W 0).det| = c.density μ vol 0
  rw [this, mul_comm]

/-- `σ(W) = σ(0) / |det D(W, 0)|`, and `D(W, 0)` is invertible, for `W ∈ B`. -/
theorem density_eq_div {W : E} (hW : ‖W‖ < c.R) :
    (c.D W 0).det ≠ 0 ∧ c.density μ vol W = c.density μ vol 0 / |(c.D W 0).det| := by
  have h := c.density_mul_det μ vol hW
  have h0 := c.density_zero_pos μ vol
  have hne : (c.D W 0).det ≠ 0 := fun hd => by rw [hd, abs_zero, mul_zero] at h; linarith
  exact ⟨hne, by rw [← h, mul_div_cancel_right₀ _ (abs_pos.2 hne).ne']⟩

end ExpChart

/-- A Haar measure on a compact group is invariant under inversion: its image is a Haar measure of the same total
mass. (As in `Libraries/PeterWeyl`, `PeterWeyl/Basic.lean`.) -/
theorem isInvInvariant_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  haveI := isMulRightInvariant_of_compactSpace μ
  refine ⟨?_⟩
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have huniv : μ.inv Set.univ = μ Set.univ := by rw [Measure.inv_apply, Set.inv_univ]
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at huniv
  have hne : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hone : ((μ.inv.haarScalarFactor μ : NNReal) : ENNReal) = 1 := by
    rw [← ENNReal.mul_left_inj hne (measure_ne_top μ Set.univ), one_mul]
    exact huniv
  rw [h, ENNReal.coe_eq_one.1 hone, one_smul]

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

/-- **`σ` is even**: `φ(-X) = φ(X)⁻¹`, and the Haar measure of a compact group is invariant under inversion. -/
theorem density_neg {X : E} (hX : ‖X‖ < c.R) : c.density μ vol (-X) = c.density μ vol X := by
  haveI := isInvInvariant_of_compactSpace μ
  have hneg_ball : ∀ Y : E, Y ∈ ball (0 : E) c.R ↔ -Y ∈ ball (0 : E) c.R := fun Y => by
    simp only [mem_ball, dist_zero_right, norm_neg]
  refine (c.density_unique' μ vol (σ' := fun Y => c.density μ vol (-Y)) ?_ ?_ hX)
  · exact (c.continuousOn_density μ vol).comp continuous_neg.continuousOn fun Y hY => (hneg_ball Y).1 hY
  · intro F hF hFs
    have hU : ∀ V, V ∈ c.U → V⁻¹ ∈ c.U := fun V hV => by
      obtain ⟨Y, hY, rfl⟩ := c.mem_U_iff.1 hV
      rw [← c.φ_neg]; exact c.φ_mem_U (by rwa [norm_neg])
    have hF'c : Continuous fun V => F V⁻¹ := hF.comp continuous_inv
    have hF's : tsupport (fun V => F V⁻¹) ⊆ c.U := by
      have hcl : IsClosed ((fun V : K => V⁻¹) ⁻¹' tsupport F) := (isClosed_tsupport F).preimage continuous_inv
      refine (closure_minimal (s := Function.support fun V => F V⁻¹) (t := (fun V : K => V⁻¹) ⁻¹' tsupport F)
        (fun V hV => subset_tsupport F hV) hcl).trans fun V hV => ?_
      have := hU _ (hFs hV)
      rwa [inv_inv] at this
    rw [← integral_inv_eq_self F μ, c.integral_eq μ vol _ hF'c hF's, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    by_cases hY : Y ∈ ball (0 : E) c.R
    · rw [Set.indicator_of_mem ((hneg_ball Y).1 hY), Set.indicator_of_mem hY, c.φ_neg, inv_inv]
    · rw [Set.indicator_of_notMem (fun h => hY ((hneg_ball Y).2 h)), Set.indicator_of_notMem hY]

end ExpChart

end HaarChartDensity

end
