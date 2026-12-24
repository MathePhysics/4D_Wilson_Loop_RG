module

public import HaarChartDensity.Average

@[expose] public section

/-!
# The density of the Haar measure in an exponential chart

`ExpChart.haar_density`: for an exponential chart `c` of a compact group `K`, a Haar measure `μ` of `K` and an additive
Haar measure `vol` of `E`, the function `σ = c.density μ vol` is continuous and nonnegative on the ball, `σ(0) > 0`,
`∫ F dμ = ∫_B F(φ(X)) σ(X) dX` for every continuous `F` on `K` whose closed support lies in `φ(B)`, and `σ` is the only
function continuous on the ball with this property.

The construction: `σ_η` (`HaarChartDensity.Average`) is a continuous density of `ν` on `‖X‖ < R - η`; two of them
agree where both are densities (`density_unique`), and `σ(Z) = σ_{η(Z)}(Z)` with `η(Z) = (R - ‖Z‖)/2`.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace HaarChartDensity

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

/-! ### Patching -/

open Classical in
/-- The averaged density for the parameter `η`. -/
def sigAt (η : ℝ) : E → ℝ :=
  if h : 0 < η ∧ η < c.R then
    c.sigmaEta μ η (Classical.choose (c.exists_avgParams h.1 h.2))
      (bump vol (Classical.choose (Classical.choose_spec (c.exists_avgParams h.1 h.2))))
  else fun _ => 0

lemma sigAt_spec {η : ℝ} (hη : 0 < η) (hηl : η < c.R) :
    Continuous (c.sigAt μ vol η) ∧ (∀ Z, 0 ≤ c.sigAt μ vol η Z) ∧
      ∀ f : E → ℝ, Continuous f → (∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - η) →
        ∫ X, f X ∂(c.nuL μ) = ∫ Z, f Z * c.sigAt μ vol η Z ∂vol := by
  classical
  have h : 0 < η ∧ η < c.R := ⟨hη, hηl⟩
  set ρ := Classical.choose (c.exists_avgParams h.1 h.2)
  set δ := Classical.choose (Classical.choose_spec (c.exists_avgParams h.1 h.2))
  have hp := Classical.choose_spec (Classical.choose_spec (c.exists_avgParams h.1 h.2))
  have e : c.sigAt μ vol η = c.sigmaEta μ η ρ (bump vol δ) := by simp only [sigAt, dif_pos h]; rfl
  obtain ⟨hbc, hbn, hb0, hb1⟩ := bump_props vol hp.δ_pos
  rw [e]
  exact ⟨continuous_sigmaEta μ hp hbc hb0, sigmaEta_nonneg μ hbn,
    fun f hfc hf => averaged_density vol μ hp _ hbc hb0 hb1 f hfc hf⟩

lemma sigAt_eq {η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h₁l : η₁ < c.R) (h₂ : 0 < η₂) (h₂l : η₂ < c.R) {Z : E}
    (hZ : ‖Z‖ < c.R - max η₁ η₂) : c.sigAt μ vol η₁ Z = c.sigAt μ vol η₂ Z := by
  obtain ⟨c₁, -, i₁⟩ := c.sigAt_spec μ vol h₁ h₁l
  obtain ⟨c₂, -, i₂⟩ := c.sigAt_spec μ vol h₂ h₂l
  refine density_unique vol c₁ c₂ (fun f hfc hf => ?_) hZ
  rw [← i₁ f hfc fun X hX => (hf X hX).trans (by linarith [le_max_left η₁ η₂]),
    ← i₂ f hfc fun X hX => (hf X hX).trans (by linarith [le_max_right η₁ η₂])]

/-- **`σ`**: the density of the Haar measure in the chart, `σ(Z) = σ_{η(Z)}(Z)` with `η(Z) = (R - ‖Z‖)/2`. -/
def density (Z : E) : ℝ := c.sigAt μ vol ((c.R - ‖Z‖) / 2) Z

lemma density_eq {η : ℝ} (hη : 0 < η) (hηl : η < c.R) {Z : E} (hZ : ‖Z‖ < c.R - η) :
    c.density μ vol Z = c.sigAt μ vol η Z := by
  have hn := norm_nonneg Z
  have hR := c.R_pos
  refine c.sigAt_eq μ vol (by linarith) (by linarith) hη hηl ?_
  rcases le_total ((c.R - ‖Z‖) / 2) η with h | h
  · rw [max_eq_right h]; exact hZ
  · rw [max_eq_left h]; linarith

lemma density_nonneg (Z : E) : 0 ≤ c.density μ vol Z := by
  unfold density sigAt
  split_ifs with h
  · exact sigmaEta_nonneg μ (bump_props vol (Classical.choose_spec (Classical.choose_spec
      (c.exists_avgParams h.1 h.2))).δ_pos).2.1 Z
  · exact le_rfl

/-- `σ` is a density of `ν`. -/
theorem nu_density {η : ℝ} (hη : 0 < η) (hηl : η < c.R) (f : E → ℝ) (hfc : Continuous f)
    (hf : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - η) : ∫ X, f X ∂(c.nuL μ) = ∫ Z, f Z * c.density μ vol Z ∂vol := by
  obtain ⟨-, -, hint⟩ := c.sigAt_spec μ vol (η := η / 2) (by linarith) (by linarith)
  rw [hint f hfc fun X hX => (hf X hX).trans (by linarith)]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  dsimp only
  by_cases hZ : f Z = 0
  · rw [hZ, zero_mul, zero_mul]
  · rw [c.density_eq μ vol (η := η / 2) (by linarith) (by linarith) (by linarith [hf Z hZ])]

/-- `σ` is continuous on the ball. -/
theorem continuousOn_density : ContinuousOn (c.density μ vol) (ball 0 c.R) := by
  intro Z₀ hZ₀
  rw [mem_ball, dist_zero_right] at hZ₀
  set η := (c.R - ‖Z₀‖) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηl : η < c.R := by rw [hη]; linarith [norm_nonneg Z₀]
  have hev : ∀ᶠ Z in 𝓝 Z₀, c.density μ vol Z = c.sigAt μ vol η Z := by
    have hlt : ‖Z₀‖ < c.R - η := by rw [hη]; linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hlt)] with Z hZ
    exact c.density_eq μ vol hη0 hηl hZ
  exact ((c.sigAt_spec μ vol hη0 hηl).1.continuousAt.congr (EventuallyEq.symm hev)).continuousWithinAt

/-! ### `σ(0) > 0` -/

/-- `ν` charges every ball around `0`: its image under the chart is an open neighbourhood of `1`. -/
theorem nu_ball_pos {r : ℝ} (hr : 0 < r) : 0 < c.nuL μ (ball 0 r) := by
  set U' : Set K := c.U ∩ c.log ⁻¹' ball 0 r
  have hU'o : IsOpen U' := c.continuousOn_log.isOpen_inter_preimage c.isOpen_image isOpen_ball
  have h1 : (1 : K) ∈ U' := by
    refine ⟨c.one_mem_U, ?_⟩
    show c.log 1 ∈ ball (0 : E) r
    rw [← c.φ_zero, c.log_φ 0 (by rw [norm_zero]; exact c.R_pos)]
    exact mem_ball_self hr
  set T : Set c.Ball := Subtype.val ⁻¹' ball 0 r
  have hsub : U' ⊆ c.chartS '' T := fun V hV => by
    obtain ⟨hφ, hlt⟩ := c.φ_log hV.1
    refine ⟨⟨c.log V, by rw [mem_ball, dist_zero_right]; exact hlt⟩, hV.2, hφ⟩
  calc 0 < μ U' := hU'o.measure_pos μ ⟨1, h1⟩
    _ ≤ μ (c.chartS '' T) := measure_mono hsub
    _ = c.nuS μ T := (c.chartS_me.comap_apply _ _).symm
    _ = c.nuL μ (ball 0 r) := by rw [nuL, Measure.map_apply measurable_subtype_coe isOpen_ball.measurableSet]

lemma D_zero : c.D 0 0 = ContinuousLinearMap.id ℝ E := by
  have hR := c.R_pos
  have h0 : ‖(0 : E)‖ < c.R := by rw [norm_zero]; exact hR
  have h1 := c.hasFDerivAt 0 0 h0 h0 (c.Ψ_zero_left h0).1.2.2
  have hev : (fun Z => c.log (c.φ 0 * c.φ Z)) =ᶠ[𝓝 0] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h0)] with Z hZ
    exact (c.Ψ_zero_left hZ).2
  exact h1.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hev)

/-- **`σ_η(0) > 0`**. -/
theorem sigmaEta_zero_pos {η ρ δ : ℝ} (hp : c.AvgParams η ρ δ) : 0 < c.sigmaEta μ η ρ (bump vol δ) 0 := by
  obtain ⟨hbc, hbn, hb0, hb1⟩ := bump_props vol hp.δ_pos
  have hR := c.R_pos
  -- the determinant near `X = 0`
  have hopen : IsOpen {p : E × E | (-p.1, p.2) ∈ c.O} :=
    c.isOpen_O.preimage (continuous_fst.neg.prodMk continuous_snd)
  have hmem : ((0 : E), (0 : E)) ∈ {p : E × E | (-p.1, p.2) ∈ c.O} := by
    show (-(0 : E), (0 : E)) ∈ c.O
    rw [neg_zero]; exact (c.Ψ_zero_left (by rw [norm_zero]; exact hR)).1
  have hca := (continuousOn_D_neg (c := c)).continuousAt (hopen.mem_nhds hmem)
  have hemb : Continuous fun X : E => ((X, (0 : E)) : E × E) := continuous_id.prodMk continuous_const
  have hdc : ContinuousAt (fun X : E => (c.D (-X) 0).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (ContinuousAt.comp (g := fun p : E × E => c.D (-p.1) p.2) (f := fun X : E => ((X, (0 : E)) : E × E))
        (x := 0) hca hemb.continuousAt)
  have hd0 : (c.D (-0) 0).det = 1 := by
    rw [neg_zero, c.D_zero]
    show LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  obtain ⟨ε, hε, hεd⟩ := Metric.continuousAt_iff.1 hdc (1 / 2) (by norm_num)
  set r := min (min ε δ) (min ρ (c.R - η / 2)) with hr
  have hr0 : 0 < r := lt_min (lt_min hε hp.δ_pos) (lt_min hp.ρ_pos (by linarith [hp.η_lt]))
  have hpos : ∀ X : E, ‖X‖ < r → 0 < c.kern η ρ (bump vol δ) X 0 := fun X hX => by
    have h1 : ‖X‖ < ε := lt_of_lt_of_le hX ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ‖X‖ < δ := lt_of_lt_of_le hX ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : ‖X‖ < ρ := lt_of_lt_of_le hX ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : ‖X‖ < c.R - η / 2 := lt_of_lt_of_le hX ((min_le_right _ _).trans (min_le_right _ _))
    have hcond : ‖X‖ < c.R - η / 2 ∧ ‖(0 : E) - X‖ < ρ := ⟨h4, by rw [zero_sub, norm_neg]; exact h3⟩
    simp only [kern]
    rw [if_pos hcond, (c.Ψ_zero_right (by rw [norm_neg]; linarith [hp.η_pos])).2]
    refine mul_pos ?_ ?_
    · have := hεd (show dist X 0 < ε by rw [dist_zero_right]; exact h1)
      rw [hd0, Real.dist_eq] at this
      have : (1 : ℝ) / 2 < (c.D (-X) 0).det := by have := abs_lt.1 this; linarith [this.1]
      exact abs_pos.2 (by linarith)
    · refine div_pos ?_ (integral_tent_pos vol hp.δ_pos)
      simp only [tent, norm_neg]
      exact lt_max_of_lt_right (by linarith)
  obtain ⟨C, hC⟩ := exists_det_bound hp
  obtain ⟨Mh, hMh⟩ := exists_bound_of_support hbc (R := δ) fun Y hY => by
    by_contra hlt; exact hY (hb0 Y (not_le.1 hlt).le)
  have hnn : 0 ≤ fun X => c.kern η ρ (bump vol δ) X 0 := fun X => by
    simp only [kern]; split_ifs
    · exact mul_nonneg (abs_nonneg _) (hbn _)
    · exact le_rfl
  have hint : Integrable (fun X => c.kern η ρ (bump vol δ) X 0) (c.nuL μ) := by
    refine integrable_of_bdd (S := Set.univ) (measure_ne_top _ _) (measurable_kern hp hbc).of_uncurry_right
      (fun X hX => absurd (Set.mem_univ X) hX) (M := max C 0 * max Mh 0) fun X => ?_
    simp only [kern]; split_ifs with hq
    · rw [abs_mul, abs_abs]
      exact mul_le_mul ((hC _ _ hq.1.le hq.2.le).trans (le_max_left _ _)) ((hMh _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]; exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [sigmaEta, integral_pos_iff_support_of_nonneg hnn hint]
  calc (0 : ENNReal) < c.nuL μ (ball 0 r) := c.nu_ball_pos μ hr0
    _ ≤ c.nuL μ (Function.support fun X => c.kern η ρ (bump vol δ) X 0) := by
        refine measure_mono fun X hX => ?_
        rw [mem_ball, dist_zero_right] at hX
        exact (hpos X hX).ne'

/-- **`σ(0) > 0`**. -/
theorem density_zero_pos : 0 < c.density μ vol 0 := by
  classical
  have hR := c.R_pos
  have h : 0 < c.R / 2 ∧ c.R / 2 < c.R := ⟨by linarith, by linarith⟩
  have e : c.density μ vol 0 = c.sigAt μ vol (c.R / 2) 0 := by simp only [density, norm_zero, sub_zero]
  rw [e]
  simp only [sigAt, dif_pos h]
  exact c.sigmaEta_zero_pos μ vol (Classical.choose_spec (Classical.choose_spec (c.exists_avgParams h.1 h.2)))

/-! ### The identity on `K` -/

/-- A continuous cutoff: `1` on `‖X‖ ≤ a`, `0` on `‖X‖ ≥ b`. -/
def cutoff (a b : ℝ) (X : E) : ℝ := max 0 (min 1 ((b - ‖X‖) / (b - a)))

lemma continuous_cutoff (a b : ℝ) : Continuous (cutoff (E := E) a b) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const _))

lemma cutoff_one {a b : ℝ} (hab : a < b) {X : E} (hX : ‖X‖ ≤ a) : cutoff a b X = 1 := by
  have h1 : 1 ≤ (b - ‖X‖) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp only [cutoff, min_eq_left h1, max_eq_right zero_le_one]

lemma cutoff_zero {a b : ℝ} (hab : a < b) {X : E} (hX : b ≤ ‖X‖) : cutoff a b X = 0 := by
  have h1 : (b - ‖X‖) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [cutoff]
  exact max_eq_left ((min_le_right _ _).trans h1)

/-- The logarithms of a compact subset of `U` stay below some `M < R`. -/
lemma exists_log_bound {S : Set K} (hS : IsCompact S) (hSU : S ⊆ c.U) :
    ∃ M < c.R, ∀ V ∈ S, ‖c.log V‖ ≤ M := by
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨0, c.R_pos, fun V hV => by rw [hSe] at hV; exact absurd hV (Set.notMem_empty _)⟩
  obtain ⟨V₀, hV₀S, hmax⟩ := hS.exists_isMaxOn hSne (c.continuousOn_log.mono hSU).norm
  exact ⟨‖c.log V₀‖, (c.φ_log (hSU hV₀S)).2, fun V hV => hmax hV⟩

/-- **The identity**: `∫ F dμ = ∫_B F(φ(X)) σ(X) dX` for continuous `F` with closed support in `φ(B)`. -/
theorem integral_eq (F : K → ℝ) (hF : Continuous F) (hFs : tsupport F ⊆ c.U) :
    ∫ V, F V ∂μ = ∫ X, (ball (0 : E) c.R).indicator (fun X => F (c.φ X) * c.density μ vol X) X ∂vol := by
  classical
  have hR := c.R_pos
  obtain ⟨M, hMl, hM⟩ := c.exists_log_bound (isClosed_tsupport F).isCompact hFs
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM'l : M' < c.R := max_lt hMl hR
  set b := (M' + c.R) / 2 with hb
  have hMb : M' < b := by rw [hb]; linarith
  have hbl : b < c.R := by rw [hb]; linarith
  set f : E → ℝ := fun X => F (c.φ X) * cutoff M' b X with hf
  have hfc : Continuous f := (hF.comp c.continuous_φ).mul (continuous_cutoff M' b)
  have hfs : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - (c.R - b) := fun X hX => by
    by_contra hlt
    have h' : c.R - (c.R - b) < ‖X‖ := not_le.1 hlt
    apply hX
    simp only [hf]
    rw [cutoff_zero hMb (by linarith), mul_zero]
  have hfF : ∀ X : E, ‖X‖ < c.R → f X = F (c.φ X) := fun X hX => by
    simp only [hf]
    by_cases hFX : F (c.φ X) = 0
    · rw [hFX, zero_mul]
    · have hK : c.φ X ∈ tsupport F := subset_tsupport F hFX
      have := hM _ hK
      rw [c.log_φ X hX] at this
      rw [cutoff_one hMb (this.trans (le_max_left _ _)), mul_one]
  have hF0 : ∀ V, V ∉ Set.range c.chartS → F V = 0 := fun V hV => by
    by_contra hne
    obtain ⟨X, hX, hXV⟩ := c.mem_U_iff.1 (hFs (subset_tsupport F hne))
    exact hV ⟨⟨X, by rw [mem_ball, dist_zero_right]; exact hX⟩, hXV⟩
  calc ∫ V, F V ∂μ = ∫ s, F (c.chartS s) ∂(c.nuS μ) := c.integral_haar_chart μ F hF0
    _ = ∫ s, f s.1 ∂(c.nuS μ) := integral_congr_ae (Eventually.of_forall fun s => (hfF s.1 (by
          have := s.2; rwa [mem_ball, dist_zero_right] at this)).symm)
    _ = ∫ X, f X ∂(c.nuL μ) := (c.integral_nuL μ f).symm
    _ = ∫ Z, f Z * c.density μ vol Z ∂vol := c.nu_density μ vol (by linarith) (by linarith) f hfc hfs
    _ = _ := integral_congr_ae (Eventually.of_forall fun X => by
        dsimp only
        by_cases hX : X ∈ ball (0 : E) c.R
        · rw [Set.indicator_of_mem hX, hfF X (by rwa [mem_ball, dist_zero_right] at hX)]
        · have hX' : c.R ≤ ‖X‖ := by rwa [mem_ball, dist_zero_right, not_lt] at hX
          rw [Set.indicator_of_notMem hX]
          simp only [hf]
          rw [cutoff_zero hMb (by linarith), mul_zero, zero_mul])

/-! ### Uniqueness -/

open Classical in
/-- The lift of a function on the ball to `K`: `F(V) = f(log V)` on `U`, zero off `U`. -/
def lift (f : E → ℝ) (V : K) : ℝ := if V ∈ c.U then f (c.log V) else 0

lemma lift_φ (f : E → ℝ) {X : E} (hX : ‖X‖ < c.R) : c.lift f (c.φ X) = f X := by
  classical
  simp only [lift, if_pos (c.φ_mem_U hX), c.log_φ X hX]

/-- The lift of a continuous function vanishing outside `‖X‖ ≤ R - η` is continuous, with closed support in `U`. -/
theorem lift_spec {η : ℝ} (hη : 0 < η) {f : E → ℝ} (hfc : Continuous f) (hf : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - η) :
    Continuous (c.lift f) ∧ tsupport (c.lift f) ⊆ c.U := by
  classical
  set S : Set K := c.φ '' closedBall 0 (c.R - η)
  have hSc : IsClosed S := ((isCompact_closedBall _ _).image c.continuous_φ).isClosed
  have hSU : S ⊆ c.U := by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hX
    exact c.φ_mem_U (by linarith)
  have hsupp : Function.support (c.lift f) ⊆ S := fun V hV => by
    simp only [Function.mem_support, lift] at hV
    split_ifs at hV with hVU
    · obtain ⟨hφ, -⟩ := c.φ_log hVU
      exact ⟨c.log V, by rw [mem_closedBall, dist_zero_right]; exact hf _ hV, hφ⟩
    · exact absurd rfl hV
  refine ⟨continuous_iff_continuousAt.2 fun V => ?_, (closure_minimal hsupp hSc).trans hSU⟩
  by_cases hVU : V ∈ c.U
  · have hev : ∀ᶠ W in 𝓝 V, c.lift f W = f (c.log W) :=
      Filter.eventually_of_mem (c.isOpen_image.mem_nhds hVU) fun W (hW : W ∈ c.U) => by
        simp only [lift]; rw [if_pos hW]
    exact ContinuousAt.congr (hfc.continuousAt.comp (c.continuousOn_log.continuousAt
      (c.isOpen_image.mem_nhds hVU))) (EventuallyEq.symm hev)
  · have hVS : V ∉ S := fun h => hVU (hSU h)
    have hev : ∀ᶠ W in 𝓝 V, c.lift f W = 0 :=
      Filter.eventually_of_mem (hSc.isOpen_compl.mem_nhds hVS) fun W hW => by
        by_contra hne; exact hW (hsupp hne)
    exact ContinuousAt.congr continuousAt_const (EventuallyEq.symm hev)

/-- A function continuous on an open set and vanishing outside a compact subset of it is continuous. -/
lemma continuous_of_continuousOn_compact {u : E → ℝ} {U' S : Set E} (hU : IsOpen U') (hu : ContinuousOn u U')
    (hS : IsCompact S) (hSU : S ⊆ U') (h0 : ∀ x, x ∉ S → u x = 0) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U'
  · exact hu.continuousAt (hU.mem_nhds hx)
  · have hev : ∀ᶠ y in 𝓝 x, u y = 0 :=
      Filter.eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds fun h => hx (hSU h)) fun y hy => h0 y hy
    exact ContinuousAt.congr continuousAt_const (EventuallyEq.symm hev)

/-- **Uniqueness**: a function continuous on the ball with the identity of `integral_eq` is `σ` there. -/
theorem density_unique' {σ' : E → ℝ} (hσ' : ContinuousOn σ' (ball 0 c.R))
    (hid : ∀ F : K → ℝ, Continuous F → tsupport F ⊆ c.U →
      ∫ V, F V ∂μ = ∫ X, (ball (0 : E) c.R).indicator (fun X => F (c.φ X) * σ' X) X ∂vol)
    {Z₀ : E} (hZ₀ : ‖Z₀‖ < c.R) : σ' Z₀ = c.density μ vol Z₀ := by
  classical
  set R' := (‖Z₀‖ + c.R) / 2 with hR'
  set ε := R' - ‖Z₀‖ with hε
  have hε0 : 0 < ε := by rw [hε, hR']; linarith
  have hR'l : R' < c.R := by rw [hR']; linarith
  set g : E → ℝ := fun X => σ' X - c.density μ vol X
  have hgc : ContinuousOn g (ball 0 c.R) := hσ'.sub (c.continuousOn_density μ vol)
  set φt : E → ℝ := fun X => max 0 (ε - ‖X - Z₀‖)
  have hφc : Continuous φt := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  set S : Set E := closedBall Z₀ ε
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSnorm : ∀ X ∈ S, ‖X‖ ≤ R' := fun X hX => by
    rw [mem_closedBall, dist_eq_norm] at hX
    have := norm_add_le Z₀ (X - Z₀)
    rw [add_sub_cancel] at this; rw [hε] at hX; linarith
  have hSU : S ⊆ ball 0 c.R := fun X hX => by rw [mem_ball, dist_zero_right]; linarith [hSnorm X hX]
  have hout : ∀ X, X ∉ S → φt X = 0 := fun X hX => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hX
    exact max_eq_left (by linarith)
  set f : E → ℝ := fun X => g X * φt X
  have hfc : Continuous f := continuous_of_continuousOn_compact isOpen_ball (hgc.mul hφc.continuousOn) hSc hSU
    fun X hX => by simp only [f, hout X hX, mul_zero]
  have hfs : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - (c.R - R') := fun X hX => by
    have hXS : X ∈ S := by by_contra h; exact hX (by simp only [f, hout X h, mul_zero])
    linarith [hSnorm X hXS]
  obtain ⟨hFc, hFs⟩ := c.lift_spec (η := c.R - R') (by linarith) hfc hfs
  have hFf : ∀ X : E, X ∈ ball (0 : E) c.R → c.lift f (c.φ X) = f X := fun X hX =>
    c.lift_φ f (by rwa [mem_ball, dist_zero_right] at hX)
  have h1 := hid (c.lift f) hFc hFs
  have h2 := c.integral_eq μ vol (c.lift f) hFc hFs
  have hrw : ∀ u : E → ℝ,
      (fun X => (ball (0 : E) c.R).indicator (fun X => c.lift f (c.φ X) * u X) X) = fun X => f X * u X :=
    fun u => by
    funext X
    by_cases hX : X ∈ ball (0 : E) c.R
    · rw [Set.indicator_of_mem hX, hFf X hX]
    · rw [Set.indicator_of_notMem hX]
      simp only [f, hout X (fun h => hX (hSU h)), mul_zero, zero_mul]
  rw [hrw σ'] at h1
  rw [hrw _] at h2
  have hint : ∀ u : E → ℝ, ContinuousOn u (ball 0 c.R) → Integrable (fun X => f X * u X) vol := fun u hu =>
    (continuous_of_continuousOn_compact isOpen_ball (hfc.continuousOn.mul hu) hSc hSU
      fun X hX => by simp only [f, Pi.mul_apply, hout X hX, mul_zero, zero_mul]).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hSc fun X hX => by simp only [f, Pi.mul_apply, hout X hX, mul_zero, zero_mul])
  have hzero : ∫ X, f X * g X ∂vol = 0 := by
    have : (fun X => f X * g X) = fun X => f X * σ' X - f X * c.density μ vol X := by
      funext X; simp only [g]; ring
    rw [this, integral_sub (hint σ' hσ') (hint _ (c.continuousOn_density μ vol)), ← h1, ← h2, sub_self]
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
  have h0 : f Z₀ * g Z₀ = 0 := congrFun hall Z₀
  have hφZ : φt Z₀ = ε := by simp only [φt, sub_self, norm_zero, sub_zero]; exact max_eq_right hε0.le
  have : g Z₀ ^ 2 * ε = 0 := by rw [← hφZ, ← h0]; simp only [f]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
  · exact absurd h hε0.ne'

/-- **The density of the Haar measure in an exponential chart.** `σ = c.density μ vol` is continuous and nonnegative
on the ball, `σ(0) > 0`, `∫ F dμ = ∫_B F(φ(X)) σ(X) dX` for every continuous `F` on `K` with closed support in `φ(B)`,
and `σ` is the only function continuous on the ball with this property. -/
theorem haar_density :
    ContinuousOn (c.density μ vol) (ball 0 c.R) ∧ (∀ X, 0 ≤ c.density μ vol X) ∧ 0 < c.density μ vol 0 ∧
      (∀ F : K → ℝ, Continuous F → tsupport F ⊆ c.U →
        ∫ V, F V ∂μ = ∫ X, (ball (0 : E) c.R).indicator (fun X => F (c.φ X) * c.density μ vol X) X ∂vol) ∧
      ∀ σ' : E → ℝ, ContinuousOn σ' (ball 0 c.R) →
        (∀ F : K → ℝ, Continuous F → tsupport F ⊆ c.U →
          ∫ V, F V ∂μ = ∫ X, (ball (0 : E) c.R).indicator (fun X => F (c.φ X) * σ' X) X ∂vol) →
        ∀ X, ‖X‖ < c.R → σ' X = c.density μ vol X :=
  ⟨c.continuousOn_density μ vol, c.density_nonneg μ vol, c.density_zero_pos μ vol, c.integral_eq μ vol,
    fun σ' hσ' hid X hX => c.density_unique' μ vol hσ' hid hX⟩

end ExpChart

end HaarChartDensity

end
