module

public import HaarChartDensity.Formula
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

/-!
# The density as an identity of measures; translated charts and products of charts

* `nuS_eq`: on the ball, the image `ν` of the Haar measure is `σ dX`, as measures (from `nu_density` by the
  uniqueness of regular measures with the same integrals of compactly supported continuous functions);
  `lintegral_chart`: `∫⁻_{φ(B)} g dμ = ∫⁻_B g(φ(X)) σ(X) dX` for every `g ≥ 0`.
* `lintegral_chart_mul`: the same in the chart `X ↦ φ(X)a` translated by `a` (right invariance).
* `hasFDerivAt_left`: `∂_XΨ(X, Y) = D(-Y, -X)` on `O`, from `Ψ(X, Y) = -Ψ(-Y, -X)`; `density_mul_det_neg`:
  `σ(W)|det D(-W, 0)| = σ(0)`, and `density_pos`: `σ > 0` on the ball.
* `lintegral_pi_prod`: `∫⁻ ∏ gᵢ(xᵢ) d(πm) = ∏ ∫⁻ gᵢ dm`; `pi_withDensity`: `π(m f) = (πm)(∏ f(xᵢ))`.
* `lintegral_chartPi`: `∫⁻_{∏ φ(B)aᵢ} g dμ^ι = ∫⁻_{B^ι} ∏σ(Xᵢ) g((φ(Xᵢ)aᵢ)ᵢ) dX`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal CompactlySupported

noncomputable section

namespace HaarChartDensity

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

/-- `σ` as a density with values in `[0, ∞]`. -/
def dens (X : E) : ℝ≥0∞ := ENNReal.ofReal (c.density μ vol X)

/-- The measure `σ dX` on the ball. -/
def sigmaS : Measure c.Ball := (vol.comap Subtype.val).withDensity fun s => c.dens μ vol s.1

instance : LocallyCompactSpace c.Ball := isOpen_ball.locallyCompactSpace

instance : IsFiniteMeasureOnCompacts (vol.comap (Subtype.val : c.Ball → E)) := by
  refine ⟨fun k hk => ?_⟩
  rw [c.subtype_me.comap_apply]
  exact (hk.image continuous_subtype_val).measure_lt_top

lemma continuous_density_ball : Continuous fun s : c.Ball => c.density μ vol s.1 :=
  (c.continuousOn_density μ vol).comp_continuous continuous_subtype_val fun s => s.2

instance : IsLocallyFiniteMeasure (c.sigmaS μ vol) := by
  unfold sigmaS dens
  exact IsLocallyFiniteMeasure.withDensity_ofReal (c.continuous_density_ball μ vol)

open Classical in
/-- The extension by zero of a function on the ball. -/
def extend (f : c.Ball → ℝ) (X : E) : ℝ := if h : X ∈ ball (0 : E) c.R then f ⟨X, h⟩ else 0

lemma extend_val (f : c.Ball → ℝ) (s : c.Ball) : c.extend f s.1 = f s := by
  simp only [extend, dif_pos s.2]

/-- The extension of a compactly supported continuous function on the ball is continuous and vanishes outside a
smaller closed ball. -/
lemma extend_spec (f : C_c(c.Ball, ℝ)) :
    Continuous (c.extend f) ∧ ∃ η > 0, η < c.R ∧ ∀ X, c.extend f X ≠ 0 → ‖X‖ ≤ c.R - η := by
  set S : Set E := Subtype.val '' tsupport (f : c.Ball → ℝ)
  have hSc : IsCompact S := f.hasCompactSupport.isCompact.image continuous_subtype_val
  have hSU : S ⊆ ball (0 : E) c.R := by rintro _ ⟨s, -, rfl⟩; exact s.2
  have h0 : ∀ X, X ∉ S → c.extend f X = 0 := fun X hX => by
    unfold extend
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun h' => hX ⟨⟨X, h⟩, h', rfl⟩
    · rfl
  have hon : ContinuousOn (c.extend f) (ball (0 : E) c.R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (ball (0 : E) c.R).domRestrict (c.extend f) = (f : c.Ball → ℝ) := funext fun s => c.extend_val f s
    rw [e]; exact f.continuous
  refine ⟨continuous_of_continuousOn_compact isOpen_ball hon hSc hSU h0, ?_⟩
  have hR := c.R_pos
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨c.R / 2, by linarith, by linarith, fun X hX => absurd (h0 X (by rw [hSe]; exact notMem_empty X)) hX⟩
  obtain ⟨X₀, hX₀S, hmax⟩ := hSc.exists_isMaxOn hSne continuous_norm.continuousOn
  have hX₀ : ‖X₀‖ < c.R := mem_ball_zero_iff.1 (hSU hX₀S)
  refine ⟨(c.R - ‖X₀‖) / 2, by linarith, by linarith [norm_nonneg X₀], fun X hX => ?_⟩
  have hXS : X ∈ S := by by_contra h; exact hX (h0 X h)
  have := hmax hXS
  simp only [mem_setOf_eq] at this
  linarith

/-- **On the ball, `ν = σ dX` as measures.** -/
theorem nuS_eq : c.nuS μ = c.sigmaS μ vol := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨hfc, η, hη, hηl, hf⟩ := c.extend_spec f
  have h1 : ∫ s, f s ∂(c.nuS μ) = ∫ X, c.extend f X ∂(c.nuL μ) := by
    rw [c.integral_nuL]; simp only [c.extend_val]
  rw [h1, c.nu_density μ vol hη hηl _ hfc hf]
  have hm : Measurable fun s : c.Ball => c.dens μ vol s.1 :=
    (c.continuous_density_ball μ vol).measurable.ennreal_ofReal
  unfold sigmaS
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h2 : ∫ X, c.extend f X * c.density μ vol X ∂vol =
      ∫ X in ball (0 : E) c.R, c.extend f X * c.density μ vol X ∂vol := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_).symm
    simp only [extend, dif_neg hX, zero_mul]
  rw [h2, ← map_comap_subtype_coe isOpen_ball.measurableSet, c.subtype_me.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [c.extend_val, dens, ENNReal.toReal_ofReal (c.density_nonneg μ vol _), smul_eq_mul]
  rw [mul_comm]

/-- **The density for nonnegative functions**: `∫⁻_{φ(B)} g dμ = ∫⁻_B σ(X) g(φ(X)) dX`. -/
theorem lintegral_chart (g : K → ℝ≥0∞) :
    ∫⁻ V in c.φ '' ball 0 c.R, g V ∂μ = ∫⁻ X in ball 0 c.R, c.dens μ vol X * g (c.φ X) ∂vol := by
  have hr : Set.range c.chartS = c.φ '' ball 0 c.R := by
    ext V; constructor
    · rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩
    · rintro ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩
  rw [← hr, ← c.chartS_me.map_comap, c.chartS_me.lintegral_map]
  show ∫⁻ s, g (c.φ s.1) ∂(c.nuS μ) = _
  have hm : Measurable fun s : c.Ball => c.dens μ vol s.1 :=
    (c.continuous_density_ball μ vol).measurable.ennreal_ofReal
  rw [c.nuS_eq μ vol, sigmaS, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← map_comap_subtype_coe isOpen_ball.measurableSet, c.subtype_me.lintegral_map]
  rfl

/-! ### Translated charts and the derivative in the left variable -/

/-- **The density in the chart translated by `a`**: `∫⁻_{φ(B)a} g dμ = ∫⁻_B σ(X) g(φ(X)a) dX`. -/
theorem lintegral_chart_mul (a : K) (g : K → ℝ≥0∞) :
    ∫⁻ V in (fun X => c.φ X * a) '' ball 0 c.R, g V ∂μ =
      ∫⁻ X in ball 0 c.R, c.dens μ vol X * g (c.φ X * a) ∂vol := by
  haveI := isMulRightInvariant_of_compactSpace μ
  have hS : (fun X => c.φ X * a) '' ball 0 c.R = (fun V => V * a⁻¹) ⁻¹' (c.φ '' ball 0 c.R) := by
    ext V; constructor
    · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, by simp⟩
    · rintro ⟨X, hX, hV⟩; exact ⟨X, hX, by show c.φ X * a = V; rw [hV, inv_mul_cancel_right]⟩
  have hmp : MeasurePreserving (fun V : K => V * a⁻¹) μ μ := measurePreserving_mul_right μ a⁻¹
  have hme : MeasurableEmbedding (fun V : K => V * a⁻¹) := (MeasurableEquiv.mulRight a⁻¹).measurableEmbedding
  rw [hS]
  have := hmp.setLIntegral_comp_preimage_emb hme (fun V => g (V * a)) (c.φ '' ball 0 c.R)
  simp only [inv_mul_cancel_right] at this
  rw [this, c.lintegral_chart μ vol]

lemma mem_U_inv {V : K} (hV : V ∈ c.U) : V⁻¹ ∈ c.U := by
  obtain ⟨X, hX, rfl⟩ := c.mem_U_iff.1 hV
  rw [← c.φ_neg]; exact c.φ_mem_U (by rw [norm_neg]; exact hX)

lemma log_inv {V : K} (hV : V ∈ c.U) : c.log V⁻¹ = -c.log V := by
  obtain ⟨X, hX, rfl⟩ := c.mem_U_iff.1 hV
  rw [← c.φ_neg, c.log_φ _ (by rw [norm_neg]; exact hX), c.log_φ X hX]

lemma O_swap {X Y : E} (h : (X, Y) ∈ c.O) : (-Y, -X) ∈ c.O := by
  refine ⟨by rw [norm_neg]; exact h.2.1, by rw [norm_neg]; exact h.1, ?_⟩
  show c.φ (-Y) * c.φ (-X) ∈ c.U
  rw [c.φ_neg, c.φ_neg, ← mul_inv_rev]; exact c.mem_U_inv h.2.2

/-- `Ψ(X, Y) = -Ψ(-Y, -X)` on `O`. -/
lemma Ψ_swap {X Y : E} (h : (X, Y) ∈ c.O) : c.Ψ X Y = -c.Ψ (-Y) (-X) := by
  unfold Ψ
  rw [c.φ_neg, c.φ_neg, ← mul_inv_rev, c.log_inv h.2.2, neg_neg]

/-- **The derivative of `Ψ` in its left variable**: `∂_XΨ(X, Y) = D(-Y, -X)` on `O`. -/
theorem hasFDerivAt_left {X Y : E} (h : (X, Y) ∈ c.O) :
    HasFDerivAt (fun Z => c.Ψ Z Y) (c.D (-Y) (-X)) X := by
  have hs := c.O_swap h
  have hD : HasFDerivAt (fun Z => c.Ψ (-Y) Z) (c.D (-Y) (-X)) (-X) := c.hasFDerivAt (-Y) (-X) hs.1 hs.2.1 hs.2.2
  have hneg : HasFDerivAt (fun Z : E => -Z) (-ContinuousLinearMap.id ℝ E) X := HasFDerivAt.neg (hasFDerivAt_id X)
  have hc := HasFDerivAt.neg (HasFDerivAt.comp X hD hneg)
  have e : -((c.D (-Y) (-X)).comp (-ContinuousLinearMap.id ℝ E)) = c.D (-Y) (-X) := by
    ext1 v; simp
  rw [e] at hc
  have hO : ∀ᶠ Z in 𝓝 X, (Z, Y) ∈ c.O :=
    (c.isOpen_O.preimage (continuous_id.prodMk continuous_const)).mem_nhds h
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hO] with Z hZ
  show c.Ψ Z Y = -(c.Ψ (-Y) (-Z))
  exact c.Ψ_swap hZ

/-- `σ(W)|det D(-W, 0)| = σ(0)` on the ball. -/
theorem density_mul_det_neg {W : E} (hW : ‖W‖ < c.R) :
    c.density μ vol W * |(c.D (-W) 0).det| = c.density μ vol 0 := by
  have h := c.density_mul_det μ vol (W := -W) (by rw [norm_neg]; exact hW)
  rwa [c.density_neg μ vol hW] at h

/-- **`σ > 0` on the ball**: `σ(W)|det D(-W, 0)| = σ(0) > 0` (`density_mul_det_neg`,
`density_zero_pos`). -/
theorem density_pos {W : E} (hW : ‖W‖ < c.R) : 0 < c.density μ vol W := by
  refine (c.density_nonneg μ vol W).lt_of_ne fun h ↦ (c.density_zero_pos μ vol).ne ?_
  rw [← c.density_mul_det_neg μ vol hW, ← h, zero_mul]

end ExpChart

/-! ### Products -/

section Products

variable {α : Type*} [MeasurableSpace α] (m : Measure α) [SigmaFinite m]

lemma lintegral_pi_prod_fin (n : ℕ) (g : Fin n → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin n => m) = ∏ i, ∫⁻ y, g i y ∂m := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => m) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hF : ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin (n + 1) => m) =
        ∫⁻ x, (fun z : α × (Fin n → α) => g 0 z.1 * ∏ j, g j.succ (z.2 j)) (e x)
          ∂(Measure.pi fun _ : Fin (n + 1) => m) := lintegral_congr fun x => by
      simp only [Fin.prod_univ_succ]
      rfl
    rw [hF]
    refine Eq.trans (hmp.lintegral_comp_emb e.measurableEmbedding
      (fun z : α × (Fin n → α) => g 0 z.1 * ∏ j, g j.succ (z.2 j))) ?_
    have hm2 : Measurable fun y : Fin n → α => ∏ j, g j.succ (y j) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    show ∫⁻ z : α × (Fin n → α), g 0 z.1 * (fun y : Fin n → α => ∏ j, g j.succ (y j)) z.2
      ∂(m.prod (Measure.pi fun _ : Fin n => m)) = _
    rw [lintegral_prod_mul (hg 0).aemeasurable hm2.aemeasurable]
    rw [ih _ fun j => hg j.succ, Fin.prod_univ_succ]

/-- **`∫⁻ ∏ gᵢ(xᵢ) d(πm) = ∏ ∫⁻ gᵢ dm`.** -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] (g : ι → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : ι => m) = ∏ i, ∫⁻ y, g i y ∂m := by
  set e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => m) e.symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => α) e.symm).measurableEmbedding]
  have h1 : ∀ x : Fin (Fintype.card ι) → α, ∀ i,
      (MeasurableEquiv.piCongrLeft (fun _ : ι => α) e.symm x) i = x (e i) := fun x i => by
    conv_lhs => rw [show i = e.symm (e i) from (e.symm_apply_apply i).symm]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι => α) e.symm x (e i)
  simp only [h1]
  have h2 : ∀ x : Fin (Fintype.card ι) → α, ∏ i, g i (x (e i)) = ∏ k, g (e.symm k) (x k) := fun x =>
    Fintype.prod_equiv e _ _ fun i => by simp
  simp only [h2]
  rw [lintegral_pi_prod_fin m _ _ fun k => hg (e.symm k)]
  exact Fintype.prod_equiv e.symm _ _ fun k => rfl

/-- **`π(m f) = (πm)(∏ f(xᵢ))`**: the product of measures with a density. -/
theorem pi_withDensity {ι : Type*} [Fintype ι] (f : α → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (m.withDensity f)] :
    Measure.pi (fun _ : ι => m.withDensity f) = (Measure.pi fun _ : ι => m).withDensity fun x => ∏ i, f (x i) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h : ∫⁻ x in Set.univ.pi s, ∏ i, f (x i) ∂(Measure.pi fun _ : ι => m) =
      ∫⁻ x, ∏ i, (s i).indicator f (x i) ∂(Measure.pi fun _ : ι => m) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra hne; push_neg at hne; exact hx fun i _ => hne i
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h, lintegral_pi_prod m _ fun i => hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

end Products

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

lemma density_eq_zero {Z : E} (hZ : c.R ≤ ‖Z‖) : c.density μ vol Z = 0 := by
  unfold density sigAt
  rw [dif_neg fun h => by linarith [h.1]]

lemma measurable_density : Measurable (c.density μ vol) :=
  measurable_of_continuousOn_open isOpen_ball (c.continuousOn_density μ vol) fun Z hZ =>
    c.density_eq_zero μ vol (by rw [mem_ball_zero_iff, not_lt] at hZ; exact hZ)

lemma measurable_dens : Measurable (c.dens μ vol) := (c.measurable_density μ vol).ennreal_ofReal

/-- `σ dX` on the ball has the total mass `μ(φ(B))`. -/
lemma lintegral_dens : ∫⁻ X in ball 0 c.R, c.dens μ vol X ∂vol = μ (c.φ '' ball 0 c.R) := by
  have h := c.lintegral_chart μ vol 1
  simp only [Pi.one_apply, mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at h
  exact h.symm

instance : IsFiniteMeasure ((vol.restrict (ball (0 : E) c.R)).withDensity (c.dens μ vol)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, c.lintegral_dens μ vol]
  exact measure_lt_top μ _

/-- The density in the translated chart, as an identity of measures. -/
theorem restrict_chart_mul (a : K) :
    μ.restrict ((fun X => c.φ X * a) '' ball 0 c.R) =
      ((vol.restrict (ball 0 c.R)).withDensity (c.dens μ vol)).map (fun X => c.φ X * a) := by
  have hT : Measurable (fun X : E => c.φ X * a) := (c.continuous_φ.mul continuous_const).measurable
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), Measure.restrict_apply hA]
  have h1 := c.lintegral_chart_mul μ vol a (A.indicator 1)
  rw [lintegral_indicator_one hA, Measure.restrict_apply hA] at h1
  rw [h1, ← lintegral_indicator (hT hA)]
  refine lintegral_congr fun X => ?_
  by_cases hX : c.φ X * a ∈ A
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (show X ∈ (fun X => c.φ X * a) ⁻¹' A from hX),
      Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (show X ∉ (fun X => c.φ X * a) ⁻¹' A from hX),
      mul_zero]

/-- **The density in a product of translated charts**: for `a : ι → K`,
`∫⁻_{∏ φ(B)aᵢ} g dμ^ι = ∫⁻_{B^ι} ∏ σ(Xᵢ) g((φ(Xᵢ)aᵢ)ᵢ) dX`. -/
theorem lintegral_chartPi {ι : Type*} [Fintype ι] (a : ι → K) (g : (ι → K) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ V in Set.univ.pi (fun i => (fun X => c.φ X * a i) '' ball 0 c.R), g V ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ X in Set.univ.pi (fun _ : ι => ball (0 : E) c.R),
        (∏ i, c.dens μ vol (X i)) * g (fun i => c.φ (X i) * a i) ∂(Measure.pi fun _ : ι => vol) := by
  have hT : ∀ i, Measurable (fun X : E => c.φ X * a i) := fun i =>
    (c.continuous_φ.mul continuous_const).measurable
  haveI : ∀ i, SigmaFinite (((vol.restrict (ball (0 : E) c.R)).withDensity (c.dens μ vol)).map
      (fun X => c.φ X * a i)) := fun i => by
    rw [← c.restrict_chart_mul μ vol (a i)]; infer_instance
  have hTm : Measurable (fun (x : ι → E) (i : ι) => c.φ (x i) * a i) :=
    measurable_pi_iff.mpr fun i => (hT i).comp (measurable_pi_apply i)
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  simp_rw [c.restrict_chart_mul μ vol]
  rw [← Measure.pi_map_pi fun i => (hT i).aemeasurable,
    lintegral_map hg hTm,
    pi_withDensity _ _ (c.measurable_dens μ vol)]
  have hprod : Measurable fun x : ι → E => ∏ i, c.dens μ vol (x i) :=
    Finset.measurable_prod _ fun i _ => (c.measurable_dens μ vol).comp (measurable_pi_apply i)
  exact lintegral_withDensity_eq_lintegral_mul _ hprod (hg.comp hTm)

end ExpChart

end HaarChartDensity
