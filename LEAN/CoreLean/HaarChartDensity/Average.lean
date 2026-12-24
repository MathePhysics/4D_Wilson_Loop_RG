module

public import HaarChartDensity.Nu
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The averaged density

For an exponential chart `c`, a Haar measure `μ` of `K` and an additive Haar measure `vol` of `E`:

* `change_of_variables`: for fixed `X` with `‖X‖ < R - η/2` and `h` vanishing outside `‖Y‖ < δ`,
  `∫ h(Y) f(Ψ(X, Y)) dY = ∫_{‖Z - X‖ < ρ} |det D(-X, Z)| h(Ψ(-X, Z)) f(Z) dZ`;
* `averaged_density`: with the kernel `k(X, Z) = 1{‖X‖ < R - η/2, ‖Z - X‖ < ρ} |det D(-X, Z)| h(Ψ(-X, Z))` and
  `σ_η(Z) = ∫ k(X, Z) dν(X)`, `∫ f dν = ∫ f σ_η dX` for continuous `f` vanishing outside `‖X‖ ≤ R - η`;
* `continuous_sigmaEta`, `density_unique`, `exists_avgParams`, `bump_props`.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace HaarChartDensity

/-! ### Generic lemmas -/

lemma measurable_of_continuousOn_open {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {F : α → ℝ} {O : Set α} (hO : IsOpen O) (hF : ContinuousOn F O) (h0 : ∀ x, x ∉ O → F x = 0) :
    Measurable F := by
  classical
  have e : F = O.piecewise F (fun _ => 0) := funext fun x => by
    by_cases hx : x ∈ O
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h0 x hx]
  rw [e]
  exact hF.measurable_piecewise continuousOn_const hO.measurableSet

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} {S : Set α}
    (hS : μ S ≠ ⊤) (hF : Measurable F) (hsupp : ∀ x, x ∉ S → F x = 0) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    Integrable F μ := by
  have h1 : Function.support F ⊆ S := fun x hx => by
    by_contra h; exact hx (hsupp x h)
  refine (integrableOn_iff_integrable_of_support_subset h1).1
    (Measure.integrableOn_of_bounded (M := M) hS hF.aestronglyMeasurable
      (Eventually.of_forall (p := fun a => ‖F a‖ ≤ M) fun x => by rw [Real.norm_eq_abs]; exact hM x))

lemma exists_bound_of_support {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {F : E → ℝ} (hF : Continuous F)
    {R : ℝ} (hsupp : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) : ∃ M, ∀ x, |F x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : F x = 0
  · rw [hx, abs_zero]; exact le_max_right _ _
  · have := hM x (by rw [mem_closedBall, dist_zero_right]; exact hsupp x hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E)

/-- The parameters of the averaging step for a given `η`. -/
structure AvgParams (η ρ δ : ℝ) : Prop where
  η_pos : 0 < η
  η_lt : η < c.R
  ρ_pos : 0 < ρ
  ρ_inv : ∀ X Z : E, ‖X‖ ≤ c.R - η / 2 → ‖Z - X‖ ≤ ρ → (-X, Z) ∈ c.O
  δ_pos : 0 < δ
  δ_fwd : ∀ X Y : E, ‖X‖ ≤ c.R - η / 2 → ‖Y‖ ≤ δ → (X, Y) ∈ c.O ∧ ‖c.Ψ X Y - X‖ < ρ / 2
  δ_inv : ∀ Z W : E, ‖Z‖ ≤ c.R - η → ‖W‖ ≤ δ → (Z, W) ∈ c.O ∧ ‖c.Ψ Z W - Z‖ < η / 2

lemma exists_avgParams [ProperSpace E] {η : ℝ} (hη : 0 < η) (hηl : η < c.R) : ∃ ρ δ, c.AvgParams η ρ δ := by
  obtain ⟨ρ, hρ, hρu⟩ := c.exists_rho (η := η / 2) (ε := 1) (by linarith) one_pos
  obtain ⟨δ₁, hδ₁, hδ₁f⟩ := c.exists_delta (η := η / 2) (ε := ρ / 2) (by linarith) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂i⟩ := c.exists_delta (η := η) (ε := η / 2) hη (by linarith)
  exact ⟨ρ, min δ₁ δ₂, hη, hηl, hρ, fun X Z hX hZ => (hρu X Z hX hZ).1, lt_min hδ₁ hδ₂,
    fun X Y hX hY => hδ₁f X Y hX (hY.trans (min_le_left _ _)),
    fun Z W hZ hW => hδ₂i Z W hZ (hW.trans (min_le_right _ _))⟩

variable {c} {η ρ δ : ℝ}

/-! ### The change of variables -/

variable (vol : Measure E) [vol.IsAddHaarMeasure]

/-- **The change of variables** `Y = Ψ(-X, Z)` for fixed `X`. -/
theorem change_of_variables (hp : c.AvgParams η ρ δ) {X : E} (hX : ‖X‖ < c.R - η / 2) (h f : E → ℝ)
    (hh : ∀ Y : E, δ ≤ ‖Y‖ → h Y = 0) :
    ∫ Y, h Y * f (c.Ψ X Y) ∂vol =
      ∫ Z, (if ‖Z - X‖ < ρ then |(c.D (-X) Z).det| * h (c.Ψ (-X) Z) * f Z else 0) ∂vol := by
  classical
  set s : Set E := ball X ρ with hs
  have hmemS : ∀ Z, Z ∈ s ↔ ‖Z - X‖ < ρ := fun Z => by rw [hs, mem_ball, dist_eq_norm]
  have hO : ∀ Z ∈ s, (-X, Z) ∈ c.O := fun Z hZ => hp.ρ_inv X Z hX.le ((hmemS Z).1 hZ).le
  set u := c.Ψ (-X) with hu
  have hderiv : ∀ Z ∈ s, HasFDerivWithinAt u (c.D (-X) Z) s Z := fun Z hZ =>
    (c.hasFDerivAt (-X) Z (hO Z hZ).1 (hO Z hZ).2.1 (hO Z hZ).2.2).hasFDerivWithinAt
  have hinv : ∀ Z ∈ s, c.Ψ X (u Z) = Z := fun Z hZ => (c.Ψ_Ψ_neg_left (hO Z hZ)).2
  have hinj : Set.InjOn u s := fun Z₁ h₁ Z₂ h₂ he => by
    rw [← hinv Z₁ h₁, ← hinv Z₂ h₂, he]
  have himg : ∀ Y : E, ‖Y‖ < δ → Y ∈ u '' s := fun Y hY => by
    obtain ⟨hXY, hlt⟩ := hp.δ_fwd X Y hX.le hY.le
    refine ⟨c.Ψ X Y, (hmemS _).2 (by linarith [hp.ρ_pos]), ?_⟩
    exact (c.Ψ_neg_Ψ hXY).2
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul vol isOpen_ball.measurableSet hderiv hinj
    (fun Y => h Y * f (c.Ψ X Y))
  have hL : ∫ Y in u '' s, h Y * f (c.Ψ X Y) ∂vol = ∫ Y, h Y * f (c.Ψ X Y) ∂vol := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => ?_
    have : δ ≤ ‖Y‖ := by
      by_contra hlt; exact hY (himg Y (not_le.1 hlt))
    rw [hh Y this, zero_mul]
  have hR : ∫ Z in s, |(c.D (-X) Z).det| • (h (u Z) * f (c.Ψ X (u Z))) ∂vol =
      ∫ Z, (if ‖Z - X‖ < ρ then |(c.D (-X) Z).det| * h (c.Ψ (-X) Z) * f Z else 0) ∂vol := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    dsimp only
    by_cases hZ : Z ∈ s
    · rw [Set.indicator_of_mem hZ, if_pos ((hmemS Z).1 hZ), hinv Z hZ, smul_eq_mul, mul_assoc]
    · rw [Set.indicator_of_notMem hZ, if_neg (fun h' => hZ ((hmemS Z).2 h'))]
  rw [← hL, hcv, hR]

/-! ### The kernel and the averaged density -/

variable (c)

/-- The kernel `k(X, Z) = 1{‖X‖ < R - η/2, ‖Z - X‖ < ρ} |det D(-X, Z)| h(Ψ(-X, Z))`. -/
def kern (η ρ : ℝ) (h : E → ℝ) (X Z : E) : ℝ :=
  if ‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ then |(c.D (-X) Z).det| * h (c.Ψ (-X) Z) else 0

/-- `σ_η(Z) = ∫ k(X, Z) dν(X)`. -/
def sigmaEta (μ : Measure K) (η ρ : ℝ) (h : E → ℝ) (Z : E) : ℝ := ∫ X, c.kern η ρ h X Z ∂(c.nuL μ)

variable {c}

lemma continuousOn_D_neg :
    ContinuousOn (fun p : E × E => c.D (-p.1) p.2) {p | (-p.1, p.2) ∈ c.O} := by
  have hneg : Continuous fun p : E × E => ((-p.1, p.2) : E × E) := continuous_fst.neg.prodMk continuous_snd
  exact c.continuousOn_D.comp hneg.continuousOn fun p hp => hp

lemma continuousOn_Ψ_neg :
    ContinuousOn (fun p : E × E => c.Ψ (-p.1) p.2) {p | (-p.1, p.2) ∈ c.O} := by
  have hneg : Continuous fun p : E × E => ((-p.1, p.2) : E × E) := continuous_fst.neg.prodMk continuous_snd
  exact c.continuousOn_Ψ.comp hneg.continuousOn fun p hp => hp

/-- The determinant is bounded on the closed region. -/
lemma exists_det_bound (hp : c.AvgParams η ρ δ) :
    ∃ C, ∀ X Z : E, ‖X‖ ≤ c.R - η / 2 → ‖Z - X‖ ≤ ρ → |(c.D (-X) Z).det| ≤ C := by
  set Kc : Set (E × E) := {p | ‖p.1‖ ≤ c.R - η / 2 ∧ ‖p.2 - p.1‖ ≤ ρ}
  have hKc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E × E)) (r := c.R + ρ)).subset fun p hpK => ?_
    have h2 : ‖p.2‖ ≤ ‖p.1‖ + ‖p.2 - p.1‖ := by
      have := norm_add_le p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
    have hη := hp.η_pos
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by linarith [hpK.1, hp.ρ_pos], by linarith [hpK.1, hpK.2]⟩
  have hc : ContinuousOn (fun p : E × E => |(c.D (-p.1) p.2).det|) Kc :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_D_neg.mono
      fun p (hpK : p ∈ Kc) => hp.ρ_inv p.1 p.2 hpK.1 hpK.2)).abs
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc
  exact ⟨C, fun X Z hX hZ => by
    have := hC (X, Z) ⟨hX, hZ⟩
    rwa [Real.norm_eq_abs, abs_abs] at this⟩

lemma measurable_kern (hp : c.AvgParams η ρ δ) {h : E → ℝ} (hhc : Continuous h) :
    Measurable (Function.uncurry (c.kern η ρ h)) := by
  classical
  refine measurable_of_continuousOn_open (O := {q : E × E | ‖q.1‖ < c.R - η / 2 ∧ ‖q.2 - q.1‖ < ρ}) ?_ ?_ ?_
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_fst).norm continuous_const)
  · have hdom : ∀ q ∈ {q : E × E | ‖q.1‖ < c.R - η / 2 ∧ ‖q.2 - q.1‖ < ρ}, q ∈ {p : E × E | (-p.1, p.2) ∈ c.O} :=
      fun q hq => hp.ρ_inv q.1 q.2 hq.1.le hq.2.le
    refine ((ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_D_neg.mono hdom)).abs.mul
      (hhc.comp_continuousOn (continuousOn_Ψ_neg.mono hdom))).congr ?_
    rintro ⟨X, Z⟩ hq
    simp only [Function.uncurry_apply_pair, kern, Function.comp_apply, Pi.mul_apply]
    rw [if_pos (show ‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ from hq)]
  · rintro ⟨X, Z⟩ hq
    simp only [Function.uncurry_apply_pair, kern]
    rw [if_neg (show ¬ (‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ) from hq)]

variable (μ : Measure K)

/-- **`∫ f dν = ∫ f σ_η dX`** for continuous `f` vanishing outside `‖X‖ ≤ R - η`, with a continuous bump `h` of
integral one vanishing outside `‖Y‖ < δ`. -/
theorem averaged_density [μ.IsHaarMeasure] (hp : c.AvgParams η ρ δ) (h : E → ℝ) (hhc : Continuous h)
    (hh0 : ∀ Y : E, δ ≤ ‖Y‖ → h Y = 0) (hh1 : ∫ Y, h Y ∂vol = 1) (f : E → ℝ) (hfc : Continuous f)
    (hf : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - η) :
    ∫ X, f X ∂(c.nuL μ) = ∫ Z, f Z * c.sigmaEta μ η ρ h Z ∂vol := by
  classical
  have hη := hp.η_pos; have hδ0 := hp.δ_pos; have hρ0 := hp.ρ_pos
  set I : E → E → ℝ := fun X Y => if ‖X‖ < c.R - η / 2 then f (c.Ψ X Y) else 0 with hI
  obtain ⟨Mh, hMh⟩ := exists_bound_of_support hhc (R := δ) fun Y hY => by
    by_contra hlt; exact hY (hh0 Y (not_le.1 hlt).le)
  obtain ⟨Mf, hMf⟩ := exists_bound_of_support hfc (R := c.R - η) fun X hX => hf X hX
  obtain ⟨C, hC⟩ := exists_det_bound hp
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh 0)
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hB : ∀ X W : E, ‖X‖ ≤ c.R - η / 2 → ‖W‖ ≤ δ → (X, W) ∈ c.O := fun X W hX hW => (hp.δ_fwd X W hX hW).1
  -- step 1: insert the bump and the invariance
  have step1 : ∫ X, f X ∂(c.nuL μ) = ∫ Y, h Y * ∫ X, I X Y ∂(c.nuL μ) ∂vol := by
    calc ∫ X, f X ∂(c.nuL μ) = (∫ Y, h Y ∂vol) * ∫ X, f X ∂(c.nuL μ) := by rw [hh1, one_mul]
      _ = ∫ Y, h Y * ∫ X, f X ∂(c.nuL μ) ∂vol := (integral_mul_const _ _).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun Y => by
          by_cases hY : δ ≤ ‖Y‖
          · simp only [hh0 Y hY, zero_mul]
          · have := c.nu_invariant μ hη hp.δ_inv hB f hf (Y := Y) (not_le.1 hY).le
            simp only [hI]; rw [this])
  -- step 2: Fubini
  have hF1meas : Measurable (Function.uncurry fun Y X => h Y * I X Y) := by
    refine measurable_of_continuousOn_open (O := {q : E × E | ‖q.1‖ < δ ∧ ‖q.2‖ < c.R - η / 2}) ?_ ?_ ?_
    · exact (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
    · have hsw : Continuous fun q : E × E => ((q.2, q.1) : E × E) := continuous_snd.prodMk continuous_fst
      have hps := c.continuousOn_Ψ.comp hsw.continuousOn (fun q (hq : q ∈ {q : E × E | ‖q.1‖ < δ ∧
          ‖q.2‖ < c.R - η / 2}) => hB q.2 q.1 hq.2.le hq.1.le)
      refine ((hhc.comp continuous_fst).continuousOn.mul (hfc.comp_continuousOn hps)).congr ?_
      rintro ⟨Y, X⟩ hq
      simp only [Function.uncurry_apply_pair, hI, Function.comp_apply, Pi.mul_apply]
      rw [if_pos (show ‖X‖ < c.R - η / 2 from hq.2)]
    · rintro ⟨Y, X⟩ hq
      simp only [Function.uncurry_apply_pair, hI]
      by_cases h1 : δ ≤ ‖Y‖
      · rw [hh0 _ h1, zero_mul]
      · have h2 : ¬ ‖X‖ < c.R - η / 2 := fun h2 => hq ⟨not_le.1 h1, h2⟩
        rw [if_neg h2, mul_zero]
  have hF1 : Integrable (Function.uncurry fun Y X => h Y * I X Y) (vol.prod (c.nuL μ)) := by
    refine integrable_of_bdd (S := ball 0 δ ×ˢ Set.univ) ?_ hF1meas ?_ (M := Mh * Mf) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
    · rintro ⟨Y, X⟩ hq
      simp only [Function.uncurry_apply_pair]
      have : δ ≤ ‖Y‖ := by
        by_contra hlt
        exact hq ⟨by rw [mem_ball, dist_zero_right]; exact not_le.1 hlt, Set.mem_univ _⟩
      rw [hh0 _ this, zero_mul]
    · rintro ⟨Y, X⟩
      simp only [Function.uncurry_apply_pair, abs_mul]
      refine mul_le_mul (hMh _) ?_ (abs_nonneg _) hMh0
      simp only [hI]; split_ifs
      · exact hMf _
      · rw [abs_zero]; exact hMf0
  have step2 : ∫ Y, h Y * ∫ X, I X Y ∂(c.nuL μ) ∂vol = ∫ X, ∫ Y, h Y * I X Y ∂vol ∂(c.nuL μ) := by
    rw [← integral_integral_swap hF1]
    exact integral_congr_ae (Eventually.of_forall fun Y => (integral_const_mul _ _).symm)
  -- step 3: the change of variables
  have step3 : ∫ X, ∫ Y, h Y * I X Y ∂vol ∂(c.nuL μ) = ∫ X, ∫ Z, c.kern η ρ h X Z * f Z ∂vol ∂(c.nuL μ) := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    dsimp only
    by_cases hX : ‖X‖ < c.R - η / 2
    · simp only [hI, if_pos hX]
      rw [change_of_variables vol hp hX h f hh0]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      simp only [kern]
      by_cases hZ : ‖Z - X‖ < ρ
      · rw [if_pos hZ, if_pos ⟨hX, hZ⟩]
      · rw [if_neg hZ, if_neg (fun h' : ‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ => hZ h'.2), zero_mul]
    · simp only [hI, if_neg hX, mul_zero, integral_zero]
      symm
      refine (integral_congr_ae (Eventually.of_forall fun Z => ?_)).trans (integral_zero _ _)
      simp only [kern]
      rw [if_neg (fun h' : ‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ => hX h'.1), zero_mul]
  -- step 4: Fubini again
  have hF2meas : Measurable (Function.uncurry fun X Z => c.kern η ρ h X Z * f Z) :=
    (measurable_kern hp hhc).mul (hfc.measurable.comp measurable_snd)
  have hF2 : Integrable (Function.uncurry fun X Z => c.kern η ρ h X Z * f Z) ((c.nuL μ).prod vol) := by
    refine integrable_of_bdd (S := Set.univ ×ˢ closedBall 0 c.R) ?_ hF2meas ?_ (M := max C 0 * Mh * Mf) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (isCompact_closedBall _ _).measure_lt_top.ne
    · rintro ⟨X, Z⟩ hq
      simp only [Function.uncurry_apply_pair, kern]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      apply hq
      refine ⟨Set.mem_univ _, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact (hp.ρ_inv X Z h1.le h2.le).2.1.le
    · rintro ⟨X, Z⟩
      simp only [Function.uncurry_apply_pair, kern]
      split_ifs with hq
      · rw [abs_mul, abs_mul, abs_abs]
        exact mul_le_mul (mul_le_mul ((hC _ _ hq.1.le hq.2.le).trans (le_max_left _ _)) (hMh _) (abs_nonneg _)
          (le_max_right _ _)) (hMf _) (abs_nonneg _) (mul_nonneg (le_max_right _ _) hMh0)
      · rw [zero_mul, abs_zero]; exact mul_nonneg (mul_nonneg (le_max_right _ _) hMh0) hMf0
  have step4 : ∫ X, ∫ Z, c.kern η ρ h X Z * f Z ∂vol ∂(c.nuL μ) = ∫ Z, f Z * c.sigmaEta μ η ρ h Z ∂vol := by
    rw [integral_integral_swap hF2]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    dsimp only
    rw [integral_mul_const, sigmaEta, mul_comm]
  rw [step1, step2, step3, step4]

/-! ### Continuity of `σ_η` -/

/-- **Each section `Z ↦ k(X, Z)` is continuous**: at the edge `‖Z - X‖ = ρ` the bump vanishes. -/
theorem continuous_kern (hp : c.AvgParams η ρ δ) {h : E → ℝ} (hhc : Continuous h)
    (hh0 : ∀ Y : E, δ ≤ ‖Y‖ → h Y = 0) (X : E) : Continuous (c.kern η ρ h X) := by
  classical
  by_cases hX : ‖X‖ < c.R - η / 2
  swap
  · have e : c.kern η ρ h X = fun _ => 0 := funext fun Z => by
      simp only [kern]; rw [if_neg (fun h' : ‖X‖ < c.R - η / 2 ∧ _ => hX h'.1)]
    rw [e]; exact continuous_const
  set g := fun Z : E => |(c.D (-X) Z).det| * h (c.Ψ (-X) Z)
  have hdomZ : ∀ Z : E, ‖Z - X‖ ≤ ρ → (-X, Z) ∈ c.O := fun Z hZ => hp.ρ_inv X Z hX.le hZ
  have hemb : Continuous fun Z : E => ((X, Z) : E × E) := continuous_const.prodMk continuous_id
  have hcore : ContinuousOn g {Z | ‖Z - X‖ ≤ ρ} :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_D_neg.comp hemb.continuousOn
      fun Z hZ => hdomZ Z hZ)).abs).mul (hhc.comp_continuousOn (continuousOn_Ψ_neg.comp hemb.continuousOn
      fun Z hZ => hdomZ Z hZ))
  have hk : ∀ Z, c.kern η ρ h X Z = if ‖Z - X‖ < ρ then g Z else 0 := fun Z => by
    simp only [kern, g]
    by_cases hZ : ‖Z - X‖ < ρ
    · rw [if_pos (⟨hX, hZ⟩ : ‖X‖ < c.R - η / 2 ∧ _), if_pos hZ]
    · rw [if_neg (fun h' : ‖X‖ < c.R - η / 2 ∧ ‖Z - X‖ < ρ => hZ h'.2), if_neg hZ]
  have hdist : Continuous fun Z : E => ‖Z - X‖ := (continuous_id.sub continuous_const).norm
  refine continuous_iff_continuousAt.2 fun Z₀ => ?_
  rcases lt_trichotomy ‖Z₀ - X‖ ρ with hlt | heq | hgt
  · have hev : ∀ᶠ Z in 𝓝 Z₀, c.kern η ρ h X Z = g Z :=
      (hdist.continuousAt.eventually (gt_mem_nhds hlt)).mono fun Z hZ => by rw [hk, if_pos hZ]
    refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
    exact hcore.continuousAt (mem_of_superset (hdist.continuousAt.eventually (gt_mem_nhds hlt))
      fun Z (hZ : ‖Z - X‖ < ρ) => show ‖Z - X‖ ≤ ρ from hZ.le)
  · have hg0 : g Z₀ = 0 := by
      simp only [g]
      rw [hh0 _, mul_zero]
      by_contra hsmall
      push_neg at hsmall
      have hO := hdomZ Z₀ heq.le
      have hinv := (c.Ψ_Ψ_neg_left hO).2
      have h1 := (hp.δ_fwd X (c.Ψ (-X) Z₀) hX.le hsmall.le).2
      rw [hinv] at h1
      linarith [hp.ρ_pos]
    have hk0 : c.kern η ρ h X Z₀ = 0 := by rw [hk, if_neg (by rw [heq]; exact lt_irrefl _)]
    rw [ContinuousAt, hk0]
    have hcw : ContinuousWithinAt g {Z | ‖Z - X‖ ≤ ρ} Z₀ := hcore Z₀ heq.le
    rw [ContinuousWithinAt, hg0] at hcw
    rw [Metric.tendsto_nhds] at hcw ⊢
    intro ε hε
    have := hcw ε hε
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with Z hZ
    rw [hk]
    split_ifs with hZρ
    · exact hZ hZρ.le
    · rw [dist_self]; exact hε
  · have hev : ∀ᶠ Z in 𝓝 Z₀, c.kern η ρ h X Z = 0 :=
      (hdist.continuousAt.eventually (lt_mem_nhds hgt)).mono fun Z hZ => by rw [hk, if_neg (not_lt.2 hZ.le)]
    exact ContinuousAt.congr continuousAt_const (EventuallyEq.symm hev)

/-- **`σ_η` is continuous** (dominated convergence). -/
theorem continuous_sigmaEta [IsFiniteMeasure μ] (hp : c.AvgParams η ρ δ) {h : E → ℝ} (hhc : Continuous h)
    (hh0 : ∀ Y : E, δ ≤ ‖Y‖ → h Y = 0) : Continuous (c.sigmaEta μ η ρ h) := by
  obtain ⟨Mh, hMh⟩ := exists_bound_of_support hhc (R := δ) fun Y hY => by
    by_contra hlt; exact hY (hh0 Y (not_le.1 hlt).le)
  obtain ⟨C, hC⟩ := exists_det_bound hp
  have hmeas := measurable_kern hp hhc
  refine continuous_of_dominated (bound := fun _ => max C 0 * max Mh 0) (fun Z => ?_) (fun Z => ?_)
    (integrable_const _) (Eventually.of_forall fun X => continuous_kern hp hhc hh0 X)
  · exact hmeas.of_uncurry_right.aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs]
    simp only [kern]
    split_ifs with hq
    · rw [abs_mul, abs_abs]
      exact mul_le_mul ((hC _ _ hq.1.le hq.2.le).trans (le_max_left _ _)) ((hMh _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]; exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

lemma sigmaEta_nonneg {h : E → ℝ} (hh : ∀ Y, 0 ≤ h Y) (Z : E) : 0 ≤ c.sigmaEta μ η ρ h Z := by
  refine integral_nonneg fun X => ?_
  simp only [kern]
  split_ifs
  · exact mul_nonneg (abs_nonneg _) (hh _)
  · exact le_rfl

end ExpChart

/-! ### The bump and uniqueness -/

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]

/-- The tent `max(0, δ - ‖Y‖)`. -/
def tent (δ : ℝ) (Y : E) : ℝ := max 0 (δ - ‖Y‖)

lemma continuous_tent (δ : ℝ) : Continuous (tent (E := E) δ) :=
  continuous_const.max (continuous_const.sub continuous_norm)

lemma tent_nonneg (δ : ℝ) (Y : E) : 0 ≤ tent δ Y := le_max_left _ _

lemma tent_zero {δ : ℝ} {Y : E} (hY : δ ≤ ‖Y‖) : tent δ Y = 0 := max_eq_left (by linarith)

lemma integral_tent_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ Y, tent δ Y ∂vol := by
  refine (continuous_tent δ).integral_pos_of_hasCompactSupport_nonneg_ne_zero ?_ (tent_nonneg δ) (x := 0) ?_
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) δ) fun Y hY => tent_zero ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hY
    exact hY.le
  · simp only [tent, norm_zero, sub_zero]
    exact (max_eq_right hδ.le).trans_ne hδ.ne'

/-- The bump: the tent normalised to integral one. -/
def bump (δ : ℝ) (Y : E) : ℝ := tent δ Y / ∫ Y', tent δ Y' ∂vol

lemma bump_props {δ : ℝ} (hδ : 0 < δ) :
    Continuous (bump vol δ) ∧ (∀ Y, 0 ≤ bump vol δ Y) ∧ (∀ Y : E, δ ≤ ‖Y‖ → bump vol δ Y = 0) ∧
      ∫ Y, bump vol δ Y ∂vol = 1 := by
  have hpos := integral_tent_pos vol hδ
  refine ⟨(continuous_tent δ).div_const _, fun Y => div_nonneg (tent_nonneg δ Y) hpos.le,
    fun Y hY => by rw [bump, tent_zero hY, zero_div], ?_⟩
  simp only [bump]
  rw [integral_div, div_self hpos.ne']

/-- **Uniqueness of continuous densities**: continuous `g₁`, `g₂` with `∫ f g₁ = ∫ f g₂` for every continuous `f`
vanishing outside `‖X‖ ≤ R` agree on `‖X‖ < R`. -/
theorem density_unique {R : ℝ} {g₁ g₂ : E → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (hint : ∀ f : E → ℝ, Continuous f → (∀ X, f X ≠ 0 → ‖X‖ ≤ R) →
      ∫ X, f X * g₁ X ∂vol = ∫ X, f X * g₂ X ∂vol)
    {Z₀ : E} (hZ₀ : ‖Z₀‖ < R) : g₁ Z₀ = g₂ Z₀ := by
  set ε := R - ‖Z₀‖ with hε
  have hε0 : 0 < ε := by linarith
  set φ : E → ℝ := fun X => max 0 (ε - ‖X - Z₀‖) with hφ
  have hφc : Continuous φ := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have hφ0 : ∀ X : E, ε ≤ ‖X - Z₀‖ → φ X = 0 := fun X hX => max_eq_left (by linarith)
  set f : E → ℝ := fun X => (g₁ X - g₂ X) * φ X with hf
  have hfc : Continuous f := (h₁.sub h₂).mul hφc
  have hfs : ∀ X, f X ≠ 0 → ‖X‖ ≤ R := fun X hX => by
    by_contra hlt
    apply hX
    have hR : R < ‖X‖ := not_le.1 hlt
    have : ε ≤ ‖X - Z₀‖ := by have := norm_sub_norm_le X Z₀; linarith
    simp only [hf, hφ0 X this, mul_zero]
  have hzeroOut : ∀ X, X ∉ closedBall (0 : E) R → f X = 0 := fun X hX => by
    rw [mem_closedBall, dist_zero_right, not_le] at hX
    by_contra hne; exact absurd (hfs X hne) (not_le.2 hX)
  have hi : ∀ g : E → ℝ, Continuous g → Integrable (fun X => f X * g X) vol := fun g hg =>
    (hfc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall _ _)
      fun X hX => by show f X * g X = 0; rw [hzeroOut X hX, zero_mul])
  have hzero : ∫ X, f X * (g₁ X - g₂ X) ∂vol = 0 := by
    simp only [mul_sub]
    rw [integral_sub (hi g₁ h₁) (hi g₂ h₂), hint f hfc hfs, sub_self]
  have hcont : Continuous (fun X => f X * (g₁ X - g₂ X)) := hfc.mul (h₁.sub h₂)
  have hcs : HasCompactSupport (fun X => f X * (g₁ X - g₂ X)) :=
    HasCompactSupport.intro (isCompact_closedBall _ _) fun X hX => by rw [hzeroOut X hX, zero_mul]
  have hnn : 0 ≤ fun X => f X * (g₁ X - g₂ X) := fun X => by
    simp only [hf]
    have : (g₁ X - g₂ X) * φ X * (g₁ X - g₂ X) = (g₁ X - g₂ X) ^ 2 * φ X := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (le_max_left _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn (hcont.integrable_of_hasCompactSupport hcs)).1 hzero
  have hall := (hcont.ae_eq_iff_eq vol continuous_const).1 hae
  have h0 : f Z₀ * (g₁ Z₀ - g₂ Z₀) = 0 := congrFun hall Z₀
  have hφZ : φ Z₀ = ε := by simp only [hφ, sub_self, norm_zero, sub_zero]; exact max_eq_right hε0.le
  have : (g₁ Z₀ - g₂ Z₀) ^ 2 * ε = 0 := by rw [← hφZ, ← h0]; simp only [hf]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
  · exact absurd h hε0.ne'

end Bump

end HaarChartDensity

end
