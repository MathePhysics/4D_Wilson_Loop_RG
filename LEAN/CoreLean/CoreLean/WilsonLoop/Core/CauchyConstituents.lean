module

public import CoreLean.AnalyticIntegral
public import CoreLean.LAActionFamily
public import CoreLean.LocalUnitsUnits
public import CoreLean.ParamLocA
public import CoreLean.ParamLocE
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The constituents of a term with the bound of Cauchy

`prop:cauchy-potentials` (Core, `BALABAN_CORE.tex`), "The constituents": for a function `Φ` of the
`1`-forms and a function `ζ` of the sites with values in `[0, 1]`, the function
`eq:cauchy-constituent` of the form `H`,
`∫₀¹ (∂/∂τ) Φ((t + τ ζ) H) |_{τ = 0} dt`.

* `scaleForm`: the form `w H` for a function `w` of the first ends of the bonds.
* `cauchyConstituent`: the function `eq:cauchy-constituent`.
* `analyticAt_cauchyConstituent`: it is holomorphic where `Φ` is holomorphic on the segment `t H`.
* `sum_cauchyConstituent`: for functions `ζ_□` with the sum one, `Σ_□ f_□ = Φ(H) - Φ(0)`.
* `norm_cauchyConstituent_le`: the estimate of Cauchy.
* `cauchyConstituent_congr`, `cauchyConstituent_eq_zero`, `cauchyConstituent_gauge`: the sites which it
  reads, its vanishing, and the invariance under gauge transformations.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies MeasureTheory Lattices SeqDom

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N n

/-- The form `(w H)(b) = w(b₋) H(b)`, linear in `H`. -/
def scaleForm (w : Site n → ℂ) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H μ x ↦ w x • H μ x
      map_add' := fun H H' ↦ by funext μ x; exact smul_add (w x) (H μ x) (H' μ x)
      map_smul' := fun c H ↦ by funext μ x; exact smul_comm (w x) c (H μ x) }

@[simp] theorem scaleForm_apply (w : Site n → ℂ) (H : Forms) (μ : Fin 4) (x : Site n) :
    scaleForm w H μ x = w x • H μ x := rfl

/-- **The function `eq:cauchy-constituent`** of a form `H`. -/
def cauchyConstituent (Φ : Forms → ℂ) (ζ : Site n → ℝ) (H : Forms) : ℂ :=
  ∫ t in (0 : ℝ)..1, deriv (fun τ : ℂ ↦ Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) 0

/-- The derivative in `eq:cauchy-constituent` is that of `Φ` at `t H` in the direction `ζ H`. -/
theorem deriv_scaleForm {Φ : Forms → ℂ} (ζ : Site n → ℝ) {H : Forms} {t : ℂ}
    (hΦ : DifferentiableAt ℂ Φ (t • H)) :
    deriv (fun τ : ℂ ↦ Φ (scaleForm (fun x ↦ t + τ * ζ x) H)) 0 =
      fderiv ℂ Φ (t • H) (scaleForm (fun x ↦ (ζ x : ℂ)) H) := by
  have e : ∀ τ : ℂ, scaleForm (fun x ↦ t + τ * ζ x) H =
      t • H + τ • scaleForm (fun x ↦ (ζ x : ℂ)) H := fun τ ↦ by
    funext μ x
    simp only [scaleForm_apply, Pi.add_apply, Pi.smul_apply, add_smul, mul_smul]
  have h1 : HasDerivAt (fun τ : ℂ ↦ t • H + τ • scaleForm (fun x ↦ (ζ x : ℂ)) H)
      (scaleForm (fun x ↦ (ζ x : ℂ)) H) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (scaleForm (fun x ↦ (ζ x : ℂ)) H)).const_add (t • H)
  have h2 : HasFDerivAt Φ (fderiv ℂ Φ (t • H))
      (t • H + (0 : ℂ) • scaleForm (fun x ↦ (ζ x : ℂ)) H) := by
    rw [zero_smul, add_zero]; exact hΦ.hasFDerivAt
  simp only [e]
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

/-- **`Σ_□ f_□ = Φ(H) - Φ(0)`** for functions `ζ_□` whose sum is one at the first ends of the bonds at
which `H` does not vanish (the proof of `prop:cauchy-potentials`(i)). -/
theorem sum_cauchyConstituent {ι : Type*} (𝒮 : Finset ι) {Φ : Forms → ℂ} {ζ : ι → Site n → ℝ}
    {H : Forms} (hζ : ∀ x, (∃ μ, H μ x ≠ 0) → ∑ i ∈ 𝒮, ζ i x = 1)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ Φ ((t : ℂ) • H)) :
    ∑ i ∈ 𝒮, cauchyConstituent Φ (ζ i) H = Φ H - Φ 0 := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hline : Continuous fun t : ℝ ↦ (t : ℂ) • H := Complex.continuous_ofReal.smul continuous_const
  have hfd : ContinuousOn (fun t : ℝ ↦ fderiv ℂ Φ ((t : ℂ) • H)) (Set.uIcc 0 1) := fun t ht ↦ by
    rw [hu] at ht
    exact ((hΦ t ht).fderiv.continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) • H)
      hline.continuousAt).continuousWithinAt
  have hint : ∀ v : Forms, IntervalIntegrable (fun t : ℝ ↦ fderiv ℂ Φ ((t : ℂ) • H) v) volume 0 1 :=
    fun v ↦ (hfd.clm_apply continuousOn_const).intervalIntegrable
  have h1 : ∀ i, cauchyConstituent Φ (ζ i) H =
      ∫ t in (0 : ℝ)..1, fderiv ℂ Φ ((t : ℂ) • H) (scaleForm (fun x ↦ (ζ i x : ℂ)) H) := fun i ↦
    intervalIntegral.integral_congr fun t ht ↦
      deriv_scaleForm (ζ i) (hΦ t (by rwa [hu] at ht)).differentiableAt
  have h2 : ∑ i ∈ 𝒮, scaleForm (fun x ↦ (ζ i x : ℂ)) H = H := by
    funext μ x
    simp only [Finset.sum_apply, scaleForm_apply]
    by_cases hx : H μ x = 0
    · simp [hx]
    · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hζ x ⟨μ, hx⟩, Complex.ofReal_one, one_smul]
  have h3 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Φ ((t : ℂ) • H))
      (fderiv ℂ Φ ((t : ℂ) • H) H) t := fun t ht ↦ by
    rw [hu] at ht
    have h4 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) • H) H t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const H
    exact ((hΦ t ht).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h4
  simp only [h1]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint _]
  simp only [← map_sum, h2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (hint H)]
  simp

/-- **The estimate of Cauchy**: if `τ ↦ Φ((t + τ ζ) H)` is holomorphic and bounded by `K` on the disc
`|τ| < r` for `0 ≤ t ≤ 1`, the function `eq:cauchy-constituent` is at most `K/r`. -/
theorem norm_cauchyConstituent_le {Φ : Forms → ℂ} {ζ : Site n → ℝ} {H : Forms} {K r : ℝ} (hr : 0 < r)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ
      (fun τ : ℂ ↦ Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) (Metric.ball 0 r))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ τ : ℂ, ‖τ‖ < r →
      ‖Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)‖ ≤ K) :
    ‖cauchyConstituent Φ ζ H‖ ≤ K / r := by
  have h1 : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv (fun τ : ℂ ↦ Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) 0‖ ≤ K / r := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h2 : ∀ r' ∈ Set.Ioo 0 r,
        ‖deriv (fun τ : ℂ ↦ Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) 0‖ ≤ K / r' := fun r' hr' ↦ by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'.1 ?_ fun τ hτ ↦ hK t ht' τ ?_
      · exact ((hd t ht').mono (Metric.closedBall_subset_ball hr'.2)).diffContOnCl_ball subset_rfl
      · rw [mem_sphere_zero_iff_norm.1 hτ]; exact hr'.2
    have h3 : Filter.Tendsto (fun r' ↦ K / r') (nhdsWithin r (Set.Iio r)) (nhds (K / r)) :=
      ((continuousAt_const.div continuousAt_id hr.ne').tendsto).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h3 (Filter.mem_of_superset (Ioo_mem_nhdsLT hr) h2)
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  simpa [cauchyConstituent] using h4

/-- **The function `eq:cauchy-constituent` is holomorphic** at the forms `H₀` for which `Φ` is
holomorphic at the forms `t H₀`, `0 ≤ t ≤ 1`. -/
theorem analyticAt_cauchyConstituent {Φ : Forms → ℂ} (ζ : Site n → ℝ) {H₀ : Forms}
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ Φ ((t : ℂ) • H₀)) :
    AnalyticAt ℂ (cauchyConstituent Φ ζ) H₀ := by
  -- a neighbourhood of `H₀` on which `Φ` is holomorphic on the segments
  have hΩ : IsOpen {p : Form1 N n × ℝ | AnalyticAt ℂ Φ ((p.2 : ℂ) • p.1)} :=
    (isOpen_analyticAt ℂ Φ).preimage
      ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst)
  obtain ⟨O, V, hO, -, hH₀, hV, hOV⟩ := generalized_tube_lemma (isCompact_singleton (x := H₀))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hΩ (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Set.mem_prod.1 hp
      rw [Set.mem_singleton_iff] at h1
      change AnalyticAt ℂ Φ ((p.2 : ℂ) • p.1)
      rw [h1]; exact hΦ _ h2)
  have hO' : ∀ H ∈ O, ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticAt ℂ Φ ((t : ℂ) • H) := fun H hH t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hOV (Set.mk_mem_prod hH (hV ht))
  set D : Form1 N n →L[ℂ] Form1 N n := scaleForm fun x ↦ (ζ x : ℂ) with hD
  set F : Form1 N n → ℝ → ℂ := fun H t ↦ fderiv ℂ Φ ((t : ℂ) • H) (D H) with hF
  have hF₁ : ContinuousOn (Function.uncurry F) (O ×ˢ Set.uIcc (0 : ℝ) 1) := fun p hp ↦ by
    have h1 : ContinuousAt (fun p : Form1 N n × ℝ ↦ fderiv ℂ Φ ((p.2 : ℂ) • p.1)) p :=
      ContinuousAt.comp (f := fun p : Form1 N n × ℝ ↦ (p.2 : ℂ) • p.1)
        (hO' p.1 hp.1 p.2 hp.2).fderiv.continuousAt
        ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst).continuousAt
    exact (h1.clm_apply (D.continuous.comp continuous_fst).continuousAt).continuousWithinAt
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun H ↦ F H t) O := fun t ht H hH ↦ by
    have h1 : AnalyticAt ℂ (fun H : Form1 N n ↦ fderiv ℂ Φ ((t : ℂ) • H)) H :=
      AnalyticAt.comp (g := fderiv ℂ Φ) (f := fun H : Form1 N n ↦ (t : ℂ) • H)
        (hO' H hH t ht).fderiv (analyticAt_id.const_smul (c := (t : ℂ)))
    exact h1.clm_apply (D.analyticAt H)
  have h1 : (fun H ↦ ∫ t in Set.uIoc (0 : ℝ) 1, F H t) =ᶠ[nhds H₀] cauchyConstituent Φ ζ := by
    filter_upwards [hO.mem_nhds (hH₀ rfl)] with H hH
    rw [Set.uIoc_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral.integral_congr fun t ht ↦
      deriv_scaleForm ζ (hO' H hH t ht).differentiableAt).symm
  refine AnalyticAt.congr ?_ h1
  obtain ⟨R, hR, hRO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hH₀ rfl))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall H₀ R).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF₁.mono (Set.prod_mono hRO subset_rfl))
  have hsub : Metric.ball H₀ R ⊆ O := Metric.ball_subset_closedBall.trans hRO
  refine AnalyticIntegral.analyticAt_integral (M := fun _ ↦ C) hR ?_ ?_ ?_ fun H hH ↦ ?_
  · exact (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦
      (hF₂ t (Set.uIoc_subset_uIcc ht)).mono hsub
  · exact (ae_restrict_mem measurableSet_uIoc).mono fun t ht H hH ↦
      hC (H, t) ⟨Metric.ball_subset_closedBall hH, Set.uIoc_subset_uIcc ht⟩
  · rw [Set.uIoc_of_le zero_le_one]
    exact integrable_const C
  · have h2 : ContinuousOn (fun t ↦ F H t) (Set.uIoc (0 : ℝ) 1) :=
      hF₁.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨hsub hH, Set.uIoc_subset_uIcc ht⟩
    exact h2.aestronglyMeasurable measurableSet_uIoc

/-- The function `eq:cauchy-constituent` reads the form where `Φ` reads it. -/
theorem cauchyConstituent_congr {Φ : Forms → ℂ} (ζ : Site n → ℝ) {P : Fin 4 → Site n → Prop}
    (hΦ : ∀ H H' : Forms, (∀ μ x, P μ x → H μ x = H' μ x) → Φ H = Φ H') {H H' : Forms}
    (h : ∀ μ x, P μ x → H μ x = H' μ x) : cauchyConstituent Φ ζ H = cauchyConstituent Φ ζ H' := by
  unfold cauchyConstituent
  have e : ∀ w : Site n → ℂ, Φ (scaleForm w H) = Φ (scaleForm w H') := fun w ↦
    hΦ _ _ fun μ x hx ↦ by rw [scaleForm_apply, scaleForm_apply, h μ x hx]
  simp only [e]

/-- The function `eq:cauchy-constituent` of a function which reads the form at the sites of `C` reads it there. -/
theorem cauchyConstituent_formP {S : SeqDom} {C : Set (Tor (ellT S.L S.mT))}
    {Φ : Form1 N (SequenceAverages.N0 S) → ℂ} (hΦ : ∀ X, Φ (formP C X) = Φ X)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (X : Form1 N (SequenceAverages.N0 S)) :
    cauchyConstituent Φ ζ (formP C X) = cauchyConstituent Φ ζ X := by
  unfold cauchyConstituent
  have e : ∀ w : Site (SequenceAverages.N0 S) → ℂ, Φ (scaleForm w (formP C X)) = Φ (scaleForm w X) := fun w ↦ by
    rw [← hΦ (scaleForm w X)]
    congr 1
    funext μ x
    by_cases hx : S.ef x ∈ C <;> simp [formP, hx]
  simp only [e]

/-- The function `eq:cauchy-constituent` vanishes if `ζ H` vanishes where `Φ` reads the form. -/
theorem cauchyConstituent_eq_zero {Φ : Forms → ℂ} {ζ : Site n → ℝ} {P : Fin 4 → Site n → Prop}
    (hΦ : ∀ H H' : Forms, (∀ μ x, P μ x → H μ x = H' μ x) → Φ H = Φ H') {H : Forms}
    (h : ∀ μ x, P μ x → ζ x = 0 ∨ H μ x = 0) : cauchyConstituent Φ ζ H = 0 := by
  unfold cauchyConstituent
  have e : ∀ (t : ℝ) (τ : ℂ), Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H) =
      Φ (scaleForm (fun _ ↦ (t : ℂ)) H) := fun t τ ↦ hΦ _ _ fun μ x hx ↦ by
    rw [scaleForm_apply, scaleForm_apply]
    rcases h μ x hx with h | h <;> simp [h]
  simp only [e, deriv_const, intervalIntegral.integral_zero]

/-- **The invariance** (`prop:cauchy-potentials`(v)): a linear map which acts at the sites, as `Ad_w`
does, and which carries `Φ` to `Φ'` carries the functions `eq:cauchy-constituent`. -/
theorem cauchyConstituent_gauge {Φ Φ' : Forms → ℂ} (ζ : Site n → ℝ) (T : Forms → Forms)
    (hT : ∀ (w : Site n → ℂ) (H : Forms), T (scaleForm w H) = scaleForm w (T H))
    (hΦ : ∀ H, Φ' (T H) = Φ H) (H : Forms) :
    cauchyConstituent Φ' ζ (T H) = cauchyConstituent Φ ζ H := by
  unfold cauchyConstituent
  simp only [← hT, hΦ]

end CoreLean.WilsonLoop

end
