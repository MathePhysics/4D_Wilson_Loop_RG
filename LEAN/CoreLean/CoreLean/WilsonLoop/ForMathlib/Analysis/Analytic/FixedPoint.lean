import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Analytic dependence of fixed points on parameters

Let `Φ : P × Z → Z` be a family of maps of a Banach space `Z`, depending on a parameter in a Banach
space `P`, and let `f : P → Z` pick a fixed point `f p` of `Φ (p, ·)` for every `p`.  If `Φ` is
analytic at `(p₀, f p₀)`, `f` is continuous at `p₀` and `1 - ∂_z Φ (p₀, f p₀)` is invertible, then
`f` is analytic at `p₀`: near `(p₀, f p₀)` the fixed points are the zeros of
`(p, z) ↦ z - Φ (p, z)`, which by the implicit function theorem (Mathlib's
`ContDiffAt.implicitFunction`, of class `C^ω`) form the graph of an analytic map.

The typical use is a family of contractions: if `Φ (p, ·)` is `K`-Lipschitz on a set `s` for every
`p` near `p₀`, with `K < 1`, and the fixed points lie in `s`, then `f` is continuous at `p₀`
(`continuousAt_of_isFixedPt_of_lipschitzOnWith`, which needs neither a linear structure nor
completeness), and if `f p₀` is an interior point of `s`, then `‖∂_z Φ (p₀, f p₀)‖ ≤ K < 1`.  The
fixed point of a family of contractions which depends analytically on a parameter is analytic in
the parameter (`analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`).

The partial derivative in the second variable of an analytic map of two variables is analytic in
both (`AnalyticAt.analyticAt_fderiv_right`).

## Main statements

* `continuousAt_of_isFixedPt_of_lipschitzOnWith`: fixed points of a family of contractions which is
  continuous in the parameter are continuous in the parameter.
* `analyticAt_of_isFixedPt`, `analyticAt_of_isFixedPt_of_norm_fderiv_lt_one`: analyticity of a
  continuous family of fixed points, from the implicit function theorem.
* `analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`: analyticity of the fixed points of an analytic
  family of contractions, at the parameters whose fixed point is interior.
* `AnalyticAt.analyticAt_fderiv_right`: partial derivatives of analytic maps are analytic.

## Implementation notes

The fixed points are given as a function `f`, with `Function.IsFixedPt (fun z ↦ Φ (p, z)) (f p)`,
rather than constructed: in applications the fixed point is usually defined first, by a
contraction argument on a set which need not be all of `Z`, with its own API.
-/

open Filter Function Metric Set

open scoped Topology NNReal ContDiff

section Continuity

variable {X Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Z]

/-- **Fixed points of contractions depend continuously on a parameter.**  Let `Φ (x, ·)` be
`K`-Lipschitz on `s` for every `x` near `x₀`, with `K < 1`, and let `f x ∈ s` be a fixed point of
`Φ (x, ·)` for every `x` near `x₀`.  If `x ↦ Φ (x, f x₀)` is continuous at `x₀`, then `f` is
continuous at `x₀`: `dist (f x) (f x₀) ≤ (1 - K)⁻¹ dist (Φ (x, f x₀)) (Φ (x₀, f x₀))`. -/
theorem continuousAt_of_isFixedPt_of_lipschitzOnWith {Φ : X × Z → Z} {f : X → Z} {s : Set Z}
    {K : ℝ≥0} {x₀ : X} (hK : K < 1) (hΦ : ContinuousAt (fun x ↦ Φ (x, f x₀)) x₀)
    (hlip : ∀ᶠ x in 𝓝 x₀, LipschitzOnWith K (fun z ↦ Φ (x, z)) s)
    (hfix : ∀ᶠ x in 𝓝 x₀, IsFixedPt (fun z ↦ Φ (x, z)) (f x)) (hs : ∀ᶠ x in 𝓝 x₀, f x ∈ s) :
    ContinuousAt f x₀ := by
  have hK' : (0 : ℝ) < 1 - K := sub_pos.2 (by exact_mod_cast hK)
  have hfix₀ : Φ (x₀, f x₀) = f x₀ := hfix.self_of_nhds
  have hs₀ : f x₀ ∈ s := hs.self_of_nhds
  have key : ∀ᶠ x in 𝓝 x₀,
      dist (f x) (f x₀) ≤ (1 - (K : ℝ))⁻¹ * dist (Φ (x, f x₀)) (f x₀) := by
    filter_upwards [hlip, hfix, hs] with x hlx hfx hsx
    rw [le_inv_mul_iff₀ hK']
    have h1 : dist (f x) (f x₀) ≤ K * dist (f x) (f x₀) + dist (Φ (x, f x₀)) (f x₀) := by
      calc dist (f x) (f x₀) = dist (Φ (x, f x)) (f x₀) := by rw [hfx.eq]
        _ ≤ dist (Φ (x, f x)) (Φ (x, f x₀)) + dist (Φ (x, f x₀)) (f x₀) := dist_triangle _ _ _
        _ ≤ K * dist (f x) (f x₀) + dist (Φ (x, f x₀)) (f x₀) := by
          gcongr
          exact hlx.dist_le_mul _ hsx _ hs₀
    linarith
  have hlim : Tendsto (fun x ↦ (1 - (K : ℝ))⁻¹ * dist (Φ (x, f x₀)) (f x₀)) (𝓝 x₀) (𝓝 0) := by
    have := ((hΦ.tendsto.dist (tendsto_const_nhds (x := f x₀))).const_mul (1 - (K : ℝ))⁻¹)
    simpa [hfix₀] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) key hlim)

end Continuity

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]

/-- **Partial derivatives of analytic maps are analytic**: if `f : P × Z → W` is analytic at
`(p₀, z₀)`, then `p ↦ ∂_z f (p, z₀)` is analytic at `p₀`.  Near `(p₀, z₀)` it is
`p ↦ D f (p, z₀) ∘ inr`, and `D f` is analytic there. -/
theorem AnalyticAt.analyticAt_fderiv_right {f : P × Z → W} {p₀ : P} {z₀ : Z}
    (hf : AnalyticAt 𝕜 f (p₀, z₀)) :
    AnalyticAt 𝕜 (fun p ↦ fderiv 𝕜 (fun z ↦ f (p, z)) z₀) p₀ := by
  have hpair : AnalyticAt 𝕜 (fun p : P ↦ (p, z₀)) p₀ := analyticAt_id.prod analyticAt_const
  have hD₁ : AnalyticAt 𝕜 (fderiv 𝕜 f ∘ fun p ↦ (p, z₀)) p₀ := hf.fderiv.comp_of_eq hpair rfl
  have hD : AnalyticAt 𝕜 (fun p ↦ (fderiv 𝕜 f (p, z₀)).comp (ContinuousLinearMap.inr 𝕜 P Z)) p₀ :=
    (((ContinuousLinearMap.compL 𝕜 Z (P × Z) W).flip
      (ContinuousLinearMap.inr 𝕜 P Z)).analyticAt _).comp hD₁
  refine hD.congr ?_
  have hev : ∀ᶠ p in 𝓝 p₀, DifferentiableAt 𝕜 f (p, z₀) :=
    hpair.continuousAt.eventually (hf.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
  filter_upwards [hev] with p hp
  exact (hp.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right p z₀)).fderiv.symm

/-- If `‖T‖ < 1`, then `1 - T` is invertible (the series of Neumann). -/
theorem ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one [CompleteSpace Z] {T : Z →L[𝕜] Z}
    (hT : ‖T‖ < 1) :
    (ContinuousLinearMap.id 𝕜 Z - T).IsInvertible := by
  let u := Units.oneSub T hT
  have h1 : (ContinuousLinearMap.id 𝕜 Z - T) * ↑u⁻¹ = 1 := by
    change (1 - T) * ↑u⁻¹ = 1
    rw [← Units.val_oneSub T hT, Units.mul_inv]
  have h2 : ↑u⁻¹ * (ContinuousLinearMap.id 𝕜 Z - T) = 1 := by
    change ↑u⁻¹ * (1 - T) = 1
    rw [← Units.val_oneSub T hT, Units.inv_mul]
  exact .of_inverse h1 h2

end NontriviallyNormedField

section Analytic

variable {𝕜 : Type*} [RCLike 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]

variable {Φ : P × Z → Z} {f : P → Z} {p₀ : P}

/-- **Analyticity of a continuous family of fixed points** (the analytic implicit function
theorem): if `f p` is a fixed point of `Φ (p, ·)` for `p` near `p₀`, `f` is continuous at `p₀`, `Φ`
is analytic at `(p₀, f p₀)` and `1 - ∂_z Φ (p₀, f p₀)` is invertible, then `f` is analytic at `p₀`.
Near `(p₀, f p₀)` the zeros of `(p, z) ↦ z - Φ (p, z)` are the graph of the implicit function,
which is analytic (`ContDiffAt.contDiffAt_implicitFunction` with `n = ω`). -/
theorem analyticAt_of_isFixedPt (hΦ : AnalyticAt 𝕜 Φ (p₀, f p₀))
    (hfix : ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p)) (hf : ContinuousAt f p₀)
    (hinv : (ContinuousLinearMap.id 𝕜 Z -
      (fderiv 𝕜 Φ (p₀, f p₀)).comp (ContinuousLinearMap.inr 𝕜 P Z)).IsInvertible) :
    AnalyticAt 𝕜 f p₀ := by
  set u : P × Z := (p₀, f p₀)
  set F : P × Z → Z := fun v ↦ v.2 - Φ v
  have hF : AnalyticAt 𝕜 F u := analyticAt_snd.sub hΦ
  have cdf : ContDiffAt 𝕜 ω F u := hF.contDiffAt
  have hFd : fderiv 𝕜 F u = ContinuousLinearMap.snd 𝕜 P Z - fderiv 𝕜 Φ u :=
    (hasFDerivAt_snd.sub hΦ.differentiableAt.hasFDerivAt).fderiv
  have if₂ : ((fderiv 𝕜 F u).comp (ContinuousLinearMap.inr 𝕜 P Z)).IsInvertible := by
    rwa [hFd, ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr]
  have hpn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := (cdf.contDiffAt_implicitFunction hpn if₂).analyticAt
  refine hψ.congr ?_
  have hFu : F u = 0 := sub_eq_zero.2 (hfix.self_of_nhds).symm
  have hgraph : Tendsto (fun p ↦ (p, f p)) (𝓝 p₀) (𝓝 u) :=
    (continuousAt_id.prodMk hf).tendsto
  filter_upwards [hgraph.eventually (cdf.eventually_apply_eq_iff_implicitFunction hpn if₂),
    hfix] with p hp hfp
  exact hp.1 (by rw [hFu]; exact sub_eq_zero.2 hfp.eq.symm)

/-- **Analyticity of a continuous family of fixed points**, with `‖∂_z Φ (p₀, f p₀)‖ < 1` in the
place of the invertibility of `1 - ∂_z Φ (p₀, f p₀)` (`analyticAt_of_isFixedPt`). -/
theorem analyticAt_of_isFixedPt_of_norm_fderiv_lt_one (hΦ : AnalyticAt 𝕜 Φ (p₀, f p₀))
    (hfix : ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p)) (hf : ContinuousAt f p₀)
    (hlt : ‖fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀)‖ < 1) :
    AnalyticAt 𝕜 f p₀ := by
  refine analyticAt_of_isFixedPt hΦ hfix hf ?_
  have e : fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀) =
      (fderiv 𝕜 Φ (p₀, f p₀)).comp (ContinuousLinearMap.inr 𝕜 P Z) :=
    (hΦ.differentiableAt.hasFDerivAt.comp (f p₀) (hasFDerivAt_prodMk_right p₀ (f p₀))).fderiv
  rw [← e]
  exact ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one hlt

/-- **The fixed points of an analytic family of contractions are analytic in the parameter.**  Let
`U` be open, and for `p ∈ U` let `Φ (p, ·)` be `K`-Lipschitz on `s`, with `K < 1`, with a fixed
point `f p` in the interior of `s`, at which `Φ` is analytic.  Then `f` is analytic on `U`: it is
continuous (`continuousAt_of_isFixedPt_of_lipschitzOnWith`), and at an interior point of `s`,
`‖∂_z Φ (p, f p)‖ ≤ K` (`analyticAt_of_isFixedPt_of_norm_fderiv_lt_one`). -/
theorem analyticOnNhd_of_isFixedPt_of_lipschitzOnWith {U : Set P} {s : Set Z} {K : ℝ≥0}
    (hU : IsOpen U) (hK : K < 1) (hΦ : ∀ p ∈ U, AnalyticAt 𝕜 Φ (p, f p))
    (hfix : ∀ p ∈ U, IsFixedPt (fun z ↦ Φ (p, z)) (f p))
    (hlip : ∀ p ∈ U, LipschitzOnWith K (fun z ↦ Φ (p, z)) s) (hs : ∀ p ∈ U, f p ∈ interior s) :
    AnalyticOnNhd 𝕜 f U := by
  intro p₀ hp₀
  have hU' : ∀ᶠ p in 𝓝 p₀, p ∈ U := hU.mem_nhds hp₀
  have hcont : ContinuousAt f p₀ := by
    refine continuousAt_of_isFixedPt_of_lipschitzOnWith (s := s) hK ?_ (hU'.mono hlip)
      (hU'.mono hfix) (hU'.mono fun p hp ↦ interior_subset (hs p hp))
    have hpair : ContinuousAt (fun p ↦ (p, f p₀)) p₀ := continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (g := Φ) (hΦ p₀ hp₀).continuousAt hpair
  refine analyticAt_of_isFixedPt_of_norm_fderiv_lt_one (hΦ p₀ hp₀) (hU'.mono hfix) hcont ?_
  have hd : HasFDerivAt (fun z ↦ Φ (p₀, z)) (fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀)) (f p₀) :=
    ((hΦ p₀ hp₀).differentiableAt.comp (f p₀)
      (differentiableAt_const p₀ |>.prodMk differentiableAt_id)).hasFDerivAt
  exact (hd.le_of_lipschitzOn (mem_interior_iff_mem_nhds.1 (hs p₀ hp₀)) (hlip p₀ hp₀)).trans_lt
    (by exact_mod_cast hK)

end Analytic
