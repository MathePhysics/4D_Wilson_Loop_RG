module

public import CoreLean.WilsonLoop.Core.CellEnergyOrigin
public import CoreLean.WilsonLoop.Core.SecondOrder
public import CoreLean.WilsonLoop.Core.SmoothPairSpace

/-!
# The terms in the chart of the pairs near the trivial one

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The third order" and "The quadratic part": a term of a regular family is a function `f(A, J)` of a field `A` and a second entry `J` with values in `𝔤^c` by the pair `(e^{iaA}, J)`. Here the second entry is a variable of its own, not the current of the configuration. The first derivative of `f` at zero vanishes, the second derivative is bounded by Cauchy's estimate, and it vanishes at the pairs `(∂λ, 0)`.

* `nearPair`, `nearChart`: the pair of a field and a second entry, and the chart.
* `RegularFamily.IsRegular.analyticAt_nearChart_term`, `RegularFamily.IsRegular.fderiv_nearChart_term_eq_zero`.
* `RegularFamily.IsRegular.norm_secondForm_nearChart_le`: the bound of the second derivative.
* `RegularFamily.IsRegular.secondForm_nearChart_gradient`: the Ward identity.
-/

@[expose] public section

open Finset Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField _root_.CoreLean.GaugeGroup

/-- **The second derivative along a complex line** of a function which is holomorphic at zero. -/
theorem iteratedDeriv_two_complexLine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → ℂ} (h : AnalyticAt ℂ φ 0) (v : V) : iteratedDeriv 2 (fun s : ℂ ↦ φ (s • v)) 0 = iteratedFDeriv ℂ 2 φ 0 ![v, v] := by
  have hl : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ z • v) v z := fun z ↦ by simpa using (hasDerivAt_id z).smul_const v
  have ht : Tendsto (fun z : ℂ ↦ z • v) (𝓝 0) (𝓝 0) := (hl 0).continuousAt.tendsto.trans (by rw [zero_smul])
  have h1 : deriv (fun s : ℂ ↦ φ (s • v)) =ᶠ[𝓝 0] fun z ↦ fderiv ℂ φ (z • v) v := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z (hl z)).deriv
  have h3 : HasDerivAt (fun z : ℂ ↦ fderiv ℂ φ (z • v)) (fderiv ℂ (fderiv ℂ φ) 0 v) 0 :=
    h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hl 0) (zero_smul ℂ v).symm
  have h7 : HasDerivAt (fun z : ℂ ↦ fderiv ℂ φ (z • v) v) (fderiv ℂ (fderiv ℂ φ) 0 v v) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h3)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (h1.deriv_eq.trans h7.deriv).trans (iteratedFDeriv_two_apply φ 0 ![v, v]).symm

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pair `(e^{iaA}, J)`** on the bonds of `X`. -/
def nearPair (a : ℂ) (X : Finset (Site n)) (A J : Form1 N n) : PairOn N X :=
  ⟨fun b ↦ expU ((Complex.I * a) • A b.1.1 b.1.2), fun b ↦ J b.1.1 b.1.2⟩

/-- The gradient `∂λ` at the trivial configuration. -/
def flatGradient (a : ℂ) (l : Form0 N n) : Form1 N n := fun μ x ↦ a⁻¹ • (l (x + unit n μ) - l x)

/-- The pairs of a field and a second entry with values in `𝔤^c`. -/
abbrev NearForms (n : ℕ) (hG : G.LieInput) := (Fin 4 × Site n) ⊕ (Fin 4 × Site n) → G.lieCSubmodule hG

/-- **The chart** `(A, J) ↦ (e^{iaA}, J)` of the pairs near the trivial one. -/
def nearChart (hG : G.LieInput) (a : ℂ) (X : Finset (Site n)) (v : NearForms n hG) : PairOn N X :=
  nearPair a X (fun μ x ↦ v (.inl (μ, x))) fun μ x ↦ v (.inr (μ, x))

/-- A field and a second entry as a point of the chart, by the projection onto `𝔤^c`. -/
def toNearForms (hG : G.LieInput) : (Form1 N n × Form1 N n) →L[ℂ] NearForms n hG :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P i ↦ lieCProj hG (Sum.elim (fun b ↦ P.1 b.1 b.2) (fun b ↦ P.2 b.1 b.2) i)
      map_add' := fun P Q ↦ by funext i; rcases i with b | b <;> simp
      map_smul' := fun c P ↦ by funext i; rcases i with b | b <;> simp }

theorem toNearForms_inl (hG : G.LieInput) {P : Form1 N n × Form1 N n} {b : Fin 4 × Site n} (h : P.1 b.1 b.2 ∈ G.lieC) : (toNearForms hG P (.inl b) : Mat) = P.1 b.1 b.2 := lieCProj_coe hG h

theorem toNearForms_inr (hG : G.LieInput) {P : Form1 N n × Form1 N n} {b : Fin 4 × Site n} (h : P.2 b.1 b.2 ∈ G.lieC) : (toNearForms hG P (.inr b) : Mat) = P.2 b.1 b.2 := lieCProj_coe hG h

/-- The chart at a field and a second entry with values in `𝔤^c` on the bonds of `X`. -/
theorem nearChart_toNearForms (hG : G.LieInput) (a : ℂ) {X : Finset (Site n)} {P : Form1 N n × Form1 N n} (h₁ : ∀ b ∈ bondsIn X, P.1 b.1 b.2 ∈ G.lieC) (h₂ : ∀ b ∈ bondsIn X, P.2 b.1 b.2 ∈ G.lieC) : nearChart hG a X (toNearForms hG P) = nearPair a X P.1 P.2 := by
  unfold nearChart nearPair
  congr 1 <;> funext b
  · exact congrArg (fun M ↦ expU ((Complex.I * a) • M)) (toNearForms_inl hG (b := b.1) (h₁ _ b.2))
  · exact toNearForms_inr hG (b := b.1) (h₂ _ b.2)

theorem nearChart_zero (hG : G.LieInput) (a : ℂ) (X : Finset (Site n)) : nearChart hG a X 0 = .trivial := by
  unfold nearChart nearPair PairOn.trivial
  congr 1 <;> funext b
  refine Units.ext ?_
  simp

theorem differentiable_nearChart (hG : G.LieInput) (a : ℂ) (X : Finset (Site n)) : Differentiable ℂ (PairOn.toAmbient ∘ nearChart hG a X) := by
  have he : Differentiable ℂ (NormedSpace.exp : Mat → Mat) := fun M ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) M).differentiableAt
  have hc : ∀ i : (Fin 4 × Site n) ⊕ (Fin 4 × Site n), Differentiable ℂ fun v : NearForms n hG ↦ (v i : Mat) := fun i ↦
    ((G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Fin 4 × Site n) ⊕ (Fin 4 × Site n) ↦ G.lieCSubmodule hG) i)).differentiable
  refine Differentiable.prodMk (differentiable_pi.2 fun b ↦ ?_) (differentiable_pi.2 fun b ↦ hc _)
  exact he.comp ((hc (.inl b.1)).const_smul (Complex.I * a))

theorem nearChart_memComplexified (hG : G.LieInput) (a : ℂ) (X : Finset (Site n)) (v : NearForms n hG) : (nearChart hG a X v).MemComplexified G := fun b ↦ by
  refine ⟨?_, (v (.inr b.1)).2⟩
  have h := expMul_mem_complexified (a := a) hG (W := 1) (fun _ _ ↦ G.complexified.one_mem) (A := fun μ x ↦ (v (.inl (μ, x)) : Mat)) (fun μ x ↦ (v (.inl (μ, x))).2) b.1.1 b.1.2
  change expU _ ∈ G.complexified
  simpa only [expMul, Pi.one_apply, mul_one] using h

/-- The chart is equivariant for the constant gauge transformations with values in `G`. -/
theorem nearChart_adField (hG : G.LieInput) (a : ℂ) (X : Finset (Site n)) (w : G.carrier) (v : (Fin 4 × Site n) ⊕ (Fin 4 × Site n) → LieSpace hG) :
    nearChart hG a X (realField hG _ (adField hG _ w v)) = (nearChart hG a X (realField hG _ v)).gauge fun _ ↦ w := by
  unfold nearChart nearPair PairOn.gauge
  congr 1 <;> funext b
  refine Eq.trans ?_ (expU_conj (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) _).symm
  rw [Ad_smul]
  rfl

namespace RegularFamily.IsRegular

variable {π c : CubeGrid n} {E : RegularFamily N π c} {D : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G D E₀ κ) {hG : G.LieInput} {a : ℂ} {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
  (hD : ∀ᶠ v in 𝓝 (0 : NearForms n hG), nearChart hG a (π.unionSites X) v ∈ D X)

include hE hX hz

/-- A term in the chart is holomorphic where the pairs lie in its domain. -/
theorem differentiableOn_nearChart_term {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} {φ : V → NearForms n hG} (hφ : DifferentiableOn ℂ φ U) (hU : ∀ v ∈ U, nearChart hG a (π.unionSites X) (φ v) ∈ D X) : DifferentiableOn ℂ (fun v ↦ E X (nearChart hG a (π.unionSites X) (φ v)) z) U :=
  (hE.holomorphicNear X hX z hz).holomorphicOn.differentiableOn_comp (φ := fun v ↦ nearChart hG a (π.unionSites X) (φ v)) (Differentiable.comp_differentiableOn (g := PairOn.toAmbient ∘ nearChart hG a (π.unionSites X)) (differentiable_nearChart hG a _) hφ) fun v hv ↦ ⟨hU v hv, nearChart_memComplexified hG a _ _⟩

include hD in

theorem analyticAt_nearChart_term : AnalyticAt ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 := by
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1 hD
  exact (hE.differentiableOn_nearChart_term hX hz (φ := id) differentiableOn_id hU).analyticAt_of_finiteDimensional (hUo.mem_nhds hU0)

include hD in
/-- **The first derivative at zero vanishes**: it is invariant under the constant gauge transformations, and `𝔤` is simple. -/
theorem fderiv_nearChart_term_eq_zero (hsimple : G.IsSimple) : fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 = 0 := by
  refine fderiv_eq_zero_of_adInvariant hsimple (hE.analyticAt_nearChart_term hX hz hD).differentiableAt fun w ↦ ?_
  have ht : Tendsto (realField hG ((Fin 4 × Site n) ⊕ (Fin 4 × Site n))) (𝓝 0) (𝓝 0) := (realField hG _).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually hD] with v hv
  rw [nearChart_adField]
  exact hE.gauge_invariant X hX z hz _ hv _ fun _ ↦ w.2

include hD in
/-- **The bound of the second derivative** by Cauchy's estimate: if the pairs of `sv` lie in the domain of the term for `|s| < r`, then `|D²f(0)[v, v]| ≤ 8 E₀ e^{-κd(X)} / r²`. -/
theorem norm_secondForm_nearChart_le {v : NearForms n hG} {r : ℝ} (hr : 0 < r) (hv : ∀ s ∈ ball (0 : ℂ) r, nearChart hG a (π.unionSites X) (s • v) ∈ D X) :
    ‖iteratedFDeriv ℂ 2 (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 ![v, v]‖ ≤ 8 * (E₀ * Real.exp (-κ * π.linSize X)) / r ^ 2 := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ E X (nearChart hG a (π.unionSites X) (s • v)) z) (ball 0 r) :=
    hE.differentiableOn_nearChart_term hX hz (φ := fun s : ℂ ↦ s • v) (differentiableOn_id.smul_const v) hv
  have h2 : iteratedDeriv 2 (fun s : ℂ ↦ E X (nearChart hG a (π.unionSites X) (s • v)) z) 0 = iteratedFDeriv ℂ 2 (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 ![v, v] :=
    iteratedDeriv_two_complexLine (hE.analyticAt_nearChart_term hX hz hD) v
  have hs : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith only [hr])
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (half_pos hr) (h1.diffContOnCl_ball hs) (fun s hs' ↦ hE.norm_le X hX z hz _ (hv s (hs (sphere_subset_closedBall hs'))))
  rw [h2] at h3
  refine h3.trans_eq ?_
  rw [Nat.factorial_two]
  push_cast
  field_simp
  ring

/-- **The second derivative does not change if a gradient is subtracted from the field**, at a field `A` and a gauge function `l` with values in `𝔤`: the transform of the pair of `t(A, J)` by `e^{itl}` has the tangent `(A - ∂l, J)`. -/
theorem secondForm_nearChart_sub_gradient [CompactSpace G.carrier] {a : ℝ} (ha : a ≠ 0) (hD : ∀ᶠ v in 𝓝 (0 : NearForms n hG), nearChart hG (a : ℂ) (π.unionSites X) v ∈ D X) (hsimple : G.IsSimple) {A J : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) (hJ : ∀ μ x, J μ x ∈ G.lieC) {l : Form0 N n} (hl : ∀ x, l x ∈ G.lie) :
    iteratedFDeriv ℂ 2 (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z) 0 ![toNearForms hG (A - flatGradient (a : ℂ) l, J), toNearForms hG (A - flatGradient (a : ℂ) l, J)] =
      iteratedFDeriv ℂ 2 (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z) 0 ![toNearForms hG (A, J), toNearForms hG (A, J)] := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hI := Complex.I_ne_zero
  obtain ⟨r, hr0, hr4, hlog⟩ := RelativeAverage.log_mem_lie G G.isClosed_mats
  have hexp : ∀ Z : Mat, HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • Z)) Z 0 := fun Z ↦ by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) Z (0 : ℂ)
  -- the transform of `e^{iazA}` by `e^{izl}`
  obtain ⟨W, hW⟩ : ∃ W : Fin 4 → Site n → ℂ → Mat, W = fun μ x s ↦ NormedSpace.exp (s • (Complex.I • l x)) * NormedSpace.exp (s • ((Complex.I * a) • A μ x)) * NormedSpace.exp (s • -(Complex.I • l (x + unit n μ))) := ⟨_, rfl⟩
  have hW0 : ∀ μ x, W μ x 0 = 1 := fun μ x ↦ by simp [hW]
  have hWd : ∀ μ x, HasDerivAt (W μ x) (Complex.I • l x + (Complex.I * a) • A μ x - Complex.I • l (x + unit n μ)) 0 := fun μ x ↦ by
    have h1 := ((hexp (Complex.I • l x)).mul (hexp ((Complex.I * a) • A μ x))).mul (hexp (-(Complex.I • l (x + unit n μ))))
    rw [hW]
    refine HasDerivAt.congr_deriv (f := fun s : ℂ ↦ NormedSpace.exp (s • (Complex.I • l x)) * NormedSpace.exp (s • ((Complex.I * a) • A μ x)) * NormedSpace.exp (s • -(Complex.I • l (x + unit n μ)))) h1 ?_
    simp [sub_eq_add_neg]
  have hWG : ∀ (t : ℝ) μ x, ∃ g ∈ G.carrier, (g : Mat) = W μ x t ∧ g = expU (Complex.I • ((t : ℂ) • l x)) * expU ((Complex.I * a) • ((t : ℂ) • A μ x)) * (expU (Complex.I • ((t : ℂ) • l (x + unit n μ))))⁻¹ := fun t μ x ↦ by
    have h1 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl x) t)
    have h2 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl (x + unit n μ)) t)
    have h3 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a * t))
    have e : expU (Complex.I • (((a * t : ℝ) : ℂ) • A μ x)) = expU ((Complex.I * a) • ((t : ℂ) • A μ x)) := by
      congr 1
      rw [smul_smul, smul_smul]
      push_cast
      ring_nf
    rw [e] at h3
    refine ⟨_, G.carrier.mul_mem (G.carrier.mul_mem h1 h3) (G.carrier.inv_mem h2), ?_, rfl⟩
    rw [hW]
    simp only [Units.val_mul, expU_val, RetainedWard.expU_inv_val]
    rw [smul_comm Complex.I (t : ℂ) (l x), smul_comm Complex.I (t : ℂ) (l _), smul_comm (Complex.I * (a : ℂ)) (t : ℂ), ← smul_neg]
  have hof : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  obtain ⟨B, hB⟩ : ∃ B : ℝ → Form1 N n, B = fun (t : ℝ) μ x ↦ (a : ℂ)⁻¹ • ((1 / Complex.I) • LogM (W μ x t)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → Form1 N n, K = fun (t : ℝ) μ x ↦ Ad (expU (Complex.I • ((t : ℂ) • l x))) ((t : ℂ) • J μ x) := ⟨_, rfl⟩
  have hBt : ∀ μ x, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • B t μ x) (𝓝[≠] 0) (𝓝 ((A - flatGradient (a : ℂ) l) μ x)) := fun μ x ↦ by
    have hL : HasFDerivAt (LogM (N := N)) (ContinuousLinearMap.id ℂ Mat) (W μ x 0) := by
      rw [hW0]
      exact RelativeAverage.hasFDerivAt_LogM_one
    have hd := (((hL.comp_hasDerivAt (0 : ℂ) (hWd μ x)).const_smul (1 / Complex.I)).const_smul (a : ℂ)⁻¹)
    have ht := tendsto_tangent_of_hasDerivAt hd (by
      simp only [Pi.smul_apply, Function.comp_apply]
      rw [hW0, LogM_one, smul_zero, smul_zero])
    have e : (A - flatGradient (a : ℂ) l) μ x = (a : ℂ)⁻¹ • ((1 / Complex.I) • (Complex.I • l x + (Complex.I * a) • A μ x - Complex.I • l (x + unit n μ))) := by
      show A μ x - (a : ℂ)⁻¹ • (l (x + unit n μ) - l x) = _
      match_scalars <;> field_simp
    rw [e, hB]
    exact ht
  have hKt : ∀ μ x, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • K t μ x) (𝓝[≠] 0) (𝓝 (J μ x)) := fun μ x ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ Ad (expU (Complex.I • ((t : ℂ) • l x))) (J μ x)) (𝓝[≠] 0) (𝓝 (J μ x)) := by
      have h2 := (analyticAt_Ad_expU (J μ x) (0 : Mat)).continuousAt.tendsto
      have h3 : Ad (expU (0 : Mat)) (J μ x) = J μ x := by simp [Ad]
      rw [h3] at h2
      refine h2.comp ?_
      have h4 : Continuous fun s : ℂ ↦ Complex.I • (s • l x) := by fun_prop
      exact (h4.tendsto' 0 0 (by simp)).comp hof
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hK]
    simp only [Ad_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_smul]
  refine iteratedFDeriv_two_eq_of_curves (hE.analyticAt_nearChart_term hX hz hD) (hE.fderiv_nearChart_term_eq_zero hX hz hD hsimple) (U := fun t : ℝ ↦ (t : ℂ) • toNearForms hG (A, J)) (V := fun t ↦ toNearForms hG (B t, K t)) ?_ ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_smul]
  · have h1 : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ • B t, (t : ℂ)⁻¹ • K t)) (𝓝[≠] 0) (𝓝 (A - flatGradient (a : ℂ) l, J)) :=
      Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ hBt μ x) (tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ hKt μ x)
    refine (((toNearForms hG).continuous.tendsto _).comp h1).congr fun t ↦ ?_
    exact map_smul (toNearForms hG) (t : ℂ)⁻¹ (B t, K t)
  · have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ μ x, ‖W μ x t - 1‖ < r := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
      have h1 := (hWd μ x).continuousAt.tendsto.comp hof
      rw [hW0] at h1
      filter_upwards [h1.eventually (Metric.ball_mem_nhds _ hr0)] with t ht
      rwa [← dist_eq_norm]
    have hsm : Tendsto (fun t : ℝ ↦ (t : ℂ) • toNearForms hG (A, J)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Continuous fun s : ℂ ↦ s • toNearForms hG (A, J) := by fun_prop
      exact (h1.tendsto' 0 0 (zero_smul _ _)).comp hof
    filter_upwards [hnear, hsm.eventually hD] with t hn hs
    have hu : ∀ x, expU (Complex.I • ((t : ℂ) • l x)) ∈ G.carrier := fun x ↦ RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl x) t)
    have hBl : ∀ μ x, B t μ x ∈ G.lie := fun μ x ↦ by
      obtain ⟨g, hg, hgW, -⟩ := hWG t μ x
      rw [hB, show (a : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      refine G.smul_mem_lie ?_ _
      rw [← hgW]
      exact (hlog g hg r (by rw [hgW]; exact (hn μ x).le) le_rfl).1
    have hKl : ∀ μ x, K t μ x ∈ G.lieC := fun μ x ↦ by
      rw [hK]
      exact Ad_mem_lieC_of_mem (hu x) ((G.lieCSubmodule hG).smul_mem _ (hJ μ x))
    have e1 : nearChart hG (a : ℂ) (π.unionSites X) (toNearForms hG (B t, K t)) = (nearChart hG (a : ℂ) (π.unionSites X) ((t : ℂ) • toNearForms hG (A, J))).gauge fun x ↦ expU (Complex.I • ((t : ℂ) • l x)) := by
      rw [← map_smul, nearChart_toNearForms hG _ (fun b _ ↦ G.lie_subset_lieC (hBl b.1 b.2)) (fun b _ ↦ hKl b.1 b.2), nearChart_toNearForms hG _ (fun b _ ↦ (G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hA b.1 b.2))) (fun b _ ↦ (G.lieCSubmodule hG).smul_mem _ (hJ b.1 b.2))]
      unfold nearPair PairOn.gauge
      congr 1 <;> funext b
      · obtain ⟨g, hg, hgW, hge⟩ := hWG t b.1.1 b.1.2
        refine Eq.trans (Units.ext ?_) hge
        rw [expU_val, hgW, hB]
        simp only [smul_smul]
        rw [show Complex.I * (a : ℂ) * ((a : ℂ)⁻¹ * (1 / Complex.I)) = 1 by field_simp, one_smul]
        exact exp_LogM ((hn b.1.1 b.1.2).trans_le (hr4.trans (by norm_num)))
      · rw [hK]
        rfl
    rw [e1]
    exact hE.gauge_invariant X hX z hz _ hs _ hu

/-- **The Ward identity**: the second derivative of a term vanishes at the pairs `(∂l, 0)`, for the functions `l` with values in `𝔤^c`. -/
theorem secondForm_nearChart_gradient [CompactSpace G.carrier] {a : ℝ} (ha : a ≠ 0) (hD : ∀ᶠ v in 𝓝 (0 : NearForms n hG), nearChart hG (a : ℂ) (π.unionSites X) v ∈ D X) (hsimple : G.IsSimple) {A J : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lieC) (hJ : ∀ μ x, J μ x ∈ G.lieC) {l : Form0 N n} (hl : ∀ x, l x ∈ G.lieC) :
    fderiv ℂ (fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG (flatGradient (a : ℂ) l, 0)) (toNearForms hG (A, J)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f, f = fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z := ⟨_, rfl⟩
  have han := hE.analyticAt_nearChart_term hX hz hD
  have hsym : ∀ u v, fderiv ℂ (fderiv ℂ f) 0 u v = fderiv ℂ (fderiv ℂ f) 0 v u := by
    rw [hf]
    exact (han.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have hr : ∀ (l' : Form0 N n) (A' J' : Form1 N n), (∀ x, l' x ∈ G.lie) → (∀ μ x, A' μ x ∈ G.lie) → (∀ μ x, J' μ x ∈ G.lieC) →
      fderiv ℂ (fderiv ℂ f) 0 (toNearForms hG (flatGradient (a : ℂ) l', 0)) (toNearForms hG (A', J')) = 0 := fun l' A' J' hl' hA' hJ' ↦ by
    have h1 := hE.secondForm_nearChart_sub_gradient hX hz ha hD hsimple hA' hJ' hl'
    have h2 := hE.secondForm_nearChart_sub_gradient hX hz ha hD hsimple hA' hJ' (l := -l') fun x ↦ by simpa using G.smul_mem_lie (hl' x) (-1)
    rw [← hf, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h1 h2
    have e1 : ((A' - flatGradient (a : ℂ) l', J') : Form1 N n × Form1 N n) = (A', J') - (flatGradient (a : ℂ) l', 0) := by simp
    have e2 : ((A' - flatGradient (a : ℂ) (-l'), J') : Form1 N n × Form1 N n) = (A', J') + (flatGradient (a : ℂ) l', 0) := by
      refine Prod.ext ?_ (by simp)
      funext μ x
      simp only [flatGradient, Pi.neg_apply, Prod.fst_add, Pi.sub_apply, Pi.add_apply]
      match_scalars <;> ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, _root_.sub_apply, _root_.add_apply] at h1 h2
    have h3 := hsym (toNearForms hG (flatGradient (a : ℂ) l', 0)) (toNearForms hG (A', J'))
    linear_combination (1 / 4 : ℂ) * h2 - (1 / 4 : ℂ) * h1 + (1 / 2 : ℂ) * h3
  rw [← hf]
  choose l₁ hl₁ l₂ hl₂ hll using hl
  choose A₁ hA₁ A₂ hA₂ hAA using hA
  have e1 : ((flatGradient (a : ℂ) l, 0) : Form1 N n × Form1 N n) = (flatGradient (a : ℂ) l₁, 0) + Complex.I • (flatGradient (a : ℂ) l₂, 0) := by
    refine Prod.ext ?_ (by simp)
    funext μ x
    simp only [flatGradient, hll, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    match_scalars <;> ring
  have e2 : ((A, J) : Form1 N n × Form1 N n) = (A₁, J) + Complex.I • (A₂, 0) := by
    refine Prod.ext ?_ (by simp)
    funext μ x
    simp only [hAA, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
  have h0 : ∀ μ x, (0 : Form1 N n) μ x ∈ G.lieC := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
  rw [e1, e2]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hr _ _ _ hl₁ hA₁ hJ, hr _ _ _ hl₁ hA₂ h0, hr _ _ _ hl₂ hA₁ hJ, hr _ _ _ hl₂ hA₂ h0, smul_zero, add_zero]

end RegularFamily.IsRegular

end CoreLean.WilsonLoop

end
