module

public import CoreLean.WilsonLoop.Core.TreatedMeasure
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.PiNormSq
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The mass `m_X` of the measure of a treated component

The bounds of the integral over a treated component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`, `lem:component-cost`) keep a half of
the weights of the outer variables, which make the integral over them finite.  The mass `m_X` is the
mass of the measure of the variables `(B', (B_j), (A'_j))` in `μ_X`, multiplied by
`exp(-(1/8) γ₀ ∑_j ∑_b tr A'_j(b)²)`.  This file defines it, bounds it factor by factor, and proves
the integral bound of `prop:lumped-real` from a bound of the exponent.

## Main definitions

* `Label.IsSmallOld.outerNormSq`: `∑_j ∑_b tr A'_j(b)²`.
* `Label.IsSmallOld.treatedMass`: **the mass `m_X`**.

## Main statements

* `Label.IsSmallOld.treatedMass_eq`: `m_X` is the product of the masses of the box, of the stages,
  and of the Gaussian integrals of the outer variables.
* `Label.stageVariableMeasure_univ_le_one`: a stage has at most the mass one if `δ'_j ≤ 1/2`.
* `Label.lintegral_exp_cplVariableMeasure_le`: the integral of an outer variable is at most
  `(8π/γ₀)^{𝖽 #𝖡^out/2}`.
* `Label.IsSmallOld.treatedMass_le`: the three bounds together.
* `Label.IsSmallOld.lintegral_exp_re_treatedMeasure_le`: **the integral of `prop:lumped-real`**.

## Implementation notes

* **`γ₀`** is the number of `thm:unit-lattice`(i) in the Core.  Here it is an argument.
* **The trace.**  The trace of the Core is normalised, and `tr A² = |A|²` is the square of the norm
  of `LieSpace` (`Label.IsSmallOld.outerNormSq_eq_sum_ntr`), with respect to which the Lebesgue
  measure of `𝔤` is normalised.
* **Lower integrals.**  The integrands are positive and `m_X` is an element of `[0, ∞]`, so that the
  integral bound needs neither measurability of the exponent nor integrability.
* **The box** has at most the mass one (`Label.IsSmallOld.boxVariableMeasure_univ_le_one`), where
  the Core has `C^{𝖽 #𝐁₀}`: its measure is a restriction of a product of Haar measures.

## References

* Core, `def:component-measure`, `prop:lumped-real` ("The integral"), `lem:component-cost`
  ("The mass `m_X`").
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

namespace Label

/-! ### The masses of the factors -/

section Stage

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {j : ℕ} {hj : j < n}

/-- **The coordinates of a stage have at most the mass one** (Core, `lem:component-cost`, "The mass
`m_X`") if `δ'_j ≤ 1/2`: the Jacobian `g_j^{𝖽 #D*_j}` changes the coordinates to `g_j B_j`, and the
ball `‖Y‖ < δ'_j` of `𝔤` has at most the volume one. -/
theorem stageVariableMeasure_univ_le_one (hg : 0 < 𝔫.g j) (hδ : P.δ' j ≤ 1 / 2) :
    ℓ.stageVariableMeasure P X 𝔫 j hj Set.univ ≤ 1 := by
  rw [stageVariableMeasure_univ hg]
  exact pow_le_one₀ zero_le ((measure_mono (LieSpace.opBall_subset_ball _)).trans
    (InnerProductSpace.volume_ball_le_one 0 hδ))

/-- **The Gaussian integral of an outer variable** (Core, `lem:component-cost`, "The mass `m_X`"):
the measure `χ^{(j)}_cpl ν^{(j)}_X` is at most the Lebesgue measure, so that
`∫ exp(-(1/8) γ₀ ∑_b tr A'_j(b)²) χ^{(j)}_cpl dν^{(j)}_X ≤ (8π/γ₀)^{𝖽 #𝖡^out/2}`. -/
theorem lintegral_exp_cplVariableMeasure_le {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (t : ℝ≥0∞) :
    ∫⁻ A, ENNReal.ofReal (Real.exp (-(γ₀ / 8) * ∑ b, ‖A b‖ ^ 2))
        ∂ℓ.cplVariableMeasure X 𝔫 j hj t ≤
      ENNReal.ofReal (√(8 * Real.pi / γ₀) ^
        (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) * #(ℓ.componentOuterBonds X j hj))) := by
  refine (lintegral_mono' (cplVariableMeasure_le t) le_rfl).trans_eq ?_
  rw [GaussianFourier.lintegral_ofReal_rexp_neg_mul_sum_sq_norm (by positivity), Fintype.card_coe]
  congr 3
  field_simp

end Stage

namespace IsSmallOld

variable [CompactSpace G.carrier] {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (t : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4))

/-! ### The mass `m_X` -/

variable {hX hL 𝔫 R} in
/-- **`∑_j ∑_b tr A'_j(b)²`** (Core, `prop:lumped-real`), the sum over the stages `h ≤ j < n` and
the bonds of `𝖡^out_{Z_{j+1} ∩ X}`, for the outer variables of the integral of a component. -/
def outerNormSq (f : hX.FluctVariables hL 𝔫 R) : ℝ :=
  ∑ m, ∑ b, ‖f.2.2 m b‖ ^ 2

omit [CompactSpace G.carrier] in
variable {hX hL 𝔫 R} in
/-- The square of the norm of `𝔤` is the normalised trace `tr A²` of the Core. -/
theorem outerNormSq_eq_sum_ntr (f : hX.FluctVariables hL 𝔫 R) :
    outerNormSq f =
      ∑ m, ∑ b, (ntr (LieSpace.val (f.2.2 m b) * LieSpace.val (f.2.2 m b))).re := by
  simp_rw [outerNormSq, ← LieSpace.inner_eq_re_ntr, real_inner_self_eq_norm_sq]

/-- **The mass `m_X`** (Core, `prop:lumped-real`): the mass of the measure of the variables
`(B', (B_j), (A'_j))` in `μ^r_X`, multiplied by `exp(-(1/8) γ₀ ∑_j ∑_b tr A'_j(b)²)`. -/
def treatedMass (γ₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ f, ENNReal.ofReal (Real.exp (-(γ₀ / 8) * outerNormSq f)) ∂hX.fluctVariableMeasure hL 𝔫 t R

/-- **The mass `m_X` is the product of the masses of its factors** (Core, `lem:component-cost`, "The
mass `m_X`"): those of the box and of the stages, and the Gaussian integrals of the outer
variables. -/
theorem treatedMass_eq (γ₀ : ℝ) :
    hX.treatedMass hL 𝔫 t R γ₀ =
      hX.boxVariableMeasure hL 𝔫.cubeTest.hG R Set.univ *
        ((∏ m : Fin P.depth, ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
            (hX.isActive.oldOrder_add_lt m.2) Set.univ) *
          ∏ m : Fin P.depth, ∫⁻ A, ENNReal.ofReal (Real.exp (-(γ₀ / 8) * ∑ b, ‖A b‖ ^ 2))
            ∂ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
              (t (P.oldOrder n + m))) := by
  have h (A : ∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m)
      (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) :
      ENNReal.ofReal (Real.exp (-(γ₀ / 8) * ∑ m, ∑ b, ‖A m b‖ ^ 2)) =
        ∏ m, ENNReal.ofReal (Real.exp (-(γ₀ / 8) * ∑ b, ‖A m b‖ ^ 2)) := by
    rw [mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hm (m : Fin P.depth) : Measurable fun A : ℓ.componentOuterBonds X (P.oldOrder n + m)
      (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG ↦
        ENNReal.ofReal (Real.exp (-(γ₀ / 8) * ∑ b, ‖A b‖ ^ 2)) := by fun_prop
  have hm' := Finset.measurable_fun_prod univ fun m _ ↦ (hm m).comp (measurable_pi_apply m)
  rw [← lintegral_fintype_prod_eq_prod hm, ← Measure.pi_univ, treatedMass, fluctVariableMeasure]
  simp_rw [outerNormSq, h]
  have h₁ := lintegral_prod_mul (μ := hX.boxVariableMeasure hL 𝔫.cubeTest.hG R)
    (ν := (Measure.pi fun m : Fin P.depth ↦ ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2)).prod
      (Measure.pi fun m : Fin P.depth ↦ ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) (t (P.oldOrder n + m)))) (f := fun _ ↦ 1)
    aemeasurable_const (hm'.comp measurable_snd).aemeasurable
  have h₂ := lintegral_prod_mul (μ := Measure.pi fun m : Fin P.depth ↦
      ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2))
    (ν := Measure.pi fun m : Fin P.depth ↦ ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) (t (P.oldOrder n + m))) (f := fun _ ↦ 1)
    aemeasurable_const hm'.aemeasurable
  simp only [one_mul, lintegral_one, Function.comp_apply] at h₁ h₂
  rw [h₁, h₂]

/-- **The bound of the mass `m_X` by the outer variables** (Core, `lem:component-cost`, "The mass
`m_X`"): if `δ'_j ≤ 1/2` for `h ≤ j < n`, the box and the stages have at most the mass one, and
`m_X ≤ (8π/γ₀)^{𝖽 ∑_j #𝖡^out_{Z_{j+1} ∩ X}/2}`. -/
theorem treatedMass_le {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hg : ∀ m < P.depth, 0 < 𝔫.g (P.oldOrder n + m))
    (hδ : ∀ m < P.depth, P.δ' (P.oldOrder n + m) ≤ 1 / 2) :
    hX.treatedMass hL 𝔫 t R γ₀ ≤ ENNReal.ofReal (√(8 * Real.pi / γ₀) ^
      (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) * ∑ m : Fin P.depth,
        #(ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)))) := by
  rw [treatedMass_eq, mul_sum, ← prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  refine (mul_le_of_le_one_left' (hX.boxVariableMeasure_univ_le_one hL _ R)).trans ?_
  refine (mul_le_of_le_one_left' (prod_le_one fun m _ ↦
    stageVariableMeasure_univ_le_one (hg _ m.2) (hδ _ m.2))).trans ?_
  exact prod_le_prod fun m _ ↦ lintegral_exp_cplVariableMeasure_le hγ₀ _

/-! ### The integral -/

/-- **The integral of the lumped term** (Core, `prop:lumped-real`, "The integral"): let `T` be a
function of the variables `f = (B', (B_j), (A'_j), F)` with
`Re T(f) ≤ a(F) - (1/8) γ₀ ∑_j ∑_b tr A'_j(b)² + K` at `μ^r_X`-almost every `f`.  Then

`∫ e^{Re T} dμ^r_X ≤ e^K m_X ∫ χ_{h,1/2}(F) e^{a(F)} λ_h(dF)`.

The Core has it for the lumped term `𝖥_X(P₀; ·)` of `def:left-behind`, with
`a(F) = -A(g''⁻² χ_{W_h}, U_{h,1/2}(F)) + Ĉ_Z(F)` and `K` the sum of the other numbers of
`eq:lumped-real`; the last integral is then `𝔔_X`.  The term `𝖥_X` is not defined in Lean yet, so
that its bound `eq:lumped-real` is the hypothesis `h` here. -/
theorem lintegral_exp_re_treatedMeasure_le (O : ℓ.OldRegionFields G P X) {γ₀ K : ℝ}
    {T : hX.TreatedVariables hL 𝔫 O R → ℂ}
    {a : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ → ℝ}
    (h : ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R,
      (T f).re ≤ a f.2 - γ₀ / 8 * outerNormSq f.1 + K) :
    ∫⁻ f, ENNReal.ofReal (Real.exp (T f).re) ∂hX.treatedMeasure hL 𝔫 t O R ≤
      ENNReal.ofReal (Real.exp K) * hX.treatedMass hL 𝔫 t R γ₀ *
        ∫⁻ F, ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data F)) *
          ENNReal.ofReal (Real.exp (a F)) ∂O.fieldMeasure := by
  have hO : ∫⁻ F, ENNReal.ofReal (Real.exp (a F)) ∂O.measure 𝔫 =
      ∫⁻ F, ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data F)) *
        ENNReal.ofReal (Real.exp (a F)) ∂O.fieldMeasure :=
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      ((ℓ.measurable_boxHalfFactorAt P X 𝔫).comp O.measurable_data).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
  have hf : ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R, ENNReal.ofReal (Real.exp (T f).re) ≤
      ENNReal.ofReal (Real.exp K) * (ENNReal.ofReal (Real.exp (-(γ₀ / 8) * outerNormSq f.1)) *
        ENNReal.ofReal (Real.exp (a f.2))) := h.mono fun f hf ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  rw [← hO]
  refine (lintegral_mono_ae hf).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  gcongr
  refine (lintegral_prod_le _).trans_eq ?_
  have hm : Measurable fun f : hX.FluctVariables hL 𝔫 R ↦
      ENNReal.ofReal (Real.exp (-(γ₀ / 8) * outerNormSq f)) := by
    unfold outerNormSq
    fun_prop
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mul_const _ hm

end IsSmallOld

end Label

end CoreLean.WilsonLoop
