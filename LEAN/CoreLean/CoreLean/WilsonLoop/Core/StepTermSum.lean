module

public import CoreLean.WilsonLoop.Core.StepBoundaryChange
public import CoreLean.WilsonLoop.Core.StepJacobianBound

/-!
# The terms of the step summed over the regions `Λ_{n+1}` — `lem:step-term`, `def:step-operation`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`, the remark after it, and
the proof of `lem:step-term`, "The change of variables") forms the terms of the new density from a
term `(Ω_{n+1}, 𝖱)` of `eq:step-identity`, at each field `V^{out}_n` and each field `W ∈ 𝒲`, by
inserting `1 = Σ_Λ 𝟏_Λ` into the integral over the fluctuation `A` and changing the variables of
the summand of `Λ` by the map `Ψ_{n+1}` of `Λ`.  The layer of one region `Λ` is
`Core/BoundaryChangeRegion.lean`; this file sums it.

* **The term of `(Ω_{n+1}, 𝖱, Λ)`.**  `StepIdentitySetting.regionChangeTerm Ω R t' Λ` is the
  integral of the region `Λ` (`BoundaryChangeStep.regionChangeIntegral`) at the step of the choice
  `Label.StepChoice.ofCascade Ω R Λ`, with the other factors of the integrand over `A` in the place
  of `F`.  It is indexed by `(Ω_{n+1}, 𝖱, Λ)`, as in the Core: every choice with the region
  `Ω_{n+1}`, the set `𝖱` and `Λ_{n+1} = Λ` gives it (`regionChangeTerm_eq_regionChangeIntegral`).
* **One fibre, before the change of variables.**  `regionFluctIntegral Ω R t' Λ` is the integral
  over `A` of `𝟏_Λ` times the integrand of the term of `(Ω_{n+1}, 𝖱)`.  At a fibre where the
  integrand over `A` is integrable, the integral over `A` is `Σ_Λ regionFluctIntegral`
  (`integral_fluctIntegrand_eq_sum_regionFluctIntegral`): `1 = Σ_Λ 𝟏_Λ` (`sum_regionIndicator`)
  and the exchange of the finite sum with the integral.  The integrand is integrable on its compact
  domain (`integrableOn_fluctIntegrand`): it is measurable, and bounded uniformly on `T₃`
  (`exists_forall_norm_fluctIntegrand_le`), since `ζ(Ω^c_{n+1})` is a finite sum of bounded terms
  (`stepZeta_le`) and the Jacobian ratio is bounded uniformly
  (`exists_forall_abs_stepJacobianRatio_le`).
* **One region, the change of variables.**  Under the hypotheses of `prop:boundary-change` at the
  step of the region, `regionFluctIntegral = regionChangeTerm`
  (`regionFluctIntegral_eq_regionChangeTerm`), so the integral over `A` is `Σ_Λ regionChangeTerm`
  (`integral_fluctIntegrand_eq_sum_regionChangeTerm`).  Where the plaquette tests of
  `Ω^{∼2}_{n+1}` fail at the reference field of the fibre, `χ_{n+1}(Ω_{n+1}) ζ(Ω^c_{n+1})` vanishes
  (`regionTest_mul_stepZeta_eq_zero`), and so do both sides; elsewhere the hypotheses of
  `prop:boundary-change` hold at every region (`hyp_toBoundaryChangeStep`).  So, under the
  hypotheses of the proposition on the numbers, `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` times the two
  terms agree at every `W ∈ 𝒲` (`smul_regionFluctIntegral_eq_smul_regionChangeTerm`).

The sum over `Λ` is taken out of the integrals over `W` and `V^{out}_n` in
`Core/StepTermExchange.lean`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.regionChangeTerm`: the term of
  `(Ω_{n+1}, 𝖱, Λ)` after the change of variables of `Λ`.
* `StepIdentitySetting.regionFluctIntegral`: the term of `(Ω_{n+1}, 𝖱, Λ)` before the change of
  variables.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.regionTest_mul_stepZeta_eq_zero`: the plaquette tests of
  `Ω^{∼2}` are factors of `χ_{n+1}(Ω) ζ(Ω^c)`, for every set `Ω` of cubes of `𝗋_{n+1}` (the
  geometry of the grouping by the new region in `thm:step-identity`).
* `HistoryTests.zetaTerm_le`, `HistoryTests.stepZeta_le`,
  `HistoryTests.stepFieldWeight_le_stepZeta`: `ζ(Ω^c_{n+1})` is bounded by the inverse
  normalisations of its gauge fixings, and bounds the factors `ζ χ_n e^{-g⁻² 𝐆}`;
  `TransportRule.exp_neg_gaugeFixingFunction_le_one`: `e^{-g⁻² 𝐆} ≤ 1`.
* `HistoryTests.continuousOn_stepJacobianRatio`: the Jacobian ratio is continuous in `A`.
* `HistoryTests.StepIdentitySetting.regionChangeTerm_eq_regionChangeIntegral`: the term of
  `(Ω_{n+1}, 𝖱, Λ)` is the integral of the region `Λ` at the step of every choice with the region
  `Ω_{n+1}`, the set `𝖱` and `Λ_{n+1} = Λ`;
  `StepIdentitySetting.regionChangeTerm_eq_zero_of_notMem_cascadeRegions`: it vanishes for a `Λ`
  which is not a region of the cascade.
* `StepIdentitySetting.norm_fluctIntegrand_le`,
  `StepIdentitySetting.exists_forall_norm_fluctIntegrand_le`,
  `StepIdentitySetting.integrableOn_fluctIntegrand`: the integrand over `A` is bounded uniformly on
  `T₃`, and integrable on its domain.
* `StepIdentitySetting.exists_forall_abs_stepOuterWeight_le`,
  `StepIdentitySetting.exists_forall_abs_outerFactor_le`: the outer factors are bounded uniformly on
  `T₂`; `StepIdentitySetting.integrableOn_outerFactor_smul_setIntegral_smul_fluctIntegrand`,
  `StepIdentitySetting.integrableOn_integrand`: the integrand over `W`, with a weight of `A` or
  without, is integrable on `T₂`.
* `StepIdentitySetting.integral_fluctIntegrand_eq_sum_regionFluctIntegral`: the integral over `A`
  is the sum over the regions of the terms before the change of variables.
* `StepIdentitySetting.regionFluctIntegral_eq_regionChangeTerm`,
  `StepIdentitySetting.integral_fluctIntegrand_eq_sum_regionChangeTerm`: the change of variables of
  one region, and of the sum over the regions.
* `StepIdentitySetting.smul_regionFluctIntegral_eq_smul_regionChangeTerm`: the summand of a region
  after the change of variables, at every `W ∈ 𝒲`, under the hypotheses on the numbers.

## Implementation notes

* **The order of the moves.**  The Lean inserts `Σ_Λ 𝟏_Λ` at `A` and changes the variables of
  each summand by the `Ψ_{n+1}` of its `Λ`, as the remark after `def:step-operation` does; the
  proof of `lem:step-term` inserts `Σ_Λ 𝟏_Λ(A')` after the change, which read per `Λ` is the same.
* **The factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})`** stay in the function `F` of
  `eq:boundary-change-identity`, at the field `eq:step-field` of `Ψ_{n+1}(A')`: the proof of
  `lem:step-term` applies the identity "with the remaining factors of the integrand over `A` in the
  place of `F`".
* **The thresholds.**  The tests of the fluctuation keep `ϑ_n`; the region `Λ_{n+1}` takes any
  threshold `t' ≤ ϑ_n` (the Core: `ϑ_n/K_m`, `K_m ≥ 1`).
* **The form.**  `regionChangeTerm` is the term before the split into inner and outer variables:
  it keeps `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` whole, `e^{-g⁻² 𝐆}` and the Jacobian ratio in `F`, the
  whole `z^{(n)}` in the outer factors, and has no `𝟏_reg`.

## References

* Core, `def:step-operation` and the remark after it, `lem:step-term` and its proof ("The change of
  variables"), `thm:step-identity` and its proof ("the grouping by the new region"),
  `prop:boundary-change`, `eq:boundary-change-identity`, `def:step-regions`(i), (vi).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The weight `e^{-g^{-2} 𝐆(𝖯, V_n)}` of the gauge fixing is at most `1`**, at every coupling:
`𝐆 ≥ 0` (`gaugeFixingFunction_nonneg`). -/
theorem exp_neg_gaugeFixingFunction_le_one (g : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    Real.exp (-(1 / g ^ 2) * 𝔱.gaugeFixingFunction n hn P V) ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
    (𝔱.gaugeFixingFunction_nonneg n hn P V))

end TransportRule

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### Where the plaquette tests of `Ω^{∼2}_{n+1}` fail -/

/-- **The plaquette tests of `def:step-regions`(i) for the cubes of `Ω^{∼2}` are factors of
`χ_{n+1}(Ω) ζ(Ω^c)`**, for every set `Ω` of cubes of `𝗋_{n+1}` (Core, the proof of `lem:step-term`,
"The change of variables": "The factors of the test functions of Definition `def:step-regions`(i)
for the cubes of `Ω^{∼2}_{n+1}` are among these factors"; the proof of `thm:step-identity`, "the
grouping by the new region"), at a field `V_n` and its average `V_{n+1} = M(V_n)`: if the plaquette
tests of `Ω^{∼2}` vanish, so does `χ_{n+1}(Ω) ζ(Ω^c)`.  A cube of `𝗌_{n+1}` in `Ω` carries a factor
of `χ_{n+1}(Ω)`.  A cube of `Ω^{∼2}` off `Ω` lies, for every pair `(𝖯, 𝖰)` with `Ω(𝖯, 𝖰) = Ω`, in
`D₂ ⊂ D₁` (by `eq:new-omega`, `Ω` keeps a distance of three cubes of `𝗋_{n+1}` from the complement
of `D₂`) and off `𝖯` (which `D₂` does not meet), so that its factor `χ̄(f/ε_{n+1})` is one of the
term of `(𝖯, 𝖰)` in `ζ(Ω^c)`.  The Core states it at the regions of the step; at any other set
`ζ(Ω^c)` is an empty sum. -/
theorem regionTest_mul_stepZeta_eq_zero {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
    (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) {Vn : GField G (C.cellNum n)}
    (h : H.plaquetteTestProduct n hk ((C.r (n + 1) hk).unionSites (enlargeIter 2 Ω)) Vn = 0) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) = 0 := by
  rw [plaquetteTestProduct, CubeTestParams.testProduct_eq_softProduct, softProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk), Finset.prod_eq_zero_iff] at h
  obtain ⟨c, hc, hc0⟩ := h
  rw [mem_refine] at hc
  by_cases hcΩ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ Ω
  · -- the cube lies in `Ω`: a factor of `χ_{n+1}(Ω)` vanishes
    refine mul_eq_zero_of_left ?_ _
    rw [H.regionTest_of_ne_zero (Nat.succ_ne_zero n), CubeTestParams.testProduct_eq_softProduct,
      softProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]
    exact Finset.prod_eq_zero (mem_refine.2 hcΩ) hc0
  · -- the cube lies off `Ω`: a factor of every term of `ζ(Ω^c)` vanishes
    refine mul_eq_zero_of_right _ ?_
    rw [stepZeta]
    refine Finset.sum_eq_zero fun P _ ↦ Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hQ
    obtain ⟨R, hR, hRc⟩ := mem_enlargeIter.1 hc
    have hD₂ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ ℓ.D₂ hk P := by
      by_contra hn
      exact (mem_compl.1 hR) (mem_union_right _
        (mem_enlargeIter.2 ⟨_, mem_compl.2 hn, (hRc.mono (by omega)).symm⟩))
    have hcP : c ∉ P := fun hcP ↦ by
      have hm : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈
          meet (C.s (n + 1) hk) (C.r (n + 1) hk) P := mem_refine.1 (subset_refine_meet P hcP)
      rw [Label.D₂, mem_compl] at hD₂
      exact hD₂ (mem_union_left _ (subset_enlarge _ hm))
    have h0 : softTerm H.κs (H.ε (n + 1))
        (fun c ↦ H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
          refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q))
        (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q)) = 0 := by
      rw [softTerm]
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := c) ?_ hc0) _
      simp only [mem_sdiff, mem_refine]
      exact ⟨⟨ℓ.D₂_subset_D₁ hk hD₂, hcΩ⟩, fun h ↦ hcP h.1⟩
    simp only [zetaTerm, h0, zero_mul]

variable {H} in
/-- **`ζ(Ω^c_{n+1})` is a factor of `stepFieldWeight`**: where it vanishes, so do the factors
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` of the integrand over `A`. -/
theorem stepFieldWeight_eq_zero_of_stepZeta_eq_zero {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {Ω : Finset (C.r (n + 1) hk).Idx} {g : ℝ} {Vn : GField G (C.cellNum n)}
    {Vn' : GField G (C.cellNum (n + 1))} (h : H.stepZeta ℓ hk g Ω Vn Vn' = 0) :
    H.stepFieldWeight ℓ Ω g Vn Vn' = 0 := by
  rw [stepFieldWeight, h, zero_mul, zero_mul]

/-! ### Bounds of the weights -/

section Bounds

variable {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **A term of `ζ(Ω^c_{n+1})` is at most the inverse of the normalisation of its gauge fixing**,
`z(g_n, ε_n)^{-(L⁴ - 1) |Γ|}` with `Γ` the points of the gauge fixing of `𝖯` off `Ω_{n+1}`: its
two soft tests, its cutoff `χ_Ax` and its exponential `e^{-g_n^{-2} 𝐆}` lie in `[0, 1]`. -/
theorem zetaTerm_le (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W ≤
      (gaugeNormalisation G g (H.ε n).toReal ^
        ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ := by
  have hz := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g (H.ε n).toReal)
    ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))
  rw [zetaTerm]
  refine (mul_le_of_le_one_right ?_ (H.𝔱.exp_neg_gaugeFixingFunction_le_one ..)).trans
    ((mul_le_of_le_one_right ?_ (H.𝔱.axialCutoff_le_one ..)).trans (mul_le_of_le_one_left hz ?_))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) hz)
      (H.𝔱.axialCutoff_nonneg ..)
  · exact mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) hz
  · exact (mul_le_of_le_one_right (softTerm_nonneg ..) (softTerm_le_one ..)).trans
      (softTerm_le_one ..)

/-- **`ζ(Ω^c_{n+1})` is bounded**, by the sum over its pairs `(𝖯, 𝖰)` of the inverse
normalisations of their gauge fixings (`zetaTerm_le`): unlike the tests it need not be at most
`1`. -/
theorem stepZeta_le (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω V W ≤
      ∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
        #((refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset.filter
            fun Q ↦ ℓ.newΩ hk P Q = Ω) *
          (gaugeNormalisation G g (H.ε n).toReal ^
            ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ := by
  refine sum_le_sum fun P _ ↦ (sum_le_sum fun Q _ ↦ H.zetaTerm_le ℓ hk g Ω P Q V W).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

/-- **`ζ(Ω^c_{n+1})` bounds the factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}`**:
the test and the exponential lie in `[0, 1]`. -/
theorem stepFieldWeight_le_stepZeta (Vn : GField G (C.cellNum n))
    (Vn' : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ Ω g Vn Vn' ≤ H.stepZeta ℓ hk g Ω Vn Vn' := by
  have hζ := H.stepZeta_nonneg ℓ hk g Ω Vn Vn'
  have hχ := H.regionTest_mem_Icc n hk.le
    (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge Ω)) Vn
  rw [stepFieldWeight]
  exact (mul_le_of_le_one_right (mul_nonneg hζ hχ.1)
    (H.𝔱.exp_neg_gaugeFixingFunction_le_one ..)).trans (mul_le_of_le_one_right hζ hχ.2)

end Bounds

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} in
/-- **The factor `𝒥 / 𝒥|_{A=0}` of `eq:step-identity` is continuous in `A`** on the fluctuations
with `g ‖A‖_∞ ≤ a`, at a point `(W, V^{out}_n)` in the coordinate setting at `a_8`
(`IsStepCoordinatePoint`: `W ∈ 𝒲` of a reference family and the first condition
`(2 + 4 L³ C_ul) a_8 ≤ a_7` of `eq:coordinates-constant`), for `0 ≤ a ≤ a_8`: the Jacobian is
continuous on the domain of the coordinates (`continuousOn_fluctJacobian`), into which
`A ↦ (V^{ref}_W, g A)` maps the fluctuations, and the denominator does not depend on `A`. -/
theorem continuousOn_stepJacobianRatio {ε a₈ : ℝ} {Vo : GField G (C.cellNum n)}
    {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
    (hp : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a₈ w Vo) {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    (haa₈ : a ≤ a₈) :
    ContinuousOn (fun A ↦ H.stepJacobianRatio ℓ hLR Ω W V g A w Vo)
      (fluctDomain H.cubeTest.hG g a) := by
  refine ContinuousOn.div_const ?_ _
  have hm : Set.MapsTo (fun A ↦ (H.stepReference ℓ hLR Ω W V w Vo, H.stepScaledFluct ℓ hLR Ω g A))
      (fluctDomain H.cubeTest.hG g a)
      (fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈) :=
    fun A hA ↦ hp.isCoordinateSetting.mk_mem_fluctChartDomain
      ((H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha hA).trans haa₈)
  exact ((continuousOn_fluctJacobian H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk)
    hp.a₈_le).comp
    (continuous_const.prodMk (H.continuous_stepScaledFluct ℓ hLR Ω g)).continuousOn hm :)

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Where the plaquette tests of `Ω^{∼2}_{n+1}` fail and `χ_{n+1}(Ω_{n+1})` does not vanish, the
other factors of the integrand over `A` vanish** on the domain of the integral: at every
fluctuation `A` of the domain the average of the field `eq:step-field` is `(W, M(V^{out}_n))`, that
of the reference field of the fibre (`stepAverage_stepField`), so that the plaquette tests fail
there as well, and `ζ(Ω^c_{n+1})` vanishes (`regionTest_mul_stepZeta_eq_zero`). -/
theorem fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero (Ω : ℓ.newRegions hk)
    {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0)
    (Φ : GField G (C.cellNum n) → E) {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    T.fluctFactor Ω Φ A w (T.outField Ω Vout) = 0 := by
  have hp := T.isStepCoordinatePoint_stepRadius hw
  have e := H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have e₀ := H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_zero_le Ω)
  have hP' : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = 0 := by
    rw [plaquetteTestProduct, e, ← e₀]
    exact hP
  have h := H.regionTest_mul_stepZeta_eq_zero ℓ Ω T.g hP'
  rw [e] at h
  rw [fluctFactor, stepFluctFactor,
    stepFieldWeight_eq_zero_of_stepZeta_eq_zero ((mul_eq_zero.1 h).resolve_left hχ), zero_mul,
    zero_smul]

/-! ### The term of a region `Λ` -/

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` after the change of variables of `Λ`** (Core,
`def:step-operation` and the remark after it; the proof of `lem:step-term`, "The change of
variables"): for a region `Ω = Ω_{n+1}` of the step, a set `R = 𝖱`, a threshold `t'` of the
region, a union `Λ` of cubes of `𝗋_{n+1}`, a function `Φ`, a field `W` and a field `V^{out}_n`, the
integral of the region `Λ` (`BoundaryChangeStep.regionChangeIntegral`) at the step of the choice
`Label.StepChoice.ofCascade Ω R Λ` (with the region `Ω`, the set `𝖱` and `Λ_{n+1} = Λ` wherever
`𝟏_Λ ≢ 0`) and the reference field of the fibre (`fibreField`), with the threshold `ϑ_n` of the
tests, the sets `Ω^{∼-1}_{n+1} \ 𝖱` and `𝖱`, and the other factors of the integrand over `A`
(`fluctFactor`) on the fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` in the place of `F`:

`∫_{𝒜'} 𝟏_Λ(A') χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A'))
  |det DΨ_{n+1}(A')| dA'`.

It is indexed by `(Ω_{n+1}, 𝖱, Λ)`, as in the Core, and it is the integral of the region `Λ` at the
step of every choice with the region `Ω`, the set `𝖱` and `Λ_{n+1} = Λ`
(`regionChangeTerm_eq_regionChangeIntegral`).  It is the form before the split into inner and outer
variables: it claims nothing about the split of `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` by `Λ`, the Gaussian
weight, `𝟏_reg` or `z^{(n)}_out` (`BoundaryChangeStep.regionChangeIntegral`). -/
def regionChangeTerm (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) : E :=
  (T.toBoundaryChangeStep (.ofCascade Ω R Λ)
      (T.fibreField Ω w (T.outField Ω Vout))).regionChangeIntegral (H.ϑ n) t'
    (ℓ.regionInnerCubes Ω \ R) R Λ
    ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
      T.fluctFactor Ω Φ A w (T.outField Ω Vout))

section regionChangeTerm

variable (t' : ℝ≥0∞) (Φ : GField G (C.cellNum n) → E)

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` is the integral of the region `Λ` at the step of every choice
with the region `Ω_{n+1}`, the set `𝖱` and `Λ_{n+1} = Λ`** (Core, `def:step-operation`: the term is
indexed by `Ω_{n+1}`, `𝖱` and `Λ_{n+1}`).  The label of the step, hence `Ψ_{n+1}`, `𝒜'` and
`V^{(n)}_𝖸`, is that of `ofCascade Ω_{n+1} R Λ` for every `R` with `𝖱 = R ∩ Ω^{∼-1}_{n+1}`
(`Label.step_ofCascade`, `regionChangeIntegral_congr`). -/
theorem regionChangeTerm_eq_regionChangeIntegral (σ : ℓ.StepChoice hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : σ.R = R ∩ C.innerCubes hk σ.region)
    {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : σ.newΛ = Λ) (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier) :
    T.regionChangeTerm σ.region R t' Λ Φ w Vout =
      (T.toBoundaryChangeStep σ
          (T.fibreField σ.region w (T.outField σ.region Vout))).regionChangeIntegral (H.ϑ n) t'
        (ℓ.stepInnerCubes σ \ R) R Λ
        ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
          T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) := by
  subst hΛ
  exact T.regionChangeIntegral_congr _ hR.symm (Label.StepChoice.newΛ_ofCascade_self hR) ..

variable {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}

/-- **The term of a union `Λ` which is not a region of the cascade vanishes** (Core, the remark
after `def:step-operation`): its indicator `𝟏_Λ` is zero
(`regionIndicator_eq_zero_of_notMem_cascadeRegions`), so that the sum over `Λ` runs in effect over
the regions of the cascade. -/
theorem regionChangeTerm_eq_zero_of_notMem_cascadeRegions (h : Λ ∉ C.cascadeRegions hk Ω R) :
    T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 :=
  HistoryTests.BoundaryChangeStep.regionChangeIntegral_eq_zero_of_notMem_cascadeRegions
    (T.fibreStep (.ofCascade Ω R Λ) w Vout) h ..

/-- **The term of a union `Λ` outside the start of the cascade vanishes** (Core, the remark after
`def:step-operation`): it is not a region of the cascade
(`CubeSystem.notMem_cascadeRegions_of_not_subset`). -/
theorem regionChangeTerm_eq_zero_of_not_subset (h : ¬Λ ⊆ C.cascadeStart hk Ω R) :
    T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 :=
  T.regionChangeTerm_eq_zero_of_notMem_cascadeRegions t' Φ
    (CubeSystem.notMem_cascadeRegions_of_not_subset h)

variable {Φ} in
/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` vanishes where the other factors of the integrand over `A`
vanish on the domain of the integral.** -/
theorem regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero
    (h : ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      T.fluctFactor Ω Φ A w (T.outField Ω Vout) = 0) :
    T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 := by
  rw [regionChangeTerm, Set.indicator_eq_zero'.2 ?_]
  · exact BoundaryChangeStep.regionChangeIntegral_zero ..
  exact Set.disjoint_left.2 fun A hA hA' ↦ hA (h A hA')

end regionChangeTerm

/-! ### Bounds of the integrand over `A` -/

variable {Φ : GField G (C.cellNum n) → E}

/-- **The integrand over `A` is at most `c_ζ |𝒥 / 𝒥|_{A=0}| c_Φ`**, at every fluctuation `A`, every
field `W` and every field `V^{out}_n`, for bounds `c_ζ` of `ζ(Ω^c_{n+1})` and `c_Φ` of `‖Φ‖`: the
tests lie in `[0, 1]` (`stepFluctWeight_mem_Icc`), and
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` is at most `ζ(Ω^c_{n+1})`
(`stepFieldWeight_le_stepZeta`). -/
theorem norm_fluctIntegrand_le (Ω : ℓ.newRegions hk) {cζ cΦ : ℝ}
    (hcζ : ∀ Vn Vn', H.stepZeta ℓ hk T.g Ω Vn Vn' ≤ cζ) (hcΦ : ∀ V', ‖Φ V'‖ ≤ cΦ)
    (R : Finset (C.s (n + 1) hk).Idx) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) :
    ‖T.fluctIntegrand Ω R Φ A w Vo‖ ≤
      cζ * |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w Vo| * cΦ := by
  set Vn := H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w Vo
  have h₁ := H.stepFluctWeight_mem_Icc Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) Vn
  have h₂ := H.stepFieldWeight_nonneg ℓ Ω T.g Vn (H.stepNewField ℓ T.hLR Ω w Vo)
  have h₃ := (H.stepFieldWeight_le_stepZeta ℓ hk T.g Ω Vn
    (H.stepNewField ℓ T.hLR Ω w Vo)).trans (hcζ _ _)
  rw [fluctIntegrand, stepFluctIntegrand, stepFluctFactor, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg h₁.1, abs_of_nonneg h₂]
  refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg h₂ (abs_nonneg _)) (norm_nonneg _))
    h₁.2).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)) (hcΦ _) (norm_nonneg _)
    (mul_nonneg (h₂.trans h₃) (abs_nonneg _))

/-- **The integrand over `A` is bounded uniformly** on `T₃`, for a bounded function `Φ`: one
constant bounds it at every field `V^{out}_n`, every field `W ∈ 𝒲` and every fluctuation `A` of
the domain (`norm_fluctIntegrand_le`): `ζ(Ω^c_{n+1})` is a finite sum of bounded terms
(`stepZeta_le`), and the Jacobian ratio is bounded uniformly
(`exists_forall_abs_stepJacobianRatio_le`, `lem:jacobian-factor`(ii),(iv)). -/
theorem exists_forall_norm_fluctIntegrand_le (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) (Ω : ℓ.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) :
    ∃ M, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        ‖T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)‖ ≤ M := by
  obtain ⟨cΦ, hcΦ⟩ := hΦb
  obtain ⟨cJ, hcJ⟩ := T.exists_forall_abs_stepJacobianRatio_le Ω
  obtain ⟨cζ, hcζ⟩ : ∃ c, ∀ Vn Vn', H.stepZeta ℓ hk T.g Ω Vn Vn' ≤ c :=
    ⟨_, H.stepZeta_le ℓ hk T.g Ω⟩
  have hζ₀ := (H.stepZeta_nonneg ℓ hk T.g Ω T.F
    (stepAverage C.toScales H.cubeTest.hr n hk T.F)).trans (hcζ _ _)
  refine ⟨cζ * cJ * cΦ, fun Vout w hw A hA ↦ (T.norm_fluctIntegrand_le Ω hcζ hcΦ R A w _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcJ Vout w hw A hA) hζ₀)
    ((norm_nonneg _).trans (hcΦ T.F))

/-- **The integrand over `A` is integrable on its domain** (Core, implicit in `thm:step-identity`
and in the proof of `lem:step-term`, which exchanges the sum `1 = Σ_Λ 𝟏_Λ` with the integral over
`A`), at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a bounded Borel function `Φ`: the integrand
is measurable (`aestronglyMeasurable_stepFluctIntegrand`) and bounded on the domain
(`exists_forall_norm_fluctIntegrand_le`), and the domain is compact (`isCompact_fluctDomain`). -/
theorem integrableOn_fluctIntegrand (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    IntegrableOn (fun A ↦ T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) := by
  obtain ⟨M, hM⟩ := T.exists_forall_norm_fluctIntegrand_le hΦb Ω R
  exact IntegrableOn.of_bound (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top
    (T.aestronglyMeasurable_stepFluctIntegrand hΦ Ω R Vout hw) M
    ((ae_restrict_iff' (measurableSet_fluctDomain _ _)).2
      (Filter.Eventually.of_forall (hM Vout w hw)))

/-! ### Bounds of the outer factors, uniform on `T₂` -/

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` of `eq:step-identity` are bounded uniformly on
`T₂`** (Core, `def:step-weights`(iii), `eq:step-constant`, `lem:jacobian-factor`(ii),(iv)): the
test lies in `[0, 1]` (`regionTest_mem_Icc`), `E₀` reads only `g_n`, `ε_n` and `Ω_{n+1}`, and the
factor `z^{(n)}` of the central bonds at the reference field of a field `W ∈ 𝒲` is at most
`z̄ = (L^{3d} e^{d/3})^{#𝖼'}` (`stepCentralBound`, `centralFactor_stepReference_le`). -/
theorem exists_forall_abs_stepOuterWeight_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      |H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout)| ≤ c := by
  set e := Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
    ((C.r (n + 1) hk).unionSites Ω))
  have he : 0 < e := Real.exp_pos _
  refine ⟨e * H.stepCentralBound ℓ T.hLR Ω, fun Vout w hw ↦ ?_⟩
  rw [abs_of_nonneg (stepOuterWeight_nonneg ..), stepOuterWeight]
  exact mul_le_mul (mul_le_of_le_one_left he.le (H.regionTest_mem_Icc ..).2)
    (T.centralFactor_stepReference_le Ω hw) (T.centralFactor_stepReference_nonneg Ω Vout w) he.le

/-- **The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are bounded uniformly on `T₂`**, for a
bounded function `f` (`exists_forall_abs_stepOuterWeight_le`). -/
theorem exists_forall_abs_outerFactor_le {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      |T.outerFactor Ω f w Vout| ≤ c := by
  obtain ⟨cf, hcf⟩ := hfb
  obtain ⟨cO, hcO⟩ := T.exists_forall_abs_stepOuterWeight_le Ω
  refine ⟨cf * cO, fun Vout w hw ↦ ?_⟩
  rw [outerFactor, stepOuterFactor, abs_mul]
  have hcf₀ := (abs_nonneg _).trans (hcf (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)))
  exact mul_le_mul (hcf _) (hcO Vout w hw) (abs_nonneg _) hcf₀

/-! ### The integrand over `W`, with a weight of the fluctuation -/

/-- **The integral over `A` of the integrand of a term, with a weight `ρ(A)` bounded by `1`, is
bounded uniformly on `T₂`** (Core, tacit in `thm:step-identity` and `lem:step-term`), for a bounded
function `Φ`: by the volume of the domain of the integral over `A` (compact,
`isCompact_fluctDomain`) times the uniform bound of the integrand over `A`
(`exists_forall_norm_fluctIntegrand_le`).  The constant serves every weight; the weights used are
`1` and the indicators `𝟏_Λ`. -/
theorem exists_forall_norm_setIntegral_smul_fluctIntegrand_le (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) :
    ∃ c, ∀ ρ : (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) → ℝ, (∀ A, ‖ρ A‖ ≤ 1) →
      ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
        (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
        ‖∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
          ρ A • T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)‖ ≤ c := by
  obtain ⟨M, hM⟩ := T.exists_forall_norm_fluctIntegrand_le hΦb Ω R
  refine ⟨M * volume.real (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)),
    fun ρ hρ Vout w hw ↦ norm_setIntegral_le_of_norm_le_const
      (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top fun A hA ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hρ A)).trans (hM Vout w hw A hA)

/-- **The integrand over `W`, with a Borel weight `ρ(A)` bounded by `1` in the integral over `A`,
is integrable on `T₂`** (Core, tacit in `thm:step-identity` and `lem:step-term`, which take finite
sums out of the integrals over `V^{out}_n` and `W`), for bounded Borel functions `Φ` and `f`: it is
Borel on `T₂` (`aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp`) and bounded
there (`exists_forall_abs_outerFactor_le`,
`exists_forall_norm_setIntegral_smul_fluctIntegrand_le`), for the finite product of the Haar
measures.  The weight `1` is the term of `(Ω_{n+1}, 𝖱)` (`integrableOn_integrand`), and `𝟏_Λ` that
of `(Ω_{n+1}, 𝖱, Λ)`. -/
theorem integrableOn_outerFactor_smul_setIntegral_smul_fluctIntegrand (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f)
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    {ρ : (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) → ℝ} (hρ : Measurable ρ)
    (hρ1 : ∀ A, ‖ρ A‖ ≤ 1) :
    IntegrableOn (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
      T.outerFactor Ω f p.2 p.1 • ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        ρ A • T.fluctIntegrand Ω R Φ A p.2 (T.outField Ω p.1))
      (T.outerDomain Ω) ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) := by
  obtain ⟨cO, hcO⟩ := T.exists_forall_abs_outerFactor_le hfb Ω
  obtain ⟨cI, hcI⟩ := T.exists_forall_norm_setIntegral_smul_fluctIntegrand_le hΦb Ω R
  refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ (cO * cI)
    ((ae_restrict_iff' (T.measurableSet_outerDomain Ω)).2
      (Filter.Eventually.of_forall fun p hp ↦ ?_))
  · exact (H.aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp T.minimiserSetting
      T.F (T.W Ω) (T.isStepReferenceFamily Ω) T.hyp.mul_stepRadius_le
      T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl hf R hΦ hρ
      (μ := (Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G))
      (T.measurableSet_outerDomain Ω) (ψ := fun p ↦ p) measurable_id' fun _ hp ↦ hp :)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hcO p.1 p.2 hp) (hcI ρ hρ1 p.1 p.2 hp) (norm_nonneg _)
    ((abs_nonneg _).trans (hcO p.1 p.2 hp))

/-- **The integrand of the term of `(Ω_{n+1}, 𝖱)` is integrable on `T₂`** (Core, tacit in
`thm:step-identity`): the weight `1` of
`integrableOn_outerFactor_smul_setIntegral_smul_fluctIntegrand`. -/
theorem integrableOn_integrand (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) :
    IntegrableOn (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
      T.integrand Ω R f Φ p.2 (T.outField Ω p.1))
      (T.outerDomain Ω) ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) := by
  simpa only [one_smul, integrand_outField] using
    T.integrableOn_outerFactor_smul_setIntegral_smul_fluctIntegrand hΦ hΦb hf hfb Ω R
      (ρ := fun _ ↦ 1) measurable_const fun _ ↦ norm_one.le

/-! ### The term of a region `Λ` before the change of variables -/

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables** (Core, the remark after
`def:step-operation`: "the terms of the new density are formed by inserting
`1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}` into a term of `eq:step-identity`"): for a region `Ω = Ω_{n+1}`, a
set `R = 𝖱`, a threshold `t'`, a union `Λ` of cubes of `𝗋_{n+1}`, a function `Φ`, a field `W` and
a field `V^{out}_n`, the integral over the fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of `𝟏_Λ(A)`
times the integrand over `A` of the term of `(Ω_{n+1}, 𝖱)`.  The sum over `Λ` is the integral over
`A` (`integral_fluctIntegrand_eq_sum_regionFluctIntegral`), and under the hypotheses of
`prop:boundary-change` it is the term after the change of variables of `Λ`
(`regionFluctIntegral_eq_regionChangeTerm`). -/
def regionFluctIntegral (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) : E :=
  ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
    C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) •
      T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)

/-- **The integral over `A` of a term of `eq:step-identity` is the sum over the regions `Λ` of
the terms before the change of variables** (Core, the remark after `def:step-operation`: "the
terms of the new density are formed by inserting `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}` into a term of
`eq:step-identity`"), at a field `W` and a field `V^{out}_n` at which the integrand over `A` is
integrable on its domain (`integrableOn_fluctIntegrand`): `1 = Σ_Λ 𝟏_Λ` (`sum_regionIndicator`),
and the exchange of the finite sum with the integral, each `𝟏_Λ` being Borel and at most `1`. -/
theorem integral_fluctIntegrand_eq_sum_regionFluctIntegral (Ω : ℓ.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hI : IntegrableOn (fun A ↦ T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))) :
    ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
      ∑ Λ, T.regionFluctIntegral Ω R t' Λ Φ w Vout := by
  have hsum : ∀ A, T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
      ∑ Λ, C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) •
        T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) := fun A ↦ by
    rw [← Finset.sum_smul, C.sum_regionIndicator, one_smul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsum)]
  exact integral_finsetSum _ fun Λ _ ↦ hI.bdd_smul 1
    (CubeSystem.measurable_regionIndicator_fluctOnBonds _ R T.g t' Λ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ CubeSystem.norm_regionIndicator_le_one)

/-! ### The change of variables of one region -/

/-- **The term of a region `Λ` after the change of variables of `Λ`** (Core, the remark after
`def:step-operation`; the proof of `lem:step-term`, "The change of variables"): at a region
`Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a field `V^{out}_n` and a field `W ∈ 𝒲`, under
the hypotheses of `prop:boundary-change` at the step of `ofCascade Ω_{n+1} 𝖱 Λ` and the reference
field of the fibre, the term of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables
(`regionFluctIntegral`) is the term after it (`regionChangeTerm`), for every threshold `t' ≤ ϑ_n`
of the region. -/
theorem regionFluctIntegral_eq_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (Ω : ℓ.newRegions hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞}
    (ht' : t' ≤ H.ϑ n) (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout)
    (h : (T.toBoundaryChangeStep (.ofCascade Ω R Λ)
      (T.fibreField Ω w (T.outField Ω Vout))).Hyp B O) :
    T.regionFluctIntegral Ω R t' Λ Φ w Vout = T.regionChangeTerm Ω R t' Λ Φ w Vout := by
  rw [regionFluctIntegral, ← integral_indicator (measurableSet_fluctDomain _ _), regionChangeTerm]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_))
    ((T.boundaryChangeHolds hB).integral_regionIndicator_smul_eq h le_rfl ht' sdiff_subset hR Λ _
      (fun A hA ↦ Set.mem_of_indicator_ne_zero (right_ne_zero_of_smul hA))
      (fun A ↦ H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
      fun A hA ↦ T.stepField_isStepField (.ofCascade Ω R Λ) hw
        (Set.mem_of_indicator_ne_zero (right_ne_zero_of_smul hA)))
  have e := T.indicator_fluctIntegrand_eq (.ofCascade Ω R Λ) hR Φ Vout w A
  dsimp only [Label.StepChoice.ofCascade_region] at e
  rw [Set.indicator_smul_apply, e]
  exact smul_comm _ _ _

/-- **The integral over `A` of one fibre after the change of variables of every region**
(Core, the remark after `def:step-operation`; the proof of `lem:step-term`, "The change of
variables"): at a region `Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a field `V^{out}_n` and
a field `W ∈ 𝒲` at which the integrand over `A` is integrable on its domain, under the hypotheses
of `prop:boundary-change` at the step of every `ofCascade Ω_{n+1} 𝖱 Λ` and the reference field of
the fibre,

`∫ χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) F(A) dA = Σ_Λ regionChangeTerm`,

the sum over the unions `Λ` of cubes of `𝗋_{n+1}`, for every threshold `t' ≤ ϑ_n` of the regions:
`integral_fluctIntegrand_eq_sum_regionFluctIntegral` and
`regionFluctIntegral_eq_regionChangeTerm`. -/
theorem integral_fluctIntegrand_eq_sum_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (Ω : ℓ.newRegions hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞}
    (ht' : t' ≤ H.ϑ n) (Φ : GField G (C.cellNum n) → E)
    (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout)
    (hI : IntegrableOn (fun A ↦ T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)))
    (h : ∀ Λ, (T.toBoundaryChangeStep (.ofCascade Ω R Λ)
      (T.fibreField Ω w (T.outField Ω Vout))).Hyp B O) :
    ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
      ∑ Λ, T.regionChangeTerm Ω R t' Λ Φ w Vout :=
  (T.integral_fluctIntegrand_eq_sum_regionFluctIntegral Ω R t' Vout hI).trans
    (Finset.sum_congr rfl fun Λ _ ↦
      T.regionFluctIntegral_eq_regionChangeTerm hB Ω hR ht' Λ Φ Vout hw (h Λ))

/-- **The summand of a region `Λ` of a term of `eq:step-identity`, after the change of variables
of `Λ`, at every `W ∈ 𝒲`** (Core, `lem:step-term`, "The change of variables"): under the
hypotheses of `prop:boundary-change` on the numbers (`BoundaryChangeNumbers`, which read no
choice) and `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, the factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` times the term
of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables (`regionFluctIntegral`) are these factors times
the term after it (`regionChangeTerm`); with `f`, `mul_smul`.  Where the plaquette tests of
`Ω^{∼2}_{n+1}` do not vanish at the reference field of the fibre, the hypotheses of the
proposition hold at the step of the region (`hyp_toBoundaryChangeStep`), and the terms agree
(`regionFluctIntegral_eq_regionChangeTerm`); where they vanish, `χ_{n+1}(Ω_{n+1})` or the other
factors of the integrand over `A` vanish (`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`),
and both sides are `0`.  The Core fixes the fibres "at which `ζ(Ω^c_{n+1}) χ_{n+1}(Ω_{n+1})` does
not vanish". -/
theorem smul_regionFluctIntegral_eq_smul_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (Ω : ℓ.newRegions hk) (hΛ : T.ContainsBoundaryHull Ω)
    {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
        T.regionFluctIntegral Ω R t' Λ Φ w Vout =
      H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
        T.regionChangeTerm Ω R t' Λ Φ w Vout := by
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  swap
  · rw [T.regionFluctIntegral_eq_regionChangeTerm hB Ω hR ht' Λ Φ Vout hw
      (T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛ) hw hP)]
  by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
  · simp only [stepOuterWeight, hχ, zero_mul, zero_smul]
  have h₀ := fun A (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) ↦
    T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero Ω hw hP hχ Φ hA
  rw [T.regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero t' h₀, regionFluctIntegral,
    setIntegral_eq_zero_of_forall_eq_zero fun A hA ↦ ?_]
  rw [fluctIntegrand, stepFluctIntegrand]
  exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (h₀ A hA))

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
