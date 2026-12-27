module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.FirstStepRegular
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.StepIdentity
public import CoreLean.WilsonLoop.Core.TestFactorisation

/-!
# The field where the tests of a step pass lies in the domain of the mean

Where the tests of the step `n + 1` pass at a gauge field `V_n` (`HistoryTests.StepTestsPass`),
`lem:old-tests`(i) bounds the plaquette tests `f_□(V_n) ≤ ε_n` of the cubes of `𝗌_n` in
`Ω^∼_{n+1}` (`OldTestsConstants.PlaquetteTestsHold`).  So the plaquettes of `V_n` with their corners
in `Ω^∼_{n+1}` are at most `2 ε_n` (`prop:regular-averages`(ii); at the scale `0` the test is the
largest plaquette itself), and `V_n` lies in the domain of the mean at the points of `T^{(n)}` whose
block of order one has its centre in `Ω^∼_{n+1}`, for every radius `ρ ≤ 1/2` with
`ρ ≥ √N · 6h² · 2ε_n`, `h = (L - 1)/2` (`Scales.meanDomain_of_plaqBoundHS`).

In the setting of `thm:step-identity` this radius is far below the radius `ϱ_m` of the mean
transports: the Core's choice of `c₈` (`MinimiserConstants.IsC₈Choice`, `10 B₃ L² c₈ ≤ a^v_1`) with
`2 B₃ a^v_1 ≤ a^v_0 ≤ c₂` and `2 ε_n ≤ c₈` gives `√N · 6h² · 2ε_n ≤ ϱ_m/40`.  So the transports
`V_n(y, x)` which the gauge-fixing function `𝐆(Γ_{n+1}, V_n)` reads are the mean transports of
`def:group-mean` wherever the tests pass (Core, the proof of `thm:step-identity`, "The gauge
fixing", with `lem:moved-transports`(iii)).

## Main statements

* `CubeSystem.R_succ_le`, `HistoryTests.OldTestsNumbers.fifty_le_R_self`: `R_{n+1} ≤ R_n`, so that
  `R_n ≥ 50` under the hypotheses of `lem:old-tests` on the numbers.
* `OldTestsConstants.PlaquetteTestsHold.plaqDev_le`: where the tests of the step pass, the
  plaquettes of `V_n` with their corners in `Ω^∼_{n+1}` are at most `2 ε_n`.
* `OldTestsConstants.PlaquetteTestsHold.meanDomain`: there `V_n` lies in the domain of the mean.
* `MinimiserConstants.IsC₈Choice.sqrt_mul_le_meanRadiusOf`: the Core's choice of `c₈` puts the
  radius of that domain below `ϱ_m/40`.
* `HistoryTests.MinimiserSetting.parameterBounds`: the bounds on the parameters of the tests in the
  setting of `thm:minimiser`.
* `HistoryTests.StepIdentitySetting.meanDomain_of_stepTestsPass`: in the setting of
  `thm:step-identity`, the field where the tests of a step pass lies in the domain of the mean of
  the radius `ϱ_m` at the points whose block has its centre in `Ω^∼_{n+1}`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:old-tests`(i), `prop:regular-averages`(ii),
  `def:group-mean`, `lem:group-mean`, `lem:moved-transports`(iii), `thm:step-identity` (proof, "The
  gauge fixing").
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

/-- **`R_{j+1} ≤ R_j`** (Core, `def:parameters`). -/
theorem CubeSystem.R_succ_le (C : CubeSystem) {j : ℕ} (hj : j < C.k) : C.R (j + 1) ≤ C.R j :=
  Nat.pow_le_pow_right C.L_pos (C.eR_succ_le j hj)

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {n : ℕ}

omit [CompactSpace G.carrier] in
/-- Under the hypotheses of `lem:old-tests` on the numbers, `R_n ≥ R_{n+1} ≥ 50`. -/
theorem HistoryTests.OldTestsNumbers.fifty_le_R_self (h : H.OldTestsNumbers O n) (hk : n < C.k) :
    50 ≤ C.R n :=
  h.fifty_le_R.trans (C.R_succ_le hk)

/-! ### The plaquettes and the domain of the mean where the tests pass -/

namespace OldTestsConstants.PlaquetteTestsHold

variable [NeZero N] (h : O.PlaquetteTestsHold H) {hk : n < C.k} {ℓ : Label C n}
  {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
include h

/-- **The plaquettes of `V_n` in `Ω^∼_{n+1}` are at most `2 ε_n` where the tests of the step pass**
(Core, `lem:old-tests`(i) with `prop:regular-averages`(ii)): a plaquette of `T^{(n)}` with its
corners in `Ω^∼_{n+1}` lies in `□^∼` for the cube `□` of `𝗌_n` of its first corner
(`CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`), a cube in `Ω^∼_{n+1}` whose test is at
most `ε_n` (`PlaquetteTestsHold`).  At the scale `0` the test is the largest plaquette in `□^∼`
(`CubeTestParams.plaqDev_le_plaquetteTest_zero`); at the scales `n ≥ 1` it is the test of the
minimiser of the cube, and `prop:regular-averages`(ii) gives `2 ε_n`
(`plaqDev_le_two_mul_of_cubeTest_le_of_small`, with `0 ≤ a^v_0 ≤ c₂ᵘ`). -/
theorem plaqDev_le (hP : H.cubeTest.ParameterBounds) (hnum : H.OldTestsNumbers O n)
    (hT : H.StepTestsPass ℓ σ Vn) {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites n hk.le p ⊆
      (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (n + 1) hk).Idx))) :
    (plaqDev Vn p : ℝ) ≤ 2 * (H.ε n).toReal := by
  obtain ⟨y, μ, ν⟩ := p
  have hε0 : 0 ≤ (H.ε n).toReal := ENNReal.toReal_nonneg
  rcases eq_or_ne μ ν with rfl | hμν
  · have h0 : (plaqDev Vn (y, μ, μ) : ℝ) = 0 := by
      simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
        CoreLean.SupportCont.hs_zero]
    rw [h0]
    positivity
  have hz : (C.cells n hk.le).centre y ∈ DomainSeq.plaqCornerSites n hk.le (y, μ, ν) := by
    simp [DomainSeq.plaqCornerSites]
  have hc := cubeOf_mem_inner_unionSites (C.s_side_dvd_r_of_le n.le_succ hk) (hp hz)
  have hle := h.plaquetteTest_le n hk ℓ σ Vn hnum hT _ hc
  rw [← ENNReal.ofReal_toReal hnum.ε_ne_top] at hle
  rcases eq_or_ne n 0 with rfl | hn0
  · -- the scale `0`: the test bounds the plaquettes in `□^∼`, in either orientation
    have key : ∀ q : Site (C.cellNum 0) × Fin 4 × Fin 4, q.2.1 < q.2.2 →
        (C.cells 0 hk.le).centre y ∈ DomainSeq.plaqCornerSites 0 hk.le q →
        (plaqDev Vn q : ℝ) ≤ (H.ε 0).toReal := fun q hq hzq ↦ by
      have := (H.cubeTest.plaqDev_le_plaquetteTest_zero hk.le Vn hq hzq).trans hle
      simpa using ENNReal.toReal_le_of_le_ofReal hε0 this
    have h0 : (plaqDev Vn (y, μ, ν) : ℝ) ≤ (H.ε 0).toReal := by
      rcases lt_or_gt_of_ne hμν with hlt | hlt
      · exact key _ hlt hz
      · rw [plaqDev_swap Vn y ν μ]
        exact key _ hlt (by simp [DomainSeq.plaqCornerSites])
    linarith
  · rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn0] at hle
    exact plaqDev_le_two_mul_of_cubeTest_le_of_small hP.M₁_le hP.eMc_le_eM₂
      ((by norm_num : 7 ≤ 50).trans (hnum.fifty_le_R_self hk)) hε0
      (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩) hle
      (C.plaqCornerSites_subset_cubeSupport_cubeOf hμν hz)

/-- **Where the tests of the step pass, `V_n` lies in the domain of the mean** (Core, the proof of
`thm:step-identity`, "The gauge fixing", with `lem:moved-transports`(iii)): at a point `z` of
`T^{(n)}` whose block of order one has its centre in `Ω^∼_{n+1}`, the plaquettes of that block
are at most `2 ε_n` (`plaqDev_le`), so `V_n` lies in the domain of the mean of every radius
`ρ ≤ 1/2` with `ρ ≥ √N · 6h² · 2ε_n` (`Scales.meanDomain_of_plaqBoundHS`). -/
theorem meanDomain (hP : H.cubeTest.ParameterBounds) (hnum : H.OldTestsNumbers O n)
    (hT : H.StepTestsPass ℓ σ Vn) {ρ : ℝ}
    (hρ : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (H.ε n).toReal)) ≤ ρ)
    (hρ₂ : ρ ≤ 1 / 2) {z : Site (C.cellNum n)}
    (hz : (C.cells (n + 1) hk).centre
        (CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
      (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (n + 1) hk).Idx))) :
    C.MeanDomain hk ρ Vn.toConfig z := by
  have hW : (C.cells (n + 1) hk).IsUnion
      ((C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (n + 1) hk).Idx))) :=
    (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)
  exact C.meanDomain_of_plaqBoundHS hk (GField.isGaugeField_toConfig _)
    (C.plaqBoundHS_regB_blockCentre_of_plaqDev_le hk ((hW.centre_mem_iff _).1 hz)
      fun _ hp ↦ h.plaqDev_le hP hnum hT hp) (by positivity) hρ hρ₂

end OldTestsConstants.PlaquetteTestsHold

/-! ### The radius of the mean in the setting of `thm:step-identity` -/

/-- **The Core's choice of `c₈` puts the radius of the domain below `ϱ_m/40`** (Core, the proof of
`thm:step-identity`, "The gauge fixing"): for `0 ≤ a ≤ c₈` (in use `a = 2 ε_n`),
`√N · 6h² a ≤ ϱ_m/40`, `h = (L - 1)/2`.  Indeed `6h² ≤ 3L²/2`, while `10 B₃ L² c₈ ≤ a^v_1`,
`2 B₃ a^v_1 ≤ a^v_0` and `B₃ ≥ 1` give `20 L² c₈ ≤ a^v_0`, and `3 √N a^v_0 ≤ ϱ_m` since
`a^v_0 ≤ c₂` (`three_mul_sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst`). -/
theorem MinimiserConstants.IsC₈Choice.sqrt_mul_le_meanRadiusOf [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (h : K.IsC₈Choice hr hG eMc O) (hL : 2 ≤ L) {a : ℝ} (ha : 0 ≤ a) (haO : a ≤ O.c₈) :
    Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * a) ≤ GaugeGroup.meanRadiusOf r / 40 := by
  have hm := three_mul_sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst (G := G) hr.pos.le hL
    K.a₀v_le_regAvgSmallConst
  have hh : (((L - 1) / 2 : ℕ) : ℝ) * 2 ≤ L := by
    exact_mod_cast (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hh0 : (0 : ℝ) ≤ (((L - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc₈ : 0 ≤ O.c₈ := ha.trans haO
  have hB := K.one_le_B₃
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 * O.c₈ := by positivity
  -- `20 L² c₈ ≤ a^v_0`
  have h20 : 20 * ((L : ℝ) ^ 2 * O.c₈) ≤ K.a₀v := by
    have h10 : 10 * ((L : ℝ) ^ 2 * O.c₈) ≤ K.a₁v := by
      nlinarith [h.ten_mul_B₃_mul_le]
    nlinarith [K.two_mul_B₃_mul_a₁v_le, K.a₁v_pos]
  -- `6 h² a ≤ 3/2 L² c₈`
  have h6 : 6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * a ≤ 3 / 2 * ((L : ℝ) ^ 2 * O.c₈) := by
    have hsq : (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 4 ≤ (L : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul hsq haO ha (by positivity)]
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h6 hN, mul_le_mul_of_nonneg_left h20 hN]

namespace HistoryTests

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The bounds on the parameters of the tests in the setting of `thm:minimiser`**
(`MinimiserConstants.parameterBounds_cubeTestParams`). -/
theorem MinimiserSetting.parameterBounds (hS : H.MinimiserSetting K hr hG eMc) :
    H.cubeTest.ParameterBounds :=
  hS.cubeTest_eq ▸ K.parameterBounds_cubeTestParams hr hG hS.L_eq (hS.L_eq ▸ hS.R₂_mul_M₁_le)
    hS.eMc_le_eM₂

variable {hk : n < C.k} {ℓ : Label C n}

/-- **In the setting of `thm:step-identity`, the field where the tests of a step pass lies in the
domain of the mean of the radius `ϱ_m`** (Core, the proof of `thm:step-identity`, "The gauge
fixing", with `lem:moved-transports`(iii)) at every point of `T^{(n)}` whose block of order one has
its centre in `Ω^∼_{n+1}`: the radius `√N · 6h² · 2ε_n` of `PlaquetteTestsHold.meanDomain` is at
most `ϱ_m/40` by the choice of `c₈` (`MinimiserConstants.IsC₈Choice.sqrt_mul_le_meanRadiusOf`).
So there the transports `V_n(y, x)` of the rule `m` are the mean transports `V_n(Γ_{y,x})`
(`TransportRule.mean_transport_of_meanDomain`). -/
theorem StepIdentitySetting.meanDomain_of_stepTestsPass
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (σ : ℓ.StepChoice hk)
    {Vn : GField G (C.cellNum n)} (hT : H.StepTestsPass ℓ σ Vn) {z : Site (C.cellNum n)}
    (hz : (C.cells (n + 1) hk).centre
        (CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
      (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (n + 1) hk).Idx))) :
    C.MeanDomain hk (GaugeGroup.meanRadiusOf r) Vn.toConfig z := by
  have hρ := GaugeGroup.meanRadiusOf_pos hr.pos
  refine T.holds.meanDomain T.minimiserSetting.parameterBounds T.hyp.numbers hT ?_
    ((GaugeGroup.meanRadiusOf_le_inv_1024 r).trans (by norm_num)) hz
  have hL : 2 ≤ L := T.minimiserSetting.L_eq ▸ (by have := C.three_le_L; omega)
  rw [T.minimiserSetting.L_eq]
  refine (T.isOldTestsConstants.isC₈Choice.sqrt_mul_le_meanRadiusOf hL (by positivity)
    T.hyp.numbers.two_mul_toReal_ε_le).trans ?_
  linarith

end HistoryTests

end WilsonLoop

end CoreLean
