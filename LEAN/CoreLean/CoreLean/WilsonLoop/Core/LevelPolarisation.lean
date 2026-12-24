module

public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.LevelRegularTerms
public import CoreLean.WilsonLoop.Core.ZeroCouplingLimit
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The polarisations of the levels at small momenta

The functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level `j + 1` on a torus of the
chain (`ZeroCouplingSetting.levelFunction`) is, up to a constant, the sum of the family
`𝐄^{(j+1)}_0` of order zero of the step `j + 1` ([WL] `lem:zero-coupling-family`), which is a
family of regular terms with the constants of Core `thm:small-field-step` (Supplement
`S-lem:zero-order-family`).  Core `prop:polarisation` therefore applies to it: its kernel
`Π_{μν}(x)` decays exponentially (`prop:polarisation`(i)), and its moments of the orders `0`, `1`,
`2` are `0`, `0` and those of the tensor `β(δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} - 2δ_{μν}δ_{κλ})`, up to
an error exponentially small in the side of the torus (`prop:polarisation`(iv),
`eq:polarisation-moments`).  These two properties are read off upstream's `prop_polarisation`
(`exists_polarisationKernel_bounds`), the functional of the level being given by regular terms
(`ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction`, sorried).

From them, by the expansion of the symbols to the second order (`Core/KernelSymbol.lean`):

* the coefficients `b_{j+1}` are bounded uniformly in `j` (the bound `C_b` of
  `S-lem:zero-order-family`);
* the symbol `Π̂_{j+1}(θ)` of the polarisation of the level is `β_{j+1}(|θ|² δ_{μν} - θ_μ θ_ν)`
  up to `C|θ|³ + ε(m)`, with `ε(m) → 0` along the chain (the proof of Supplement
  `S-prop:gaussian-total`, "The symbols", for the part `Π_j` of `R_j = Π_j - b_j Π^a_j`).

## Main statements

* `exists_abs_polarisationKernel_levelFunction_le`: the decay of the kernels of the
  levels, Core `prop:polarisation`(i).
* `exists_abs_polarisationKernel_levelFunction_moments_le`: their moments, Core
  `prop:polarisation`(iv).
* `exists_abs_zeroCouplingCoeff_le`: `|b_{j+1}| ≤ C_b` for all `j`.
* `exists_norm_polarisationSymbol_levelFunction_sub_le`:
  `‖Π̂_{j+1}(θ) - β_{j+1}(|θ|² - θθᵀ)‖ ≤ C |θ|³ + ε(m)`.

## Implementation notes

* **Units.**  The kernel of the level `j + 1` lives on the lattice `T^{(j+1)}`, in its units: the
  coordinates `x̃ = ZMod.valMinAbs x` are the source's `n(x) = x / a_{j+1}`, and the side
  `ℓ_𝕋 / a_{j+1}` of the torus is `(P.chainScales n m).cellNum (j + 1)`, at least `2L^{e+m+1}`
  (`Scales.cellNum_succ_torusChain_le_cellNum`).
* **The distance.**  The decay is stated with `|x̃|_∞`, which is at most the distance of the torus
  used in Core `prop:polarisation`(i), as in the proof of `S-prop:gaussian-total`.

## References

* Core `prop:polarisation`(i),(iv), `eq:polarisation-moments`.
* Supplement `S-lem:zero-order-family`, the proof of `S-prop:gaussian-total` ("The symbols").
* [WL] `lem:zero-coupling-family`.
-/

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The kernels of the levels -/

/-- **The decay of the kernels of the levels** (Core `prop:polarisation`(i), for the family
`𝐄^{(j+1)}_0` of order zero, a family of regular terms with the constants of Core
`thm:small-field-step` by Supplement `S-lem:zero-order-family`; [WL] `lem:zero-coupling-family`
identifies its sum with the functional of the level up to a constant): in the regime there are
numbers `C ≥ 0` and `δ > 0` such that on every torus of the chain which admits the step `n + 1`, at
every level `j + 1 ≤ n + 1`, `|Π_{μν}(x)| ≤ C e^{-δ|x̃|_∞}` (`IsExpDecay`), with the coordinates
`x̃ ∈ (-ℓ/2, ℓ/2]^4` of `x` in the units of `T^{(j+1)}`.  The source's numbers are `C = C_9 E_0` and
`δ = δ_4`, which depend on the constants of the construction only; `|x̃|_∞` is at most the distance
of the torus of the source. -/
theorem exists_abs_polarisationKernel_levelFunction_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (μ ν : Fin 4),
          IsExpDecay C δ (polarisationKernel (P.levelFunction n m j) μ ν) := by
  refine ZeroCouplingSetting.eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, -, hP₀, hrep⟩ :=
    ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction (G := G) hL h49 hsimple
  filter_upwards [hrep] with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, hrep⟩
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_polarisationKernel_bounds G.lieInput_of_compactSpace
    (isClosed_mats G) G.isConnected_carrier hsimple R₀ P₀ hP₀ P.e hα₀ hα₁ hE₀ (by linarith)
  refine ⟨C, δ, hC, hδ, fun n m hstep j μ ν ↦ ?_⟩
  obtain ⟨r⟩ := hrep n m hstep j
  exact (hb r μ ν).1

/-- **The moments of the kernels of the levels** (Core `prop:polarisation`(iv),
`eq:polarisation-moments`, for the family `𝐄^{(j+1)}_0` of order zero, Supplement
`S-lem:zero-order-family`): in the regime there are numbers `C ≥ 0` and `δ > 0` such that on every
torus of the chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1`, the moments of the
kernel `Π_{μν}` of the orders `0`, `1`, `2` are `0`, `0` and `β T_{μνκλ}`, with the coefficient
`β = β(f_{j+1})` of the level (`levelMoment`) and the tensor `T` (`polarisationTensor`), each up to
`C e^{-δ ℓ/4}`, with the side `ℓ` of the torus in the units of `T^{(j+1)}`.  The source's numbers
are `C = C_9 E_0` and `δ = δ_4`. -/
theorem exists_abs_polarisationKernel_levelFunction_moments_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : Fin (n + 1)) (μ ν : Fin 4),
        |∑ x, polarisationKernel (P.levelFunction n m j) μ ν x| ≤
            C * Real.exp (-δ * (P.chainScales n m).cellNum (j + 1) / 4) ∧
          (∀ κ, |∑ x, polarisationKernel (P.levelFunction n m j) μ ν x * ((x κ).valMinAbs : ℝ)| ≤
            C * Real.exp (-δ * (P.chainScales n m).cellNum (j + 1) / 4)) ∧
          ∀ κ l, |(polarisationMoment (P.levelFunction n m j) μ ν κ l : ℝ) -
              P.levelMoment n m j * polarisationTensor μ ν κ l| ≤
            C * Real.exp (-δ * (P.chainScales n m).cellNum (j + 1) / 4) := by
  refine ZeroCouplingSetting.eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, -, hP₀, hrep⟩ :=
    ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction (G := G) hL h49 hsimple
  filter_upwards [hrep] with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, hrep⟩
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_polarisationKernel_bounds G.lieInput_of_compactSpace
    (isClosed_mats G) G.isConnected_carrier hsimple R₀ P₀ hP₀ P.e hα₀ hα₁ hE₀ (by linarith)
  refine ⟨C, δ, hC, hδ, fun n m hstep j μ ν ↦ ?_⟩
  obtain ⟨r⟩ := hrep n m hstep j
  exact (hb r μ ν).2

/-- `cellNum (j + 1) ≥ 2 L^{m+1}` on the torus `𝕋_m` of the chain, so that the errors
`C e^{-δ ℓ/4}` of the level `j + 1` are at most `C e^{-δ L^{m+1}/2}`, one sequence for all steps and
levels. -/
theorem ZeroCouplingSetting.exp_neg_mul_cellNum_div_four_le (P : ZeroCouplingSetting G L)
    {δ : ℝ} (hδ : 0 ≤ δ) {n m i : ℕ} (hi : i ≤ n + 1) :
    Real.exp (-δ * (P.chainScales n m).cellNum i / 4) ≤
      Real.exp (-δ * (L : ℝ) ^ (m + 1) / 2) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := P.three_le_L; omega)
  have hle : (2 * L ^ (P.e + m + 1) : ℝ) ≤ (P.chainScales n m).cellNum i := by
    exact_mod_cast Scales.cellNum_succ_torusChain_le_cellNum hi
  have hpow : (L : ℝ) ^ (m + 1) ≤ L ^ (P.e + m + 1) :=
    pow_le_pow_right₀ hL (by omega)
  refine Real.exp_le_exp.2 ?_
  rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ two_pos four_pos]
  nlinarith

/-- `e^{-δ L^{m+1}/2} → 0` along the chain. -/
theorem ZeroCouplingSetting.tendsto_exp_neg_mul_pow_div_two (P : ZeroCouplingSetting G L)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ ↦ Real.exp (-δ * (L : ℝ) ^ (m + 1) / 2)) atTop (𝓝 0) := by
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := P.three_le_L; omega)
  have h : Tendsto (fun m : ℕ ↦ δ / 2 * (L : ℝ) ^ (m + 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hL).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by positivity)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun m ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-! ### The coefficients -/

/-- **The coefficients `b_{j+1}` are bounded** (Supplement `S-lem:zero-order-family`, the last
assertion): in the regime there is a number `C_b ≥ 0` with `|b_{j+1}| ≤ C_b` for every `j`.  The
moment `β(F_m) = Σ_x Π_{12}(x) x̃₁ x̃₂` is at most `C Σ_{v ∈ ℤ^4} |v|_∞² e^{-δ|v|_∞}` by the decay
of the kernel (`exists_abs_polarisationKernel_levelFunction_le`), and `b_{j+1}` is its limit
(`tendsto_zeroCouplingMoment`). -/
theorem exists_abs_zeroCouplingCoeff_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ j, |zeroCouplingCoeff P j| ≤ Cb := by
  filter_upwards [exists_abs_polarisationKernel_levelFunction_le hsimple,
    tendsto_zeroCouplingMoment hsimple] with P ⟨C, δ, hC, hδ, hK⟩ hlim
  refine ⟨C * expMoment 4 2 δ, mul_nonneg hC (expMoment_nonneg 2 δ), fun j ↦ ?_⟩
  refine le_of_tendsto (hlim j).abs ?_
  filter_upwards [Scales.eventually_admitsStep_torusChain] with m hm
  rw [← P.levelMoment_last, ZeroCouplingSetting.levelMoment, polarisationBeta,
    polarisationMoment_eq_sum]
  exact abs_sum_mul_valMinAbs_mul_valMinAbs_le hδ (hK j m hm (Fin.last j) 0 1) 0 1

/-! ### The symbols of the levels -/

/-- **The symbols of the polarisations of the levels at small momenta** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", for the part `Π_{j+1}`): in the regime there are a number
`C ≥ 0` and numbers `ε(m) ≥ 0`, `ε(m) → 0` along the chain, such that on every torus `𝕋_m` of the
chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1` and every momentum `θ` of
`T^{(j+1)}`, `‖Π̂_{j+1}(θ) - β_{j+1}(|θ|² δ_{μν} - θ_μ θ_ν)‖ ≤ C|θ|³ + ε(m)`, with the coefficient
`β_{j+1}` of the level (`levelMoment`).  The expansion of `e^{iθ·x̃}` to the second order
(`norm_sum_mul_planeWave_sub_le_of_moments`), with the decay and the moments of the kernel
(`exists_abs_polarisationKernel_levelFunction_le`,
`exists_abs_polarisationKernel_levelFunction_moments_le`), gives each entry; the operator norm is at
most `4` times the largest entry (`Matrix.l2_opNorm_le_of_norm_apply_le`). -/
theorem exists_norm_polarisationSymbol_levelFunction_sub_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))),
            ‖polarisationSymbol (P.levelFunction n m j) (planeWave θ) -
                (P.levelMoment n m j : ℂ) • transverseSymbol (momentum θ)‖ ≤
              C * (∑ μ, momentum θ μ ^ 2) ^ (3 / 2 : ℝ) + ε m := by
  filter_upwards [exists_abs_polarisationKernel_levelFunction_le hsimple,
    exists_abs_polarisationKernel_levelFunction_moments_le hsimple] with
    P ⟨C₁, δ₁, hC₁, hδ₁, hK⟩ ⟨C₂, δ₂, hC₂, hδ₂, hM⟩
  set c : ℝ := 1 + 4 * Real.pi + 8 * Real.pi ^ 2
  have hc : 0 ≤ c := by positivity
  have hS := expMoment_nonneg (d := 4) 3 δ₁
  refine ⟨4 * (C₁ * 8 * expMoment 4 3 δ₁ / 6), by positivity,
    fun m ↦ 4 * (c * (C₂ * Real.exp (-δ₂ * (L : ℝ) ^ (m + 1) / 2))), ?_,
    fun m ↦ by positivity, fun n m h j θ ↦ ?_⟩
  · simpa using ((P.tendsto_exp_neg_mul_pow_div_two hδ₂).const_mul C₂).const_mul c |>.const_mul 4
  set p := momentum θ
  set s := ∑ i, |p i|
  set ρ := ∑ μ, p μ ^ 2
  set ε := C₂ * Real.exp (-δ₂ * (P.chainScales n m).cellNum (j + 1) / 4)
  have hs₀ : 0 ≤ s := by positivity
  have hs : s ≤ 4 * Real.pi := by
    calc s ≤ ∑ _i : Fin 4, Real.pi := Finset.sum_le_sum fun i _ ↦ abs_momentum_le θ i
      _ = 4 * Real.pi := by simp
  have hs₂ : s ^ 3 ≤ 8 * ρ ^ (3 / 2 : ℝ) := by
    have h₂ := sum_abs_le_sqrt_card_mul_sqrt_sum_sq p
    rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq two_pos.le] at h₂
    calc s ^ 3 ≤ (2 * √ρ) ^ 3 := pow_le_pow_left₀ hs₀ h₂ 3
      _ = 8 * √ρ ^ 3 := by ring
      _ = 8 * ρ ^ (3 / 2 : ℝ) := by rw [Real.sqrt_pow_eq_rpow (by positivity)]; norm_num
  have hε : ε ≤ C₂ * Real.exp (-δ₂ * (L : ℝ) ^ (m + 1) / 2) :=
    mul_le_mul_of_nonneg_left
      (P.exp_neg_mul_cellNum_div_four_le hδ₂.le (Nat.succ_le_succ j.is_le)) hC₂
  -- each entry
  have hentry (μ ν : Fin 4) :
      ‖(polarisationSymbol (P.levelFunction n m j) (planeWave θ) -
          (P.levelMoment n m j : ℂ) • transverseSymbol p) μ ν‖ ≤
        C₁ * 8 * expMoment 4 3 δ₁ / 6 * ρ ^ (3 / 2 : ℝ) +
          c * (C₂ * Real.exp (-δ₂ * (L : ℝ) ^ (m + 1) / 2)) := by
    obtain ⟨h₀, h₁, h₂⟩ := hM n m h j μ ν
    have key := norm_sum_mul_planeWave_sub_le_of_moments (A := fun κ l ↦
        P.levelMoment n m j * polarisationTensor μ ν κ l) hδ₁ (hK n m h j μ ν) h₀ h₁
      (fun κ l ↦ by rw [← polarisationMoment_eq_sum]; exact h₂ κ l) θ
    have e : (polarisationSymbol (P.levelFunction n m j) (planeWave θ) -
        (P.levelMoment n m j : ℂ) • transverseSymbol p) μ ν =
        ∑ x, ((polarisationKernel (P.levelFunction n m j) μ ν x : ℝ) : ℂ) * planeWave θ x +
          ((∑ κ, ∑ l, p κ * p l * (P.levelMoment n m j * polarisationTensor μ ν κ l) : ℝ) :
            ℂ) / 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, polarisationSymbol_apply, transverseSymbol_apply,
        ← neg_sum_polarisationTensor_div_two, smul_eq_mul, sub_eq_add_neg]
      congr 1
      simp only [mul_left_comm _ (P.levelMoment n m j), ← Finset.mul_sum]
      push_cast
      ring
    rw [e]
    refine key.trans ?_
    have h₃ : (1 + s + s ^ 2 / 2) * ε ≤ c * (C₂ * Real.exp (-δ₂ * (L : ℝ) ^ (m + 1) / 2)) := by
      have hε₀ : 0 ≤ ε := by positivity
      gcongr
      · nlinarith
    have h₄ : C₁ * s ^ 3 * expMoment 4 3 δ₁ / 6 ≤
        C₁ * 8 * expMoment 4 3 δ₁ / 6 * ρ ^ (3 / 2 : ℝ) := by
      have := expMoment_nonneg (d := 4) 3 δ₁
      calc C₁ * s ^ 3 * expMoment 4 3 δ₁ / 6 ≤ C₁ * (8 * ρ ^ (3 / 2 : ℝ)) *
          expMoment 4 3 δ₁ / 6 := by gcongr
        _ = _ := by ring
    linarith
  refine (l2_opNorm_le_of_norm_apply_le _ hentry).trans_eq ?_
  rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) * (4 : ℕ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

end CoreLean.WilsonLoop
