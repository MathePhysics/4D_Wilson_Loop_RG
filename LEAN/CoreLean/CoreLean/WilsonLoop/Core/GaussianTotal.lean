module

public import CoreLean.WilsonLoop.Core.LevelLift
public import CoreLean.WilsonLoop.Core.LevelLiftPolarisation
public import CoreLean.WilsonLoop.Core.LevelPolarisation
public import CoreLean.WilsonLoop.Core.MinimalSymbolTaylor
public import CoreLean.WilsonLoop.Core.PolarisationFourier
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.Core.ZeroCouplingLimit

@[expose] public section

/-!
# The total of the Gaussian factors

Supplement `S-prop:gaussian-total`: on a torus of the chain `𝔗_∞` which admits the step `k`, the
symbol of the polarisation of `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const` is
`Φ_k Δ̂_k(p)`, `Φ_k = Σ_{j=1}^k b_j`, up to `C_G + ε_k(p)`.  The Supplement proves it in three
steps, which are here named theorems:

* **the reduction** (`S-lem:level-lift`(iv),(v)): the difference of the two polarisations is the
  sum over the levels `j ≤ k` of the forms `R_j = Π_j - b_j Π^a_j` of the levels, read on the fields
  `V_j = a_j Q_j H_k B` (`polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`, from
  `polarisationSymbol_gaussianTotal_eq_sum_symbolForm` and
  `star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`);
* **the symbols** `r_j` of the `R_j` have the relations `S-eq:level-symbols` with `α = 1/4`
  (`polarisationSymbol_levelFunction_annihilates`, `exists_norm_levelSymbol_le`);
* **the sum** over the levels (`S-lem:level-sums`, `norm_sum_symbolForm_levelField_le`).

## Main definitions

* `ZeroCouplingSetting.gaussianTotal P n m`: `B ↦ Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))`, the
  function `ℒ_{n+1}` of `S-prop:gaussian-total` up to a constant.
* `ZeroCouplingSetting.levelSymbol P n m j`: the symbol
  `r_{j+1}(θ) = Π̂_{j+1}(θ) - b_{j+1} Δ̂_{j+1}(θ)` of the form `R_{j+1}` of the level `j + 1`.

## Main statements

* `polarisation_levelFunction_bondGradient`: the polarisations of the levels vanish on the
  gradients (Core `prop:polarisation`(iii), upstream's `prop_polarisation` through
  `ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction`).
* `polarisationSymbol_levelFunction_annihilates`: `Π̂_{j+1}(θ) v(θ) = 0 = v(θ)^* Π̂_{j+1}(θ)`, the
  first two relations `S-eq:level-symbols`, from `polarisation_levelFunction_bondGradient`,
  `levelFunction_comp_translateBond` and `contDiffAt_levelFunction`, by
  `polarisationSymbol_annihilates`.
* `exists_norm_levelSymbol_le_cube`: `‖r_{j+1}(θ)‖ ≤ C |θ|³ + ε_𝕋`, from the expansions of the
  symbols of the levels and of the action (`Core/LevelPolarisation.lean`,
  `Core/MinimalSymbolTaylor.lean`), and
  `exists_norm_levelSymbol_le`: `‖r_{j+1}(θ)‖ ≤ C_R |θ|^{5/2} + ε_𝕋`, the third relation.
* `gaussianTotal_comp_latticeSymm`: `ℒ_{n+1}` is invariant under the symmetries of `T^{(n+1)}`
  (stronger than the source's use of it), from the invariance of every term
  (`levelNormalisation_levelMinimiser_comp_latticeSymm`).
* `polarisationForm_gaussianTotal_planeWaveField`: `S-lem:level-lift`(iv) for the Gaussian total on
  a plane wave, `Π_ℒ(B^*, B) = Σ_j Π_{j+1}(V_{j+1}^*, V_{j+1})`, from its form for one level
  (`polarisationForm_comp_chainMinimiser_planeWaveField`, `Core/LevelLiftPolarisation.lean`).
* `polarisationSymbol_gaussianTotal_eq_sum_symbolForm`: the same read on the symbols, by
  `S-eq:symbol-plane-wave` and `S-eq:level-form-symbol` (`Core/PolarisationFourier.lean`);
  `polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`: the reduction, from it and
  `S-lem:level-lift`(v) on the symbols (`star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`).
* `exists_gaussianTotal_symbol_sub_le`: **`S-prop:gaussian-total`**, from the three and
  `S-lem:level-sums`.

## Implementation notes

* **Indices.**  `Z^{(j)}` is the normalisation of the step from the scale `j` to `j + 1`, so that
  the source's level `j + 1` carries the functional `log Z^{(j)}(U_{j+1}(e^{iB'}))` and the
  coefficient `b_{j+1} = zeroCouplingCoeff P j`; the levels are indexed by `j : Fin (n + 1)`.
* **The family of order zero.**  The source's `Π_{j+1}` is the polarisation of the family
  `𝐄^{(j+1)}_0`; by [WL] `lem:zero-coupling-family`, `Σ_z 𝐄^{(j+1)}_0(U_{j+1}(e^{iB'}), z)` is
  `log Z^{(j)}(U_{j+1}(e^{iB'}))` up to a constant, which has the same polarisation
  (`polarisationSymbol_add_const`).  `ZeroCouplingSetting.levelFunction` is that function, on the
  torus of the step `n + 1` (`Core/ZeroCoupling.lean`).
* **The action.**  The symbol of the polarisation `Π^a_{j+1}` of the action at the scale `j + 1` is
  `Δ̂_{j+1}` (Core `lem:action-coefficient`(i), `prop:momentum-space`(iv)), taken in its closed form
  `minimalSymbol`, as in the statement of `S-prop:gaussian-total`.
* **Norms.**  `‖r(θ)‖` is the operator norm of `ℂ^4` (`Matrix.Norms.L2Operator`).
* **Amplitudes.**  The source's amplitudes are `b ∈ (𝔤^c)^4` with `‖b‖² = Σ_μ tr(b_μ^* b_μ)`.  The
  symbols are matrices of trace-form coefficients (`polarisationKernel`), so the source's form is
  `Σ_a star c^a ⬝ᵥ Π̂ c^a` over the components `c^a ∈ ℂ^4` of `b` in an orthonormal basis of `𝔤`;
  the estimates for every `c ∈ ℂ^4` with `‖c‖² = Σ_μ |c_μ|²` are therefore equivalent to the
  source's.

## References

* Supplement `S-prop:gaussian-total`, `S-lem:level-lift`, `S-lem:level-sums`,
  `S-lem:alias-summability`, `S-lem:zero-order-family`, `S-eq:symbol-plane-wave`.
* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`(iii).
* Core `prop:polarisation`, `lem:action-coefficient`, `lem:minimal-sums`.
-/

open Filter Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The Gaussian total** `B ↦ Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the
chain (Supplement `S-prop:gaussian-total`: `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const`
for `k = n + 1`; the constant does not change the polarisation, `polarisationSymbol_add_const`).
Its last term is `F_m = chainFunction` (`gaussianTotal_eq`). -/
def gaussianTotal (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j : Fin (n + 1), Real.log (P.levelNormalisation n m j j.is_le (P.chainMinimiser n m B))

/-- The Gaussian total is the sum of the earlier steps and `F_m = log Z^{(n)}(U_{n+1}(e^{iB}))`. -/
theorem gaussianTotal_eq (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.gaussianTotal n m B =
      ∑ j : Fin n, Real.log (P.levelNormalisation n m j j.is_lt.le (P.chainMinimiser n m B)) +
        P.chainFunction n m B := by
  rw [gaussianTotal, Fin.sum_univ_castSucc]
  rfl

/-- **The symbol `r_{j+1}` of the form of the level `j + 1`** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols"): `R_{j+1} = Π_{j+1} - b_{j+1} Π^a_{j+1}` has the symbol
`r_{j+1}(θ) = Π̂_{j+1}(θ) - b_{j+1} Δ̂_{j+1}(θ)` at the momenta `θ` of `T^{(j+1)}` (in its units),
with the symbol `Π̂_{j+1}` of the polarisation of the functional of the level (`levelFunction`), the
coefficient `b_{j+1} = zeroCouplingCoeff P j` and the symbol `Δ̂_{j+1}` of the action at the
scale `j + 1` (`minimalSymbol`, `2r + 1 = L^{j+1}`). -/
def levelSymbol (n m : ℕ) (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  polarisationSymbol (P.levelFunction n m j) (planeWave θ) -
    (zeroCouplingCoeff P j : ℂ) • minimalSymbol (Blocks.half L (j + 1)) (momentum θ)

end ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The symbols of the levels -/

/-- **The polarisations of the levels vanish on the gradients** (Core `prop:polarisation`(iii), for
the family `𝐄^{(j+1)}_0` of the level, which is a family of regular terms by
`S-lem:zero-order-family`; the input of the proof of Supplement `S-prop:gaussian-total`, "The
symbols"): in the regime, on every torus of the chain which admits the step `n + 1`, the
polarisation of the functional of every level `j + 1 ≤ n + 1` has `Π_{j+1}(dλ, B) = 0`.

The Core's proof: the functional is invariant under the gauge transformations `g` of `T^{(j+1)}`
near `id` acting on the data `e^{iB}`.  For `ĝ` a gauge transformation of the fine lattice equal
to `g` on `T^{(j+1)}`, `U_{j+1}(V)^ĝ` is minimal for `V^g` (Core `lem:problem-covariance`), hence
in the orbit of `U_{j+1}(V^g)` under `𝒢_𝐁` (`thm:minimiser`(ii)), and `Z^{(j)}` is gauge invariant
(`gaussianNormalisation_gauge`, used with `u ∈ 𝒢_𝐁` in `levelFunction_comp_latticeSymm`); then
Core `lem:ward`(ii), the centre of the simple `𝔤` being trivial, gives `Π(dλ, B) = 0`.  Here
the statement is read off upstream's `prop_polarisation`(iii): the functional of the level is
given by regular terms (`ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction`, [WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`), and
`RegularTermsPresentation.polarisation_bondGradient_eq_zero` transfers (iii). -/
theorem polarisation_levelFunction_bondGradient [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (l : Site ((P.chainScales n m).cellNum (j + 1)) →
          LieSpace G.lieInput_of_compactSpace) B,
          polarisation (P.levelFunction n m j) (bondGradient _ l) B = 0 := by
  refine ZeroCouplingSetting.eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, -, hP₀, hrep⟩ :=
    ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction (G := G) hL h49 hsimple
  filter_upwards [hrep] with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, hrep⟩ n m hstep j l B
  obtain ⟨r⟩ := hrep n m hstep j
  exact r.polarisation_bondGradient_eq_zero (isClosed_mats G) G.isConnected_carrier hsimple hP₀
    hα₀ hα₁ hE₀ (by linarith) l B

/-- **The polarisations of the levels annihilate the gradients** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", the first two relations `S-eq:level-symbols` for `Π_{j+1}`):
in the regime, on every torus of the chain which admits the step `n + 1`, the symbol of the
polarisation of the functional of every level `j + 1 ≤ n + 1` has
`Π̂_{j+1}(θ) v(θ) = 0` and `v(θ)^* Π̂_{j+1}(θ) = 0`, `v(θ) = (e^{iθ_μ} - 1)_μ`: from the vanishing
on the gradients (`polarisation_levelFunction_bondGradient`), the translation invariance
(`levelFunction_comp_translateBond`) and the symmetry of the second derivative
(`contDiffAt_levelFunction`) (`polarisationSymbol_annihilates`). -/
theorem polarisationSymbol_levelFunction_annihilates [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))),
          (polarisationSymbol (P.levelFunction n m j) (planeWave θ)).Annihilates
            (d1sym (momentum θ)) := by
  filter_upwards [polarisation_levelFunction_bondGradient hsimple, contDiffAt_levelFunction]
    with P hgrad hC n m h j θ
  rw [← gradientSymbol_planeWave_eq_d1sym]
  exact polarisationSymbol_annihilates (hC n m h j) (levelFunction_comp_translateBond P h j)
    (hgrad n m h j) _

/-- **The symbols of the levels are small at small momenta** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", the third relation `S-eq:level-symbols` before its
weakening to `α = 1/4`): in the regime there are a number `C ≥ 0` and numbers `ε(m) ≥ 0`,
`ε(m) → 0` along the chain, such that on every torus `𝕋_m` of the chain which admits the step
`n + 1`, at every level `j + 1 ≤ n + 1` and every momentum `θ ≠ 0` of `T^{(j+1)}`,
`‖r_{j+1}(θ)‖ ≤ C |θ|³ + ε(m)`.  The source's `C = (16/3) C' Σ_n |n|_∞³ e^{-δ_R |n|_∞}` and
`ε_𝕋 = 4(1 + 4π + 8π²) ε'` depend on the constants of the construction only and on the side of the
torus in the units of `T^{(k)}`, which is `2L^{e+m+1}` for every step; the proof expands
`e^{iθ·n}` to the second order, with the decay of the kernels (Core `prop:polarisation`(i),
`lem:action-coefficient`(ii), `S-lem:zero-order-family`) and their moments of the orders `0, 1, 2`
(Core `eq:polarisation-moments`, `lem:action-coefficient`(iii), [WL] `lem:infinite-volume`(iii)).

The Lean proof instead expands `Π_{j+1}` and `b_{j+1} Π^a_{j+1}` separately, and reads `Π^a` on
the closed form of its symbol, with `σ_{μν}(p) = 1 + O(|p|²)`
(`MomentumSymbols.abs_sigma_sub_one_le`) in place of `lem:action-coefficient`(ii),(iii):
`r_{j+1} = (Π̂_{j+1} - β_{j+1} T) + (β_{j+1} - b_{j+1}) T - b_{j+1}(Δ̂_{j+1} - T)` with
`T = |θ|² δ_{μν} - θ_μ θ_ν` (`transverseSymbol`) and the coefficient `β_{j+1}` of the level
(`levelMoment`): the first term is the expansion of the kernel of the level
(`exists_norm_polarisationSymbol_levelFunction_sub_le`), the last the expansion of the symbol of
the action, read on its closed form (`exists_norm_minimalSymbol_sub_transverseSymbol_le`), with
`|b_{j+1}| ≤ C_b` (`exists_abs_zeroCouplingCoeff_le`).  The moments of the level `j + 1` on the
torus of the step `n + 1` are compared with `b_{j+1} = zeroCouplingCoeff P j`, which is defined on
the chain of the step `j + 1`, by [WL] `lem:infinite-volume`(iii) at every level of every torus of
every chain, with an error which depends on `m` only
(`exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform`); the re-indexing between the chains is
in its proof (`levelMoment_eq_zeroCouplingMoment`, ledger row 430). -/
theorem exists_norm_levelSymbol_le_cube [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))), θ ≠ 0 →
            ‖P.levelSymbol n m j θ‖ ≤ C * (∑ μ, momentum θ μ ^ 2) ^ (3 / 2 : ℝ) + ε m := by
  filter_upwards [exists_norm_polarisationSymbol_levelFunction_sub_le hsimple,
    exists_abs_zeroCouplingCoeff_le hsimple,
    exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform hsimple] with
    P ⟨C₁, hC₁, ε₁, hε₁, hε₁₀, h₁⟩ ⟨Cb, hCb, hb⟩ ⟨C₃, hC₃, h₃⟩
  obtain ⟨Ca, hCa, ha⟩ := exists_norm_minimalSymbol_sub_transverseSymbol_le
  set η : ℕ → ℝ := fun m ↦ C₃ * Real.exp (-((L : ℝ) ^ (m + 1) / 8))
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := (P.tendsto_exp_neg_mul_pow_div_two (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C₃
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    simp only [η]
    ring_nf
  refine ⟨C₁ + Cb * Ca, by positivity, fun m ↦ ε₁ m + 32 * Real.pi ^ 2 * η m, ?_,
    fun m ↦ by have := hε₁₀ m; positivity, fun n m h j θ _ ↦ ?_⟩
  · simpa using hε₁.add (hη.const_mul (32 * Real.pi ^ 2))
  set p := momentum θ
  set T := transverseSymbol p
  set β := P.levelMoment n m j
  set b := zeroCouplingCoeff P j
  set ρ := ∑ μ, p μ ^ 2
  have e : P.levelSymbol n m j θ =
      (polarisationSymbol (P.levelFunction n m j) (planeWave θ) - (β : ℂ) • T) +
        ((β - b : ℝ) : ℂ) • T - (b : ℂ) • (minimalSymbol (Blocks.half L (j + 1)) p - T) := by
    simp only [ZeroCouplingSetting.levelSymbol, Complex.ofReal_sub, sub_smul, smul_sub, p, b]
    abel
  have hT : ‖T‖ ≤ 32 * Real.pi ^ 2 := by
    refine (norm_transverseSymbol_le p).trans ?_
    have := sum_momentum_sq_le θ
    push_cast at this ⊢
    nlinarith
  have hρ : 0 ≤ ρ ^ (3 / 2 : ℝ) := by positivity
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs]
  have h₂ : |β - b| * ‖T‖ ≤ η m * (32 * Real.pi ^ 2) :=
    mul_le_mul (h₃ n m h j) hT (norm_nonneg _) (by positivity)
  have h₄ : |b| * ‖minimalSymbol (Blocks.half L (j + 1)) p - T‖ ≤ Cb * (Ca * ρ ^ (3 / 2 : ℝ)) :=
    mul_le_mul (hb j) (ha _ p (abs_momentum_le θ)) (norm_nonneg _) hCb
  have h₅ := h₁ n m h j θ
  nlinarith

/-- `|θ|³ ≤ (2π)^{1/2} |θ|^{5/2}` on the momenta, `|θ| ≤ 2π`. -/
theorem sum_momentum_sq_rpow_three_halves_le {K : ℕ} [NeZero K] (θ : Site K) :
    (∑ μ, momentum θ μ ^ 2) ^ (3 / 2 : ℝ) ≤
      (4 * Real.pi ^ 2) ^ (1 / 4 : ℝ) * (∑ μ, momentum θ μ ^ 2) ^ (5 / 4 : ℝ) := by
  set s := ∑ μ, momentum θ μ ^ 2
  have hs : 0 ≤ s := by positivity
  have hs₁ : s ≤ 4 * Real.pi ^ 2 := by exact_mod_cast sum_momentum_sq_le θ
  rw [show (3 / 2 : ℝ) = 1 / 4 + 5 / 4 by norm_num, Real.rpow_add' hs (by norm_num)]
  gcongr

/-- **The third relation `S-eq:level-symbols` with `α = 1/4`** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols"): `‖r_{j+1}(θ)‖ ≤ C_R |θ|^{5/2} + ε(m)` with
`C_R = (2π)^{1/2} C`, from `exists_norm_levelSymbol_le_cube` and `|θ| ≤ 2π`. -/
theorem exists_norm_levelSymbol_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CR : ℝ, 0 ≤ CR ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))), θ ≠ 0 →
            ‖P.levelSymbol n m j θ‖ ≤ CR * (∑ μ, momentum θ μ ^ 2) ^ (5 / 4 : ℝ) + ε m := by
  filter_upwards [exists_norm_levelSymbol_le_cube hsimple] with P hP
  obtain ⟨C, hC, ε, hε, hε₀, hbd⟩ := hP
  refine ⟨C * (4 * Real.pi ^ 2) ^ (1 / 4 : ℝ), by positivity, ε, hε, hε₀,
    fun n m h j θ hθ ↦ (hbd n m h j θ hθ).trans ?_⟩
  rw [mul_assoc]
  gcongr
  exact sum_momentum_sq_rpow_three_halves_le θ

/-- **The symbols of the levels have the relations `S-eq:level-symbols`** with `α = 1/4`, in the
regime: the first two from `polarisationSymbol_levelFunction_annihilates` and the same relations of
`Δ̂` (`minimalSymbol_annihilates`), the third from `exists_norm_levelSymbol_le`. -/
theorem exists_isLevelSymbol_levelSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CR : ℝ, 0 ≤ CR ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
          IsLevelSymbol (P.levelSymbol n m j) (1 / 4) CR (ε m) := by
  filter_upwards [polarisationSymbol_levelFunction_annihilates hsimple,
    exists_norm_levelSymbol_le hsimple] with P htr hbd
  obtain ⟨CR, hCR, ε, hε, hε₀, hbd⟩ := hbd
  refine ⟨CR, hCR, ε, hε, hε₀, fun n m h j ↦ ⟨fun θ ↦ ?_, fun θ hθ ↦ ?_⟩⟩
  · exact (htr n m h j θ).sub ((minimalSymbol_annihilates _ _).smul _)
  · convert hbd n m h j θ hθ using 3
    norm_num

/-! ### The reduction to the levels -/

/-- **The Gaussian total is invariant under the symmetries of `T^{(n+1)}`** near `0`, for every
setting, on every torus of the chain which admits the step `n + 1`: for every isometry `h` of the
lattice `T^{(n+1)}` (`LatticeSymm`), `ℒ_{n+1} ∘ h = ℒ_{n+1}` near `0`.  This is the invariance of
the function itself, stronger than the source's use of it: the proof of Supplement
`S-prop:gaussian-total` reads `Π_ℒ` on its symbol by `S-eq:symbol-plane-wave`, which needs only
the invariance of `Π_ℒ` under the translations (`IsTranslationInvariantCoeff`).  The source's
support for it is that of the terms of the levels: Supplement `S-lem:zero-order-family`, property
(iv) (the isometries which preserve `T^{(j)}`), Core `lem:minimal-sums`(iii) and [WL]
`lem:zero-coupling-family`, as for `levelFunction_comp_latticeSymm`.

The proof is that of `levelFunction_comp_latticeSymm`, at every term `log Z^{(j)}(U_{n+1}(e^{iB}))`
(`levelNormalisation_levelMinimiser_comp_latticeSymm` at the level `n + 1` and the step `j`):
`U_{n+1}(e^{i hB}) = (ĥ⁻¹ U_{n+1}(e^{iB}))^u` (`ZeroCouplingSetting.levelMinimiser_latticeSymm`),
`Z^{(j)}` is gauge invariant at `U_{n+1}(e^{iB})` for `B` near `0` (`gaussianNormalisation_gauge`;
the transports of the step `j` are means there,
`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`) and invariant under the lift `ĥ`
of `h` to the fine lattice, which is the lift of a symmetry of `T^{(j+1)}` (the refinement of `h⁻¹`,
`CubeGrid.liftSymm_refineSymm`; `gaussianNormalisation_latticeSymm`). -/
theorem gaussianTotal_comp_latticeSymm (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (h : LatticeSymm ((P.chainScales n m).cellNum (n + 1))) :
    P.gaussianTotal n m ∘ h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) =ᶠ[𝓝 0]
      P.gaussianTotal n m := by
  filter_upwards [eventually_all.2 fun j : Fin (n + 1) ↦
    levelNormalisation_levelMinimiser_comp_latticeSymm P hm le_rfl j.is_le h] with B hB
  simp only [Function.comp_apply, ZeroCouplingSetting.gaussianTotal]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Real.log ?_
  -- `exact congrArg Real.log (hB j)` hits the maximum recursion depth: unfold the composition
  have := hB j
  rw [Function.comp_apply] at this
  exact this

/-- **The Gaussian total is invariant under the translations of `T^{(n+1)}`** near `0`, for every
setting, on every torus of the chain which admits the step `n + 1`: the hypothesis of
`polarisationForm_planeWaveField` (`IsTranslationInvariantCoeff.of_comp_translateBond`); the
case of the translations of `gaussianTotal_comp_latticeSymm` (`LatticeSymm.fieldEquiv_translation`).
-/
theorem gaussianTotal_comp_translateBond (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.gaussianTotal n m ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0] P.gaussianTotal n m := by
  simpa only [LatticeSymm.fieldEquiv_translation] using
    gaussianTotal_comp_latticeSymm P hm (LatticeSymm.translation a)

/-- **The Gaussian total on a plane wave is the sum of the levels on their fields** (the proof of
Supplement `S-prop:gaussian-total`, "The reduction", from `S-lem:level-lift`(i),(iv)): in the
regime, on every torus `𝕋_m` of the chain which admits the step `n + 1`, for every momentum
`q ≠ 0` of `T^{(n+1)}` and every amplitude `c`,
`Π_ℒ(B^*, B) = Σ_{j ≤ n} Π_{j+1}(V_{j+1}^*, V_{j+1})` for the plane wave `B = c e^{ip·y}`
(`planeWaveField`), with the polarisations of the functionals of the levels (`levelFunction`) on
the complex fields (`polarisationForm`) and the fields
`V_{j+1} = a_{j+1} Q_{j+1} H_{n+1} B` of `T^{(j+1)}`, given by their transforms (`bondField`,
`levelField`).

The source: `Σ_z 𝐄^{(j+1)}_0(U_{n+1}(e^{iB}), z) = 𝗌_{j+1}(B_{j+1}(B))` (`S-lem:level-lift`(i),
Core `lem:minimal-sums`), whose first derivative at `0` vanishes (it is invariant under the
constant gauge transformations, Core `lem:problem-covariance`, and the centre of `𝔤` is trivial)
and whose second derivative `Π_{j+1}` vanishes on the gradients (Core `prop:polarisation`(iii));
so `S-lem:level-lift`(iv) gives `Π_ℒ(B₁, B₂) = Σ_j Π_{j+1}(a_{j+1} Q_{j+1} H_{n+1} B₁,
a_{j+1} Q_{j+1} H_{n+1} B₂)`, which at `B₁ = B^*`, `B₂ = B` is the statement, the operators being
real.  The field `bondField (levelField …)` is `a_{j+1} Q_{j+1} A_*`
(`Scales.bondField_levelField`, `Core/AliasField.lean`), with the minimiser `A_*` of
`S-lem:alias-summability`(ii) in place of `H_{n+1} B`, from which it differs by a gradient, on
which `Π_{j+1}` vanishes (`polarisation_levelFunction_bondGradient`).

The proof: `ℒ_{n+1}` is the sum over the levels of `log Z^{(j)}(U_{n+1}(e^{iB}))`, each of class
`C²` at `0` (`contDiffAt_comp_chainMinimiser`), so its polarisation is the sum of theirs
(`polarisationForm_sum`); `Z^{(j)}` is gauge invariant at the minimal configurations of its level
(`ZeroCouplingSetting.eventually_levelNormalisation_gauge_levelMinimiser`), and each term is
`S-lem:level-lift`(iv) on the plane wave (`polarisationForm_comp_chainMinimiser_planeWaveField`).
That rests on `S-lem:level-lift`(i), proved in `Core/LevelLiftOrbit.lean`
(`eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`), and on one cited statement, the
lift of the plane wave: `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i),(ii)
(`exists_piExtend_linearFineLift_planeWaveField`, `Core/LevelLiftPolarisation.lean`). -/
theorem polarisationForm_gaussianTotal_planeWaveField [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          polarisationForm (P.gaussianTotal n m) (planeWaveField q c) =
            ∑ j : Fin (n + 1), polarisationForm (P.levelFunction n m j)
              (bondField (levelField (P.chainScales n m) (n + 1) (j + 1) q c)) := by
  filter_upwards [contDiffAt_comp_chainMinimiser, contDiffAt_levelFunction,
    polarisation_levelFunction_bondGradient hsimple,
    polarisationForm_comp_chainMinimiser_planeWaveField hsimple]
    with P hC hf hgrad hlevel n m h q hq c
  -- the term of the level `j + 1`, as a function of the configurations of the fine lattice
  let F (j : Fin (n + 1)) (U : Config N (P.chainScales n m).size) : ℝ :=
    Real.log (P.levelNormalisation n m j j.is_le U)
  have hsum : P.gaussianTotal n m = ∑ j, fun B ↦ F j (P.chainMinimiser n m B) := by
    ext B
    simp only [F, ZeroCouplingSetting.gaussianTotal, Finset.sum_apply]
  have hinv (j : Fin (n + 1)) := (P.eventually_levelNormalisation_gauge_levelMinimiser h j).mono
    fun B' hB' u hu ↦ congrArg Real.log (hB' u hu)
  rw [hsum, polarisationForm_sum (F := fun j B ↦ F j (P.chainMinimiser n m B)) _
    fun j _ ↦ hC n m h j (F j) (hinv j) (hf n m h j)]
  exact Finset.sum_congr rfl fun j _ ↦ hlevel n m h j (F j) (hinv j) (hf n m h j)
    (vanishesOnGradients_of_polarisation fun l B ↦ hgrad n m h j l B) q hq c

/-- **The Gaussian total, read on the levels** (the proof of Supplement `S-prop:gaussian-total`,
"The reduction" and "The symbols", from `S-lem:level-lift`(iv)): in the regime, on every torus
`𝕋_m` of the chain which admits the step `n + 1`, for every momentum `q ≠ 0` of `T^{(n+1)}` and
every amplitude `c`, `star c ⬝ᵥ Π̂(p) c = |T^{(n+1)}|⁻¹ Σ_{j ≤ n} Π_{j+1}(V_{j+1})`, with the forms
of the symbols `Π̂_{j+1}` of the polarisations of the functionals of the levels (`symbolForm`,
`levelFunction`) and the fields `V_{j+1} = a_{j+1} Q_{j+1} H_{n+1} B` of the plane wave
`B = c e^{ip·y}` (`levelField`).

The left side is `|T^{(n+1)}|⁻¹ Π_ℒ(B^*, B)` (`S-eq:symbol-plane-wave`,
`polarisationForm_planeWaveField`, with `gaussianTotal_comp_translateBond`), which is
`|T^{(n+1)}|⁻¹ Σ_j Π_{j+1}(V_{j+1}^*, V_{j+1})`
(`polarisationForm_gaussianTotal_planeWaveField`); and each `Π_{j+1}(V_{j+1}^*, V_{j+1})` is the
form of the symbol (`S-eq:level-form-symbol` on `T^{(j+1)}`,
`polarisationForm_bondField_eq_symbolForm`, with `levelFunction_comp_translateBond`), the fields
of the levels having no zero mode (`levelField_zero`). -/
theorem polarisationSymbol_gaussianTotal_eq_sum_symbolForm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              ∑ j : Fin (n + 1),
                symbolForm (fun θ ↦ polarisationSymbol (P.levelFunction n m j) (planeWave θ))
                  (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  filter_upwards [polarisationForm_gaussianTotal_planeWaveField hsimple]
    with P hred n m h q hq c
  rw [star_dotProduct_polarisationSymbol_mulVec_eq_inv_mul
    (.of_comp_translateBond (gaussianTotal_comp_translateBond P h)), hred n m h q hq c]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ polarisationForm_bondField_eq_symbolForm
    (.of_comp_translateBond (levelFunction_comp_translateBond P h j)) ?_
  exact levelField_zero _ (Nat.succ_le_succ j.is_le) (Nat.le_add_left _ _) hq c

/-- **The reduction to the levels** (the proof of Supplement `S-prop:gaussian-total`, "The
reduction", from `S-lem:level-lift`(iv),(v)): in the regime, on every torus `𝕋_m` of the chain
which admits the step `n + 1`, for every momentum `q ≠ 0` of `T^{(n+1)}` and every amplitude `c`,
`star c ⬝ᵥ (Π̂(p) - Φ_{n+1} Δ̂_{n+1}(p)) c = |T^{(n+1)}|⁻¹ Σ_{j ≤ n} R_{j+1}(V_{j+1})`, with the
forms `R_{j+1}` of the symbols `r_{j+1}` (`symbolForm`, `levelSymbol`) and the fields `V_{j+1}` of
the plane wave `B = c e^{ip·y}` (`levelField`): the Gaussian total read on the levels
(`polarisationSymbol_gaussianTotal_eq_sum_symbolForm`, `S-lem:level-lift`(iv)) minus the action
read on the levels (`star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`, `S-lem:level-lift`(v)),
the form being linear in the symbol. -/
theorem polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
              (∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
                minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              ∑ j : Fin (n + 1), symbolForm (P.levelSymbol n m j)
                (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  filter_upwards [polarisationSymbol_gaussianTotal_eq_sum_symbolForm hsimple]
    with P hPi n m h q hq c
  have hDelta (j : Fin (n + 1)) :
      star c ⬝ᵥ (minimalSymbol (Blocks.half L (n + 1)) (momentum q) *ᵥ c) =
      (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ))
        (levelField (P.chainScales n m) (n + 1) (j + 1) q c) :=
    star_dotProduct_minimalSymbol_mulVec_eq_symbolForm (P.chainScales n m)
      (Nat.succ_le_succ j.is_le) (Nat.le_add_left _ _) hq c
  have hr (j : Fin (n + 1)) : P.levelSymbol n m j =
      (fun θ ↦ polarisationSymbol (P.levelFunction n m j) (planeWave θ)) -
        (zeroCouplingCoeff P j : ℂ) • fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ) :=
    rfl
  have hX : star c ⬝ᵥ (((∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
      minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c) =
      (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        ∑ j : Fin (n + 1), (zeroCouplingCoeff P j : ℂ) *
          symbolForm (fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ))
            (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
    rw [smul_mulVec, dotProduct_smul, ← Fin.sum_univ_eq_sum_range (fun j ↦ zeroCouplingCoeff P j),
      Finset.sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hDelta j, Complex.real_smul]
    ring
  rw [sub_mulVec, dotProduct_sub, hPi n m h q hq c, hX]
  simp only [hr, symbolForm_sub, symbolForm_smul, Finset.sum_sub_distrib, mul_sub]

/-- **(a) The Gaussian total** (Supplement `S-prop:gaussian-total`): in the regime, there are a
number `C_G ≥ 0` and numbers `ε(m) → 0` along the chain, both independent of the step, such that
for every step `n + 1`
`|star c ⬝ᵥ (Π̂(p) - Φ_{n+1} Δ̂_{n+1}(p)) c| ≤ (C_G + L^{2(n+1)} ε(m)/|p|²) |c|²`
on every torus `𝕋_m` of the chain which admits the step, for every momentum `p ≠ 0` of `T^{(n+1)}`
and every amplitude `c ∈ ℂ^4`.  Here `Π̂(p)` is the symbol of the polarisation of the Gaussian total
`Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))` (`gaussianTotal`, `polarisationSymbol`) at the plane wave
of `p`, `Φ_{n+1} = Σ_{j=1}^{n+1} b_j` (`zeroCouplingCoeff P j = b_{j+1}`), and `Δ̂_{n+1}` the symbol
of the action (`minimalSymbol`, `2r + 1 = L^{n+1}`).  The source's error is
`ε_k(p) = π² C(0)² L^{2k} ε_𝕋 / (4(1 - L^{-2}) |p|²)`, where `ε_𝕋 → 0` along the chain depends on
the side `ℓ_𝕋` of the torus in the units of `T^{(k)}` and not on `j` or `k` (end of the proof of
`S-prop:gaussian-total`); that side is `2L^{e+m+1}` on `𝕋_m` for every step, so
`ε(m) = π² C(0)² ε_{𝕋_m} / (4(1 - L^{-2}))` is one sequence for all steps, and the factor
`L^{2k}` is kept explicit.  By `S-eq:symbol-plane-wave` and the
trace-form decomposition the bound for every `c ∈ ℂ^4` is the source's bound for every
`b ∈ (𝔤^c)^4` (implementation notes).

The proof is the source's: the reduction to the levels
(`polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`), the relations of the symbols of the
levels (`exists_isLevelSymbol_levelSymbol`), and the sum over the levels (`S-lem:level-sums`,
`norm_sum_symbolForm_levelField_le`), with `C_G = π² C(1/4)² C_R / (4(1 - L^{-1/2}))`. -/
theorem exists_gaussianTotal_symbol_sub_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CG : ℝ, 0 ≤ CG ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          ‖star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
              (∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
                minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c)‖ ≤
            (CG + (L : ℝ) ^ (2 * (n + 1)) * ε m / ∑ i, momentum q i ^ 2) * ∑ μ, ‖c μ‖ ^ 2 := by
  filter_upwards [polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm hsimple,
    exists_isLevelSymbol_levelSymbol hsimple] with P hred hlev
  obtain ⟨CR, hCR, ε, hε, hε₀, hlev⟩ := hlev
  have hL : (1 : ℝ) < L := by exact_mod_cast (by have := P.three_le_L; omega : 1 < L)
  have h₁ : 0 < 1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
  refine ⟨Real.pi ^ 2 * aliasConst (1 / 4) ^ 2 * CR / (4 * (1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))))),
    div_nonneg (by positivity) (mul_pos four_pos h₁).le,
    fun m ↦ Real.pi ^ 2 * aliasConst 0 ^ 2 * ε m / (4 * (1 - ((L : ℝ) ^ 2)⁻¹)), ?_,
    fun n m h q hq c ↦ ?_⟩
  · simpa using (hε.const_mul (Real.pi ^ 2 * aliasConst 0 ^ 2)).div_const
      (4 * (1 - ((L : ℝ) ^ 2)⁻¹))
  have hK : (0 : ℝ) < ((P.chainScales n m).cellNum (n + 1) : ℝ) ^ 4 :=
    pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 4
  rw [hred n m h q hq c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hK]
  refine (norm_sum_symbolForm_levelField_le (P.chainScales n m) (k := n + 1)
    (Nat.le_add_left _ _) _ (by norm_num) (by norm_num) hCR (hε₀ m) (hlev n m h) hq c).trans_eq ?_
  rw [mul_assoc]
  rfl

end CoreLean.WilsonLoop
