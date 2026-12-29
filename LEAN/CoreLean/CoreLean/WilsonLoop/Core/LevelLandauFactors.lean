module

public import CoreLean.WilsonLoop.Core.BoxGradientLower
public import CoreLean.WilsonLoop.Core.LevelGaugeParameterSymbol
public import CoreLean.WilsonLoop.Core.LevelUniformLandau
public import CoreLean.WilsonLoop.Core.UniformLandauGauge

/-!
# The operators of the Landau gauge of a level as factors of the one-loop integrands

The insertions of a current in the operator `G₁(1, c)⁻¹` of a level (Core
`def:landau-operators`(i)–(iii), Supplement `S-eq:g-one-inverse`) contain the operators of the
Landau gauge at `U = 1`: the gauge parameter `λ = G' R Dᵀ`, `D λ`, the propagator `Δ_𝖺⁻¹`, the
average `Q` and the minimiser `H = Δ_𝖺⁻¹ Qᵀ (Q Δ_𝖺⁻¹ Qᵀ)⁻¹`.  Their symbols are periodic, and in
the units of the level they are bounded with their derivatives by a constant which depends on `L`
and `G` only, uniformly in the step, the level and the regime.  So they are regular
factors (`IsRegularFactor`) in the sense of Supplement `S-prop:current-terms`(d).

The source bounds these factors by the decay of the kernels.  Here the bounds are those of
`IsUniformLandau`, that is, the lower bounds of the quadratic forms
(`exists_eventually_isUniformLandau`).

## Main definitions

* `ZeroCouplingSetting.levelMinimiserSymbol`: the symbol of `H`.  That of `λ` is
  `ZeroCouplingSetting.levelLandauGaugeParameterSymbol`.
* `ZeroCouplingSetting.IsLevelLandauFactors`: the five factors are regular factors with a given
  constant.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isLevelLandauFactors`: this holds with one constant for
  all the levels `j ≤ n + 1` of the towers in the regime.

## References

Core `def:landau-operators`, `thm:propagators`(i).  Supplement `S-prop:current-terms`(d),
`S-lem:coercive-step`, `S-sec:symbols` ("Symbols", "Bloch norms").
-/

@[expose] public section

open Filter ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

local notation "e₀" => LieSpace.realForm G.lieInput_of_compactSpace

/-- **The symbol of the minimiser `Δ_𝖺⁻¹ Q_jᵀ (Q_j Δ_𝖺⁻¹ Q_jᵀ)⁻¹`** of the level `j` at `U = 1`
(Core `def:landau-operators`(iii)). -/
def levelMinimiserSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  Ring.inverse (P.levelDeltaASymbol n j p) ∘ₗ
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelAverageSymbol n j p) ∘ₗ
    Ring.inverse ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).averageCovariance
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelDeltaASymbol n j p)
        (P.levelAverageSymbol n j p))

theorem momentumPeriodic_levelMinimiserSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelMinimiserSymbol n j) := fun ℓ hℓ p ↦ by
  simp only [levelMinimiserSymbol, P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ p,
    P.momentumPeriodic_levelDeltaASymbol n j ℓ hℓ p]

/-! ### The units of the level -/

variable (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4))

theorem cellL_levelLandauGaugeParameterSymbol :
    (e₀).cellL e₀ (P.levelLandauGaugeParameterSymbol n j p) =
      landauGaugeParameterL ((e₀).cellL e₀ (P.levelGaugeSymbol n 0 p))
        ((e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) (aseq 1 L j / (L : ℝ) ^ (2 * j)) := by
  rw [levelLandauGaugeParameterSymbol, landauGaugeParameterL, levelDeltaPSymbol,
    ← RealForm.cellL_constraintLaplacian, ← RealForm.cellL_landauProjection, RealForm.adjoint_cellL,
    ← RealForm.cellL_ringInverse, ← RealForm.cellL_comp, ← RealForm.cellL_comp]
  rfl

theorem cellL_levelMinimiserSymbol :
    (e₀).cellL e₀ (P.levelMinimiserSymbol n j p) =
      minimiserL ((e₀).cellL e₀ (P.levelDeltaASymbol n j p))
        ((e₀).cellL e₀ (P.levelAverageSymbol n j p)) := by
  rw [levelMinimiserSymbol, minimiserL, ← RealForm.cellL_averageCovariance, RealForm.adjoint_cellL,
    ← RealForm.cellL_ringInverse, ← RealForm.cellL_ringInverse, ← RealForm.cellL_comp,
    ← RealForm.cellL_comp]

/-- **The gauge parameter in the units of the level**, on the periodic parts. -/
theorem landauGaugeParameterL_unit :
    landauGaugeParameterL (P.unitGradient n j p) (P.unitGaugeAverage n j p) 1 =
      ((((L : ℝ) ^ j)⁻¹ : ℝ) : ℂ) • phaseTwist (boxPosition _) (fun a ↦ boxPosition _ a.2)
        (fun p ↦ (e₀).cellL e₀ (P.levelLandauGaugeParameterSymbol n j p)) p := by
  have hL : (L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne')
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  have h := phaseTwist_landauGaugeParameterL (φ₁ := boxPosition _) (φ₂ := fun a ↦ boxPosition _ a.2)
    (φ₃ := boxPosition _) (D := fun p ↦ (e₀).cellL e₀ (P.levelGaugeSymbol n 0 p))
    (P := fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p))
    (aseq 1 L j / (L : ℝ) ^ (2 * j))
  rw [unitGradient, unitGaugeAverage]
  refine (landauGaugeParameterL_smul_smul (𝕜 := ℂ) (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) _ _
    (r := (L : ℝ) ^ j) hL (Real.sqrt_pos.2 ha).ne' ?_).trans ?_
  · rw [Real.sq_sqrt ha.le, pow_mul', mul_div_cancel₀ _ (pow_ne_zero 2 hL)]
  · simp only [P.cellL_levelLandauGaugeParameterSymbol]
    exact congrArg _ (congrFun h p).symm

/-- **The operator `D λ`** does not depend on the units. -/
theorem comp_landauGaugeParameterL_unit :
    P.unitGradient n j p ∘L
        landauGaugeParameterL (P.unitGradient n j p) (P.unitGaugeAverage n j p) 1 =
      phaseTwist (fun a ↦ boxPosition _ a.2) (fun a ↦ boxPosition _ a.2)
        (fun p ↦ (e₀).cellL e₀
          (P.levelGaugeSymbol n 0 p ∘ₗ P.levelLandauGaugeParameterSymbol n j p))
          p := by
  have hL : (((L : ℝ) ^ j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne'))
  simp only [RealForm.cellL_comp e₀ e₀]
  rw [landauGaugeParameterL_unit, unitGradient, phaseTwist_comp (φ' := boxPosition _), smul_comp,
    comp_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hL, one_smul]
  rfl

/-- **The propagator `Δ_𝖺⁻¹` in the units of the level**, on the periodic parts. -/
theorem ringInverse_landauOperatorL_unit :
    Ring.inverse (landauOperatorL (adjoint (P.unitCurvature n j p) ∘L P.unitCurvature n j p)
        (P.unitGradient n j p) (P.unitAverage n j p) (P.unitGaugeAverage n j p) 1 1) =
      (((((L : ℝ) ^ j) ^ 2)⁻¹ : ℝ) : ℂ) • phaseTwist (fun a ↦ boxPosition _ a.2)
        (fun a ↦ boxPosition _ a.2)
        (fun p ↦ (e₀).cellL e₀ (Ring.inverse (P.levelDeltaASymbol n j p))) p := by
  have hL : ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne')))
  simp only [RealForm.cellL_ringInverse]
  rw [landauOperatorL_unit, Ring.inverse_smul hL, phaseTwist_ringInverse, Complex.ofReal_inv]

/-- **The minimiser does not depend on the units.** -/
theorem minimiserL_unit :
    minimiserL (landauOperatorL (adjoint (P.unitCurvature n j p) ∘L P.unitCurvature n j p)
        (P.unitGradient n j p) (P.unitAverage n j p) (P.unitGaugeAverage n j p) 1 1)
        (P.unitAverage n j p) =
      phaseTwist (fun a ↦ boxPosition _ a.2) (fun b ↦ boxPosition _ b.2)
        (fun p ↦ (e₀).cellL e₀ (P.levelMinimiserSymbol n j p)) p := by
  have hL : ((L : ℝ) ^ j) ^ 2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne'))
  have h := phaseTwist_minimiserL (φ₂ := fun a ↦ boxPosition _ a.2)
    (φ₄ := fun b ↦ boxPosition _ b.2) (h := fun p ↦ (e₀).cellL e₀ (P.levelDeltaASymbol n j p))
    (Q := fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p))
  rw [landauOperatorL_unit, unitAverage]
  refine (minimiserL_smul (𝕜 := ℂ) _ _ hL).trans ?_
  simp only [P.cellL_levelMinimiserSymbol]
  exact (congrFun h p).symm

/-! ### The factors -/

/-- **Five operators of the Landau gauge of a level are regular factors** (Supplement
`S-prop:current-terms`(d)): in the units of the level, the symbols of the gauge parameter `λ`, of
`D λ`, of the propagator `Δ_𝖺⁻¹`, of the average `Q` and of the minimiser `H` are bounded by `M`
with their derivatives, at every momentum.  The other factors of the
Landau gauge in the source's list, `G'`, `R`, `Qᵀ` and `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹`, are not included. -/
structure IsLevelLandauFactors (M : ℝ) : Prop where
  gaugeParameter : IsRegularFactor M fun p ↦
    ((((L : ℝ) ^ j)⁻¹ : ℝ) : ℂ) • (e₀).cellL e₀ (P.levelLandauGaugeParameterSymbol n j p)
  comp_gaugeParameter : IsRegularFactor M fun p ↦
    (e₀).cellL e₀ (P.levelGaugeSymbol n 0 p ∘ₗ P.levelLandauGaugeParameterSymbol n j p)
  propagator : IsRegularFactor M fun p ↦
    (((((L : ℝ) ^ j) ^ 2)⁻¹ : ℝ) : ℂ) • (e₀).cellL e₀ (Ring.inverse (P.levelDeltaASymbol n j p))
  average : IsRegularFactor M fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)
  minimiser : IsRegularFactor M fun p ↦ (e₀).cellL e₀ (P.levelMinimiserSymbol n j p)

/-- **The five operators of the Landau gauge are regular factors with one constant**, which depends
on `L` and `G` only, for the orders `j ≤ n + 1` of every tower in the regime: the levels `j ≤ n` and
the top level `n + 1`. -/
theorem exists_eventually_isLevelLandauFactors [ConnectedSpace G.carrier] :
    ∃ M, 0 ≤ M ∧ ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n + 1 → P.IsLevelLandauFactors n j M := by
  obtain ⟨c, hc, h⟩ := exists_eventually_isUniformLandau (G := G) (L := L)
  -- the norms and the derivatives of the five factors for the derivative bound `16` of the data
  set b : Fin 9 → ℝ := ![c⁻¹ * (1 + c⁻¹ ^ 3),
    c⁻¹ * landauGaugeFactorConst c 16 + 2 * c⁻¹ ^ 2 * (16 + 16) * (1 + c⁻¹ ^ 3), 1 + c⁻¹ ^ 3,
    landauGaugeFactorConst c 16 + 2 * c⁻¹ * (16 + 16) * (1 + c⁻¹ ^ 3), c⁻¹ * c⁻¹,
    4 * c⁻¹ ^ 3 * uniformLandauConst c 16, 1, 16,
    2 * c⁻¹ ^ 2 * c⁻¹ * uniformLandauConst c 16 +
      2 * c⁻¹ * c⁻¹ ^ 2 * (2 * c⁻¹ ^ 2 * uniformLandauConst c 16 + c⁻¹ * 16)] with hb
  set M := ∑ i, |b i| with hMdef
  have hM (i : Fin 9) : b i ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |b i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(1 + (2 + 2)) * M, by positivity, ?_⟩
  filter_upwards [h] with P h n j hj
  have hL : ((L : ℝ) ^ (n + 1 - j))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast P.odd_L.pos))
  have hu (p) := (h n j hj p).mono (K' := 16) (by linarith)
  have h2 (n : ℕ) (a : Fin 4 × (Fin 4 → Fin (L ^ n))) : ‖boxPosition (L ^ n) a.2‖ ≤ 2 :=
    norm_boxPosition_le_two _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact .of_smul_phaseTwist
      (fun ℓ hℓ p ↦ by rw [P.momentumPeriodic_levelLandauGaugeParameterSymbol n j ℓ hℓ p])
      zero_le_two zero_le_two (h2 _) norm_boxPosition_le_two (P.landauGaugeParameterL_unit n j)
      (fun p ↦ (hu p).norm_landauGaugeParameterL_le.trans (hM 0))
      fun p ↦ (hu p).hasFDerivBound_landauGaugeParameterL.mono (hM 1)
  · refine .of_eq_phaseTwist (fun ℓ hℓ p ↦ by
      rw [P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ,
        P.momentumPeriodic_levelLandauGaugeParameterSymbol n j ℓ hℓ p])
      zero_le_two zero_le_two (h2 _) (h2 _) (P.comp_landauGaugeParameterL_unit n j)
      (fun p ↦ (hu p).norm_comp_landauGaugeParameterL_le.trans (hM 2))
      fun p ↦ (hu p).hasFDerivBound_comp_landauGaugeParameterL.mono (hM 3)
  · exact .of_smul_phaseTwist
      (fun ℓ hℓ p ↦ by rw [P.momentumPeriodic_levelDeltaASymbol n j ℓ hℓ p])
      zero_le_two zero_le_two (h2 _) (h2 _) (P.ringInverse_landauOperatorL_unit n j)
      (fun p ↦ (hu p).norm_ringInverse_landauOperatorL_le.trans (hM 4))
      fun p ↦ (hu p).hasFDerivBound_ringInverse_landauOperatorL.mono (hM 5)
  · exact .of_eq_phaseTwist
      (fun ℓ hℓ p ↦ by rw [P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ p])
      zero_le_two zero_le_two (h2 _) (h2 _) (fun _ ↦ rfl)
      (fun p ↦ (hu p).norm_average_le.trans (hM 6))
      fun p ↦ (hu p).average.mono (hM 7)
  · exact .of_eq_phaseTwist
      (fun ℓ hℓ p ↦ by rw [P.momentumPeriodic_levelMinimiserSymbol n j ℓ hℓ p])
      zero_le_two zero_le_two (h2 _) (h2 _) (P.minimiserL_unit n j)
      (fun p ↦ (hu p).norm_minimiserL_le.trans (hM 4))
      fun p ↦ (hu p).hasFDerivBound_minimiserL.mono (hM 8)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
