module

public import CoreLean.WilsonLoop.Core.LevelGammaBounds
public import CoreLean.WilsonLoop.Core.OneLoopCoerciveIntegrand
public import CoreLean.WilsonLoop.Core.OneLoopFibreShift

/-!
# The loop of the current term has uniform one-loop symbols

The loop `½ 𝓕_{jj}[j₁ B, j₁ B]` of Supplement `S-prop:current-terms`(d) is the one-loop integrand of
the family `B ↦ Γ̃^{(j)}(1, Qᵀ B)`.  The family has symbols of the degree `0` with the cost `1` of
an insertion, and at `B = 0` it is coercive, both uniformly in the level and the torus.  So its
integrand is `ρ_χ + ρ'_{χ - ψ_q}` with one-loop fibre symbols of the total degree `2`.

## Main statements

* `ZeroCouplingSetting.exists_eventually_mul_sq_le_inner_levelStepGamma_one_zero`: the operator of
  the step at `U = 1` and the current `0` is coercive, uniformly in the level and the torus.
* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_blochFibreIntegrand_windowLoopFamily`: the
  symbols of the loop and their bounds.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`,
  `S-lem:coercive-step`; Core `thm:unit-lattice`(i).
-/

@[expose] public section

open Filter Representation AddAction Topology Module
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The operator of the step at `U = 1` and the current `0` is coercive** with a constant which
depends on `L` and `G` only (Core `thm:unit-lattice`(i); Supplement `S-lem:coercive-step`,
`S-prop:current-terms`(c)). -/
theorem exists_eventually_mul_sq_le_inner_levelStepGamma_one_zero [ConnectedSpace G.carrier] :
    ∃ γ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m j : ℕ) (hj : j ≤ n) f,
      γ * ‖f‖ ^ 2 ≤ ⟪f, P.levelStepGamma n m j hj 1 0 f⟫_ℝ := by
  obtain ⟨γ, hγ, h⟩ := exists_eventually_mul_sum_norm_sq_le_unitRealForm (G := G) (L := L)
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [h, eventually_stepGamma_zero_levelUnitData_one] with P hP hΓ n m j hj f
  have h0 := (hP n m j hj).self_of_nhds
  rw [P.levelMinimiser_zero m hj] at h0
  have h1 := UnitFormData.mul_norm_sq_le_inner_starGamma (d := P.levelUnitData n m j hj 1) h0 f
  rwa [← hΓ n m j hj, ← levelStepGamma_zero] at h1

/-- The number of the star bonds in a cell of the last level. -/
theorem card_starCell_le (L j : ℕ) :
    Fintype.card {d : Fin 4 × (Fin 4 → Fin (L ^ (j + 1 - j))) // ¬IsCentralCellBond L _ d} ≤
      4 * L ^ 4 := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  simp

/-- **Symbols and uniform estimates of the loop on the fibres** (Supplement
`S-prop:current-terms` (d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`): the one-loop integrand
(`blochFibreIntegrand`) of the family `B ↦ Γ̃^{(j)}(1, Qᵀ B)` (`windowLoopFamily`), analytic and
covariant, at the characters off the external subgroup. It is a sum of terms with internal lines at
`χ, χ + ψ_q` and at `χ - ψ_q, χ`, of total degree at most two, with a constant uniform in the step
and in the regime.

The trace of the first term in the log determinant Hessian contains the second
derivative of the operator. In a differentiated
inverse the two orders of the insertions give the two shifts. Reading both at `χ`
before the change of variable would require regularity at `χ = ψ_q` for the term
with internal line `χ - ψ_q` when `2q ≠ 0`. The equality here is pointwise, before
any sum over characters. -/
theorem exists_oneLoopFibreSymbol_blochFibreIntegrand_windowLoopFamily [ConnectedSpace G.carrier] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ ρ ρ' : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
            blochFibreIntegrand
                ((P.levelSets j m j le_rfl).complexStarRep
                  (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j)
                  G.lieInput_of_compactSpace)
                (RealForm.piLp (fun _ : (P.levelSets j m j le_rfl).starBonds ↦
                  LieSpace.realForm G.lieInput_of_compactSpace) 2)
                (Ring.inverse (P.windowLoopFamily j m 0)) (P.windowLoopFamily j m) q χ =
              ρ.fibre m q χ + ρ'.fibre m q (χ - planeWave q) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, le_rfl, .of_forall fun P ↦ absurd P.odd_L (by decide)⟩
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨γ, hγ, hc⟩ := exists_eventually_mul_sq_le_inner_levelStepGamma_one_zero (G := G) (L := L)
  obtain ⟨M₀, hM₀, hf⟩ := exists_eventually_isLevelStepFactors (G := G) (L := L)
  set M := levelGammaConst G L M₀
  set C := 2 * coerciveInverseConst γ M * M + 8 * coerciveInverseConst γ M ^ 2 * M ^ 2
  refine ⟨64 * ((4 * L ^ 4 : ℕ) * finrank ℂ 𝔤ᶜ) * max C 0, by positivity, ?_⟩
  filter_upwards [hc, hf] with P hc hf j
  have hA := (hf j j le_rfl).isOneLoopStarBond_levelRegularGamma le_rfl
  have e (m : ℕ) (B) : LinearMap.toContinuousLinearMap (P.levelRegularGamma j m j le_rfl
      (WithLp.toLp 2 (P.currentAverageField j m B))) = P.windowLoopFamily j m B :=
    congrArg (fun c ↦ LinearMap.toContinuousLinearMap (P.levelRegularGamma j m j le_rfl c))
      (P.toLp_currentAverageField j m B)
  have hA' : P.IsOneLoopStarBond j j le_rfl (fun m ↦ P.windowLoopFamily j m) 0 1 M :=
    hA.congr fun m _ B ↦ e m B
  obtain ⟨τ, τ', h⟩ := hA'.exists_oneLoopFibreSymbol_blochFibreIntegrand_of_coercive
    (P.tendsto_chainScales_cellNum j (j + 1)) hγ (.of_forall fun m _ f ↦ by
      beta_reduce
      rw [windowLoopFamily_zero]
      exact hc j m j le_rfl f) (d := 2) (by norm_num)
  have hd : (finrank ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (j + 1 - j))) //
      ¬IsCentralCellBond L _ d} → 𝔤ᶜ) : ℝ) ≤ (4 * L ^ 4 : ℕ) * finrank ℂ 𝔤ᶜ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (card_starCell_le L j)
  have hM : 0 ≤ M := hA.nonneg
  have hγM : 0 ≤ coerciveInverseConst γ M := by
    unfold coerciveInverseConst
    positivity
  have h₀ : 0 ≤ C := by positivity
  have hC := mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 64))
    (le_max_left C 0) h₀ (by positivity)
  exact ⟨τ.mono hC, τ'.mono hC, h⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
