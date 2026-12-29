module

public import CoreLean.WilsonLoop.Core.LevelCurrentJet
public import CoreLean.WilsonLoop.Core.LevelRegularFactorJet
public import CoreLean.WilsonLoop.Core.WindowLoopBounds
public import CoreLean.WilsonLoop.Core.WindowVertexIntegrand

/-!
# The vertex of the current of the window as a one-loop integrand

The trace of the vertex of the current (`windowVertexTrace`) is the one-loop integrand of the mixed
derivative of `(x, y) ↦ Γ̃^{(j)}(U(x), Q_{j+1}ᵀ y)` (`windowVertexFamily`).  If this family has a
one-loop mixed jet of the degree `0` in which an insertion costs one power of the momentum, the
trace is a sum of two terms with internal lines at `χ, χ + ψ_q` and at `χ - ψ_q, χ`, of total degree
at most two (Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`).

## Main statements

* `ZeroCouplingSetting.exists_oneLoopFibreSymbol_windowVertexTrace_of_isOneLoopMixedJet`.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`,
  `S-lem:coercive-step`.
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

/-- **The family of the vertex of the window has one-loop bounds to the first order in the
background and in the current** (Supplement `S-prop:current-terms`(d)): the degree is `0` and an
insertion costs one power of the momentum. -/
abbrev IsWindowVertexJet (P : ZeroCouplingSetting G L) (j : ℕ) (M : ℝ) : Prop :=
  IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart j m j le_rfl)
    (fun m ↦ P.levelStarChart j m j le_rfl) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j))
    (fun m ↦ P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j))
    (fun m _ p ↦ P.windowVertexFamily j m p) 0 1 M

/-- **Symbols and uniform estimates of the vertex on the fibres** (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`), from the one-loop
bounds of the operators of the step to the first order in the background and in the current. -/
theorem exists_oneLoopFibreSymbol_windowVertexTrace_of_isOneLoopMixedJet [ConnectedSpace G.carrier]
    (hF : ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ j : ℕ, P.IsWindowVertexJet j M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ τ τ' : OneLoopFibreSymbol atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1))
          4 (Matrix (Fin 4) (Fin 4) ℂ) 2 M,
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
            P.windowVertexTrace j m q χ = τ.fibre m q χ + τ'.fibre m q (χ - planeWave q) := by
  obtain ⟨γ, hγ, hc⟩ := exists_eventually_mul_sq_le_inner_levelStepGamma_one_zero (G := G) (L := L)
  obtain ⟨M, hF⟩ := hF
  set C := 2 * coerciveInverseConst γ M * M + 8 * coerciveInverseConst γ M ^ 2 * M ^ 2
  refine ⟨16 * (64 * ((4 * L ^ 4 : ℕ) * finrank ℂ 𝔤ᶜ) * max C 0), by positivity, ?_⟩
  filter_upwards [hc, hF, eventually_analyticAt_windowVertexFamily,
    eventually_windowVertexTrace_eq_mixedFibreIntegrand] with P hc hF ha hT j
  obtain ⟨τ, τ', h⟩ := (hF j).exists_oneLoopFibreSymbol_mixedFibreIntegrand_of_coercive
    (P.tendsto_chainScales_cellNum j (j + 1)) (.of_forall fun m _ ↦ (ha j m).contDiffAt) hγ
      (.of_forall fun m _ f ↦ by
        beta_reduce
        rw [windowVertexFamily_zero]
        exact hc j m j le_rfl f) (d := 2) (by norm_num)
  have hd : (finrank ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (j + 1 - j))) //
      ¬IsCentralCellBond L _ d} → 𝔤ᶜ) : ℝ) ≤ (4 * L ^ 4 : ℕ) * finrank ℂ 𝔤ᶜ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (card_starCell_le L j)
  have hK : 0 ≤ 16 * (64 * finrank ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (j + 1 - j))) //
      ¬IsCentralCellBond L _ d} → 𝔤ᶜ) * C) := τ.bound.nonneg
  have hM : ‖(-(2 : ℝ)⁻¹)‖ * (16 * (64 * finrank ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (j + 1 - j))) //
      ¬IsCentralCellBond L _ d} → 𝔤ᶜ) * C)) ≤
        16 * (64 * ((4 * L ^ 4 : ℕ) * finrank ℂ 𝔤ᶜ) * max C 0) := by
    refine (mul_le_of_le_one_left hK (by norm_num)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (le_max_right C 0))
  refine ⟨(τ.constSMul (-(2 : ℝ)⁻¹)).mono hM, (τ'.constSMul (-(2 : ℝ)⁻¹)).mono hM, ?_⟩
  filter_upwards [h] with m h q hq χ hχ
  rw [hT j m q χ hχ]
  exact (congrArg ((-(2 : ℝ)⁻¹) • ·) (h q hq χ hχ)).trans (smul_add _ _ _)

end CoreLean.WilsonLoop.ZeroCouplingSetting
