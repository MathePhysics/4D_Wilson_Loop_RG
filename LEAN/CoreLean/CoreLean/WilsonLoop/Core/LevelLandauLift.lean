module

public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.ChartAverage

/-!
# The lifts in the Landau gauge to the levels

Supplement `S-lem:level-lift` reads the functionals of the level `j` on the lift
`B_j(B) = (1/i) log M^j(e^{ia₀𝓗_k(B)})` of a field `B` of `T^{(k)}`, `k = n + 1`, bond by bond on
`T^{(j)}`.  The lift to the level `0` is `B_0 = a₀𝓗_k`, the logarithm of the configuration
`U(B) = e^{ia₀𝓗_k(B)}` in the Landau gauge (`ZeroCouplingSetting.landauLift`,
`Core/LandauLift.lean`); this file defines the lifts to the levels `j + 1 ≤ n + 1` as the source
does, from it:

`B_{j+1}(B) = (1/i) log M^{j+1}(e^{iB_0(B)})`,

with the map `A ↦ (1/i) log M^i(e^{iA})` of the fields of the fine lattice
(`Scales.chartAverage`, `Core/ChartAverage.lean`).  Unlike the lifts `levelLift` of the minimiser
in the axial gauge, these lifts are read on the configuration of the window, which commutes with
the translations of `T^{(k)}` (`S-lem:top-taylor`(i)).

## Main definitions

* `ZeroCouplingSetting.levelLandauLift P n m j hj`: the lift `B_{j+1}` in the Landau gauge.

## Main statements

* `ZeroCouplingSetting.eventually_levelLandauLift_zero`,
  `ZeroCouplingSetting.eventually_analyticAt_levelLandauLift`: `B_{j+1}(0) = 0`, and `B_{j+1}` is
  real analytic at `0`.
* `ZeroCouplingSetting.exists_fderiv_levelLandauLift_eq_piExtend`: **`S-lem:level-lift`(iii)** on
  the plane waves, `DB_{j+1}(0) B = V_{j+1} + dω`, from the derivative of the lift to the level `0`
  (`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii)).

## References

* Supplement `S-lem:level-lift`(i)–(iii), `S-lem:top-taylor`(i).
-/

@[expose] public section

open Filter LinearMap
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The lift in the Landau gauge to the level `j + 1`** (Supplement `S-lem:level-lift`:
`B_{j+1}(B) = (1/i) log M^{j+1}(e^{ia₀𝓗_k(B)})`, `k = n + 1`): on the torus `𝕋_m` of the chain for
the step `n + 1`, the chart average of the order `j + 1` (`Scales.chartAverage`) of the lift
`B_0(B) = (1/i) log U(B)` to the fine lattice (`landauLift`), `U(B) = e^{ia₀𝓗_k(B)}` the
configuration in the Landau gauge.  Near `0`, `e^{iB_0(B)} = U(B)`
(`eventually_toConfig_expField_landauLift`), so that `B_{j+1}(B) = (1/i) log M^{j+1}(U(B))`. -/
def levelLandauLift (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace :=
  (P.chainScales n m).chartAverage G.lieInput_of_compactSpace P.isLogRadius (j + 1)
    (Nat.succ_le_succ hj) (P.landauLift n m B)

theorem levelLandauLift_eq (n m j : ℕ) (hj : j ≤ n) :
    P.levelLandauLift n m j hj =
      (P.chainScales n m).chartAverage G.lieInput_of_compactSpace P.isLogRadius (j + 1)
        (Nat.succ_le_succ hj) ∘ P.landauLift n m :=
  rfl

/-- **`B_{j+1}(0) = 0`**, in the regime (Supplement `S-lem:level-lift`(i)): `B_0(0) = 0`
(`eventually_landauLift_zero`, `Scales.chartAverage_zero`). -/
theorem eventually_levelLandauLift_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      P.levelLandauLift n m j hj 0 = 0 := by
  filter_upwards [eventually_landauLift_zero] with P hP n m j hj
  rw [levelLandauLift, hP n m]
  exact Scales.chartAverage_zero _ _ _

/-- **`B_{j+1}` is real analytic at `0`**, in the regime (Supplement `S-lem:level-lift`(i)): so is
`B_0`, with `B_0(0) = 0` (`eventually_analyticAt_landauLift`), and so is the chart average at `0`
(`Scales.analyticAt_chartAverage`). -/
theorem eventually_analyticAt_levelLandauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      AnalyticAt ℝ (P.levelLandauLift n m j hj) 0 := by
  filter_upwards [eventually_landauLift_zero, eventually_analyticAt_landauLift]
    with P h0 han n m j hj
  rw [levelLandauLift_eq]
  exact (Scales.analyticAt_chartAverage _ _ _).comp_of_eq (han n m) (h0 n m)

/-- **The derivative of the lift in the Landau gauge to a level** (Supplement
`S-lem:level-lift`(iii): `DB_{j+1}(0) = a_{j+1} Q_{j+1} H_k - dΛ_{j+1}`, as `S-lem:level-sums`
reads it on the plane waves): in the regime, for a simple group, on every torus `𝕋_m` of the
chain and at every level `j + 1 ≤ n + 1`, the derivative at `0` of
the lift acts on the components alike, `DB_{j+1}(0) = A ⊗ id_𝔤` (`LinearMap.piExtend`), and `A`,
extended to the complex fields, maps the plane wave `B = c e^{ip·y}` of every momentum `q ≠ 0` of
`T^{(n+1)}` to `V_{j+1} + dω`, with the field `V_{j+1} = a_{j+1} Q_{j+1} A_*` of the level
(`bondField`, `levelField`) and a complex function `ω` of the sites of `T^{(j+1)}`.

The source's proof: `B_{j+1}` is the chart average of the order `j + 1` after `B_0`, whose
derivative at `0` is `L^{j+1} Q_{j+1} - dλ` on one component
(`Scales.exists_fderiv_chartAverage_comp_eq_piExtend`); `DB_0(0)` maps the plane wave to
`a₀ A_* + dω₀` (`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii)); and
`L^{j+1} a₀ = a_{j+1}` (`Scales.exists_piExtend_comp_planeWaveField_eq`). -/
theorem exists_fderiv_levelLandauLift_eq_piExtend [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n),
        ∃ A : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ) →ₗ[ℝ]
            (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → ℝ),
          (fderiv ℝ (P.levelLandauLift n m j hj) 0 : _ →ₗ[ℝ] _) =
              piExtend (LieSpace G.lieInput_of_compactSpace) A ∧
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
              ∃ ω : Site ((P.chainScales n m).cellNum (j + 1)) → ℂ,
                piExtend ℂ A (planeWaveField q c) =
                  bondField (levelField (P.chainScales n m) (n + 1) (j + 1) q c) +
                    bondGradient ℂ ω := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  filter_upwards [eventually_landauLift_zero, eventually_analyticAt_landauLift,
    exists_fderiv_landauLift_eq_piExtend] with P h0 han hder n m j hj
  set hG := G.lieInput_of_compactSpace
  set S := P.chainScales n m
  have hjk : j + 1 ≤ S.k := Nat.succ_le_succ hj
  obtain ⟨A₀, hA₀, hA₀q⟩ := hder n m
  obtain ⟨l, hl⟩ := Scales.exists_fderiv_chartAverage_comp_eq_piExtend hG P.isLogRadius hsimple
    hjk (g := P.landauLift n m) (han n m).differentiableAt (h0 n m) hA₀
  refine ⟨_, hl, fun q hq c ↦ ?_⟩
  · obtain ⟨ω₀, hω₀⟩ := hA₀q q hq c
    exact S.exists_piExtend_comp_planeWaveField_eq (Nat.succ_le_succ hj) (Nat.le_add_left _ _) l
      hω₀

end ZeroCouplingSetting

end CoreLean.WilsonLoop
