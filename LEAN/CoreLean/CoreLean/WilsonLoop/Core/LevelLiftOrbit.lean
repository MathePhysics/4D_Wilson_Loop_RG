module

public import CoreLean.WilsonLoop.Core.LevelLiftDerivative
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# The moved minimiser of the chain is a gauge transform of the minimiser of each level

Core `lem:minimal-sums`(ii) (Supplement `S-lem:level-lift`(i), its second assertion): the
minimiser `U_{n+1}(e^{iB})` of the torus for the data `e^{iB}` of the layer `n + 1` is, for `B`
near `0`, the transform by a gauge transformation with values in `G` of the minimiser
`U_{j+1}(e^{iB'})` of the level `j + 1 ≤ n + 1` at the lift `B' = B'_{j+1}(B)`.

The proof is the Core's.  `U_{n+1}(e^{iB})` is a critical configuration of the torus sequence of
the order `n + 1`, so its minimal configuration for its averages of the order `j + 1` lies in its
orbit under the transformations `𝒢_𝐁` of the torus sequence of the order `j + 1`
(`prop:comparison`(i) with `thm:minimiser`(ii):
`restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`, `Core/TorusComparison.lean`), and
these averages are `e^{iB'}` by the definition of the lift (`eventually_expField_levelLift`), whose
minimal configuration is `U_{j+1}(e^{iB'})`.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_expField_levelLift`:
  `e^{iB'_{j+1}(B)} = M^{j+1}(U_{n+1}(e^{iB}))` near `B = 0`.
* `CoreLean.WilsonLoop.eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`: **Core
  `lem:minimal-sums`(ii)**.

## Implementation notes

* **The lift.**  The lift `B'_{j+1}` is defined from the moved minimiser (`levelLift`), so that
  the data of `U_{n+1}(e^{iB})` at the level `j + 1` are `e^{iB'}` by definition, and the passage
  from the source's Landau-gauge lift (Core `lem:problem-covariance`) is not needed.
* **The constants.**  The data `e^{iB}` are regular with `ε = a^v_1 / (2 B₃)` near `B = 0`; then
  `U_{n+1}(e^{iB}) ∈ 𝔘(B₃ ε)` and its averages are regular with `2 B₃ ε = a^v_1`
  (`prop:regular-averages`(ii)), and `B₃ ε ≤ a^v_0 ≤ c₂`.

## References

* Core `lem:minimal-sums`(ii), `prop:comparison`(i), `thm:minimiser`(ii),
  `prop:regular-averages`(ii), `def:sequence`.
* Supplement `S-lem:level-lift`(i).
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SequenceIndex RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-! ### The torus sequences -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **The data of a configuration on the torus sequence of the order `p` are `e^{iB}` if and only
if its average of the order `p` is `e^{iB}`** (Core `def:regular-fields`(ii) on the torus
sequence, whose only layer is `Γ_p`, `mem_torus_layerBonds`): on the domain of the averages read
by the constraints, upstream's data `layerData` of the configuration are the data `e^{iB}` of the
layer `p` (`Data.expLayer`) if and only if `M^p(U) = e^{iB}` (`expField` at the base `1`). -/
theorem layerData_torus_eq_toLayer_expLayer_iff (hG : G.LieInput) {p : ℕ} {hp : p ≤ S.k}
    {U : GField G S.size} (hU : U ∈ layerAvgDomain hr (torus S e he R p hp) Finset.univ)
    (B : Fin 4 × Site (S.cellNum p) → LieSpace hG) :
    layerData (torus S e he R p hp).toSeqDom (U.cast (torus S e he R p hp).size_eq_N0).toConfig =
        (Data.expLayer hG p B).toLayer (torus S e he R p hp) ↔
      fieldAverage S hr p hp U = expField hG 1 B := by
  rw [layerData_eq_toLayer_iff hr hU]
  constructor
  · intro h
    funext μ x
    simpa [Data.expLayer] using h p hp (μ, x) (mem_torus_layerBonds.2 rfl)
  · intro h i hi b hb
    obtain rfl := mem_torus_layerBonds.1 hb
    simp [h, Data.expLayer]

end DomainSeq

/-! ### The data of the moved minimiser at the levels -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **`e^{iB'_{j+1}(B)} = M^{j+1}(U_{n+1}(e^{iB}))` near `B = 0`** (the definition of the lift,
Supplement `S-lem:level-lift`, inverted by `lem:logarithm`(ii)): in the regime, on every torus of
the chain and at every level `j + 1 ≤ n + 1`, the data `e^{iB'}` of
the lift `B' = B'_{j+1}(B)` (`levelLift`) are the averages of the order `j + 1` of the moved
minimiser, which lie in the ball of the logarithm near `B = 0` (`analyticAt_levelMinimiser`,
`analyticAt_fieldAverage_apply`, `expField_logField`). -/
theorem eventually_expField_levelLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, expField G.lieInput_of_compactSpace 1 (P.levelLift n m j B) =
          fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
            (P.chainMinimiserField n m B) := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser] with P hU n m j
  have h1 := P.chainMinimiserField_zero n m
  have hnear (μ : Fin 4) (x : Site ((P.chainScales n m).cellNum (j + 1))) :
      ∀ᶠ B in 𝓝 0, ‖((fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
        (P.succ_le_chainScales_k m j) (P.chainMinimiserField n m B) μ x :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ P.r := by
    refine (((analyticAt_fieldAverage_apply _ P.isLogRadius (fun σ w ↦ hU n m n le_rfl σ w) h1
      _ μ x).continuousAt.sub continuousAt_const).norm.eventually (Iic_mem_nhds ?_))
    change ‖((fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
      (P.chainMinimiserField n m 0) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r
    rw [h1, fieldAverage_one]
    simpa using P.isLogRadius.pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with B hB
  rw [ZeroCouplingSetting.levelLift_eq_logField,
    expField_logField _ P.isLogRadius fun μ x ↦ by simpa using hB μ x]

/-! ### `lem:minimal-sums`(ii) -/

/-- **`U_{n+1}(e^{iB})` is a gauge transform of `U_{j+1}(e^{iB'_{j+1}(B)})`** (Core
`lem:minimal-sums`(ii); Supplement `S-lem:level-lift`(i), its second assertion): in the regime, on
every torus of the chain and at every level `j + 1 ≤ n + 1`, for the
real fields `B` of `T^{(n+1)}` near `0` there is a gauge transformation `u` of the fine lattice
with values in `G` such that the moved minimiser `U_{n+1}(e^{iB})` (`chainMinimiser`) is the
transform by `u` of the moved minimiser `U_{j+1}(e^{iB'})` of the level (`levelMinimiser`) at the
lift `B' = B'_{j+1}(B)` (`levelLift`).

The proof is the source's: `U_{n+1}(e^{iB})` is a critical configuration of the torus sequence of
the order `n + 1`, and the minimal configuration of its averages of the order `j + 1`, the data
`e^{iB'}` (the definition of the lift: `eventually_expField_levelLift`), is in its orbit under the
group `𝒢_𝐁` of the torus sequence of the order `j + 1` (`prop:comparison`(i) and
`thm:minimiser`(ii): `restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`); that minimal
configuration is `U_{j+1}(e^{iB'})`, and the transformation of `𝒢_𝐁` takes values in `G`.  The
source states it for the lift `B_{j+1}` of `e^{ia₀ℋ_{n+1}(B)}`; the lift `B'_{j+1}` here is that
of the moved minimiser, for which the passage through Core `lem:problem-covariance` is not
needed. -/
theorem eventually_exists_chainMinimiser_eq_gauge_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          ∃ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.carrier) ∧
              P.chainMinimiser n m B =
                (P.levelMinimiser n m j j.is_le (P.levelLift n m j B)).gauge u := by
  filter_upwards [eventually_expField_levelLift] with P hexp n m j
  have hB₃ := P.K.one_le_B₃
  have ha₁ := P.K.a₁v_pos
  have ha₀ : 2 * P.K.B₃ * P.K.a₁v ≤ regAvgSmallConst G P.r L :=
    P.K.two_mul_B₃_mul_a₁v_le.trans P.K.a₀v_le_regAvgSmallConst
  -- the data `e^{iB}` are regular with `ε = a^v_1 / (2 B₃)` near `B = 0`
  have h2 : 2 * (P.K.B₃ * (P.K.a₁v / (2 * P.K.B₃))) = P.K.a₁v := by field_simp
  have hK (q : ℕ) (hq : q ≤ (P.chainScales n m).k) :=
    P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R q hq))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  filter_upwards [hexp n m j, Data.eventually_isRegularData_expLayer (hr := P.isLogRadius)
    (D := P.chainTorus n m) (W := Finset.univ) G.lieInput_of_compactSpace (n + 1)
    (by positivity : 0 < P.K.a₁v / (2 * P.K.B₃))]
    with B hexpB hreg
  have hdata : Data.ofLayer ((j : ℕ) + 1) (fieldAverage (P.chainScales n m) P.isLogRadius
      ((j : ℕ) + 1) (P.succ_le_chainScales_k m j) (P.chainMinimiserField n m B)) =
      Data.expLayer G.lieInput_of_compactSpace ((j : ℕ) + 1) (P.levelLift n m j B) := by
    rw [← hexpB, Data.expLayer_eq_ofLayer]
    congr 1
    funext μ x
    simp [expField_apply]
  -- `U_{j+1}(e^{iB'})` is the minimal configuration of the averages of `U_{n+1}(e^{iB})`, in its
  -- `𝒢_𝐁`-orbit (`prop:comparison`(i), `thm:minimiser`(ii))
  have h : SupportField.restrict Finset.univ (P.levelMinimiserField n m j j.is_le
      (P.levelLift n m j B)) ∈ MulAction.orbit ((P.levelTorus n m j j.is_le).detGauges G)
      (SupportField.restrict Finset.univ (P.chainMinimiserField n m B)) := by
    rw [ZeroCouplingSetting.levelMinimiserField, ← hdata]
    exact restrict_stepBackgroundField_torus_fieldAverage_mem_orbit hRM.two_mul_L_le (hK _ _)
      (hK _ _) (Nat.succ_le_succ j.is_le) (by positivity) (by positivity)
      (div_le_self ha₁.le (by linarith)) h2.le
      (by change _ ≤ regAvgSmallConst G P.r L; nlinarith) hreg
  obtain ⟨u, -, hu⟩ := DomainSeq.restrict_univ_mem_orbit_detGauges_iff.1 h
  -- the conclusion, with `u⁻¹`
  refine ⟨fun x ↦ ((u⁻¹ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ), fun x ↦ (u⁻¹ x).2, ?_⟩
  rw [← P.toConfig_chainMinimiserField, ← P.toConfig_levelMinimiserField,
    ← GField.toConfig_smul_eq_gauge]
  exact congrArg GField.toConfig (eq_inv_smul_iff.2 hu.symm)

end CoreLean.WilsonLoop
