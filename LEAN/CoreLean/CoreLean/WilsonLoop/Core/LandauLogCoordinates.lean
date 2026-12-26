module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.BondLocalMap
public import CoreLean.WilsonLoop.Core.ConfigLog
public import CoreLean.WilsonLoop.Core.HessianCurvaturePairing
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LandauMap
public import CoreLean.WilsonLoop.Core.LandauGaugeOne
public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.LandauSymbolsKernel
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.LevelLogCoordinates
public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol
public import CoreLean.WilsonLoop.Core.TaylorSymbolEquation
public import CoreLean.WilsonLoop.Core.TowerChart
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The logarithmic coordinates of the configuration in the Landau gauge

Supplement `S-sec:symbols` ("The operators": the coordinates `e^{iηA}U` of the core),
`S-lem:top-taylor` (i): the configuration `U(B)` in the Landau gauge of the top level of the chain,
read on the fine lattice of the tower, is `e^{iΦ(B)}` near `B = 0` for the field
`Φ(B) = (1/i) log U(B)` of `𝔤`-valued `1`-forms (`chainLogField`,
`eventually_nhds_towerConfig_chainLandauConfig_eq_expField`).  The map `Φ` is real analytic at `0`
with `Φ(0) = 0` (`analyticAt_chainLogField`, `chainLogField_zero`), and equivariant under the
translations of the top lattice (`eventually_isEquivariantNear_chainLogField`), so that its Taylor
coefficients at the plane waves are Bloch waves; their values on a cell have symbols
(`S-lem:top-taylor` (i), `eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`).  Those of
first order come from a fibre equation `A ∘ DΦ(0)~ = F` with an invertible symbol
(`eventually_exists_fibreEquation_chainLogField`: the normal equations of the Landau system at
`U = 1`, which `DΦ(0)` solves: the constraint and the criticality
(`eventually_chainAverageOne_fderiv_chainLogField`,
`eventually_chainCriticalityOne_fderiv_chainLogField`), and the Landau gauge
(`eventually_chainLandauGaugeOne_fderiv_chainLogField`)), through
`HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq`; that of second order is
`eventually_exists_cellSymbol₂_chainLogField` (**sorried**; its planned proof inverts the fibre at
the momentum `0` of the linearised equations, `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`).

The operators of the fine lattice at `U(B)` are then the families of the bare torus of the fine
lattice, read at `Φ(B)`: `A(U(B)) = A(e^{iΦ(B)})`.  This is the form in which the chain rule for the
symbols of the vertices applies (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`): the
vertices of every family `B ↦ A(U(B))` whose bare family `b ↦ A(e^{ib})` has symbols at the Bloch
waves of the top lattice have symbols (`hasVertexSymbolsAlong_chainConfigFamily`).

## Main definitions

* `ZeroCouplingSetting.chainLogField P n m B`: `Φ(B) = (1/i) log U(B)` on the bonds of the fine
  lattice, projected onto `𝔤`: `configLog` of `U(B)` read on the lattice `T^{(0)}` of the tower.

## Main statements

* `ZeroCouplingSetting.chainLogField_eq_formCast`: `Φ` is the lift `landauLift`, transported.
* `ZeroCouplingSetting.chainLevelLogField_zero_eq`: `Φ` is the coordinate `Φ_0` of the level `0`
  (`Core/LevelLogCoordinates.lean`), whose properties at the level `0` follow.
* `ZeroCouplingSetting.chainLogField_zero`, `ZeroCouplingSetting.analyticAt_chainLogField`: `Φ` is
  real analytic at `0`, where it vanishes.
* `ZeroCouplingSetting.chainLogField_eq_logField`: `Φ(B)` is the logarithm `logField` of `U(B)`
  where `U(B)` has its values in `G` near `1`.
* `ZeroCouplingSetting.eventually_nhds_towerConfig_chainLandauConfig_eq_expField`:
  `U(B) = e^{iΦ(B)}` near `B = 0`.
* `ZeroCouplingSetting.eventually_isEquivariantNear_chainLogField`: `Φ` is equivariant.
* `ZeroCouplingSetting.eventually_exists_fibreEquation_chainLogField`: the extended derivative
  `DΦ(0)~` solves a fibre equation with an invertible symbol (`S-lem:top-taylor` (i)).
* `ZeroCouplingSetting.eventually_chainAverageOne_fderiv_chainLogField`,
  `ZeroCouplingSetting.eventually_chainCriticalityOne_fderiv_chainLogField`,
  `ZeroCouplingSetting.eventually_chainLandauGaugeOne_fderiv_chainLogField`: `DΦ(0)` solves the
  constraint, the criticality and the Landau gauge at `U = 1`.
* `ZeroCouplingSetting.fderiv_chainLogField_apply`: `DΦ = DB_0` transported to the tower.
* `ZeroCouplingSetting.eventually_exists_cellSymbol₂_chainLogField`: the values on a cell of the
  coefficient of second order have a symbol (**sorried**).
* `ZeroCouplingSetting.eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`: the values on
  a cell of the Taylor coefficients of `Φ` have symbols.
* `ZeroCouplingSetting.eventually_exists_hasTaylorSymbolsAlong_chainLogField`: the Taylor
  coefficients of `Φ` have symbols.
* `ZeroCouplingSetting.hasVertexSymbolsAlong_chainConfigFamily`: the vertices of `B ↦ A(U(B))`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`, `S-lem:top-taylor`; Core `lem:logarithm`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-! ### The logarithm of the configuration -/

/-- **The logarithmic coordinates of `U(B)` on the fine lattice** (Supplement `S-sec:symbols`, the
coordinates `e^{iηA}U` of the core at `U = 1`): `Φ(B)(μ, x) = (1/i) log U(B)_μ(x)`, projected onto
`𝔤`, the logarithm `configLog` of the configuration `U(B)` read on the fine lattice of the tower
(`towerConfig`).  It is the lift `landauLift` of Supplement `S-lem:level-lift`, transported along
`size = nn … 0` (`chainLogField_eq_formCast`).  Near `B = 0`, where `U(B)` has its values in `G`
near `1`, it is the logarithm `logField` of the exponential chart (`chainLogField_eq_logField`). -/
def chainLogField (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace :=
  configLog G.lieInput_of_compactSpace (P.towerConfig n m (P.chainLandauConfig n m B))

/-- **`Φ(B)` is `(1/i) log U(B)` on the fine lattice of the torus, transported** to the lattice
`T^{(0)}` of the tower (`configLog_cast`): the right side is `landauLift` by definition. -/
theorem chainLogField_eq_formCast (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.chainLogField n m B = formCast (LieSpace G.lieInput_of_compactSpace)
      (P.chainScales n m).size_eq_nn
        (configLog G.lieInput_of_compactSpace (P.chainLandauConfig n m B)) :=
  configLog_cast _ _ _

/-- **`Φ` is the lift `B_0` of the level `0` transported** to the lattice `T^{(0)}` of the tower
(`chainLogField_eq_formCast`, `landauLift`). -/
theorem chainLogField_eq_formCast_comp_landauLift (n m : ℕ) :
    P.chainLogField n m =
      formCast (LieSpace G.lieInput_of_compactSpace) (P.chainScales n m).size_eq_nn ∘
        P.landauLift n m :=
  funext (P.chainLogField_eq_formCast n m)

/-- **`DΦ(B) = DB_0(B)` transported** to the lattice `T^{(0)}` of the tower: the transport is a
linear equivalence of finite-dimensional spaces (`chainLogField_eq_formCast_comp_landauLift`). -/
theorem fderiv_chainLogField_apply (n m : ℕ)
    (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    fderiv ℝ (P.chainLogField n m) B B' =
      formCast _ (P.chainScales n m).size_eq_nn (fderiv ℝ (P.landauLift n m) B B') := by
  have h := (formCast (LieSpace G.lieInput_of_compactSpace)
    (P.chainScales n m).size_eq_nn).toContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ)
      (f := (P.landauLift n m : _ → Fin 4 × Site (P.chainScales n m).size → _)) (x := B)
  rw [chainLogField_eq_formCast_comp_landauLift]
  exact DFunLike.congr_fun h B'

/-- **`Φ` is the logarithmic coordinate `Φ_0` of the level `0`** (`chainLevelLogField`): the
averaged configuration of the level `0` is the configuration itself. -/
theorem chainLevelLogField_zero_eq (n m : ℕ) : P.chainLevelLogField n m 0 = P.chainLogField n m :=
  rfl

/-- **`Φ(0) = 0`**, as `U(0) = 1` (`chainLevelLogField_zero`). -/
theorem chainLogField_zero (n m : ℕ) : P.chainLogField n m 0 = 0 :=
  P.chainLevelLogField_zero (Nat.zero_le _)

/-- **`Φ` is real analytic at `0`** (Core `lem:logarithm`): the values of `U(B)` are real analytic
at `0`, where they are `1`, and the logarithm is analytic on the ball `‖W - 1‖ < 1`; the level `0`
of `analyticAt_chainLevelLogField`. -/
theorem analyticAt_chainLogField (n m : ℕ) : AnalyticAt ℝ (P.chainLogField n m) 0 :=
  P.analyticAt_chainLevelLogField (Nat.zero_le _) (P.chainLandauConfig_zero n m)
    (P.analyticAt_chainLandauConfig n m)

/-- `analyticAt_chainLogField` in the regime.  It serves only the proof below the open statement
`exists_hasTaylorCellSymbolsAlong_chainLevelLogField` and is to be removed with the hypotheses
which it discharges there. -/
theorem eventually_analyticAt_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, AnalyticAt ℝ (P.chainLogField n m) 0 :=
  .of_forall analyticAt_chainLogField

/-- `chainLogField_zero` in the regime, kept for the same proof as
`eventually_analyticAt_chainLogField` and to be removed with it. -/
theorem eventually_chainLogField_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, P.chainLogField n m 0 = 0 :=
  .of_forall chainLogField_zero

/-- **`Φ(B)` is the logarithm of `U(B)` in the exponential chart** (Core `lem:logarithm`(ii);
`LieSpace.logChart_eq_proj_smul_logM`): where `U(B)` has its values in `G`, in the ball
`‖W - 1‖ ≤ r_G`, `Φ(B)` is `logField` of the gauge field `U(B)` at the centre `1`. -/
theorem chainLogField_eq_logField {r : ℝ} (hr : G.IsLogRadius r) {n m : ℕ}
    {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
    (hG : LatticeKappa.IsGField G (P.towerConfig n m (P.chainLandauConfig n m B)))
    (hB : ∀ μ x, ‖((P.towerConfig n m (P.chainLandauConfig n m B) μ x : GLN) : Mat) - 1‖ ≤ r) :
    P.chainLogField n m B = logField G.lieInput_of_compactSpace 1 (GField.ofConfig _ hG) := by
  funext c
  have h := hB c.1 c.2
  rw [← GField.coe_ofConfig_apply _ hG] at h
  rw [logField_apply, Pi.one_apply, Pi.one_apply, inv_one, mul_one,
    LieSpace.logChart_eq_proj_smul_logM hr h, GField.coe_ofConfig_apply]
  rfl

/-- **`U(B) = e^{iΦ(B)}`** where `U(B)` has its values in `G`, in the ball `‖W - 1‖ ≤ r_G`
(`chainLogField_eq_logField`, `expField_logField`). -/
theorem towerConfig_chainLandauConfig_eq_expField {r : ℝ} (hr : G.IsLogRadius r) {n m : ℕ}
    {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
    (hG : LatticeKappa.IsGField G (P.towerConfig n m (P.chainLandauConfig n m B)))
    (hB : ∀ μ x, ‖((P.towerConfig n m (P.chainLandauConfig n m B) μ x : GLN) : Mat) - 1‖ ≤ r) :
    P.towerConfig n m (P.chainLandauConfig n m B) =
      (expField G.lieInput_of_compactSpace 1 (P.chainLogField n m B)).toConfig := by
  rw [P.chainLogField_eq_logField hr hG hB,
    expField_logField _ hr fun μ x ↦ by simpa using hB μ x, GField.toConfig_ofConfig]

/-- **`U(B) = e^{iΦ(B)}` near `B = 0`** (Supplement `S-sec:symbols`: `U(τ) = e^{ia₀A(τ)}`): for
every step `n + 1`, on every torus of the chain, near `B = 0` the configuration `U(B)` read on the
fine lattice is the exponential of its logarithmic coordinates: the level `0` of
`eventually_chainLevelConfig_eq_expField`, where `U(B)` has its values in `G` near `U(0) = 1`. -/
theorem eventually_nhds_towerConfig_chainLandauConfig_eq_expField (n m : ℕ) :
    ∀ᶠ B in 𝓝 0, P.towerConfig n m (P.chainLandauConfig n m B) =
      (expField G.lieInput_of_compactSpace 1 (P.chainLogField n m B)).toConfig :=
  P.eventually_chainLevelConfig_eq_expField n m 0 (Nat.zero_le _)

/-- `eventually_nhds_towerConfig_chainLandauConfig_eq_expField` in the regime, on the tori of large
side, kept for the same proof as `eventually_analyticAt_chainLogField` and to be removed with it. -/
theorem eventually_towerConfig_chainLandauConfig_eq_expField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n, ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0,
      P.towerConfig n m (P.chainLandauConfig n m B) =
        (expField G.lieInput_of_compactSpace 1 (P.chainLogField n m B)).toConfig :=
  .of_forall fun P n ↦
    .of_forall (P.eventually_nhds_towerConfig_chainLandauConfig_eq_expField n)

/-! ### The translations -/

/-- **`Φ` is equivariant under the translations of the top lattice** (Supplement
`S-lem:top-taylor` (i): `A(τ)` commutes with the translations of `T^{(k)}`): in the regime, for
every step and every torus of the chain, near `B = 0` the logarithm of the configuration of the
translated field is the translated logarithm, the translations acting on the fine lattice through
`towerTranslationHom`: the level `0` of `eventually_isEquivariantNear_chainLevelLogField`. -/
theorem eventually_isEquivariantNear_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      (translation ℝ (LieSpace G.lieInput_of_compactSpace) (Site ((P.chainScales n m).cellNum
          (n + 1))) (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
        (P.chainLogField n m) 0 := by
  filter_upwards [eventually_isEquivariantNear_chainLevelLogField] with P hP n m
  exact hP n m 0 (Nat.zero_le _)

/-! ### The Landau system of the derivative -/

/-- **`DΦ(0)` solves the constraint** (Supplement `S-lem:top-taylor` (i), `S-lem:level-lift`(ii):
`a_{n+1}Q_{n+1}H_{n+1} = id`; Core `def:operators`(i)): in the regime, for every step `n + 1`, the
average `Q_{n+1}(1)` of the tower of the derivative `X = DΦ(0)B` is `L^{n+1}B`, `B` read on the
level `n + 1` (`topFieldCast`).  The steps of the tower are normalised by `L²`, so that at
`U = 1` their composite `Q̃_n(1) ⋯ Q̃_0(1)` is `L^{2(n+1)}` times the average `Q_{n+1}` of the
torus (`chainAverageOne_toLp_formCast`); `Φ` is the lift `landauLift` transported
(`fderiv_chainLogField_apply`), and `L^{n+1}Q_{n+1}X = B` on the torus
(`eventually_smul_levelAverage_fderiv_landauLift`), which gives the factor
`L^{2(n+1)}L^{-(n+1)} = L^{n+1}`. -/
theorem eventually_chainAverageOne_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ᶠ m in atTop,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        P.chainAverageOne n m (WithLp.toLp 2 (fderiv ℝ (P.chainLogField n m) 0 B)) =
          ((L : ℝ) ^ (n + 1)) • P.topFieldCast n m B := by
  filter_upwards [eventually_smul_levelAverage_fderiv_landauLift] with P hP n
  refine .of_forall fun m B ↦ ?_
  have hL : (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  have hQ := hP n m B
  rw [← eq_inv_smul_iff₀ hL] at hQ
  rw [P.fderiv_chainLogField_apply]
  refine (P.chainAverageOne_toLp_formCast n m (fderiv ℝ (P.landauLift n m) 0 B)).trans ?_
  rw [hQ, map_smul, WithLp.toLp_smul,
    smul_smul, topFieldCast_apply, P.chainScales_L, Nat.cast_pow, Nat.cast_pow,
    pow_mul', sq, mul_assoc, mul_inv_cancel₀ (by simpa [P.chainScales_L] using hL), mul_one]

/-- **`DΦ(0)` is critical** (Core `prop:fixed-points`; Supplement `S-lem:alias-summability`(i)):
in the regime, for every step `n + 1`, the derivative `X = DΦ(0)B`, read on the tower, solves the
criticality `E₂X = Π𝐇(1)X = 0` (`chainCriticalityOne`) on the tori of the chain of large side.

`Π` is the orthogonal projection onto `ker Q_{n+1}(1)`, so `E₂X = 0` iff `𝐇(1)X ⊥ ker Q_{n+1}(1)`
(`chainCriticalityOne_eq_zero_iff`).  The kernel of `Q_{n+1}(1)` is that of the average `Q_{n+1}`
of the torus, transported (`chainAverageOne_toLp_formCast_eq_zero_iff`), the pairing is
`⟨δ, 𝐇(1)X⟩ = ⟨∂X, ∂δ⟩` (`inner_levelHessian_one_eq_curvaturePairing`), and `⟨∂X, ∂δ⟩ = 0`
whenever `Q_{n+1}δ = 0` (`curvaturePairing_fderiv_landauLift_eq_zero`, `Φ` being `landauLift`
transported, `fderiv_chainLogField_apply`). -/
theorem eventually_chainCriticalityOne_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ᶠ m in atTop,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        P.chainCriticalityOne n m (WithLp.toLp 2 (fderiv ℝ (P.chainLogField n m) 0 B)) = 0 := by
  filter_upwards [curvaturePairing_fderiv_landauLift_eq_zero] with P hP n
  refine .of_forall fun m B ↦ ?_
  rw [chainCriticalityOne_eq_zero_iff, Submodule.mem_orthogonal']
  intro δ hδ
  -- `δ` is the field of a form `δ'` of the fine lattice of the torus, with `Q_{n+1}δ' = 0`
  obtain ⟨δ', rfl⟩ : ∃ δ', WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn δ') = δ :=
    ⟨(formCast _ (P.chainScales n m).size_eq_nn).symm δ.ofLp, by
      rw [LinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]⟩
  rw [LinearMap.mem_ker, chainAverageOne_toLp_formCast_eq_zero_iff] at hδ
  rw [real_inner_comm, inner_levelHessian_one_eq_curvaturePairing, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, P.fderiv_chainLogField_apply]
  exact (curvaturePairing_formCast (P.chainScales n m).size_eq_nn
    (fderiv ℝ (P.landauLift n m) 0 B) δ').trans (hP n m B δ' hδ)

/-- **`DΦ(0)` is in the Landau gauge of `1`** (Core `def:landau-gauge`, `def:operators`(iii)): in
the regime, for every step `n + 1`, the derivative `X = DΦ(0)B`, read on the tower, solves
`E₃X = Π'ΔDᵀX = 0` (`chainLandauGaugeOne`) on the tori of the chain of large side.

The derivative of the lift at `0` is in the Landau gauge of `1`, `R(1)D^*(1)X = 0`
(`eventually_inLandauGauge_fderiv_landauLift`), and such fields have `E₃X = 0`
(`ZeroCouplingSetting.chainLandauGaugeOne_eq_zero_of_inLandauGauge`): `R` is the orthogonal
projection onto `Δ(ker Q')` (Core `def:operators`(iii)), so `ΔD^*X` is orthogonal to `ker Q'(1)`,
which contains the kernel of the coarse gauge average `P_{n+1}(1)` of the tower, and `Π'` is the
orthogonal projection onto `ker P_{n+1}(1)`. -/
theorem eventually_chainLandauGaugeOne_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ᶠ m in atTop,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        P.chainLandauGaugeOne n m (WithLp.toLp 2 (fderiv ℝ (P.chainLogField n m) 0 B)) = 0 := by
  filter_upwards [eventually_inLandauGauge_fderiv_landauLift] with P hP n
  refine Eventually.of_forall fun m B ↦ P.chainLandauGaugeOne_eq_zero_of_inLandauGauge ?_
  rw [P.fderiv_chainLogField_apply]
  -- `valForm1L2_toLp_formCast` by unfolding: the cast is read at `cellNum 0 = size`, which `rw`
  -- does not see
  exact hP n m B

/-! ### The Taylor coefficients -/

/-- **The extended derivative `DΦ(0)~` solves a fibre equation with an invertible symbol**
(Supplement `S-lem:top-taylor` (i): `Φ₁ = a₀A₁ = a₀H_kB`, `H_k = GQ^*(QGQ^*)^{-1}`;
`S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): in the regime, for every step
`n + 1`, there are operators `A_m` of the complex fields of the fine lattice and `F_m` from the
complex fields of the top lattice to them, whose fibres have symbols `s(p)`, `f(p)` along the
chain (`HasFibreSymbol`, in the charts `towerBondChart` of the fine lattice and the one-point
charts of the top lattice), periodic, `s` continuous and invertible at every momentum (the
momentum `0` included, as the second order needs) and `f` continuous,
such that on the tori of the chain of large side `A_m ∘ DΦ(0)~ = F_m`, `DΦ(0)~` the complex
extension of the derivative of `Φ` at `0` (`complexFieldDerivMap`).

With the witness `A = id`, `F = DΦ(0)~`, the statement is equivalent to: `DΦ(0)~` has a fibre
symbol, periodic and continuous.  Its content is in the choice of `A` and `F`: the
normal equations of the Landau system at `U = 1` (`Core/LandauSystemOne.lean`).  `X = DΦ(0)B`, read
on the tower, solves three linear equations: the constraint `Q_{n+1}(1)X = cB`
(`eventually_chainAverageOne_fderiv_chainLogField`), the criticality `E₂X = 0`
(`eventually_chainCriticalityOne_fderiv_chainLogField`) and the Landau gauge `E₃X = 0`
(`eventually_chainLandauGaugeOne_fderiv_chainLogField`).  So it solves the normal equations
`AX = Q_{n+1}(1)ᵀ(cB)` of the Gram operator `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`
(`chainLandauGramOne_apply`), whose symbol is continuous and invertible at every `p`
(`exists_hasFibreSymbol_chainLandauGramOne`); `F = cQ_{n+1}(1)ᵀι` has the symbol `c q(p)^*ι`, `ι`
the reading of the top fields on the tower (`hasFibreSymbol_complexTopFieldCast`). -/
theorem eventually_exists_fibreEquation_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ (A : ∀ m, Module.End ℂ (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ))
        (F : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ))
        (s : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ))
        (f : EuclideanSpace ℝ (Fin 4) →
          (Fin 4 × Unit → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)),
        HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) A s ∧
        HasFibreSymbol atTop
          (fun m ↦ (AddAction.FundamentalChart.self
            (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) F f ∧
        (∀ p, IsUnit (s p)) ∧
        (∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, s (p + ℓ) = s p) ∧
        (∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, f (p + ℓ) = f p) ∧
        Continuous s ∧ Continuous f ∧
        ∀ᶠ m in atTop, A m ∘ₗ complexFieldDerivMap (LieSpace.realForm G.lieInput_of_compactSpace)
          (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n m) = F m := by
  filter_upwards [eventually_chainAverageOne_fderiv_chainLogField,
    eventually_chainCriticalityOne_fderiv_chainLogField,
    eventually_chainLandauGaugeOne_fderiv_chainLogField] with P h₁ h₂ h₃ n
  have hc := h₁ n
  generalize (L : ℝ) ^ (n + 1) = c at hc
  obtain ⟨q, hq, hqc, hqper, -⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  obtain ⟨s, hs, hsc, hsper, hsu⟩ := P.exists_hasFibreSymbol_chainLandauGramOne n hq hqc hqper
  -- the symbol `c q(p)^* ι` of `F = c Qᵀ ι`
  have hQi (m : ℕ) :=
    (P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  refine ⟨fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend (P.chainLandauGramOne n m),
    fun m ↦ (c : ℂ) • ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainAverageOne n m).adjoint ∘ₗ
        (RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.topFieldCast n m)),
    s, fun p ↦ (c : ℂ) • ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))) (q p) ∘ₗ
        LinearMap.funLeft ℂ 𝔤ᶜ fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ())),
    hs, ?_, hsu, hsper, fun ℓ hℓ p ↦ ?_, hsc, ?_, ?_⟩
  · exact ((P.hasFibreSymbol_complexTopFieldCast n).comp
      (hq.adjoint _ _ (.of_forall hQi))
      (.of_forall (P.isIntertwiningMap_translation_complexTopFieldCast n))).smul (c : ℂ)
  · simp only [hqper ℓ hℓ]
  · exact (((RealForm.continuous_adjoint _ _).comp hqc).linearMap_comp
      continuous_const).const_smul (c : ℂ)
  · filter_upwards [hc, h₂ n, h₃ n] with m hm₁ hm₂ hm₃
    refine (RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).ext_incl fun B ↦ ?_
    have hX : (RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).incl
        (fderiv ℝ (P.chainLogField n m) 0 B) = (cellForm (Fin 4 × Site (P.levelSize n m 0))).incl
          (WithLp.toLp 2 (fderiv ℝ (P.chainLogField n m) 0 B)) := rfl
    rw [LinearMap.comp_apply, complexFieldDerivMap_incl, hX, RealForm.extend_incl,
      P.chainLandauGramOne_apply rfl (hm₂ B) (hm₃ B), hm₁ B, LinearMap.smul_apply,
      LinearMap.comp_apply, RealForm.extendHom_incl, RealForm.extendHom_incl, map_smul, map_smul,
      Complex.coe_smul]

/-- **The coefficients of first order of `Φ` are Bloch waves with symbols** (Supplement
`S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1`, there
are functions `φ₁(p)`, `φ₁'(p)` of the momentum such that the derivatives of `Φ` at `0` at the plane
wave `e_ν ψ_q ⊗ X` and at its conjugate are Bloch waves, whose values on the cells have the symbols
`φ₁`, `φ₁'` (`HasTaylorSymbols₁Along`).

`DΦ(0)~` solves a fibre equation with an invertible symbol
(`eventually_exists_fibreEquation_chainLogField`) and commutes with the translations
(`eventually_isEquivariantNear_chainLogField`, `isIntertwiningMap_complexFieldDerivMap`), so its
fibres have a symbol (`HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq`), which gives `φ₁`
and `φ₁'` (`HasTaylorCellSymbols₁Along.of_isTorusSymbolAlong_blochFibre`); `Φ` is equivariant, so
the coefficients are Bloch waves (`HasTaylorSymbols₁Along.of_isEquivariantNear`). -/
theorem eventually_exists_hasTaylorSymbols₁Along_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ,
        HasTaylorSymbols₁Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' := by
  filter_upwards [eventually_exists_fibreEquation_chainLogField,
    eventually_isEquivariantNear_chainLogField] with P h₁ he n
  obtain ⟨A, F, s, f, hA, hF, hs, hsper, hfper, hsc, hfc, hAT⟩ := h₁ n
  -- `DΦ(0)~` commutes with the translations of the top lattice
  have hT := fun m ↦ isIntertwiningMap_complexFieldDerivMap
    (LieSpace.realForm G.lieInput_of_compactSpace)
    (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
      LieSpace.realForm G.lieInput_of_compactSpace)
    (RealForm.isComplexification_translation _ _ _) (he n m)
  -- so its fibres have the symbol `s(p)⁻¹ f(p)`
  have hM := HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq (Eventually.of_forall hT) hA
    hF hAT (fun p _ ↦ hs p) hsper hfper hsc.continuousOn hfc.continuousOn
  exact ⟨_, _, HasTaylorSymbols₁Along.of_isEquivariantNear (fun _ _ _ ↦ rfl) (he n)
    (HasTaylorCellSymbols₁Along.of_isTorusSymbolAlong_blochFibre _ hM)⟩

/-- **The values on a cell of the coefficient of second order of `Φ` have a symbol** (Supplement
`S-lem:top-taylor` (i), `S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1`, there
is a function `φ₂(p)` of the momentum, continuous off `p ≡ 0` and periodic, such that on the tori
of the chain of large side the values on the cells of the top lattice of the second derivative
of `Φ` at `0` at the pair of the conjugate plane wave `e_μ ψ_q^* ⊗ X` and the plane wave
`e_ν ψ_q ⊗ X` are `φ₂` at the momentum of `q ≠ 0` (the field `symbol₂` of
`HasTaylorCellSymbolsAlong`).

The source states that the coefficients of `A(τ)` commute with the translations and bounds them
(`S-lem:top-taylor` (i)), and uses without statement that the coefficient `A₂` of the second order
has a symbol ("Symbols"); this statement makes that step explicit.  It covers only the component
of `A₂` at the pair of momenta `(-q, q)`, a Bloch wave of the momentum `0`: the symbols of the
composites (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) read no other.

The proof is `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap`: near `0`,
`Φ` solves `F(Φ(B)) = Ψ(B)` (`eventually_chainLandauMap_formCast_landauLift`), with `F` the Landau
map `E₁ᵀF₁ + E₂ᵀF₂ + E₃ᵀE₃` (`chainLandauMap`), analytic at `0` with `DF(0)` the Gram operator
`chainLandauGramOne` (`hasFDerivAt_chainLandauMap`), and `Ψ(B) = L^{n+1}E₁ᵀB` continuous linear.
The coefficient of second order of `Φ` is then `-s(0)⁻¹f₂(p)[φ₁'(p), φ₁(p)]`, where

* `s(0)` is the symbol of the Gram operator (`exists_hasFibreSymbol_chainLandauGramOne`) at the
  momentum `0`, the fibre of `DF(0)~` at the trivial character
  (`eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap`), invertible because the Landau
  system at `U = 1` has no kernel;
* `f₂(p)` is the bilinear symbol of `D²F(0)` at the Bloch waves of `-q` and `q`
  (`exists_hasBlochSymbol₂Along_chainLandauMap`);
* `φ₁`, `φ₁'` are the symbols of first order
  (`eventually_exists_hasTaylorSymbols₁Along_chainLogField`), and the coefficient of second order
  is a Bloch wave of `0`, `Φ` being equivariant
  (`complexFieldDeriv₂_planeWaveField_mem_isotypic_zero`). -/
theorem eventually_exists_cellSymbol₂_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ,
        ∀ μ ν X (ℓ : Module.Dual ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)),
          IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) ∅
            (fun m _ q ↦ ℓ (blochRestrict ℂ (P.towerBondChart n m 0 (Nat.zero_le _))
              (complexFieldDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
                  LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n m) X
                (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
            fun _ p ↦ ℓ (φ₂ p μ ν X) := by
  filter_upwards [eventually_exists_hasTaylorSymbols₁Along_chainLogField,
    eventually_isEquivariantNear_chainLogField, eventually_chainLandauMap_formCast_landauLift]
      with P h₁ he hFΦ n
  obtain ⟨φ₁, φ₁', hT₁⟩ := h₁ n
  obtain ⟨f₂, hf₂⟩ := P.exists_hasBlochSymbol₂Along_chainLandauMap n
  -- the symbol `s` of the Gram operator, invertible at `0`
  obtain ⟨q, hq, hqc, hqper, -⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  obtain ⟨s, hs, -, -, hsu⟩ := P.exists_hasFibreSymbol_chainLandauGramOne n hq hqc hqper
  -- `Ψ(B) = L^{n+1}E₁ᵀB`, linear
  set Ψ : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
    fun m ↦ LinearMap.toContinuousLinearMap (((L : ℝ) ^ (n + 1)) •
      ((P.chainAverageOne n m).adjoint ∘ₗ P.topFieldCast n m))
  have hΨ : ∀ᶠ m in atTop, (Ψ m : _ → _) =ᶠ[𝓝 0]
      fun B ↦ P.chainLandauMap n m (P.chainLogField n m B) := .of_forall fun m ↦ by
    filter_upwards [hFΦ n m] with B hB
    exact Eq.trans rfl
      ((congrArg (P.chainLandauMap n m) (P.chainLogField_eq_formCast n m B)).trans hB).symm
  refine ⟨fun p μ ν X ↦ -Ring.inverse (s 0) (f₂ p (φ₁' p μ X) (φ₁ p ν X)), fun μ ν X ℓ ↦ ?_⟩
  exact isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap hT₁
    (.of_forall fun m q μ ν X ↦ complexFieldDeriv₂_planeWaveField_mem_isotypic_zero
      (RealForm.isComplexification_translation (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0)) (LieSpace.realForm G.lieInput_of_compactSpace))
      (he n m) q μ ν X) hΨ
    (.of_forall fun m ↦ P.contDiffAt_chainLandauMap n m)
    (.of_forall fun m ↦ (P.analyticAt_chainLogField n m).contDiffAt)
    (.of_forall (P.chainLogField_zero n))
    (P.eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap hs) hf₂
    (by rw [← Module.End.mul_eq_comp, ← Module.End.one_eq_id]
        exact Ring.inverse_mul_cancel _ (hsu 0)) μ ν X ℓ

/-- **The values on a cell of the Taylor coefficients of `Φ` have symbols** (Supplement
`S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1`, there
are functions `φ₁(p)`, `φ₁'(p)`, `φ₂(p)` of the momentum, continuous off `p ≡ 0` and periodic,
such that on the tori of the chain of large side the values on the cells of the top lattice of the
derivatives of `Φ` at `0` at the plane wave `e_ν ψ_q ⊗ X` and at its conjugate, and of the second
derivative at the pair, are `φ₁`, `φ₁'`, `φ₂` at the momentum of `q ≠ 0`
(`HasTaylorCellSymbolsAlong`).  The source gives `Φ₁ = a₀A₁ = a₀H_kB` (`S-lem:top-taylor` (i)),
whose symbol is that of a composite of local operators and of their inverses ("Symbols"), and uses
without statement that the coefficient `A₂` of the second order has a symbol; this statement makes
that step explicit.

The coefficients of first order: `eventually_exists_hasTaylorSymbols₁Along_chainLogField`; that of
second order: `eventually_exists_cellSymbol₂_chainLogField`. -/
theorem eventually_exists_hasTaylorCellSymbolsAlong_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
        HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbols₁Along_chainLogField,
    eventually_exists_cellSymbol₂_chainLogField] with P h₁ h₂ n
  obtain ⟨φ₁, φ₁', h⟩ := h₁ n
  obtain ⟨φ₂, hφ₂⟩ := h₂ n
  exact ⟨φ₁, φ₁', φ₂, { h.toHasTaylorCellSymbols₁Along with symbol₂ := hφ₂ }⟩

/-- **The Taylor coefficients of `Φ` have symbols** (Supplement `S-lem:top-taylor` (i)–(ii)): the
coefficients at the plane waves are Bloch waves, `Φ` being equivariant
(`eventually_isEquivariantNear_chainLogField`, `HasTaylorSymbolsAlong.of_isEquivariantNear`,
`RealForm.isComplexification_translation`), and their values on a cell have symbols
(`eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`). -/
theorem eventually_exists_hasTaylorSymbolsAlong_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
        HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorCellSymbolsAlong_chainLogField,
    eventually_isEquivariantNear_chainLogField] with P hT he n
  obtain ⟨φ₁, φ₁', φ₂, h⟩ := hT n
  -- the translations of the complex fields complexify those of the real fields
  -- (`RealForm.isComplexification_translation`, by definition)
  exact ⟨φ₁, φ₁', φ₂, HasTaylorSymbolsAlong.of_isEquivariantNear (fun _ _ _ ↦ rfl) (he n) h⟩

/-! ### The vertices of the families along `U(B)` -/

/-- **The vertices of a family of the fine lattice along `U(B)` have symbols** (Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`, `S-lem:top-taylor`): if the Taylor
coefficients of `Φ` have symbols, `U(B) = e^{iΦ(B)}` near `0` on the large tori, `U(0) = 1` and
`U(B)` is real analytic at `0`, then for every family `A` of maps of the configurations of the
fine lattice whose bare family `b ↦ A(e^{ib})` is of class `C²` at `0` and has symbols at the
Bloch waves of the top lattice (`HasBlochVertexSymbolsAlong`), the vertices of
`B ↦ A(U(B)) = A(e^{iΦ(B)})` have the symbols of the chain rule
(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`): the level `0` of
`hasVertexSymbolsAlong_chainLevelConfigFamily`. -/
theorem hasVertexSymbolsAlong_chainConfigFamily {n : ℕ}
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    (hT : HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' φ₂)
    {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [Module.Finite ℂ ((D → V') →ₗ[ℂ] (D' → W'))] {Y Y' V W : ℕ → Type*}
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℝ (V m)]
    [∀ m, FiniteDimensional ℝ (V m)] [∀ m, NormedAddCommGroup (W m)]
    [∀ m, InnerProductSpace ℝ (W m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {e : ∀ m, RealForm (V m) (Y m → V')} {e' : ∀ m, RealForm (W m) (Y' m → W')}
    {A : ∀ m, Config N (P.levelSize n m 0) → V m →ₗ[ℝ] W m}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hS : HasBlochVertexSymbolsAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      e e' (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (A m)) g₁ g₁' g₁₀ g₂)
    (hS₂ : ∀ m, ContDiffAt ℝ 2 (bareMapFamily G.lieInput_of_compactSpace (A m)) 0) :
    HasVertexSymbolsAlong atTop c c' e e'
      (fun m _ ↦ configFamily (P.chainLandauConfig n m) fun U ↦ A m (P.towerConfig n m U))
      (fun p' p ν X ↦ g₁ p' p (φ₁ p ν X)) (fun p' p μ X ↦ g₁' p' p (φ₁' p μ X))
      (fun p' p μ ν X ↦ g₂ p' p (φ₁' p μ X) (φ₁ p ν X) + g₁₀ p' (φ₂ p μ ν X)) :=
  P.hasVertexSymbolsAlong_chainLevelConfigFamily (Nat.zero_le _) hT hS hS₂

end ZeroCouplingSetting

end CoreLean.WilsonLoop
