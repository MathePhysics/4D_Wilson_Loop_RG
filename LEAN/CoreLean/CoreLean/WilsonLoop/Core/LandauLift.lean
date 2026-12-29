module

public import CoreLean.WilsonLoop.Core.AliasField
public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.ConfigLog
public import CoreLean.WilsonLoop.Core.LandauFieldLinear
public import CoreLean.WilsonLoop.Core.LandauGaugeUniqueness
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelLiftPolarisation
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiScalarPartCommute
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The lift in the Landau gauge to the fine lattice

Supplement `S-lem:level-lift` reads the functionals of the level `0` on the lift
`B_0 = a₀𝓗_k(B)` of a field `B` of `T^{(k)}`, `k = n + 1`, to the fine lattice: the configuration
of the window is `U(B) = e^{ia₀𝓗_k(B)}` in the Landau gauge (`chainLandauConfig`), and
`S-prop:one-loop-window`, Step 2, and `S-prop:bare-from-top`, "The lift", read `-F_0` at `U(B)` as a
function of `B_0`.  Unlike the lift `fineLift` of the minimiser in the axial gauge, this lift
commutes with the translations of `T^{(k)}`, as `U(B)` does (`S-lem:top-taylor`(i)).

Here the lift is `B_0(B) = (1/i) log U(B)`, bond by bond (`ZeroCouplingSetting.landauLift`), the
logarithm of a configuration (`configLog`, `Core/ConfigLog.lean`) being total; for `B` near `0` it
is `a₀𝓗_k(B)` and `e^{iB_0(B)} = U(B)`
(`ZeroCouplingSetting.eventually_toConfig_expField_landauLift`).

## Main definitions

* `ZeroCouplingSetting.landauLift P n m B`: `B_0(B) = (1/i) log U(B)` on the fine lattice.

## Main statements

* `ZeroCouplingSetting.eventually_landauLift_zero`,
  `ZeroCouplingSetting.eventually_analyticAt_landauLift`: `B_0(0) = 0`, and `B_0` is real analytic
  at `0`.
* `ZeroCouplingSetting.eventually_toConfig_expField_landauLift`: `e^{iB_0(B)} = U(B)` near `0`.
* `ZeroCouplingSetting.eventually_fieldEquiv_translation_landauLift_planeWaveAverage`: at the
  average `P_q B` of `B` over the translations `T_p` of the plane wave of `q`, `B_0(P_q B)` is
  invariant under `T_p` read on the fine lattice.
* `ZeroCouplingSetting.eventually_criticalField_chainLandauConfig`: `U(B)` is critical near `0`.
* `ZeroCouplingSetting.curvaturePairing_fderiv_landauLift_eq_zero`: `DB_0(0)` takes its values
  among the critical fields of `Q_{n+1}`.
* `ZeroCouplingSetting.eventually_landauLift_eq`: `B_0(B) = a₀𝓗(ℓB)` projected on `𝔤` near `0`.
* `ZeroCouplingSetting.eventually_fderiv_landauLift_apply`: `DB_0(0) = a₀H ℓ` projected on `𝔤`,
  `H` the derivative of the Landau-gauge field at `0` and `ℓ` the rows on the torus sequence.
* `ZeroCouplingSetting.eventually_inLandauGauge_fderiv_landauLift`: `DB_0(0)B` is in the Landau
  gauge of `1`.
* `ZeroCouplingSetting.eventually_smul_levelAverage_fderiv_landauLift`:
  `L^{n+1} Q_{n+1} DB_0(0) = id`, from the linearised constraint `Q(1) H = a_{n+1}^{-1}`
  (`RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_apply`).
* `ZeroCouplingSetting.exists_levelAverage_comp_fderiv_landauLift_eq`: the constraint
  `(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`, with `Λ = 0`.
* `ZeroCouplingSetting.fderiv_landauLift_comp`: `DB_0(0)` commutes with the real linear maps of
  `𝔤`, the three properties above and the Landau gauge determining it
  (`DomainSeq.eq_zero_of_inLandauGauge_oneC`).
* `ZeroCouplingSetting.fderiv_landauLift_eq_piExtend`: `DB_0(0)` acts on the components alike.
* `ZeroCouplingSetting.exists_fderiv_landauLift_eq_piExtend`: **`S-lem:level-lift`(ii)**, the
  derivative `a₀H_k` of the lift on the plane waves, from the three properties above
  (`Scales.exists_piExtend_piScalarPart_planeWaveField`).

## References

* Supplement `S-lem:level-lift`(ii), (iii), `S-lem:alias-summability`, `S-lem:top-taylor`(i),
  `S-prop:one-loop-window` (Step 2), `S-prop:bare-from-top` ("The lift").
* Core `thm:background-field`(ii), `eq:moved-minimiser`.
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The lift in the Landau gauge -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The lift in the Landau gauge to the fine lattice** (Supplement `S-lem:level-lift`, the lift
`B_0 = a₀𝓗_k` of the level `0`): `B_0(B) = (1/i) log U(B)` (`configLog`), bond by bond on the fine
lattice of the torus `𝕋_m` of the chain for the step `n + 1`, `U(B) = e^{ia₀𝓗_{n+1}(B)}` the
configuration in the Landau gauge (`chainLandauConfig`). -/
def landauLift (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace :=
  configLog G.lieInput_of_compactSpace (P.chainLandauConfig n m B)

/-- **The lift read on a lattice of the same size**: `B_0(B)` lives on the lattice
`T^{(0)} = cellNum 0` of the tower, which is the fine lattice of the torus (`size`); its transport
along `size = k` reads it at the transported site.  A `simp` form of `formCast_apply` for the lift,
whose type `rw` does not match against `formCast_apply`. -/
@[simp]
theorem formCast_landauLift_apply (n m : ℕ) {k : ℕ} (h : (P.chainScales n m).size = k)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (b : Fin 4 × Site k) :
    formCast (LieSpace G.lieInput_of_compactSpace) h (P.landauLift n m B) b =
      P.landauLift n m B ((b.1, b.2.cast h.symm) : Fin 4 × Site (P.chainScales n m).size) :=
  rfl

/-- **`B_0(0) = 0`**, in the regime: `U(0) = 1` (`chainLandauConfig_zero`). -/
theorem eventually_landauLift_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, P.landauLift n m 0 = 0 := by
  refine .of_forall fun P n m ↦ ?_
  rw [landauLift, P.chainLandauConfig_zero n m]
  exact configLog_one _

/-- **`B_0` is real analytic at `0`**, in the regime: `U(B)` is real analytic at `0`, where it is
`1` (`analyticAt_chainLandauConfig`, `analyticAt_configLog`). -/
theorem eventually_analyticAt_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, AnalyticAt ℝ (P.landauLift n m) 0 := by
  refine .of_forall fun P n m ↦ ?_
  exact analyticAt_configLog _ (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m)

/-- **`e^{iB_0(B)} = U(B)` near `0`**, in the regime, on every torus of the chain.
Near `0`, `U(B)` has its values in `G` (`eventually_isGField_chainLandauConfig`) and
within the logarithm radius of `1`, being continuous at `0` where it is `1`
(`analyticAt_chainLandauConfig`; `toConfig_expField_configLog`). -/
theorem eventually_toConfig_expField_landauLift :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, (expField G.lieInput_of_compactSpace 1 (P.landauLift n m B)).toConfig =
        P.chainLandauConfig n m B := by
  refine .of_forall fun P n m ↦ ?_
  have hr : ∀ μ x, ∀ᶠ B in 𝓝 0,
      ‖((P.chainLandauConfig n m B μ x : GLN) : Mat) - 1‖ ≤ P.r := fun μ x ↦ by
    have hc := (P.analyticAt_chainLandauConfig n m μ x).continuousAt.sub
      (continuousAt_const (y := (1 : Mat)))
    refine hc.norm.eventually (Iic_mem_nhds ?_)
    simpa using P.isLogRadius.pos
  filter_upwards [P.eventually_isGField_chainLandauConfig n m,
    eventually_all.2 fun μ ↦ eventually_all.2 (hr μ)] with B hB h1
  exact toConfig_expField_configLog _ P.isLogRadius hB h1

/-- **`IsTopTranslationInvariant` is the invariance under the translation of the fine lattice by
the centre of the cell**: the inverse of the lift of the translation by `a ∈ T^{(n+1)}` is the
translate by the centre of `a` (`CubeGrid.act_liftSymm_translation_inv`), which is the point
`cellCentreHom a` of the fine lattice (`Scales.centre_cellCentreHom`,
`Scales.centre_cells_zero`). -/
theorem isTopTranslationInvariant_iff_translate_cellCentreHom {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))} :
    P.IsTopTranslationInvariant n m U a ↔
      StraightExtension.translate U ((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
        (P.succ_le_chainScales_k m (Fin.last n)) a) = U := by
  have e := CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U
  have hc := (P.chainScales n m).centre_cellCentreHom (Nat.zero_le (n + 1))
    (P.succ_le_chainScales_k m (Fin.last n)) a
  rw [Scales.centre_cells_zero] at hc
  have hx : (fun σ ↦ (((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
      (P.succ_le_chainScales_k m (Fin.last n)) a σ).val : ZMod (P.chainScales n m).size)) =
      (P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
        (P.succ_le_chainScales_k m (Fin.last n)) a :=
    funext fun σ ↦ ZMod.natCast_zmod_val _
  rw [IsTopTranslationInvariant, ← LatticeSymm.act_inv_eq_self_iff, e, ← hc, hx]

/-- **`B_0(P_q B)` is invariant under the translations `T_p` read on the fine lattice**, for `B`
near `0`, in the regime (Supplement `S-lem:top-taylor`(i): `U(P_q B)` is invariant under `T_p`,
`eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`), the logarithm
commuting with the translations (`configLog_translate`). -/
theorem eventually_fieldEquiv_translation_landauLift_planeWaveAverage [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0, ∀ τ ∈ (planeWave q).ker,
        (LatticeSymm.translation ((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
            (P.succ_le_chainScales_k m (Fin.last n)) τ)).fieldEquiv _
          (P.landauLift n m (planeWaveAverage _ q B)) =
          P.landauLift n m (planeWaveAverage _ q B) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hP n m q
  filter_upwards [eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
    (hP n m n le_rfl) q] with B hB τ hτ
  exact (configLog_translate _ _ _).symm.trans
    (congrArg (configLog _) ((P.isTopTranslationInvariant_iff_translate_cellCentreHom).1 (hB τ hτ)))

/-- **The configuration in the Landau gauge is critical** (Core `thm:background-field`(ii): the
Landau-gauge field of the data `e^{iY}` is a Landau critical field, `LandauCriticalField`): in the
regime, on every torus of the chain, `U(B)` read on the fine lattice of the torus sequence is a
critical field of upstream's variational problem (`RetainedVariational.CriticalField`) for `B`
near `0`, the rows of a real field having their values in `𝔤` (`DomainSeq.lieRows_mem_lie`;
`exists_trivialLandauField_spec`). -/
theorem eventually_criticalField_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      RetainedVariational.CriticalField
        (P.chainTorus n m).toSeqDom G.lieInput_of_compactSpace
        ((P.chainLandauConfig n m B).cast (DomainSeq.size_eq_N0 _)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m
  set D := P.chainTorus n m
  obtain ⟨⟨-, -, hL⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (n + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (n + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually hL] with B hB
  have hc := (hB fun c ↦ DomainSeq.lieRows_mem_lie _ c).criticalField
  change RetainedVariational.CriticalField _ _
    (((RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (n + 1) B)).cast D.size_eq_N0.symm).cast _)
  rw [Config.cast_cast, Config.cast_rfl]
  exact hc

/-- **The derivative of the lift in the Landau gauge takes its values among the critical fields of
the average** (Supplement `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i): `H_k B`
minimises `⟨∂A, ∂A⟩` under `Q_k A = B`): in the regime, on every torus of the chain,
`⟨∂ DB_0(0) B, ∂δ⟩ = 0` for every `δ` with `Q_{n+1} δ = 0`.  The configuration
`e^{iB_0(B)} = U(B)` is critical near `0` (`eventually_criticalField_chainLandauConfig`,
`eventually_toConfig_expField_landauLift`), so
`ZeroCouplingSetting.curvaturePairing_fderiv_eq_zero_of_criticalField` applies. -/
theorem curvaturePairing_fderiv_landauLift_eq_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace)
        (δ : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace),
        (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) δ = 0 →
          curvaturePairing (LieSpace G.lieInput_of_compactSpace)
            (fderiv ℝ (P.landauLift n m) 0 B) δ = 0 := by
  filter_upwards [eventually_analyticAt_landauLift, eventually_landauLift_zero,
    eventually_toConfig_expField_landauLift, eventually_criticalField_chainLandauConfig]
    with P hA h0 hE hC n m
  refine P.curvaturePairing_fderiv_eq_zero_of_criticalField (hA n m).differentiableAt (h0 n m) ?_
  filter_upwards [hC n m, hE n m] with B hc he
  exact he ▸ hc

/-- **Near `0` the lift in the Landau gauge is `a₀𝓗(ℓB)` projected on `𝔤`** (Supplement
`S-lem:level-lift`: the lift `B_0 = a₀𝓗_k`): in the regime, on every torus of the chain, for `B`
near `0` the lift `B_0(B)` is at every bond `b` of the fine lattice the projection on `𝔤` of
`a₀𝓗(ℓB)(b)`, where `ℓB` are the rows of `B` on the torus sequence (`DomainSeq.layerRows`) and
`𝓗` is the Landau-gauge field (`RetainedVariational.trivialLandauField`), read on the fine lattice
of the torus sequence.

`U(B) = e^{ia₀𝓗(ℓB)}` (`RetainedVariational.trivialLandauConfig`), and `𝓗` is continuous at `0`,
where it vanishes, so that near `0` the logarithm inverts the exponential bond by bond
(`configLog_moveC_one_apply`, `configLog_cast`). -/
theorem eventually_landauLift_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      ∀ b : Fin 4 × Site (P.chainScales n m).size,
        P.landauLift n m B b = LieSpace.proj G.lieInput_of_compactSpace
          ((PairConcrete.aC (P.chainTorus n m).toSeqDom •
            RetainedVariational.trivialLandauField (P.chainTorus n m).toSeqDom
                G.lieInput_of_compactSpace
              ((P.chainTorus n m).layerRows G.lieInput_of_compactSpace (n + 1) B) :
              Form1 N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom))
            b.1 (b.2.cast (P.chainTorus n m).size_eq_N0)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set φ := RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  have hg0 : Tendsto (fun B ↦ PairConcrete.aC D.toSeqDom • φ (ℓ B)) (𝓝 0) (𝓝 0) := by
    have h1 := hφ.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hg : HasFDerivAt (fun B ↦ PairConcrete.aC D.toSeqDom • φ (ℓ B)) _ 0 :=
      (HasFDerivAt.comp 0 (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))).const_smul
        (PairConcrete.aC D.toSeqDom)
    simpa [hφ.2.1] using hg.continuousAt.tendsto
  filter_upwards [hg0.eventually (Metric.ball_mem_nhds 0 (Real.log_pos one_lt_two))] with B hB b
  have hU : RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace (ℓ B) =
      AverageHolo.moveC 1 (PairConcrete.aC D.toSeqDom • φ (ℓ B)) := by
    rw [RetainedVariational.trivialLandauConfig, RelativeAverage.oneC_eq_one]
  refine (congrFun (configLog_cast G.lieInput_of_compactSpace h.symm
    (RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace (ℓ B)))
      b).trans ?_
  exact (congrArg (fun U ↦ configLog G.lieInput_of_compactSpace U (b.1, b.2.cast h)) hU).trans
    (configLog_moveC_one_apply _ _ (b.1, b.2.cast h)
      (((norm_le_pi_norm (_ : Site _ → Mat) _).trans (norm_le_pi_norm _ b.1)).trans_lt
        (mem_ball_zero_iff.1 hB)))

/-- **The derivative of the lift in the Landau gauge is `a₀H`** (Supplement `S-lem:level-lift`(iii)
at `j = 0`: "for `j = 0` it is `a₀H_k`", with (ii): `H_k` is the derivative of `𝓗_k` at `0`): in the
regime, on every torus of the chain, `DB_0(0) B` is at every bond `b` of the fine lattice the
projection on `𝔤` of `a₀ (H ℓB)(b)`, where `ℓB` are the rows of `B` on the torus sequence
(`DomainSeq.layerRows`) and `H = D𝓗(0)` is the derivative of the Landau-gauge field
(`RetainedVariational.trivialLandauField`), read on the fine lattice of the torus sequence: near
`0` the lift is `a₀𝓗(ℓB)` projected on `𝔤` bond by bond (`eventually_landauLift_eq`). -/
theorem eventually_fderiv_landauLift_apply [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace) (b : Fin 4 × Site (P.chainScales n m).size),
        (fderiv ℝ (P.landauLift n m) 0 B : Fin 4 × Site (P.chainScales n m).size →
            LieSpace G.lieInput_of_compactSpace) b = LieSpace.proj G.lieInput_of_compactSpace
          ((PairConcrete.aC (P.chainTorus n m).toSeqDom •
            fderiv ℂ (RetainedVariational.trivialLandauField (P.chainTorus n m).toSeqDom
                G.lieInput_of_compactSpace) 0
              ((P.chainTorus n m).layerRows G.lieInput_of_compactSpace (n + 1) B) :
              Form1 N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom))
            b.1 (b.2.cast (P.chainTorus n m).size_eq_N0)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_landauLift_eq] with P hMc hlift n m B b
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set φ := RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- the projection on `𝔤` of the forms of the fine lattice of the torus sequence
  let Ψ : Form1 N (SequenceAverages.N0 D.toSeqDom) →L[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) :=
    ContinuousLinearMap.pi fun b ↦ (LieSpace.projL G.lieInput_of_compactSpace).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site (SequenceAverages.N0 D.toSeqDom) ↦
          Mat) (b.2.cast h)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 D.toSeqDom) → Mat) b.1))
  -- `a₀𝓗` along the rows of `B`
  have hg : HasFDerivAt (fun B ↦ PairConcrete.aC D.toSeqDom • φ (ℓ B))
      (PairConcrete.aC D.toSeqDom • ((fderiv ℂ φ 0).restrictScalars ℝ ∘L ℓ)) 0 := by
    have h1 := hφ.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact (HasFDerivAt.comp 0 (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))).const_smul
      (PairConcrete.aC D.toSeqDom)
  have hev : P.landauLift n m =ᶠ[𝓝 0] fun B ↦ Ψ (PairConcrete.aC D.toSeqDom • φ (ℓ B)) :=
    (hlift n m).mono fun B hB ↦ funext hB
  rw [((Ψ.hasFDerivAt.comp 0 hg).congr_of_eventuallyEq hev).fderiv]
  rfl

/-- **The derivative of the lift is in the Landau gauge of `1`** (Supplement
`S-lem:level-lift`(iii), Core `def:landau-gauge`): in the regime, on every torus of the chain,
`DB_0(0)B`, read on the fine lattice of the torus sequence, has `R(1)D^*(1)DB_0(0)B = 0`.  It is
`a₀H ℓB` (`eventually_fderiv_landauLift_apply`) with values in `𝔤`
(`RetainedVariational.IsTrivialLandauFamily.fderiv_mem_lie`), and the derivative of the
Landau-gauge field is in the Landau gauge
(`RetainedVariational.IsTrivialLandauFamily.inLandauGauge_fderiv`), a linear condition. -/
theorem eventually_inLandauGauge_fderiv_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        RetainedGauge.InLandauGauge (P.chainTorus n m).toSeqDom G.lieInput_of_compactSpace
          Set.univ RelativeAverage.oneC fun μ x ↦ LieSpace.val
            ((fderiv ℝ (P.landauLift n m) 0 B : Fin 4 × Site (P.chainScales n m).size →
              LieSpace G.lieInput_of_compactSpace)
                (μ, x.cast (P.chainTorus n m).size_eq_N0.symm)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_fderiv_landauLift_apply] with P hMc hd n m B
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have hl : ∀ B' c, ℓ B' c ∈ G.lie := fun _ c ↦ D.lieRows_mem_lie _ c
  convert (hφ.inLandauGauge_fderiv ℓ hl B).smul (PairConcrete.aC D.toSeqDom) using 1
  funext μ x
  rw [hd n m B, Site.cast_cast_symm]
  exact congrArg LieSpace.val
    (LieSpace.proj_eq_mk (G.smul_mem_lie (hφ.fderiv_mem_lie ℓ hl B μ x) _))

/-- **The derivative of the lift in the Landau gauge inverts the average** (Supplement
`S-lem:level-lift`(ii), (iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`, and
`DB_0(0) = a₀H_{n+1}`): in the regime, on every torus of the chain,
`L^{n+1} Q_{n+1} DB_0(0) B = B` for every field `B` of `T^{(n+1)}`.

`DB_0(0) = a₀H` projected on `𝔤` (`eventually_fderiv_landauLift_apply`), and
`Q(1) H B = a_{n+1}^{-1} B` on the bonds of the single layer
(`RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_apply`), where `Q(1)` reads `Q_{n+1}`
(`DomainSeq.Qseq_oneC_eq_levelAverage`), with `a₀/a_{n+1} = L^{-(n+1)}`; the projection on `𝔤`
commutes with `Q_{n+1}` (`Scales.comp_levelAverage`).  Unlike the lift of the minimiser in the
axial gauge, no gradient appears. -/
theorem eventually_smul_levelAverage_fderiv_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
            (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
              ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
              (fderiv ℝ (P.landauLift n m) 0 B) = B := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_fderiv_landauLift_apply] with P hMc hd n m B
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set φ := RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  funext b
  -- `Q(1)` reads `Q_{n+1}` at the bond `c` of `b`
  have hk : n + 1 ≤ (P.chainScales n m).k := P.succ_le_chainScales_k m (Fin.last n)
  set Y := PairConcrete.aC D.toSeqDom • fderiv ℂ φ 0 (ℓ B)
  let A : Fin 4 × Site (P.chainScales n m).size → Mat := fun b ↦ Y b.1 (b.2.cast h)
  have hb : b ∈ D.layerBonds (n + 1) hk := DomainSeq.mem_torus_layerBonds.2 rfl
  set c := D.toLBond hk b hb
  have hA : (fun μ x ↦ A (μ, x.cast D.size_eq_N0.symm)) = Y := by
    funext μ x
    exact congrArg (Y μ) (Site.cast_cast_symm h x)
  have hℓc : ℓ B c = LieSpace.val (B b) := by
    change D.layerRows _ (n + 1) B c = _
    rw [DomainSeq.layerRows_apply, D.lieRows_toLBond _ hk b hb, Pi.single_eq_same]
  have hQ := D.Qseq_oneC_eq_levelAverage A c
  rw [hA, D.lbondSite_toLBond, map_smul, Pi.smul_apply,
    hφ.Qseq_oneC_fderiv_apply ℓ (fun _ c ↦ D.lieRows_mem_lie _ c)
      (fun _ c c' hlt ↦ absurd hlt (by
        have h₁ := DomainSeq.scale_torus c
        have h₂ := DomainSeq.scale_torus c'
        omega))
      B c, hℓc] at hQ
  have hAv : (P.chainScales n m).levelAverage Mat (n + 1) (hk.trans (Nat.le_add_left _ _)) A b =
      PairConcrete.aC D.toSeqDom • ((c.ac : ℝ) : ℂ)⁻¹ • LieSpace.val (B b) :=
    hQ.symm
  -- `a₀ / a_{n+1} = L^{-(n+1)}`
  have hL : ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  have hs : PairConcrete.aC D.toSeqDom • ((c.ac : ℝ) : ℂ)⁻¹ • LieSpace.val (B b) =
      ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ)⁻¹) • LieSpace.val (B b) := by
    rw [smul_smul, RetainedVariational.aC_mul_inv_ac, Complex.coe_smul]
    push_cast
    rfl
  have e := congrFun (Scales.comp_levelAverage (LieSpace.proj G.lieInput_of_compactSpace)
    (hk.trans (Nat.le_add_left _ _)) A) b
  have hDB : fderiv ℝ (P.landauLift n m) 0 B = LieSpace.proj G.lieInput_of_compactSpace ∘ A :=
    funext (hd n m B)
  rw [Pi.smul_apply, hDB, ← e, Function.comp_apply, hAv, hs, map_smul, LieSpace.proj_val, smul_smul,
    mul_inv_cancel₀ hL, one_smul]

/-- **The derivative of the lift in the Landau gauge inverts the average up to a gradient**
(Supplement `S-lem:level-lift`(ii),(iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`,
from `Q_k H_k B = B`): in the regime, on every torus of the chain,
there is a linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(n+1)}` with
`(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`.  This is the form of the constraint of the fine lift of
the moved minimiser (`exists_levelAverage_comp_fderiv_fineLift_eq`), which
`Scales.exists_piExtend_piScalarPart_planeWaveField` reads; for the lift in the Landau gauge
`Λ = 0` (`eventually_smul_levelAverage_fderiv_landauLift`). -/
theorem exists_levelAverage_comp_fderiv_landauLift_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∃ Λ : (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
          (Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace),
        ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
              (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
                ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) -
            bondGradient (LieSpace G.lieInput_of_compactSpace) ∘ₗ Λ) ∘ₗ
          (fderiv ℝ (P.landauLift n m) 0).toLinearMap = LinearMap.id := by
  filter_upwards [eventually_smul_levelAverage_fderiv_landauLift] with P hP n m
  refine ⟨0, LinearMap.ext fun B ↦ ?_⟩
  simp only [LinearMap.comp_zero, sub_zero, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe]
  exact hP n m B

/-- **The derivative of the lift in the Landau gauge commutes with the real linear maps of `𝔤`**
(Supplement `S-lem:level-lift`(ii): at the trivial configuration every operator of the Landau
gauge is `A ⊗ id_𝔤`): in the regime, on every torus of the chain,
`DB_0(0)(φ ∘ B) = φ ∘ DB_0(0)B` for every real linear map `φ` of `𝔤` and every field `B` of
`T^{(n+1)}`.  No simplicity of `G` is used.

The difference `X = DB_0(0)(φ ∘ B) - φ ∘ DB_0(0)B` satisfies the three conditions of
`DomainSeq.eq_zero_of_inLandauGauge_oneC`, each of which acts on the components alike:
`Q_{n+1}X = 0` (`eventually_smul_levelAverage_fderiv_landauLift`, `Scales.comp_levelAverage`);
`⟨∂X, ∂δ⟩ = 0` for `Q_{n+1}δ = 0` (`curvaturePairing_fderiv_landauLift_eq_zero`, with the
adjoint of `φ`, `curvaturePairing_comp_left`); and the Landau gauge of `1`
(`eventually_inLandauGauge_fderiv_landauLift`), which the real linear maps of `𝔤` preserve
(`RetainedGauge.InLandauGauge.oneC_comp_lie`). -/
theorem fderiv_landauLift_comp [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (φ : LieSpace G.lieInput_of_compactSpace →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
        (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace),
        fderiv ℝ (P.landauLift n m) 0 (fun b ↦ φ (B b)) =
          fun b ↦ φ ((fderiv ℝ (P.landauLift n m) 0 B :
            Fin 4 × Site ((P.chainScales n m).cellNum 0) →
              LieSpace G.lieInput_of_compactSpace) b) := by
  filter_upwards [eventually_smul_levelAverage_fderiv_landauLift,
    curvaturePairing_fderiv_landauLift_eq_zero, eventually_inLandauGauge_fderiv_landauLift]
    with P hQ hcrit hLG n m φ B
  set D := P.chainTorus n m
  have hk : n + 1 ≤ (P.chainScales n m).k := P.succ_le_chainScales_k m (Fin.last n)
  have hk' : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    hk.trans (Nat.le_add_left _ _)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- `DB_0(0)` with values in the fields of the fine lattice `T^{(0)}` of the torus
  let T : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) :=
    (fderiv ℝ (P.landauLift n m) 0).toLinearMap
  set Q := (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1) hk'
  have hcrit' : ∀ B' δ, Q δ = 0 → curvaturePairing _ (T B') δ = 0 := hcrit n m
  -- `Q_{n+1} DB_0(0) = L^{-(n+1)}`
  have hL : (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  have hQT : ∀ B', Q (T B') = ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ))⁻¹ • B' := fun B' ↦ by
    have e : (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) • Q (T B') = B' := hQ n m B'
    conv_rhs => rw [← e]
    rw [smul_smul, inv_mul_cancel₀ hL, one_smul]
  have hQφ : ∀ (ψ : LieSpace G.lieInput_of_compactSpace →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
      A, Q (fun b ↦ ψ (A b)) = fun b ↦ ψ (Q A b) := fun ψ A ↦
    (Scales.comp_levelAverage ψ hk' A).symm
  -- the difference vanishes
  suffices hX : T (fun b ↦ φ (B b)) - (fun b ↦ φ (T B b)) = 0 from sub_eq_zero.1 hX
  refine DomainSeq.eq_zero_of_inLandauGauge_oneC (e := P.e) (he := Scales.le_mT_torusChain)
    (R := P.R) hk ?_ (fun δ hδ ↦ ?_) ?_
  · -- the constraint
    rw [map_sub, hQT, hQφ, hQT]
    funext b
    simp
  · -- the criticality, with the adjoint of `φ`
    have hδ' : Q (fun b ↦ LinearMap.adjoint φ (δ b)) = 0 := by
      rw [hQφ, hδ]
      exact funext fun _ ↦ map_zero _
    rw [LinearMap.map_sub₂, hcrit' _ δ hδ, curvaturePairing_comp_left, hcrit' _ _ hδ', sub_zero]
  · -- the Landau gauge of `1`
    have e : (fun μ (x : Site (SequenceAverages.N0 D.toSeqDom)) ↦ LieSpace.val
        ((T (fun b ↦ φ (B b)) - fun b ↦ φ (T B b)) (μ, x.cast h.symm))) =
        (fun μ x ↦ LieSpace.val (T (fun b ↦ φ (B b)) (μ, x.cast h.symm))) -
          fun μ x ↦ LieSpace.val (φ (LieSpace.proj _ (LieSpace.val (T B (μ, x.cast h.symm))))) := by
      funext μ x
      simp only [Pi.sub_apply, map_sub, LieSpace.proj_val]
    rw [e]
    exact (hLG n m _).sub ((hLG n m B).oneC_comp_lie φ fun _ _ ↦ LieSpace.val_mem _)

/-- **The derivative of the lift in the Landau gauge acts on the components alike** (Supplement
`S-lem:level-lift`(ii): `DB_0(0) = a₀H_k`, and at the trivial configuration every operator of the
Landau gauge is `A ⊗ id_𝔤`): in the regime, on every torus of the chain, `DB_0(0)` is the extension
(`LinearMap.piExtend`) of its scalar part
(`LinearMap.piScalarPart`).  It commutes with every real linear map of `𝔤` applied to the values
(`fderiv_landauLift_comp`), so `LinearMap.eq_piExtend_piScalarPart_of_forall_comp` applies; no
simplicity of `G` is used.

For `𝔤 ≠ 0` this is equivalent to the first conjunct of `exists_fderiv_landauLift_eq_piExtend`
(`LinearMap.piScalarPart_piExtend`). -/
theorem fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (fderiv ℝ (P.landauLift n m) 0).toLinearMap =
        LinearMap.piExtend (LieSpace G.lieInput_of_compactSpace)
          (LinearMap.piScalarPart (fderiv ℝ (P.landauLift n m) 0).toLinearMap) := by
  filter_upwards [fderiv_landauLift_comp] with P hP n m
  exact LinearMap.eq_piExtend_piScalarPart_of_forall_comp fun φ B ↦ hP n m φ B

/-- **The derivative of the lift in the Landau gauge** (Supplement `S-lem:level-lift`(ii): "the
derivative of `𝓗_k` at `0` is `H_k`", so that `DB_0(0) = a₀H_k`, as in (iii) at `j = 0`; with
`S-lem:alias-summability`(ii) on the plane waves): in the regime, if `𝔤 ≠ 0`, on every torus `𝕋_m`
of the chain, the derivative at `0` of the lift acts on the
components alike, `DB_0(0) = A ⊗ id_𝔤` (`LinearMap.piExtend`), and `A`, extended to the complex
fields, maps the plane wave `B = c e^{ip·y}` of every momentum `q ≠ 0` of `T^{(n+1)}` to
`a₀ A_* + dω`: `a₀ = L^{-(n+1)}`, `A_*` the minimiser of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B` on the
fibre of `p` (`Scales.aliasMinimiserField`), and `ω` a complex function of the sites of the fine
lattice.

`A` is the scalar part of `DB_0(0)` (`fderiv_landauLift_eq_piExtend`), and `DB_0(0)` satisfies
the constraint and the criticality of a minimiser (`exists_levelAverage_comp_fderiv_landauLift_eq`,
`curvaturePairing_fderiv_landauLift_eq_zero`), so that
`Scales.exists_piExtend_piScalarPart_planeWaveField` applies.  The hypothesis `𝔤 ≠ 0` is that of
the scalar parts (as for `exists_piExtend_linearFineLift_eq_minimiserField`). -/
theorem exists_fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∃ A : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ) →ₗ[ℝ]
          (Fin 4 × Site ((P.chainScales n m).cellNum 0) → ℝ),
        (fderiv ℝ (P.landauLift n m) 0 : _ →ₗ[ℝ] _) =
            LinearMap.piExtend (LieSpace G.lieInput_of_compactSpace) A ∧
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
            ∃ ω : Site ((P.chainScales n m).cellNum 0) → ℂ,
              LinearMap.piExtend ℂ A (planeWaveField q c) =
                ((((L : ℝ) ^ (n + 1))⁻¹ : ℂ) •
                    (P.chainScales n m).aliasMinimiserField (n + 1) q c :
                  Fin 4 × Site ((P.chainScales n m).cellNum 0) → ℂ) +
                  bondGradient ℂ ω := by
  filter_upwards [fderiv_landauLift_eq_piExtend, exists_levelAverage_comp_fderiv_landauLift_eq,
    curvaturePairing_fderiv_landauLift_eq_zero] with P hpi hQ hcrit n m
  obtain ⟨Λ, hΛ⟩ := hQ n m
  refine ⟨_, hpi n m, fun q hq c ↦ ?_⟩
  exact (P.chainScales n m).exists_piExtend_piScalarPart_planeWaveField _ hΛ (hcrit n m) hq c

end ZeroCouplingSetting

end CoreLean.WilsonLoop
