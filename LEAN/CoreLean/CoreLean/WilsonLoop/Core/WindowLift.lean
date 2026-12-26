module

public import CoreLean.WilsonLoop.Core.BareCosetTranslation
public import CoreLean.WilsonLoop.Core.LevelLandauLiftOrbit
public import CoreLean.WilsonLoop.Core.WindowLevelLift

/-!
# The lifts: the terms of the window read on their levels

Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` and `-F_0` are functionals of the fields
of the levels `j + 1` and `0` … by `S-lem:level-lift`(iv) their coefficients of the second order
along `U(τ)` are the forms of the second order of their levels evaluated on the lifts
`a_{j+1} Q_{j+1} H_k B` and `a_0 H_k B`".  On the torus `𝕋_m` of the chain of the step `k = n + 1`,
the symbol at the plane wave of `q` of the coset sum is `|T^{(k)}|⁻¹` times the form of the level
on the field `V` of the level which the plane wave induces (`levelField`), with the symbols of the
functionals of the level formed with the cosets of `p` (`windowLevelCurrentTerm`,
`windowBareLevelFunctional`).

Both are proved in the same way (`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`):
near `0` the coset sum is the function of the level along the lift in the Landau gauge, at the
average `⟨B⟩_p` of `B` over the translations `T_p`
(`eventuallyEq_windowBareFunctional_comp_landauLift`,
`eventuallyEq_windowCurrentTerm_comp_levelLandauLift`); the lift is `B_0 = a₀𝓗_k`
(`ZeroCouplingSetting.landauLift`) at the level `0` and `B_{j+1} = (1/i) log M^{j+1}(e^{iB_0})`
(`ZeroCouplingSetting.levelLandauLift`) at the levels `j + 1`, whose derivatives map the plane wave
to `V` up to a gradient (`exists_fderiv_landauLift_eq_piExtend`,
`exists_fderiv_levelLandauLift_eq_piExtend`, `S-lem:level-lift`(ii), (iii)); and the functions of
the levels are read on their symbols (`isLevelFunction_windowBareLevelFunctional`,
`isLevelFunction_windowLevelCurrentTerm`).

## Main statements

* `eventuallyEq_windowBareFunctional_comp_landauLift`: the bare part of the window is the bare
  level along the lift `B_0`.
* `eventuallyEq_windowCurrentTerm_comp_levelLandauLift`: the term of the current is the function
  of the level `j + 1` along the lift `B_{j+1}`, from `S-lem:level-lift`(i) in the Landau gauge
  and the mean of the translates of a gauge transformation
  (`Config.eventually_exists_invariant_gauge_eq`).
* `star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`: the lift of the levels `j + 1`.
* `star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`: the lift of the level `0`.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(i)–(iv),
  `S-prop:current-total` ("The lift"), `S-prop:bare-from-top` ("The lift").
-/

@[expose] public section

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The level `0` -/

/-- **The bare level is a function of the fine lattice which its symbols read**, for a simple
group (`windowBareLevelFunctional_eq_bareKerFunctional`, `isLevelFunction_bareKerFunctional`). -/
theorem isLevelFunction_windowBareLevelFunctional (P : ZeroCouplingSetting G L)
    (hsimple : G.IsSimple) (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    IsLevelFunction (P.windowBareLevelFunctional n m q) := by
  rw [windowBareLevelFunctional_eq_bareKerFunctional]
  exact isLevelFunction_bareKerFunctional _ hsimple _ _

/-- **The bare part of the window is the bare level along the lift in the Landau gauge** (Supplement
`S-lem:level-lift`(i) at `j = 0`, `S-prop:bare-from-top`, "The lift"): in the regime, on every torus
of the chain, at every label `q` of `T^{(n+1)}`, near `0`,
`-F_0(U(⟨B⟩_p)) = 𝔣_0(B_0(⟨B⟩_p))`.  Near `0` the configuration of the window is
`U(⟨B⟩_p) = e^{iB_0(⟨B⟩_p)}` (`eventually_toConfig_expField_landauLift`), and `B_0(⟨B⟩_p)` is
invariant under `T_p` read on the fine lattice
(`eventually_fieldEquiv_translation_landauLift_planeWaveAverage`), so that the average over `T_p`
of the bare level fixes it. -/
theorem eventuallyEq_windowBareFunctional_comp_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
        P.windowBareFunctional n m q =ᶠ[𝓝 0]
          (P.windowBareLevelFunctional n m q ∘ P.landauLift n m) ∘ planeWaveAverage _ q := by
  filter_upwards [eventually_toConfig_expField_landauLift,
    eventually_fieldEquiv_translation_landauLift_planeWaveAverage] with P hexp hinv n m q
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually (hexp n m), hinv n m q]
    with B hB hBinv
  have hfix : kerAverage _ (P.fineTranslationHom n m) (planeWave q)
      (P.landauLift n m (planeWaveAverage _ q B)) = P.landauLift n m (planeWaveAverage _ q B) :=
    kerAverage_eq_self hBinv
  simp only [Function.comp_apply, windowBareFunctional, windowFunctional, windowFunctionalOn,
    windowBareLevelFunctional, hfix, hB, Pi.neg_apply]

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2: "by
`S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts … `a_0 H_k B`"; `S-prop:bare-from-top`, "The
lift"): in the regime, on every torus `𝕋_m` of the chain, at every
label `q ≠ 0` of `T^{(n+1)}` and for every amplitude `c`,
`c^* Π̂_{-F_0}(q) c = |T^{(n+1)}|⁻¹ R_0(V_0)`, with the form `R_0` (`symbolForm`) of the symbols of
`-F_0` on the cosets of `p`, read on the bare level (`windowBareLevelFunctional`), and the field
`V_0 = a_0 H_k B` of the plane wave `c e^{ip·y}` (`levelField` at the level `0`).

The proof is the source's.  Near `0` the bare part of the window is the bare level along the lift
`B_0 = (1/i) log U(⟨B⟩_p)` in the Landau gauge
(`eventuallyEq_windowBareFunctional_comp_landauLift`);
the bare level is a function of the fine lattice which its symbols read
(`isLevelFunction_windowBareLevelFunctional`); and the derivative of the lift maps the plane wave to
`a₀ A_* + dω` (`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii)), where
`a₀ A_*` is the field `V_0` of the level `0` (`Scales.bondField_levelField`)
(`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`). -/
theorem star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
        star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) =
          (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
            symbolForm (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ)
              (levelField (P.chainScales n m) (n + 1) 0 q c) := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  filter_upwards [eventually_landauLift_zero, eventually_analyticAt_landauLift,
    eventuallyEq_windowBareFunctional_comp_landauLift, exists_fderiv_landauLift_eq_piExtend]
    with P h0 han hfg hder n m q hq c
  obtain ⟨A, hA, hAq⟩ := hder n m
  obtain ⟨ω, hω⟩ := hAq q hq c
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  refine (P.isLevelFunction_windowBareLevelFunctional hsimple n m q
    ).star_dotProduct_planeWaveSymbol_mulVec_eq hsimple (han n m).contDiffAt (h0 n m)
    (hfg n m q) hA (levelField_zero _ (Nat.zero_le _) hk hq c)
    (hω.trans (congrArg (· + _) (funext fun b ↦ ?_)))
  -- `a₀ A_*` is the field of the level `0`
  change (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • (P.chainScales n m).aliasMinimiserField (n + 1) q c b = _
  rw [Scales.bondField_levelField _ (Nat.zero_le _) hk, Pi.smul_apply,
    Scales.levelAverage_zero_apply _ (P.chainScales n m).cellNum_zero]
  exact (congrArg₂ (· • ·) rfl (congrArg _ (Prod.ext rfl (Site.cast_rfl _)))).symm

/-! ### The levels `j + 1` -/

open scoped Matrix.Norms.L2Operator in
/-- **The term of the current is the function of the level `j + 1` along the lift in the Landau
gauge** (Supplement `S-lem:level-lift`(i), (iv), as used in `S-prop:current-total`, "The lift", and
`S-prop:one-loop-window`, Step 2: "`F(U_k(e^{iB})) = 𝔣_j(B_j(B))`"): in the regime, on every torus
of the chain, at every label `q` of `T^{(n+1)}` and every level
`j ≤ n`, near `0`, `𝒥^{(j)}(U(⟨B⟩_p)) = 𝔣_{j+1}(B_{j+1}(⟨B⟩_p))` on the cosets `𝒪 ≠ ℤp`, with the
lift `B_{j+1}` in the Landau gauge (`levelLandauLift`).

The proof is the source's, the coset sums being invariant only under the gauge transformations
which commute with `T_p`:
* `U(⟨B⟩_p)` is the transform `V^u` of the configuration `V = U^L_{j+1}(B_{j+1}(⟨B⟩_p))` of the
  level by a gauge transformation `u` with values in `G`
  (`eventually_exists_chainLandauConfig_eq_gauge_levelLandauConfig`, `S-lem:level-lift`(i));
* `B_{j+1}(⟨B⟩_p)` is invariant under `T_p` read on `T^{(j+1)}`, so that the average over `T_p`
  fixes it (`eventually_kerAverage_levelLandauLift_planeWaveAverage`), and both configurations
  are invariant under `T_p` read on the fine lattice (`S-lem:top-taylor`(i):
  `eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`,
  `eventually_levelLandauConfig_add_centre`);
* near `1`, two configurations invariant under `T_p` which are gauge transforms of each other are
  so by a gauge transformation invariant under `T_p`, the mean of the translates of the first
  (`Config.eventually_exists_invariant_gauge_eq`, Core `def:group-mean`, `lem:group-mean`), and
  both configurations tend to `1` (`tendsto_chainLandauConfig`, `tendsto_levelLandauConfig`);
* the coset sums of `𝒥^{(j)}` are invariant under such transformations
  (`levelBlochCurrentTerm_gauge_of_add_centre`), the steps of `V` reading means
  (`eventually_stepTransportsGood_levelLandauConfig`,
  `eventually_isRealRegime_levelUnitData_levelLandauConfig`). -/
theorem eventuallyEq_windowCurrentTerm_comp_levelLandauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        P.windowCurrentTerm n m q j =ᶠ[𝓝 0]
          (P.windowLevelCurrentTerm n m q j hj ∘ P.levelLandauLift n m j hj) ∘
            planeWaveAverage _ q := by
  filter_upwards [eventually_exists_chainLandauConfig_eq_gauge_levelLandauConfig,
    eventually_kerAverage_levelLandauLift_planeWaveAverage,
    eventually_fieldEquiv_translation_levelLandauLift_planeWaveAverage,
    eventually_levelLandauLift_zero, eventually_analyticAt_levelLandauLift,
    eventually_levelLandauConfig_add_centre, eventually_act_levelLandauConfig_eq_self,
    eventually_isRealRegime_levelUnitData_levelLandauConfig]
    with P hgauge hker hinvL h0 hanL hadd hact hR n m q j hj
  -- the translations `T_p` read on the fine lattice
  set T : AddSubgroup (Site (P.chainScales n m).size) :=
    (planeWave q).ker.map (P.fineTranslationHom n m)
  have hB := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) q
  have hBL : Tendsto (P.levelLandauLift n m j hj ∘ planeWaveAverage _ q) (𝓝 0) (𝓝 0) := by
    refine Tendsto.comp ?_ hB
    simpa only [h0 n m j hj] using (hanL n m j hj).continuousAt.tendsto
  -- `V = U^L_{j+1}(B_{j+1}(⟨B⟩_p))` and `U(⟨B⟩_p)` tend to `1`
  have hUV : Tendsto (fun B ↦ (P.levelLandauConfig n m j hj
      (P.levelLandauLift n m j hj (planeWaveAverage _ q B)),
        P.chainLandauConfig n m (planeWaveAverage _ q B))) (𝓝 0) (𝓝 (1, 1)) :=
    ((P.tendsto_levelLandauConfig n m j hj).comp hBL).prodMk_nhds
      ((P.tendsto_chainLandauConfig n m).comp hB)
  filter_upwards [hB.eventually (hgauge n m j hj), hker n m q j hj, hinvL n m q j hj,
    hUV.eventually (Config.eventually_exists_invariant_gauge_eq G.lieInput_of_compactSpace
      P.isLogRadius T),
    eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage (hact n m n le_rfl) q,
    hBL.eventually (P.eventually_isGField_levelLandauConfig n m j hj),
    hBL.eventually (hadd n m j hj),
    hBL.eventually (P.eventually_stepTransportsGood_levelLandauConfig n m j hj),
    hBL.eventually (hR n m j hj)]
    with B ⟨u, hu⟩ hkerB hinvB hrig hUinv hGV hVadd hSB hRB
  -- both configurations are invariant under `T_p`
  have hVinv : ∀ t ∈ T, ∀ μ x, P.levelLandauConfig n m j hj
      (P.levelLandauLift n m j hj (planeWaveAverage _ q B)) μ (x + t) =
        P.levelLandauConfig n m j hj (P.levelLandauLift n m j hj (planeWaveAverage _ q B)) μ x := by
    rintro _ ⟨τ, hτ, rfl⟩ μ x
    have h := hVadd (P.levelTranslationHom n m j τ) (hinvB τ hτ) μ x
    rwa [P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ τ,
      Scales.centre_eq_cellCentreHom_zero] at h
  have hUinv' : ∀ t ∈ T, ∀ μ x, P.chainLandauConfig n m (planeWaveAverage _ q B) μ (x + t) =
      P.chainLandauConfig n m (planeWaveAverage _ q B) μ x := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact StraightExtension.translate_eq_self_iff.1
      ((P.isTopTranslationInvariant_iff_translate_cellCentreHom).1 (hUinv τ hτ))
  -- so they are transforms of each other by a gauge transformation invariant under `T_p`
  obtain ⟨v, hv, hper, hvu⟩ := hrig hGV hVinv hUinv' (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (fun x ↦ (u x).2) hu.symm
  simp only [Function.comp_apply, windowCurrentTerm, windowCurrentTermOn, windowConfig,
    windowLevelCurrentTerm, hkerB, ← hvu]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  refine P.levelBlochCurrentTerm_gauge_of_add_centre hj (AddMonoidHom.id _) (planeWave q)
    (u := fun x ↦ ⟨v x, hv x⟩) (fun t ht z ↦ congrArg _ (Subtype.ext ?_)) hSB
    hRB.hasMeanTransports O
  rw [AddMonoidHom.id_apply, Scales.centre_eq_cellCentreHom_zero]
  exact hper _ ⟨t, ht, rfl⟩ z

/-- **The term of the current, read on its level** (Supplement `S-prop:one-loop-window`, Step 2:
"by `S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts `a_{j+1} Q_{j+1} H_k B`";
`S-prop:current-total`, "The lift"): in the regime, on every torus `𝕋_m` of the chain,
at every label `q ≠ 0` of `T^{(n+1)}`, for every level `j ≤ n` and
every amplitude `c`, `c^* Π̂_{𝒥^{(j)}}(q) c = |T^{(n+1)}|⁻¹ R_{j+1}(V_{j+1})`, with the form
`R_{j+1}` (`symbolForm`) of the symbols of the term of the current on the cosets of `p`, read on
the level `j + 1` (`windowLevelCurrentTerm`), and the field `V_{j+1}` of the plane wave
`c e^{ip·y}` (`levelField`).

The proof is the source's, as at the level `0`.  Near `0` the term of the current is the function of
the level `j + 1` along the lift `B_{j+1} = (1/i) log M^{j+1}(U(⟨B⟩_p))` in the Landau gauge
(`eventuallyEq_windowCurrentTerm_comp_levelLandauLift`); the function of the level is a
function of the level which its symbols read (`isLevelFunction_windowLevelCurrentTerm`, from four
sorried properties); and the derivative of the lift maps the plane wave to `V_{j+1} + dω`
(`exists_fderiv_levelLandauLift_eq_piExtend`, `S-lem:level-lift`(iii))
(`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`). -/
theorem star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ j (hj : j ≤ n),
        ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              symbolForm (fun θ ↦ planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ)
                (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  filter_upwards [eventually_levelLandauLift_zero, eventually_analyticAt_levelLandauLift,
    eventuallyEq_windowCurrentTerm_comp_levelLandauLift, exists_fderiv_levelLandauLift_eq_piExtend
      hsimple, isLevelFunction_windowLevelCurrentTerm hsimple]
    with P h0 han hfg hder hf n m q hq j hj c
  obtain ⟨A, hA, hAq⟩ := hder n m j hj
  obtain ⟨ω, hω⟩ := hAq q hq c
  exact (hf n m q j hj).star_dotProduct_planeWaveSymbol_mulVec_eq hsimple
    (han n m j hj).contDiffAt (h0 n m j hj) (hfg n m q j hj) hA
    (levelField_zero _ (Nat.succ_le_succ hj) (Nat.le_add_left _ _) hq c) hω

end ZeroCouplingSetting

end CoreLean.WilsonLoop
