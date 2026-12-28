module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.StepTestsMeanDomain
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity

/-!
# Continuity of the soft test of the box

In Core `def:box-background`(i) the infimum runs over extensions where the free minimiser
exists. At a positive value of the soft test, extensions close enough to attaining the
infimum pass its strict threshold. The two plaquette estimates of `prop:box-background`(i)
then put them in the interior of the domain of the minimiser, provided `5 ε_n < a^v_1`.

* `CubeTestParams.continuousAt_boxTestFactor` varies those extensions by fixing the bonds
  in the box. At zeros, lower semicontinuity of the infimum suffices.
* `Label.IsSmallOld.continuousAt_boxTestFactorAt` applies this to the last tests of a label.
  Only continuity of gauge invariant plaquette values is needed (`thm:minimiser`).
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace CubeTestParams

variable {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {hn : n ≤ C.k}
  {Z Λ T : Finset (Site C.size)} {κ ε : ℝ} {V : GField G (C.cellNum n)}

/-- **Continuity of the test of the box** (Core `def:box-background`(i)) when every extension
below the strict cut-off lies in the interior of the domain of the free minimiser. -/
theorem continuousAt_boxTestFactor (hκ : 0 < κ) (hε : 0 < ε)
    (h : P.IsFreeMinimiserContinuous 𝔱 n hn Z)
    (hroom : ∀ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V,
      P.IsFreeDefined 𝔱 n hn Z W →
      C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) < ENNReal.ofReal (2 * (1 + κ) * ε) →
      ∀ᶠ W' in 𝓝 W, P.IsFreeDefined 𝔱 n hn Z W') :
    ContinuousAt (P.boxTestFactor 𝔱 n hn Z Λ κ ε T) V := by
  have ht : ENNReal.ofReal (2 * ε) ≠ 0 := by positivity
  have hc := (continuous_softChi hκ).comp (ENNReal.continuous_div_const _ ht)
  have hl : LowerSemicontinuous (P.boxTest 𝔱 n hn Z Λ T) := lowerSemicontinuous_boxTest h
  by_cases hV : P.boxTestFactor 𝔱 n hn Z Λ κ ε T V = 0
  · have hu : UpperSemicontinuous (P.boxTestFactor 𝔱 n hn Z Λ κ ε T) :=
      hc.comp_lowerSemicontinuous_antitone hl fun _ _ hab ↦
        softChi_antitone hκ.le (ENNReal.div_le_div_right hab _)
    exact tendsto_order.2 ⟨fun a ha ↦ .of_forall fun W ↦
      (ha.trans_eq hV).trans_le (boxTestFactor_mem_Icc κ ε W).1, hu V⟩
  have hf := (softChi_div_ne_zero_iff hκ ht ENNReal.ofReal_ne_top).1 hV
  rw [← ofReal_softThreshold hκ.le ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), mul_left_comm, ← mul_assoc] at hf
  suffices ContinuousAt (P.boxTest 𝔱 n hn Z Λ T) V from hc.continuousAt.comp this
  refine tendsto_order.2 ⟨hl V, fun a ha ↦ ?_⟩
  have hlt := lt_min ha hf
  simp only [boxTest, iInf_lt_iff, exists_prop] at hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨W, hW, hd, hw, he⟩ := hlt
  have hval : ContinuousAt (fun W ↦ C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W)) W :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((h.continuousOn_plaqValue T).continuousAt (hroom W hW hd he))
  let B := C.bondsMeeting n hn Λ
  have hg : Tendsto (fun U ↦ GField.glue B (GField.restrict B W) U) (𝓝 V) (𝓝 W) := by
    have heq : GField.glue B (GField.restrict B W) V = W :=
      GField.glue_restrict_of_mem_extensions hW
    simpa only [Function.comp_def, id_eq, heq] using
      ((GField.continuous_glue B).comp
        (continuous_const (y := GField.restrict B W) |>.prodMk continuous_id)).tendsto V
  filter_upwards [hg.eventually (hroom W hW hd he), hg.eventually (hval.eventually
    (Iio_mem_nhds hw))] with U hu hu'
  exact (boxTest_le (GField.glue_mem_extensions B _ U) hu).trans_lt hu'

end CubeTestParams

namespace Label.IsSmallOld

open CubeGrid

variable [NeZero N] {ℓ : Label C n} {Q : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {V : GField G (C.cellNum n)}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **Continuity of `χ_{n,Λ}` on the fields passing the cube tests** (Core
`def:box-background`(i), `prop:box-background`(i)). Every extension below the cut-off
has plaquettes at most `5 ε_n` in `X`, by the box test away from `Ω_n` and the cube
tests where a corner meets `Ω_n`. -/
theorem continuousAt_boxTestFactorAt (hX : ℓ.IsSmallOld Q.toOperationParams X)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hR : 7 ≤ C.R n)
    (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4) (hε : 0 < (𝔫.ε n).toReal)
    (ha : 5 * (𝔫.ε n).toReal < 𝔫.cubeTest.a₁v)
    (hV : 𝔫.toHistoryTests.labelTest (Label.top C n ℓ.ord_le) V ≠ 0) :
    ContinuousAt (ℓ.boxTestFactorAt Q X 𝔫) V := by
  have hZ := (C.pi n ℓ.ord_le).isUnion_unionSites X
  have hP := hS.parameterBounds
  refine CubeTestParams.continuousAt_boxTestFactor hκ hε
    (hS.isFreeMinimiserContinuous 𝔫.𝔱 ℓ.ord_le hZ) fun W he hd ht ↦ ?_
  have hsm : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (5 * (𝔫.ε n).toReal) W := by
    refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
    by_cases d : Disjoint (DomainSeq.plaqCornerSites n ℓ.ord_le p) (ℓ.Ω n)
    · have hs := hX.plaqSmallOn_sdiff_of_plaqTestValue_le hP (by omega) hκ' hε.le hd ht.le
      exact Scales.plaqSmallOn_iff.1 hs p hp (subset_sdiff.2 ⟨hpX, d⟩)
    obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 d
    refine (hX.plaqDev_le_of_corner_mem_Ω hP hR hκ hκ' hε he ?_ hp.ne hz
      (mem_inter.2 ⟨hpX hz, hzΩ⟩)).trans (by linarith)
    rw [ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hε).2.ne,
      ← 𝔫.toHistoryTests.regionTest_of_ne_zero (Nat.ne_zero_of_lt hX.oldOrder_lt)]
    refine 𝔫.toHistoryTests.regionTest_ne_zero_of_inner_subset (inner_mono ?_)
      (fun _ _ ↦ ?_) hV
    · rw [Label.densityTestRegion_eq_Ω _ (by simp [Label.relicsAt])]
      simp
    · exact fun _ _ ↦ rfl
  exact (hsm.eventually_nhds ha).mono fun _ hu ↦ hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn
    (hS.minimiserHyp_freeSeq ℓ.ord_le hZ).toMinimiserUniquenessHyp hu le_rfl

end Label.IsSmallOld

end CoreLean.WilsonLoop
