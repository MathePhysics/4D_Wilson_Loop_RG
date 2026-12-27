module

public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.StageDeviation
public import CoreLean.WilsonLoop.Core.StepFactorsRegular
public import CoreLean.WilsonLoop.Core.StepFieldLocality
public import CoreLean.WilsonLoop.Core.StepRegionsTreated
public import CoreLean.WilsonLoop.Core.TestFactorisation
public import CoreLean.WilsonLoop.Core.TreatedLabelLocality

/-!
# The factors of the steps in a treated component

Let `X` be a small and old component of a label of the order `n`, `h = n - N` and `j = h + m < n`.
`lem:step-factors-component` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) says that at the
fields where the factors of the operation do not vanish, the factors of the step `j + 1` in `X`
which read a field outside `W_h^{∼1}` equal one or are functions of the outer variable `A'_j` alone.
This file has one equation for each factor which is a test or a gauge fixing, from the conclusions
of `prop:preparatory-tests` at the stage `m` (`Label.IsSmallOld.EarlierTestsPass`, which
`lem:operation-tests` gives).  The indicator `𝟏_reg` is in `Core/StepFactorsRegular.lean`.

| factor of the step `j + 1` | cubes or points in `X` | here |
| --- | --- | --- |
| plaquettes of `ζ(Ω^c_{j+1})` | cubes of `𝗌_{j+1}` in `W_j^{∼8} \ W_j^{∼4}` | one, `j + 1 < n` |
| deviations of `ζ(Ω^c_{j+1})` | cubes of `𝗌_{j+1}` in `W_j^{∼8} \ W_j^{∼6}` | one |
| gauge fixing of `ζ(Ω^c_{j+1})` | points of `T^{(j+1)}` in `W_j^{∼8} \ W_j^{∼5}` | `χ_Ax = 1` |
| `χ_j(Ω_j \ Ω^∼_{j+1})` | cubes of `𝗌_j` | one up to the excepted cubes |
| `χ'^{loc}_j(S_{j+1})` | cubes of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼8}` | one |

## Main definitions

* `CoreLean.WilsonLoop.Label.IsStepFieldIn`: the fields of the step in terms of the data of the
  stage.
* `CoreLean.WilsonLoop.Label.DeviationFactorsEq`: `prop:boundary-change`(iii) for the deviation
  factors of `ζ(Ω^c_{j+1})` in `X`.
* `CoreLean.WilsonLoop.Label.stepGaugePoints`: the points of the gauge fixing of the step in `X`.
* `CoreLean.WilsonLoop.Label.exceptedTest`: the factors of the excepted cubes.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.EarlierTestsPass.softProduct_test_eq_one`,
  `softProduct_deviation_eq_one`, `gaugeFixingWeight_eq`, `regionTest_eq`,
  `softProduct_cubeDeviation_S_eq_one`: the equations of the table.
* `CoreLean.WilsonLoop.CubeTestParams.deviationTest_eq_cubeDeviation`,
  `CoreLean.WilsonLoop.Label.deviationFactorsEq_stageStepField`: a sufficient condition for
  `DeviationFactorsEq`, and the field `𝖵_j` as an example;
  `CoreLean.WilsonLoop.Label.isStepFieldIn_stageStepField`: `𝖵_j` is a field of the step.

## Implementation notes

* **The excepted cubes.**  The lemma as printed leaves out an exception which its own source,
  `prop:preparatory` and the remark before the proof of `prop:preparatory-tests`, states: the
  factors of the test `χ_h` of the step `h + 1` for the cubes `□` of `𝗌_h` with
  `□^{∼4} ∩ W_h^{∼1} ≠ ∅` are not removed and stay in the integrand.  They read the field in
  `W_h^{∼2}`, so they need not be one, and they are no functions of `A'_h`.  With the exception
  (`exceptedTest`) the statement follows the source more closely; it is not weaker.
* **The last step.**  For `j + 1 = n` the tests of `ζ(Ω^c_n)` read the new field `V_n`, and
  `prop:preparatory-tests`(iii) is for `j + 1 < n`.  They become factors of the new label and stay.
* **The gauge fixing** is the characteristic function `χ_Ax`, which equals one, times
  `z^{-(L⁴-1)#𝖯} e^{-g_j⁻² 𝐆(𝖯, V_j)}`; the exponential is a part of the action, not a test.

## References

* Core, `lem:step-factors-component`, `prop:preparatory`, `lem:preparatory-geometry`,
  `prop:preparatory-tests`, `lem:operation-tests`, `def:step-weights`, `def:step-operation`,
  `prop:boundary-change`(iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- A soft product is one where all its tests are at most the threshold. -/
theorem softProduct_eq_one {ι : Type*} {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0∞} {f : ι → ℝ≥0∞}
    {s : Finset ι} (h : ∀ i ∈ s, f i ≤ t) : softProduct κ t f s = 1 :=
  prod_eq_one fun i hi ↦ (softChi_eq_one_iff hκ).2
    (ENNReal.div_le_of_le_mul (by simpa using h i hi))

/-- The transports of `χ_Ax(𝖯, V)` are among those of a larger set of points. -/
theorem TransportRule.axialCutoff_eq_one_of_subset {N : ℕ} {G : GaugeGroup N} {S : Scales}
    (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k} {ε : ℝ}
    {P Q : Finset (S.cells (n + 1) hn).Idx} {V : GField G (S.cellNum n)} (hPQ : P ⊆ Q)
    (h : 𝔱.axialCutoff n hn ε Q V = 1) : 𝔱.axialCutoff n hn ε P V = 1 :=
  𝔱.axialCutoff_eq_one n hn fun z hz ↦ 𝔱.axialCutoff_ne_zero_iff.1 (ne_of_eq_of_ne h one_ne_zero) z
    (Scales.offCentrePoints_mono hPQ hz)

/-- **The deviation test at an average which is known** (Core, `eq:deviation-test`): if the average
`M(V)` agrees with `W` on the bonds of `T^{(n+1)}` within `□'^{∼4}`, the test of `□'` at `W` is
finite, and `V = V'` on `(□'^{∼2})^*`, then `f'_{□'}(V)` is the largest deviation of `V'` from the
reference field of `□'` at `W`. -/
theorem CubeTestParams.deviationTest_eq_cubeDeviation {N : ℕ} {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V V' : GField G (C.cellNum n)} {W : GField G (C.cellNum (n + 1))}
    (hM : EqOnBondsIn (n := C.cellNum (n + 1))
      ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4))
      (stepAverage C.toScales P.hr n hk V) W)
    (hW : P.test (n + 1) hk c W ≠ ⊤) (hV : ∀ b ∈ deviationBonds n hk c, V b.1 b.2 = V' b.1 b.2) :
    P.deviationTest 𝔱 n hk c V =
      cubeDeviation n hk c V' (P.cubeReferenceField 𝔱 n hk c W) := by
  rw [← P.test_congr hM] at hW
  refine (deviationTest_of_test_ne_top hW).trans ?_
  exact bondsDeviation_congr hV fun _ hb ↦
    P.cubeReferenceField_apply_congr 𝔱 hM (deviationBonds_subset_bondsWithin c hb)

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The cubes of the annuli of `W_j` -/

section Geometry

/-- The cubes of `𝗌_{j+1}` in `W_j^{∼k} \ W_j^{∼l}`. -/
theorem refine_enlargeIter_sdiff {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} (hj : j < n)
    (k l : ℕ) :
    refine (C.s (j + 1) (hj.trans_le ℓ.ord_le)) (C.r (j + 1) (hj.trans_le ℓ.ord_le))
        (enlargeIter k (ℓ.oldCubes X hj) \ enlargeIter l (ℓ.oldCubes X hj)) =
      (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j k \ ℓ.oldNbhd X j l) := by
  rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj, ← unionSites_sdiff,
    inner_unionSites_of_dvd (C.s_side_dvd_r _)]

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **`W_j^{∼8} \ W_j^{∼5}` lies in `D_j`** (Core, `lem:preparatory-geometry`(iii)). -/
theorem IsSmallOld.oldNbhd_sdiff_subset_stageDomain {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 5 ⊆ ℓ.stageDomain P X j := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx
  rw [← hX.sdiff_Ω j hj hjn, mem_sdiff] at hx₁
  refine mem_inter.2 ⟨hx₁.1, mem_sdiff.2
    ⟨(mem_reducedΩ_iff_of_mem_unionSites (by omega) hx₁.1).2 fun h ↦ hx₂ ?_, hx₁.2⟩⟩
  exact oldNbhd_mono (by norm_num) (hX.reducedRegion_succ_subset_oldNbhd hj hjn h)

/-- **The cubes of `𝗌_{j+1}` in `W_j^{∼8} \ W_j^{∼4}` lie in `X ∩ (Ω_{j+1}^{∼4} \ Ω_{j+2}^∼)`**
(Core, `lem:preparatory-geometry`(iv)), `h ≤ j`, `j + 1 < n`: they are cubes of
`prop:preparatory-tests`(iii). -/
theorem IsSmallOld.inner_oldNbhd_sdiff_subset {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j + 1 < n) :
    ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 4 ⊆ (C.pi n ℓ.ord_le).unionSites X ∩
      ((C.r (j + 1) (hjn.trans_le ℓ.ord_le).le).enlargeSites 4 (ℓ.Ω (j + 1)) \
        (C.r (j + 2) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 2))) := by
  have hjn' : j < n := by omega
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx
  refine mem_inter.2 ⟨hX.oldNbhd_subset_unionSites hj hjn' (by norm_num) hx₁, mem_sdiff.2 ⟨?_, ?_⟩⟩
  · rw [mem_oldNbhd_iff hjn'] at hx₁ hx₂
    obtain ⟨q, hq, hq', hxq⟩ := hX.exists_near_mem_layer hj hjn' (s := 4) (d := 4) rfl hx₁ hx₂
    rw [enlargeSites, mem_unionSites]
    refine mem_enlargeIter.2 ⟨q, mem_meeting_iff_exists_cubeOf_eq.2 ⟨_, ?_, cubeOf_centre q⟩,
      hxq.symm⟩
    exact (mem_inter.1 (hX.sites_subset_inter_Ω hj hjn' hq hq' (centre_mem_sites q))).2
  · exact hX.notMem_enlargeSites_Ω_succ (by omega) hjn (oldNbhd_mono (Nat.zero_le _)
      (hX.oldNbhd_subset_oldNbhd_succ hj hjn (by norm_num) hx₁))

/-- **`S_{j+1} ∩ X ⊆ W_j^{∼9} \ W_j^{∼8}`** (Core, `lem:preparatory-geometry`(ii)): a cube of `X`
in `Ω_{j+1} \ Ω_{j+1}^{∼-1}` touches a cube which is not in `Ω_{j+1}`, which lies in `X`, as the
other components of `Z_n` are far away, and hence in `X \ Ω_{j+1} = W_j^{∼8}`. -/
theorem IsSmallOld.S_inter_subset_oldNbhd_sdiff {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 8 := by
  rw [hX.S_inter j hj hjn]
  intro x hx
  obtain ⟨hxX, hx⟩ := mem_inter.1 hx
  obtain ⟨hxΩ, hx⟩ := mem_sdiff.1 hx
  refine mem_sdiff.2 ⟨?_, fun h ↦ (mem_sdiff.1 (hX.sdiff_Ω j hj hjn ▸ h)).2 hxΩ⟩
  rw [shrinkSites, mem_unionSites, mem_shrink] at hx
  push Not at hx
  obtain ⟨q, hxq, hq⟩ := hx
  obtain ⟨y, hy, hyΩ⟩ := not_subset.1 (mem_inner.not.1 hq)
  rw [← mem_sites.1 hy] at hxq
  have hyX : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra h
    exact hX.notMem_Z_sdiff_of_near hjn hxX (hxq.mono (by norm_num)) (mem_sdiff.2
      ⟨ℓ.Z_mono hjn (ℓ.compl_Ω_subset_Z (j + 1) (mem_compl.2 hyΩ)), h⟩)
  have h₈ : y ∈ ℓ.oldNbhd X j 8 := hX.sdiff_Ω j hj hjn ▸ mem_sdiff.2 ⟨hyX, hyΩ⟩
  rw [oldNbhd_of_lt hjn, mem_unionSites] at h₈ ⊢
  rw [enlargeIter_succ]
  exact mem_enlarge.2 ⟨_, h₈, hxq.symm⟩

end Geometry

/-! ### The fields of a step in the data of its stage -/

section Fields

variable [CompactSpace G.carrier]

/-- **The points of the gauge fixing of the step `j + 1` in `X`** (Core, `def:step-regions`(ii),
`lem:preparatory-geometry`(iii)): the points of `T^{(j+1)}` in `W_j^{∼8} \ W_j^{∼5}`, those of
`𝖯¹ \ Ω_{j+1}` in `X` (`IsSmallOld.D₂_inter`).  The points `𝖯_j` of the gauge fixing `𝗀_j` of the
operation (`Label.stageGaugePoints`) are the other points of `T^{(j+1)}` in `D_j`. -/
def stepGaugePoints (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) {j : ℕ} (hj : j < n) :
    Finset (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).Idx :=
  (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).pointsIn (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 5)

open Classical in
/-- **The factors of the excepted cubes** (Core, `prop:preparatory`, the remark after
`prop:preparatory-tests`), `j = h + m`: for `m = 0` the product of the factors `χ̄(f_□(V_h)/ε_h)` of
the cubes `□` of `𝗌_h` in `T` with `□^{∼4} ∩ W_h^{∼1} ≠ ∅`; for `m ≥ 1` it is one, as no cube is
excepted (`exceptedTest_of_ne_zero`). -/
def exceptedTest (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m ≤ n) (T : Finset (Site C.size))
    (V : GField G (C.cellNum (P.oldOrder n + m))) : ℝ :=
  softProduct 𝔫.κs (𝔫.ε (P.oldOrder n + m))
    (fun c ↦ 𝔫.cubeTest.test _ (hm.trans ℓ.ord_le) c V)
    (((C.s (P.oldOrder n + m) (hm.trans ℓ.ord_le)).inner T).filter fun c ↦
      m = 0 ∧ ¬ Disjoint (cubeSupport C _ (hm.trans ℓ.ord_le) c 4) (ℓ.oldNbhd X (P.oldOrder n) 1))

theorem exceptedTest_of_ne_zero {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {m : ℕ} (hm₀ : m ≠ 0) (hm : P.oldOrder n + m ≤ n)
    (T : Finset (Site C.size)) (V : GField G (C.cellNum (P.oldOrder n + m))) :
    ℓ.exceptedTest P X 𝔫 hm T V = 1 := by
  simp [exceptedTest, hm₀, softProduct]

open Classical in
/-- At `m = 0` it is the product over the cubes `□` of `𝗌_h` in `T` with
`□^{∼4} ∩ W_h^{∼1} ≠ ∅`. -/
theorem exceptedTest_zero {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} (hm : P.oldOrder n + 0 ≤ n) (T : Finset (Site C.size))
    (V : GField G (C.cellNum (P.oldOrder n + 0))) :
    ℓ.exceptedTest P X 𝔫 hm T V =
      softProduct 𝔫.κs (𝔫.ε (P.oldOrder n + 0)) (fun c ↦ 𝔫.cubeTest.test _ (hm.trans ℓ.ord_le) c V)
        (((C.s (P.oldOrder n + 0) (hm.trans ℓ.ord_le)).inner T).filter fun c ↦
          ¬ Disjoint (cubeSupport C _ (hm.trans ℓ.ord_le) c 4) (ℓ.oldNbhd X (P.oldOrder n) 1)) := by
  simp only [exceptedTest, true_and]

/-- The product of the test factors of the excepted cubes in Core `prop:preparatory`
lies in `[0, 1]`, including the empty product at later stages. -/
theorem exceptedTest_mem_Icc {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {m : ℕ} (hm : P.oldOrder n + m ≤ n) (T : Finset (Site C.size))
    (V : GField G (C.cellNum (P.oldOrder n + m))) :
    ℓ.exceptedTest P X 𝔫 hm T V ∈ Set.Icc (0 : ℝ) 1 :=
  softProduct_mem_Icc ..

/-- **The fields of the step `j + 1` in `X`** (Core, `def:step-operation`), `j = h + m`, in terms of
the data `U = V^{(m)}` of the stage: `V` is the field `V_j` of the step and `W` the field `V_{j+1}`.

* On the bonds of `T^{(j)}` in `X` with no end in `Ω_{j+1}` the field `V` is `V^{out}_j`, the datum
  of the stage.  The factors of the step read it near `Ω_j` only, so this is asked in `Ω_j^{∼1}`,
  with the operation of `𝗋_j`.
* The field `W` is `V_{j+1}` on the bonds with an end in `Ω_{j+1}` and `M(V^{out}_j)` on the others
  (`HistoryTests.stepNewField`), the datum `V^{(m+1)}_{j+1}` of the next stage off `W_j^{∼3}`.

Both are definitions of the two fields.  How the deviation factors of `ζ` read the field `V` is
`Label.DeviationFactorsEq`. -/
structure IsStepFieldIn (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n) (U : Data G C.toScales)
    (V : GField G (C.cellNum j)) (W : GField G (C.cellNum (j + 1))) : Prop where
  field_eq : ∀ b ∈ C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X ∩
      (C.r j (hj.trans_le ℓ.ord_le).le).enlargeSites 1 (ℓ.Ω j)),
    b ∉ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) → V b.1 b.2 = U j b.1 b.2
  newField_eq : ∀ b ∈ C.bondsWithin (j + 1) (hj.trans_le ℓ.ord_le)
    ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X j 3),
      W b.1 b.2 = ℓ.stageNext P X 𝔫.cubeTest.hr j hj U (j + 1) b.1 b.2

/-- **The deviation factors of `ζ(Ω^c_{j+1})` in `X` are read at the field `𝖵_j`** (Core,
`prop:boundary-change`(iii)), `j = h + m`, for the data `U = V^{(m)}` and the outer variable
`A = A'_j` of the stage.  By `prop:boundary-change`(iii) the deviation factors of `ζ` at the field
`V = V_j` of the step "can be evaluated" at the field `𝖵_j` which is `e^{ig_jA'_j}V_𝖸` on the bonds
with an end in `Ω_{j+1}` (`Label.stageStepField`), with the reference field of the next datum
`V^{(m+1)}_{j+1}`; `def:step-operation` prescribes this: "`ζ` is evaluated by
`prop:boundary-change`(iii)".

This is a claim on the fields of the step, a hypothesis of `lem:step-factors-component` here.  It
holds for `V = 𝖵_j` (`Label.deviationFactorsEq_stageStepField`). -/
def DeviationFactorsEq (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n) (U : Data G C.toScales)
    (A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) (V : GField G (C.cellNum j)) : Prop :=
  ∀ c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 6),
    softChi 𝔫.κs (𝔫.deviation j (hj.trans_le ℓ.ord_le) c V / (2 * 𝔫.ϑ j)) =
      softChi 𝔫.κs (cubeDeviation j (hj.trans_le ℓ.ord_le) c (ℓ.stageStepField X 𝔫 j hj A U)
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 j (hj.trans_le ℓ.ord_le) c
          (ℓ.stageNext P X 𝔫.cubeTest.hr j hj U (j + 1))) / (2 * 𝔫.ϑ j))

/-- **The field `𝖵_j` itself is a field of the step** (Core, `prop:preparatory-tests`(v)): it and
the next datum `V^{(m+1)}_{j+1}` satisfy `IsStepFieldIn`. -/
theorem isStepFieldIn_stageStepField {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {j : ℕ} {hj : j < n} {U : Data G C.toScales}
    {A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG} :
    ℓ.IsStepFieldIn P X 𝔫 hj U (ℓ.stageStepField X 𝔫 j hj A U)
      (ℓ.stageNext P X 𝔫.cubeTest.hr j hj U (j + 1)) where
  field_eq _ _ hb := ite_eq_right hb
  newField_eq _ _ := rfl

/-- **`prop:boundary-change`(iii) at the field `𝖵_j` itself** (Core, `prop:preparatory-tests`(v)):
its deviation factors are read at `𝖵_j`, if near the cubes of the deviation tests the average of
`𝖵_j` is `V^{(m+1)}_{j+1}` and the plaquette tests of these cubes are finite there. -/
theorem deviationFactorsEq_stageStepField {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {j : ℕ} {hj : j < n} {U : Data G C.toScales}
    {A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG}
    (hM : ∀ c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 6),
      EqOnBondsIn (n := C.cellNum (j + 1)) ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).pointsIn
          (cubeSupport C (j + 1) (hj.trans_le ℓ.ord_le) c 4))
        (stepAverage C.toScales 𝔫.cubeTest.hr j (hj.trans_le ℓ.ord_le)
          (ℓ.stageStepField X 𝔫 j hj A U))
        (ℓ.stageNext P X 𝔫.cubeTest.hr j hj U (j + 1)))
    (ht : ∀ c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 6),
      𝔫.cubeTest.test (j + 1) (hj.trans_le ℓ.ord_le) c
        (ℓ.stageNext P X 𝔫.cubeTest.hr j hj U (j + 1)) ≠ ⊤) :
    ℓ.DeviationFactorsEq P X 𝔫 hj U A (ℓ.stageStepField X 𝔫 j hj A U) :=
  fun c hc ↦ congrArg (fun x ↦ softChi 𝔫.κs (x / (2 * 𝔫.ϑ j)))
    (𝔫.cubeTest.deviationTest_eq_cubeDeviation 𝔫.𝔱 (hM c hc) (ht c hc) fun _ _ ↦ rfl)

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {hm : P.oldOrder n + m < n} {δbar : ℝ} {U : Data G C.toScales}
  {A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG}
  {V : GField G (C.cellNum (P.oldOrder n + m))} {W : GField G (C.cellNum (P.oldOrder n + m + 1))}
include hX

/-- The field `V_j` of the step is the datum of the stage on the bonds of `T^{(j)}` in
`Ω_j^{∼1} ∩ W_j^{∼8}`, as `W_j^{∼8} = X \ Ω_{j+1}`. -/
theorem field_eq_of_mem_bondsWithin
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le (ℓ.oldNbhd X (P.oldOrder n + m) 8 ∩
      (C.r _ (hm.trans_le ℓ.ord_le).le).enlargeSites 1 (ℓ.Ω (P.oldOrder n + m)))) :
    V b.1 b.2 = U (P.oldOrder n + m) b.1 b.2 := by
  simp only [← hX.sdiff_Ω _ (Nat.le_add_right _ m) hm, Scales.mem_bondsWithin, mem_inter,
    mem_sdiff] at hb
  refine hf.field_eq b (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hb.1.1.1, hb.1.2⟩,
    mem_inter.2 ⟨hb.2.1.1, hb.2.2⟩⟩) fun h ↦ ?_
  exact (Scales.mem_bondsMeeting.1 h).elim hb.1.1.2 hb.2.1.2

/-- **The plaquette tests of the step at the new field are those of the next stage** (Core, the
proof of `lem:box-tests`), for the cubes in `W_j^{∼8} \ W_j^{∼4}`. -/
theorem test_newField_eq
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W)
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 8 \ ℓ.oldNbhd X (P.oldOrder n + m) 4)) :
    𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le) c W =
      𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le) c
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm U (P.oldOrder n + m + 1)) := by
  refine 𝔫.cubeTest.test_congr fun b hb ↦ hf.newField_eq b ?_
  have hsub := (cubeSupport_subset_oldNbhd_sdiff hm hc (l := 4) (by nlinarith [C.three_le_L])).trans
    (sdiff_subset_sdiff (hX.oldNbhd_subset_unionSites (Nat.le_add_right _ m) hm (by norm_num))
      Subset.rfl)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  exact Scales.mem_bondsWithin.2 ⟨hsub (mem_pointsIn.1 h₁), hsub (mem_pointsIn.1 h₂)⟩

variable {hX}

/-- **The plaquette tests of `ζ(Ω^c_{j+1})` in `X` are one** (Core, `lem:step-factors-component`),
for `j + 1 < n`, by `prop:preparatory-tests`(iii). -/
theorem EarlierTestsPass.softProduct_test_eq_one
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A) (hκ : 0 < 𝔫.κs)
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W) (hm' : P.oldOrder n + m + 1 < n) :
    softProduct 𝔫.κs (𝔫.ε (P.oldOrder n + m + 1))
      (fun c ↦ 𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le) c W)
        ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
          (ℓ.oldNbhd X (P.oldOrder n + m) 8 \ ℓ.oldNbhd X (P.oldOrder n + m) 4)) = 1 :=
  softProduct_eq_one hκ fun c hc ↦ by
    rw [hX.test_newField_eq hf hc]
    exact h.test_succ_le hm' c
      (inner_mono (hX.inner_oldNbhd_sdiff_subset (Nat.le_add_right _ m) hm') hc)

/-- **The factors of the deviations of `ζ(Ω^c_{j+1})` in `X` are one** (Core,
`lem:step-factors-component`), by `prop:preparatory-tests`(v). -/
theorem EarlierTestsPass.softProduct_deviation_eq_one
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A) (hκ : 0 < 𝔫.κs)
    (hd : ℓ.DeviationFactorsEq P.toOperationParams X 𝔫 hm U A V) :
    softProduct 𝔫.κs (2 * 𝔫.ϑ (P.oldOrder n + m))
      (fun c ↦ 𝔫.deviation _ (hm.trans_le ℓ.ord_le) c V)
        ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
          (ℓ.oldNbhd X (P.oldOrder n + m) 8 \ ℓ.oldNbhd X (P.oldOrder n + m) 6)) = 1 :=
  (prod_congr rfl fun c hc ↦ hd c hc).trans <|
    softProduct_eq_one hκ fun c hc ↦ h.cubeDeviation_le c
      (inner_mono (sdiff_subset_sdiff (oldNbhd_mono (by norm_num)) Subset.rfl) hc)

/-- **The factors `χ'^{loc}_j(S_{j+1})` in `X` are one** (Core, `lem:step-factors-component`), read
at the field `𝖵_j` as in `prop:preparatory-tests`(v): in `X` the set `S_{j+1}` is
`W_j^{∼9} \ W_j^{∼8}` (`eq:old-component`). -/
theorem EarlierTestsPass.softProduct_cubeDeviation_S_eq_one
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A) (hκ : 0 < 𝔫.κs) :
    softProduct 𝔫.κs (2 * 𝔫.ϑ (P.oldOrder n + m))
      (fun c ↦ cubeDeviation _ (hm.trans_le ℓ.ord_le) c
        (ℓ.stageStepField X 𝔫 (P.oldOrder n + m) hm A U)
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 _ (hm.trans_le ℓ.ord_le) c
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm U (P.oldOrder n + m + 1))))
      ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
        (ℓ.S (P.oldOrder n + m + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) = 1 := by
  refine softProduct_eq_one hκ fun c hc ↦ h.cubeDeviation_le c (inner_mono ?_ hc)
  exact (hX.S_inter_subset_oldNbhd_sdiff (Nat.le_add_right _ m) hm).trans
    (sdiff_subset_sdiff Subset.rfl (oldNbhd_mono (by norm_num)))

/-- **The weight of the gauge fixing of `ζ(Ω^c_{j+1})` in `X`** (Core,
`lem:step-factors-component`), by `prop:preparatory-tests`(iv): the characteristic
function `χ_Ax` is one. -/
theorem EarlierTestsPass.gaugeFixingWeight_eq
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A)
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W) (g : ℝ) :
    𝔫.𝔱.gaugeFixingWeight _ (hm.trans_le ℓ.ord_le) g (𝔫.ε (P.oldOrder n + m)).toReal
        (ℓ.stepGaugePoints X hm) V =
      (gaugeNormalisation G g (𝔫.ε (P.oldOrder n + m)).toReal ^
          ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X hm)))⁻¹ *
        Real.exp (-(1 / g ^ 2) * 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le)
          (ℓ.stepGaugePoints X hm) (U (P.oldOrder n + m))) := by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hsub : ℓ.stepGaugePoints X hm ⊆ (C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn
      (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) :=
    pointsIn_mono (hX.oldNbhd_sdiff_subset_stageDomain hj hm)
  rw [𝔫.𝔱.gaugeFixingWeight_congr _ _ _ (V' := U (P.oldOrder n + m)) fun z hz ↦ ?_,
    TransportRule.gaugeFixingWeight,
    𝔫.𝔱.axialCutoff_eq_one_of_subset hsub h.axialCutoff_eq_one, one_mul]
  -- the block of a point of `𝖯` lies in `W_j^{∼8} = X \ Ω_{j+1}`
  refine fun b hb ↦ hX.field_eq_of_mem_bondsWithin hf ?_
  have hW (k : ℕ) : (C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).IsUnion
      (ℓ.oldNbhd X (P.oldOrder n + m) k) :=
    (isUnion_oldNbhd hm k).of_dvd (C.cells_side_dvd_r _)
  have key : ∀ w, w ∈ children (C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
      (C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le))
      (parent (C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
        (C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)) z) →
      (C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).centre w ∈
        ℓ.oldNbhd X (P.oldOrder n + m) 8 ∩
          (C.r _ (hm.trans_le ℓ.ord_le).le).enlargeSites 1 (ℓ.Ω (P.oldOrder n + m)) := fun w hw ↦ by
    have hz' := mem_sdiff.1 (mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)
    rw [← mem_children.1 hw, ← (hW 8).centre_mem_iff_centre_parent_mem
      (C.cells_side_dvd_cells _ _ (Nat.le_succ _)), ← (hW 5).centre_mem_iff_centre_parent_mem
      (C.cells_side_dvd_cells _ _ (Nat.le_succ _))] at hz'
    refine mem_inter.2 ⟨hz'.1, subset_enlargeSites _ _ _ (by_contra fun h ↦ hz'.2 ?_)⟩
    exact inter_Z_subset_oldNbhd hm 5 (mem_inter.2 ⟨ℓ.compl_Ω_subset_Z _ (mem_compl.2 h),
      hX.oldNbhd_subset_unionSites hj hm (by norm_num) hz'.1⟩)
  exact Scales.mem_bondsWithin.2 ((mem_bondsIn.1 hb).imp (key _) (key _))

/-- **The function `χ_j` of the step `j + 1` in `X`, up to the excepted cubes** (Core,
`lem:step-factors-component`, with the exception of `prop:preparatory`).  For a set `T` of sites of
`X` in `Ω_j \ Ω_{j+1}^∼` the factors of `χ_j(T)` equal one, by `prop:preparatory-tests`(ii), except
for `j = h` those of the cubes `□` with `□^{∼4} ∩ W_h^{∼1} ≠ ∅`. -/
theorem EarlierTestsPass.regionTest_eq
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A) (hκ : 0 < 𝔫.κs)
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W) {T : Finset (Site C.size)}
    (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (P.oldOrder n + m) \
      (C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 1
        (ℓ.Ω (P.oldOrder n + m + 1)))) :
    𝔫.regionTest (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le T V =
      ℓ.exceptedTest P.toOperationParams X 𝔫 hm.le T (U (P.oldOrder n + m)) := by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hj₀ : P.oldOrder n + m ≠ 0 := by have := hX.isActive.1; omega
  rw [𝔫.regionTest_of_ne_zero hj₀, CubeTestParams.testProduct_eq_softProduct, exceptedTest]
  have hL₂ : C.L + 4 ≤ C.L ^ 2 := by nlinarith [C.three_le_L]
  -- the tests read the field in `W_j^{∼8}`
  have hV : ∀ c ∈ (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).inner T,
      𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le).le c V =
        𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le).le c (U (P.oldOrder n + m)) := by
    refine fun c hc ↦ 𝔫.cubeTest.test_congr fun b hb ↦ hX.field_eq_of_mem_bondsWithin hf ?_
    obtain ⟨h₁, h₂⟩ := mem_inter.1 (hT (mem_inner.1 hc (centre_mem_sites c)))
    have h₇ := (hX.mem_oldNbhd_seven_iff hj hm h₁).2 (mem_sdiff.1 h₂).2
    have hsub : cubeSupport C _ (hm.trans_le ℓ.ord_le).le c 4 ⊆
        ℓ.oldNbhd X (P.oldOrder n + m) 8 ∩
          (C.r _ (hm.trans_le ℓ.ord_le).le).enlargeSites 1 (ℓ.Ω (P.oldOrder n + m)) := by
      refine subset_inter ((CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf (Nat.le_succ _)
        (hm.trans_le ℓ.ord_le) c hL₂).trans ?_)
          ((CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf le_rfl
            (hm.trans_le ℓ.ord_le).le c hL₂).trans ?_)
      · rw [oldNbhd_of_lt hm, mem_unionSites] at h₇
        rw [oldNbhd_of_lt hm, enlargeIter_succ]
        exact unionSites_mono (enlarge_mono (singleton_subset_iff.2 h₇))
      · rw [enlargeSites, enlargeIter_one]
        exact unionSites_mono (enlarge_mono (singleton_subset_iff.2
          (mem_meeting_iff_exists_cubeOf_eq.2 ⟨_, (mem_sdiff.1 h₂).1, rfl⟩)))
    exact Scales.mem_bondsWithin.2 ((mem_bondsIn.1 hb).imp
      (fun h ↦ hsub (mem_pointsIn.1 h)) fun h ↦ hsub (mem_pointsIn.1 h))
  rw [softProduct, prod_congr rfl fun c hc ↦ by rw [hV c hc]]
  refine (prod_subset (filter_subset _ _) fun c hc hc' ↦ ?_).symm
  rw [mem_filter, not_and, not_and, not_not] at hc'
  refine (softChi_eq_one_iff hκ).2 (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  refine h.test_le c (inner_mono (hT.trans (inter_subset_inter Subset.rfl
    (sdiff_subset_sdiff (subset_enlargeSites _ _ _) Subset.rfl))) hc) (hc' hc)

end IsSmallOld

end Fields

end Label

end CoreLean.WilsonLoop
