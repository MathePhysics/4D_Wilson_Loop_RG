module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.OldTestsArith
public import CoreLean.WilsonLoop.Core.AxialStraightAverages
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.OldTestsNewData
public import CoreLean.WilsonLoop.Core.OldTestsReference
public import CoreLean.WilsonLoop.Core.StepCascade

/-!
# What the tests of a step give at a tested cube

The first paragraph of the proof of Core `lem:old-tests`(i) (`Continuum Limit
Drafts/BALABAN_CORE.tex`), used again in the proofs of its second statement and of (ii).  Let the
tests of a step `n → n + 1` pass at a gauge field `V_n` of `T^{(n)}` (`HistoryTests.StepTestsPass`),
and let `V_{n+1} = M(V_n)`.  A *tested cube* is a cube `□''` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}`.  Its
minimal configuration `U'' = U_{n+1,□''}(V_{n+1})` is defined and in the axial gauge, and with
`V^{(n)}_{□''} = M^n(U'')`:

* `f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`, that is, `|U''(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} (a₀/a_{n+1})²`
  for the plaquettes in `□''^∼`;
* `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` for `b ∈ (□''^{∼2})^*`;
* the plaquettes of `V_{n+1}` whose blocks lie in `□''^∼` are at most `2 (1 + κ_s) ε_{n+1}`, and
  those of `V^{(n)}_{□''}` at most `α_t = 2 (1 + κ_s) ε_{n+1} L⁻²` (`prop:regular-averages`(ii));
* `V^{(n)}_{□'',𝔱}(y, x) = 1` for the points `x` of `T^{(n)}` in `□''^{∼3}`: they lie in the top
  domain of the minimal sequence of `□''^{∼4}`, where the axial gauge fixes the transports.

They are the fields of one structure, `HistoryTests.TestedCube`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.cubeField`: the minimal configuration `U_{j,□}(V_j)` of a
  cube, continued by the datum `V₀`; `HistoryTests.stepCubeField`: the configuration `U''` at
  `V_{n+1} = M(V_n)`.
* `CoreLean.WilsonLoop.HistoryTests.TestedCube`: what the tests give at a tested cube.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.StepTestsPass.testedCube`: where the tests of the step pass,
  the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_testedCube`: the same for every
  large block size `M_c` at all small numbers, the form of the parts of the lemma.

## Implementation notes

* **`thm:minimiser` is used.**  The plaquette test of a cube is the largest plaquette value over
  the minimisers of its problem, while `V^{(n)}_{□''}` is the average of one of them, the minimiser
  in the axial gauge.  That it is a minimiser is `thm:minimiser` with `lem:axial-representative`
  (`MinimiserConstants.IsMinimalOrbit`): `axialMinimiser` is a junk value where there is none.  The
  bound of the plaquettes of `V_{n+1}` does not need it
  (`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`).
* **The transport rule** `𝔱` of the tests is arbitrary here.

## References

* Core, `lem:old-tests` and its proof of (i); `prop:regular-averages`(ii), `def:axial-gauge`,
  `def:cube-minimiser`(ii), `def:step-regions`(i), (iii).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The tested cube of a point -/

/-- **The points of a block of order one of a cube `□''` of `𝗌_{n+1}` lie in `□''^{∼l}`** (Core,
the proof of `lem:old-tests`(i), "The transports"): if the centre of the block of order one of a
point `z` of `T^{(n)}` lies in `□''`, so do the centres of the points `w` of the block in
`□''^{∼l}`, which contains the cube (`sites_subset_cubeSupport`) and is a union of blocks of
`T^{(n+1)}`. -/
theorem CubeSystem.centre_mem_cubeSupport_of_parent_eq (C : CubeSystem) {n : ℕ} {hk : n < C.k}
    {c : (C.s (n + 1) hk).Idx} {z w : Site (C.cellNum n)}
    (hz : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
      (C.s (n + 1) hk).sites c)
    (h : parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) (l : ℕ) :
    (C.cells n hk.le).centre w ∈ cubeSupport C (n + 1) hk c l :=
  ((isUnion_cubeSupport C (n + 1) hk c l).centre_mem_iff_centre_parent_mem
    (C.cells_side_dvd_cells _ _ n.le_succ) w).2
    ((congrArg (fun y ↦ (C.cells (n + 1) hk).centre y ∈ cubeSupport C (n + 1) hk c l) h).mpr
      (sites_subset_cubeSupport (n + 1) hk c l hz))

/-- **A cube of `𝗌_{n+1}` in `Ω^∼_{n+1}` lies in `Ω^{∼2}_{n+1}`** (Core, the proof of
`lem:old-tests`(i)): it is a tested cube. -/
theorem Label.inner_subset_inner_stepTestRegion {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    {hk : n < C.k} (Ω : ℓ.newRegions hk) :
    (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑Ω)) ⊆
      (C.s (n + 1) hk).inner (ℓ.stepTestRegion Ω) :=
  inner_mono (unionSites_mono (enlargeIter_mono_left one_le_two _))

/-- **The cube of `𝗌_{n+1}` of a point of `Ω^∼_{n+1}` lies in `Ω^{∼2}_{n+1}`** (Core, the proof of
`lem:old-tests`(i)): it is a tested cube. -/
theorem Label.cubeOf_mem_inner_stepTestRegion {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} {Ω : ℓ.newRegions hk} {x : Site C.size}
    (hx : x ∈ (C.r (n + 1) hk).unionSites (enlarge ↑Ω)) :
    (C.s (n + 1) hk).cubeOf x ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion Ω) :=
  ℓ.inner_subset_inner_stepTestRegion Ω (cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk) hx)

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}

/-! ### The numbers -/

omit [CompactSpace G.carrier] in
/-- `ϑ_n < ∞`, from `ϑ_n ≤ c₈ ε_n`. -/
theorem OldTestsNumbers.ϑ_ne_top {O : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O n) : H.ϑ n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ε_ne_top) h.ϑ_le

omit [CompactSpace G.carrier] in
/-- `ϑ_n ≤ c₈ ε_n`, in `ℝ`. -/
theorem OldTestsNumbers.toReal_ϑ_le {O : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O n) :
    (H.ϑ n).toReal ≤ O.c₈ * (H.ε n).toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ε_ne_top) h.ϑ_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.c₈_pos.le] at h'

omit [CompactSpace G.carrier] in
/-- `(1 + κ_s) 2 ϑ_n ≤ 3 ϑ_n`, by `κ_s ≤ ¼` (Core, the proof of `lem:old-tests`(i); upstream's
`OldTestsArith.tested_cube`, in `[0, ∞]`). -/
theorem OldTestsNumbers.one_add_κs_mul_two_mul_ϑ_le {O : OldTestsConstants} {n : ℕ}
    (h : H.OldTestsNumbers O n) :
    (1 + ENNReal.ofReal H.κs) * (2 * H.ϑ n) ≤ 3 * H.ϑ n := by
  rw [← H.ofReal_one_add_κs_mul h.κs_pos.le (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h.ϑ_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  refine (ENNReal.ofReal_le_ofReal
    (OldTestsArith.tested_cube h.κs_le (ENNReal.toReal_nonneg (a := H.ϑ n)))).trans_eq ?_
  rw [ENNReal.ofReal_mul three_pos.le, ENNReal.ofReal_toReal h.ϑ_ne_top, ENNReal.ofReal_ofNat]

end HistoryTests

/-! ### Tested cubes -/

namespace HistoryTests

section Def

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {n : ℕ}

/-- **The minimal configuration `U_{j,□}(V_j)` of a cube** `□` of `𝗌_j` at a gauge field `V_j` of
`T^{(j)}` (Core, `def:cube-minimiser`(ii)), in the axial gauge of the rule of the tests, a field of
the fine lattice: the minimiser on `□^{∼4}` continued by the datum `V₀` of the data of the cube. -/
def cubeField (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    GField G C.size :=
  stepBackgroundField H.cubeTest.hr
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
    H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V)

/-- **The minimal configuration `U'' = U_{n+1,□''}(V_{n+1})` of a cube** `□''` of `𝗌_{n+1}` at the
average `V_{n+1} = M(V_n)` of a gauge field `V_n` of `T^{(n)}` (`cubeField`).  Its average of the
order `n` is the reference field `V^{(n)}_{□''}` (`stepReferenceField_eq_fieldAverage`). -/
def stepCubeField (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) : GField G C.size :=
  H.cubeField (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn)

/-- The reference field `V^{(n)}_{□''}` is `M^n(U'')`. -/
theorem stepReferenceField_eq_fieldAverage (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) :
    H.stepReferenceField n hk c Vn =
      fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepCubeField n hk c Vn) :=
  rfl

/-- **What the tests of a step give at a tested cube** `□''` of `𝗌_{n+1}` (Core, the first
paragraph of the proof of `lem:old-tests`(i)), for a gauge field `V_n` of `T^{(n)}`, with
`V_{n+1} = M(V_n)`, the minimal configuration `U''` of the cube at `V_{n+1}` (`stepCubeField`) and
`V^{(n)}_{□''} = M^n(U'')` (`stepReferenceField`).  It holds for the cubes of `Ω^{∼2}_{n+1}` where
the tests of the step pass (`StepTestsPass.testedCube`). -/
structure TestedCube (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) :
    Prop where
  /-- `f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`. -/
  test_lt : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) <
    (1 + ENNReal.ofReal H.κs) * H.ε (n + 1)
  /-- `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` for `b ∈ (□''^{∼2})^*`. -/
  bondDeviation_le : ∀ b ∈ deviationBonds n hk c,
    bondDeviation Vn (H.stepReferenceField n hk c Vn) b ≤ 3 * H.ϑ n
  /-- The minimal configuration of the cube at `V_{n+1}` in the axial gauge is defined: the data are
  regular, and there is a minimal field in the axial gauge. -/
  isAxialMinimiserDefined : IsAxialMinimiserDefined H.cubeTest.hr
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
    (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
    (cubeData C H.cubeTest.hr (n + 1) hk (stepAverage C.toScales H.cubeTest.hr n hk Vn))
  /-- `|U''(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} (a₀/a_{n+1})²` for the plaquettes of `T^{(0)}` in
  `□''^∼`. -/
  plaqDev_stepCubeField_le : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C (n + 1) hk c 1 →
    (plaqDev (H.stepCubeField n hk c Vn) (x, ν, ρ) : ℝ) ≤
      (1 + H.κs) * (H.ε (n + 1)).toReal * (C.spacing 0 / C.spacing (n + 1)) ^ 2
  /-- `|V_{n+1}(∂p') - 1| ≤ 2 (1 + κ_s) ε_{n+1}` for the plaquettes of `T^{(n+1)}` whose blocks lie
  in `□''^∼`. -/
  plaqDev_stepAverage_le : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4,
    DomainSeq.plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal
  /-- `|V^{(n)}_{□''}(∂p') - 1| ≤ α_t = 2 (1 + κ_s) ε_{n+1} L⁻²` for the plaquettes of `T^{(n)}`
  whose blocks lie in `□''^∼`. -/
  plaqDev_stepReferenceField_le : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4,
    DomainSeq.plaqCornerSites n hk.le p ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (H.stepReferenceField n hk c Vn) p : ℝ) ≤
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2
  /-- `V^{(n)}_{□'',𝔱}(y, x) = 1` for the points `x` of `T^{(n)}` in `□''^{∼3}`. -/
  transport_stepReferenceField : ∀ z : Site (C.cellNum n),
    (C.cells n hk.le).centre z ∈ cubeSupport C (n + 1) hk c 3 →
      H.𝔱.transport n hk (H.stepReferenceField n hk c Vn) z = 1

namespace TestedCube

variable {H} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}

/-- `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` for `b ∈ (□''^{∼2})^*`, in `ℝ`. -/
theorem toReal_bondDeviation_le (hc : H.TestedCube hk c Vn) (hϑ : H.ϑ n ≠ ⊤)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    (bondDeviation Vn (H.stepReferenceField n hk c Vn) b).toReal ≤ 3 * (H.ϑ n).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hϑ)
    (hc.bondDeviation_le b hb)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

variable (hc : H.TestedCube hk c Vn) {z : Site (C.cellNum n)}
  (hz : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
    (C.s (n + 1) hk).sites c)
include hc hz

/-! The three facts which the proof of `lem:old-tests`(i), "The transports", uses at a block of
order one in a tested cube, given by one of its points `z`. -/

/-- **The transports of `V^{(n)}_{□''}` in a block of `□''` are trivial.** -/
theorem transport_eq_one_of_mem :
    H.𝔱.transport n hk (H.stepReferenceField n hk c Vn) z = 1 :=
  hc.transport_stepReferenceField z (C.centre_mem_cubeSupport_of_parent_eq hz rfl 3)

/-- **`‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` on the bonds of a block of `□''`**: they are bonds
of `(□''^{∼2})^*` (`Scales.mem_stepStarBonds_of_parent_eq`). -/
theorem bondDeviation_le_of_parent_eq {b : Fin 4 × Site (C.cellNum n)}
    (hb : parent (C.cells n hk.le) (C.cells (n + 1) hk) b.2 =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z)
    (hb' : parent (C.cells n hk.le) (C.cells (n + 1) hk) (b.2 + unit _ b.1) =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) :
    bondDeviation Vn (H.stepReferenceField n hk c Vn) b ≤ 3 * H.ϑ n :=
  hc.bondDeviation_le b (Scales.mem_stepStarBonds_of_parent_eq (Scales.mem_bondsMeeting.2
    (.inl (C.centre_mem_cubeSupport_of_parent_eq hz hb 2))) (hb'.trans hb.symm))

/-- **The plaquettes of `V^{(n)}_{□''}` in a block of `□''` are at most `α_t`.** -/
theorem plaqDev_le_of_parent_eq {x : Site (C.cellNum n)} {μ ν : Fin 4}
    (h : ∀ w ∈ plaqCorners x μ ν, parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) :
    (plaqDev (H.stepReferenceField n hk c Vn) (x, μ, ν) : ℝ) ≤
      2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 := by
  refine hc.plaqDev_stepReferenceField_le _ ?_
  simp only [plaqCorners, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  simp only [DomainSeq.plaqCornerSites, insert_subset_iff, singleton_subset_iff]
  exact ⟨C.centre_mem_cubeSupport_of_parent_eq hz h.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.2.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.2.2 1⟩

end TestedCube

end Def

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **Where the tests of a step pass, the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes**
(Core, the first paragraph of the proof of `lem:old-tests`(i)), in the setting of `thm:minimiser`,
at numbers of the lemma with `(5/4) c₈ ≤ c₂ᵘ`, the threshold `regAvgUniformConst G r` of
`prop:regular-averages`(ii), which does not depend on `L`.

* The factors of the two tests at the cube do not vanish, which gives the bounds of
  `f_{□''}(V_{n+1})` and the deviation (`softProduct_ne_zero_iff`), with `(1 + κ_s) 2 ϑ_n ≤ 3 ϑ_n`.
* The test is the plaquette value of `U''`
  (`MinimiserSetting.test_eq_cubeTestValue_axialMinimiser`), and `prop:regular-averages`(ii)
  bounds the plaquettes of `M^n(U'')`
  (`plaqDev_fieldAverage_le_two_mul_pow_of_le`) and of `M^{n+1}(U'') = V_{n+1}`
  (`plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`).
* `□''^{∼3}` lies in the top domain of the minimal sequence of `□''^{∼4}`
  (`cubeSupport_subset_cubeSeq_Ω`), so that the axial gauge fixes the transports of `M^n(U'')` to
  its points. -/
theorem StepTestsPass.testedCube (hS : H.MinimiserSetting K hr hG eMc) {O : OldTestsConstants}
    (hc : 5 / 4 * O.c₈ ≤ regAvgUniformConst G H.cubeTest.r) {n : ℕ} {hk : n < C.k}
    {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
    (hT : H.StepTestsPass ℓ σ Vn) (hnum : H.OldTestsNumbers O n) {c : (C.s (n + 1) hk).Idx}
    (hcX : c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region)) :
    H.TestedCube hk c Vn := by
  have hα := hnum.one_add_κs_mul_ε_succ_le.trans hc
  have hα₀ : 0 ≤ (1 + H.κs) * (H.ε (n + 1)).toReal := by have := hnum.κs_pos; positivity
  have hM₁ := hS.M₁_le
  have hR : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
  have htest := CubeTestParams.test_lt_of_testProduct_ne_zero hnum.κs_pos hnum.ε_succ_ne_zero
    hnum.ε_succ_ne_top hT.plaquetteTestProduct_ne_zero hcX
  have hdev := (softProduct_ne_zero_iff hnum.κs_pos (mul_ne_zero two_ne_zero hnum.ϑ_pos.ne')
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ϑ_ne_top)).1 hT.deviationTestProduct_ne_zero c hcX
  have htop := htest.ne_top
  have hdef := hS.isAxialMinimiserDefined_of_test_ne_top H.𝔱 htop
  -- the plaquettes of `U''`
  have hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (H.stepCubeField n hk c Vn) (x, ν, ρ) : ℝ) ≤
        (1 + H.κs) * (H.ε (n + 1)).toReal * (C.spacing 0 / C.spacing (n + 1)) ^ 2 := by
    intro x ν ρ hx
    refine C.plaqDev_extend_le_of_plaqTestValue_le (n + 1)
      (cubeSupport_one_subset_four C (n + 1) hk c) hα₀ ?_ _ hx
    refine ((hS.test_eq_cubeTestValue_axialMinimiser H.𝔱 htop).symm.trans_lt htest).le.trans_eq ?_
    exact (H.ofReal_one_add_κs_mul hnum.κs_pos.le hnum.ε_succ_ne_top).symm
  refine ⟨htest, ?_, hdef, hU, fun p hp ↦ ?_, fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · exact (CubeTestParams.le_of_deviationTest_le (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      hnum.ϑ_ne_top) (hdev.le.trans hnum.one_add_κs_mul_two_mul_ϑ_le)).2
  · rw [mul_assoc]
    exact H.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero hM₁ hnum.eMc_le_eM₂ hR
      hnum.κs_pos hnum.ε_succ_ne_zero hnum.ε_succ_ne_top hα hT.plaquetteTestProduct_ne_zero hcX hp
  · refine (plaqDev_fieldAverage_le_two_mul_pow_of_le H.cubeTest.hr hk
      (isUnion_cubeSupport C (n + 1) hk c 1) n.le_succ hα₀ hα hU p hp).trans_eq ?_
    rw [Nat.succ_sub le_rfl, Nat.sub_self, pow_one, ← mul_assoc, ← div_eq_mul_inv]
  · -- the axial gauge at the points of the top domain
    set D := cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c with hD
    have hx : (C.cells n hk.le).centre z ∈ D.Ω (n + 1) :=
      cubeSupport_subset_cubeSeq_Ω C hM₁ hnum.eMc_le_eM₂ (by simpa using hR) hz
    have hsc : n < D.toDomSeq.sc ((C.cells n hk.le).centre z) :=
      (D.toDomSeq.mem_iff _ (n + 1)).1 (D.mem_toDomSeq_Ω.2 hx)
    have h := (axialMinimiser_spec hdef.1 hdef.2).2 _ n hsc
    exact (H.𝔱.chainStep_centre_self H.cubeTest.hr _ hk z).symm.trans h

end HistoryTests

/-! ### At every large block size and all small numbers -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **Where the tests of a step pass, the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes**
(`HistoryTests.StepTestsPass.testedCube`), in the form of the parts of `lem:old-tests`: for every
large block size `M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`), for the tests of every
cube system with the numbers `K` and `M_c`.  The bound is `R₂ M₁ ≤ M_c`, and the numbers are those
with `(5/4) c₈ ≤ c₂ᵘ`. -/
theorem IsMinimalOrbit.eventually_testedCube (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
          ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
            (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
              ∀ c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region), H.TestedCube hk c Vn := by
  have hc₂ := regAvgUniformConst_pos G hr.pos
  filter_upwards [eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc he
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (5 / 4) hc₂]
    with O hO C H hU n hk ℓ σ Vn hnum hT c hc
  exact hT.testedCube (hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂))
    (by rwa [hU.r_eq]) hnum hc

end MinimiserConstants

end WilsonLoop

end CoreLean
