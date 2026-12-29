module

public import CoreLean.WilsonLoop.Core.ROperationParams
public import CoreLean.WilsonLoop.Core.ComponentInterior
public import CoreLean.WilsonLoop.Core.StageData

/-!
# The localised configurations of the stages and the cascade of test functions

In a small and old component `X` the stage `m` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:preparatory`) reads the field through the
minimal configuration `U^{(m)}_{n,X}` of the `m`-th sequence localised to `X`, and tests it by the
`m`-th function `χ^{(m)}_X` of a cascade of test functions, whose thresholds leave at each stage
the room which the removal of the previous one consumes.  This file defines these objects.

## The definitions of the Core

* `def:successive-sequences`(iii): `U^{(m)}_{n,X}` is the minimal configuration, on the support `X`
  and in the axial gauge, of the sequence `{Ω^{(m)}_i ∩ Ω_i(X)}_{i ≤ n}` localised to `X`
  (`def:localised-sequence`), for the data which are `V^{(m)}` on the bonds of its layers which
  belong to `𝐁^{(m)}` and `M^i(Q^{s*}_n V_n)` on the other bonds of its layers `i`.
* `def:cascade`: numbers are assigned to the sites of regions of `X`, `j = h + m`:
  (i) for `h ≤ i < j`, to `Z''_{i+1} \ Z''_i` (for `i = h`, `Z''_h` read as `W_h^{∼1}`) the number
  `(1 - β(1 - 2^{-(j-i+1)})) L₀^{2 max{0, i-n₀-1}} ε_i (a₀/a_i)²`;
  (ii) if `j ≤ n₀`, to `(X \ Ω_{j+1}) \ Z''_j` the number `(1 - β/2) ε_j (a₀/a_j)²`;
  (iii) if `j > n₀`, for `n₀ ≤ l ≤ j`, to `(X ∩ (Ω_l \ Ω_{l+1})) \ Z''_j` (`Ω_{n₀}` read as `X`)
  the number `c (1 - β/2) L₀^{2 max{0, j-l-1}} ε_j (a₀/a_j)²`, `c = 3` if `j = n` and `l ≥ n - 1`,
  `c = 1` otherwise.
  The threshold `T_m(p)` of a plaquette `p` of `T^{(0)}` in `X` is the largest number of its
  corners if each corner lies in a region, and `∞` otherwise.  For a cube `□` of `𝗌_i` in `X`,
  `f^{(m)}_□` is the supremum of `|U^{(m)}_{n,X}(∂p) - id| / T_m(p)` over the plaquettes `p` in
  `X^{∼-1}` (operation of `𝗋_n`) whose first corner lies in `□` and whose threshold is a number
  with the factor `ε_i`, and `∞` if `U^{(m)}_{n,X}` is not defined; and
  `χ^{(m)}_X = ∏_□ χ̄_c(f^{(m)}_□ / (1 + κ_c)^{N-m})` (`eq:cascade`).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalSeq`, `.stageLocalData`, `.stageMinimiser`: the
  localised sequence, its data, and `U^{(m)}_{n,X}`; `.IsStageRegular`: its data are regular.
* `CoreLean.WilsonLoop.CubeSystem.cascadeNumber`: the number `c ε_i (a₀/a_i)²`.
* `CoreLean.WilsonLoop.Label.cascadeInner`, `.cascadeDomain`, `.cascadeMarks`, `.cascadeThreshold`,
  `.HasCascadeIndex`: the regions and numbers of `def:cascade`, the threshold `T_m(p)` and the
  factor `ε_i` of a threshold.  The set `X^{∼-1}` is `CoreLean.WilsonLoop.Label.componentInterior`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeTest`, `.cascadeFunction`: `f^{(m)}_□` and
  `χ^{(m)}_X`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageLocalData`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageMinimiser`: the data of `U^{(m)}_{n,X}` and
  `U^{(m)}_{n,X}` are Borel functions of the data;
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_eq`: `U^{(m)}_{n,X}` is the minimiser in the
  axial gauge under `DomainSeq.MinimiserUniquenessHyp` (`thm:minimiser`(i), (ii)).
* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_mem_Icc`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_cascadeFunction`: `χ^{(m)}_X ∈ [0, 1]`, and it
  is a Borel function of the data.
* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_congr`: `χ^{(m)}_X` reads the data through
  those of `U^{(m)}_{n,X}` only.

## Implementation notes

* **The numbers of a site.**  The Core's regions are pairwise disjoint up to their boundaries,
  which contain no site, so that each site has at most one number.  Here a site carries the set
  `cascadeMarks` of the pairs (index `i` of the factor `ε_i`, number) of the regions which contain
  it; `T_m(p)` is the largest number of the corners, and "the threshold is a number with the
  factor `ε_i`" is that a corner carries the pair `(i, T_m(p))` (`HasCascadeIndex`).  No choice is
  made, and where the regions are disjoint these are the Core's objects.
* **The first corner.**  The corner of `p` "with the smallest coordinates" is its base point
  `p.1` (the plaquette `p_{μν}(x)` has the corners `x`, `x + e_μ`, `x + e_ν`, `x + e_μ + e_ν`).
* **Undefined configurations.**  `U^{(m)}_{n,X}` is "defined" where its data are regular with the
  constant `a^v_1` (`IsStageRegular`), the condition of `axialMinimiser`, as for the plaquette
  tests (`cubeTest`); there `f^{(m)}_□ := ∞` as in the Core.
* **Measurability.**  `U^{(m)}_{n,X}` is the minimiser in its measurable form
  (`measurableAxialMinimiser`), which is a Borel function of the data with no hypothesis and the
  minimiser under `DomainSeq.MinimiserUniquenessHyp`. The functions of the cascade are Borel
  functions of the data with no hypothesis.
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:successive-sequences`(iii), `def:localised-sequence`, `def:cascade`, `eq:cascade`,
  `def:soft-test`, `thm:minimiser`, `def:axial-gauge`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The number `c ε_i (a₀/a_i)²` of `def:cascade`. -/
def CubeSystem.cascadeNumber (C : CubeSystem) (ε : ℕ → ℝ≥0∞) (c : ℝ) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal c * ε i * ENNReal.ofReal ((C.spacing 0 / C.spacing i) ^ 2)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The localised configuration of a stage -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) {G : GaugeGroup N} [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

/-- **The `m`-th sequence localised to `X`** (Core, `def:successive-sequences`(iii),
`def:localised-sequence`): `{Ω^{(m)}_i ∩ Ω_i(X)}_{i ≤ n}`, with the block size `M_c` and the
distance `M₁` of the numbers `𝔫`. -/
def stageLocalSeq (m : ℕ) : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  (hX.stageSeq hL m).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
    𝔫.cubeTest.heMc 𝔫.eMc_le_eM le_rfl n ℓ.ord_le

/-- **The data of `U^{(m)}_{n,X}`** (Core, `def:successive-sequences`(iii)): on a bond of the
layer `i` of the `m`-th sequence (a bond of `𝐁^{(m)}`) the datum of `W = V^{(m)}`, and on the other
bonds of `T^{(i)}` the average `M^i(Q^{s*}_n V_n)` of the straight extension of the field `V_n` of
the scale `n` (`cubeData`); `1` beyond `k`: the two data pieced together (`Data.piecewise`). -/
def stageLocalData (m : ℕ) (W : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ (hX.stageSeq hL m).layerBonds i hi) W
    (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (W n))

/-- **The localised configuration `U^{(m)}_{n,X}`** (Core, `def:successive-sequences`(iii)): the
minimal configuration on the support `X`, in the axial gauge of the rule of `𝔫`, of the `m`-th
sequence localised to `X`, for the data `stageLocalData` of `W = V^{(m)}`.  It is the minimiser
`axialMinimiser` (with its junk value `1` off regular data) in the measurable form
`measurableAxialMinimiser`: a Borel function of the data with no hypothesis
(`measurable_stageMinimiser`), and the minimiser under `DomainSeq.MinimiserUniquenessHyp`
(`DomainSeq.MinimiserUniquenessHyp.measurableAxialMinimiser_eq`). -/
def stageMinimiser (m : ℕ) (W : Data G C.toScales) :
    SupportField G ((C.pi n ℓ.ord_le).unionSites X) :=
  measurableAxialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) _ 𝔫.cubeTest.hG 𝔫.𝔱
    𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (hX.stageLocalData hL 𝔫 m W)

/-- **`U^{(m)}_{n,X}` is defined** at the data `W`: its data are regular on `X` with the constant
`a^v_1` (Core, `def:regular-data`, `thm:minimiser`). -/
def IsStageRegular (m : ℕ) (W : Data G C.toScales) : Prop :=
  IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
    (hX.stageLocalData hL 𝔫 m W) 𝔫.cubeTest.a₁v

/-- The data of `U^{(m)}_{n,X}` are `V^{(m)}` pieced with `M^i(Q^{s*}_n V_n)` along the layers of
the `m`-th sequence. -/
theorem stageLocalData_eq_piecewise (m : ℕ) (W : Data G C.toScales) :
    hX.stageLocalData hL 𝔫 m W = Data.piecewise (fun i hi ↦ (hX.stageSeq hL m).layerBonds i hi) W
      (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (W n)) :=
  rfl

theorem stageLocalData_of_mem {m i : ℕ} (hi : i ≤ C.k) {W : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∈ (hX.stageSeq hL m).layerBonds i hi) :
    hX.stageLocalData hL 𝔫 m W i μ y = W i μ y :=
  Data.piecewise_apply_of_mem hi h

theorem stageLocalData_of_notMem {m i : ℕ} (hi : i ≤ C.k) {W : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∉ (hX.stageSeq hL m).layerBonds i hi) :
    hX.stageLocalData hL 𝔫 m W i μ y = cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (W n) i μ y :=
  Data.piecewise_apply_of_notMem hi h

/-- The data of `U^{(m)}_{n,X}` are `1` beyond `k`. -/
theorem stageLocalData_of_not_le {m i : ℕ} (hi : ¬i ≤ C.k) (W : Data G C.toScales) :
    hX.stageLocalData hL 𝔫 m W i = 1 := by
  rw [stageLocalData, Data.piecewise_apply_of_not_le _ _ hi]
  simp [cubeData, hi]

/-- **The data of `U^{(m)}_{n,X}` are a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageLocalData (m i : ℕ) :
    Measurable fun W : Data G C.toScales ↦ hX.stageLocalData hL 𝔫 m W i :=
  (measurable_pi_apply i).comp (Measurable.data_piecewise measurable_id
    (measurable_pi_iff.2 fun i ↦ (measurable_cubeData C 𝔫.cubeTest.hr n ℓ.ord_le i).comp
      (measurable_pi_apply n)))

/-- The regularity of the data of `U^{(m)}_{n,X}` is a measurable condition on the data. -/
theorem measurableSet_isStageRegular (m : ℕ) :
    MeasurableSet {W : Data G C.toScales | hX.IsStageRegular hL 𝔫 m W} :=
  measurableSet_isRegularData 𝔫.cubeTest.hr _ _ (hX.measurable_stageLocalData hL 𝔫 m) 𝔫.cubeTest.a₁v

/-- **`U^{(m)}_{n,X}` is the minimiser in the axial gauge** of its data
(`def:successive-sequences`(iii)) under the uniqueness hypotheses of `thm:minimiser` on the
localised sequence (`DomainSeq.MinimiserUniquenessHyp`). -/
theorem stageMinimiser_eq [NeZero N] {m : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 m).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (W : Data G C.toScales) :
    hX.stageMinimiser hL 𝔫 m W =
      axialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) _ 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v
        𝔫.cubeTest.a₁v (hX.stageLocalData hL 𝔫 m W) := by
  rw [stageMinimiser, H.measurableAxialMinimiser_eq]

/-- **`U^{(m)}_{n,X}` is a Borel function of the data.** -/
theorem measurable_stageMinimiser (m : ℕ) : Measurable (hX.stageMinimiser hL 𝔫 m) :=
  (measurable_measurableAxialMinimiser ..).comp
    (Measurable.of_eval (hX.measurable_stageLocalData hL 𝔫 m))

end IsSmallOld

/-! ### The thresholds of the cascade -/

variable (ℓ) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (ε : ℕ → ℝ≥0∞)

/-- The set below the regions of the index `i` (Core, `def:cascade`(i), (ii)): `Z''_i`, and
`W_h^{∼1}` (operations of `𝗋_{h+1}`) for `i = h`. -/
def cascadeInner (i : ℕ) : Finset (Site C.size) :=
  if i = P.oldOrder n then ℓ.oldNbhd X (P.oldOrder n) 1 else ℓ.reducedRegion P.toOperationParams X i

/-- The domain `Ω_l` of the label in `def:cascade`(iii): `X` for `l = n₀`. -/
def cascadeDomain (l : ℕ) : Finset (Site C.size) :=
  if l = P.baseOrder C n then (C.pi n ℓ.ord_le).unionSites X else ℓ.Ω l

open Classical in
/-- **The numbers of a site in the cascade** (Core, `def:cascade`(i)–(iii)) at the stage `m`,
`j = h + m`: the pairs `(i, t)` of the index `i` of the factor `ε_i` and the number `t` of the
regions which contain the site. -/
def cascadeMarks (m : ℕ) (x : Site C.size) : Finset (ℕ × ℝ≥0∞) :=
  let h := P.oldOrder n
  let j := h + m
  let n₀ := P.baseOrder C n
  ((Ico h j).filter fun i ↦ x ∈ ℓ.reducedRegion P.toOperationParams X (i + 1) \
      ℓ.cascadeInner P X i).image
    (fun i ↦ (i, C.cascadeNumber ε
      ((1 - P.β * (1 - 2⁻¹ ^ (j - i + 1))) * 2 ^ (2 * (i - n₀ - 1))) i)) ∪
  if j ≤ n₀ then
    (if x ∈ ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1)) \ ℓ.cascadeInner P X j then
      {(j, C.cascadeNumber ε (1 - P.β / 2) j)} else ∅)
  else
    ((Icc n₀ j).filter fun l ↦ x ∈ ((C.pi n ℓ.ord_le).unionSites X ∩
        (ℓ.cascadeDomain P X l \ ℓ.Ω (l + 1))) \ ℓ.cascadeInner P X j).image
      fun l ↦ (j, C.cascadeNumber ε
        ((if j = n ∧ n - 1 ≤ l then 3 else 1) * (1 - P.β / 2) * 2 ^ (2 * (j - l - 1))) j)

open Classical in
/-- **The threshold `T_m(p)` of a plaquette** (Core, `def:cascade`): the largest of the numbers of
its corners if each corner lies in one of the regions, `∞` otherwise. -/
def cascadeThreshold (m : ℕ) (p : Site C.size × Fin 4 × Fin 4) : ℝ≥0∞ :=
  if ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X ε m x).Nonempty then
    (plaqCorners p.1 p.2.1 p.2.2).sup fun x ↦ (ℓ.cascadeMarks P X ε m x).sup Prod.snd
  else ⊤

/-- **The threshold of a plaquette is a number with the factor `ε_i`** (Core, `def:cascade`): one
of its corners carries the pair `(i, T_m(p))`. -/
def HasCascadeIndex (m : ℕ) (p : Site C.size × Fin 4 × Fin 4) (i : ℕ) : Prop :=
  ∃ x ∈ plaqCorners p.1 p.2.1 p.2.2, (i, ℓ.cascadeThreshold P X ε m p) ∈ ℓ.cascadeMarks P X ε m x

variable {ℓ P X ε}

/-- The threshold of a plaquette with a corner in no region is `∞`. -/
theorem cascadeThreshold_eq_top {m : ℕ} {p : Site C.size × Fin 4 × Fin 4}
    (h : ¬∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X ε m x).Nonempty) :
    ℓ.cascadeThreshold P X ε m p = ⊤ := by
  classical
  simp only [cascadeThreshold, h, ↓reduceIte]

/-- The threshold of a plaquette whose corners all lie in regions is the largest of their
numbers. -/
theorem cascadeThreshold_of_forall_nonempty {m : ℕ} {p : Site C.size × Fin 4 × Fin 4}
    (h : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X ε m x).Nonempty) :
    ℓ.cascadeThreshold P X ε m p =
      (plaqCorners p.1 p.2.1 p.2.2).sup fun x ↦ (ℓ.cascadeMarks P X ε m x).sup Prod.snd := by
  classical
  exact ite_eq_left h

/-! ### The functions of the cascade -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {G : GaugeGroup N}
  [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

open Classical in
/-- **The test `f^{(m)}_□` of the cascade** (Core, `def:cascade`) of a cube `□` of `𝗌_i`: the
supremum of `|U^{(m)}_{n,X}(∂p) - id| / T_m(p)` over the plaquettes `p` of `T^{(0)}` in `X^{∼-1}`
whose first corner lies in `□` and whose threshold is a number with the factor `ε_i`, and `∞` if
`U^{(m)}_{n,X}` is not defined (its data are not regular). -/
def cascadeTest (m i : ℕ) (hi : i ≤ C.k) (c : (C.s i hi).Idx) (W : Data G C.toScales) : ℝ≥0∞ :=
  if hX.IsStageRegular hL 𝔫 m W then
    ((plaquettesIn (ℓ.componentInterior X)).filter fun p ↦
        p.1 ∈ (C.s i hi).sites c ∧ ℓ.HasCascadeIndex P X 𝔫.ε m p i).sup fun p ↦
      (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) /
        ℓ.cascadeThreshold P X 𝔫.ε m p
  else ⊤

/-- **The `m`-th function of the cascade `χ^{(m)}_X`** (Core, `def:cascade`, `eq:cascade`): the
product over the cubes `□` of `𝗌_i` in `X`, `h ≤ i ≤ n`, of `χ̄_c(f^{(m)}_□ / (1 + κ_c)^{N-m})`,
with the softness `κ_c = κ_s/(N + 1)`. -/
def cascadeFunction (m : ℕ) (W : Data G C.toScales) : ℝ :=
  ∏ i ∈ (Icc (P.oldOrder n) n).attach,
    softProduct (P.cascadeSoftness 𝔫.κs)
      (ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)))
      (fun c ↦ hX.cascadeTest hL 𝔫 m i ((mem_Icc.1 i.2).2.trans ℓ.ord_le) c W)
      ((C.s i ((mem_Icc.1 i.2).2.trans ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X))

/-- Where `U^{(m)}_{n,X}` is not defined, every test of the cascade is `∞`. -/
theorem cascadeTest_of_not_isStageRegular {m i : ℕ} {hi : i ≤ C.k} {c : (C.s i hi).Idx}
    {W : Data G C.toScales} (h : ¬hX.IsStageRegular hL 𝔫 m W) :
    hX.cascadeTest hL 𝔫 m i hi c W = ⊤ := by
  classical
  simp only [cascadeTest, h, ↓reduceIte]

/-- **`χ^{(m)}_X ∈ [0, 1]`.** -/
theorem cascadeFunction_mem_Icc (m : ℕ) (W : Data G C.toScales) :
    hX.cascadeFunction hL 𝔫 m W ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ _ ↦ (softProduct_mem_Icc ..).1,
    prod_le_one₀ (fun _ _ ↦ (softProduct_mem_Icc ..).1) fun _ _ ↦ (softProduct_mem_Icc ..).2⟩

/-- **The functions of the cascade read the data through those of `U^{(m)}_{n,X}` only** (Core,
`def:cascade`): they are functions of `U^{(m)}_{n,X}` and of the regularity of its data. -/
theorem cascadeFunction_congr {l : ℕ} {W W' : Data G C.toScales}
    (h : hX.stageLocalData hL 𝔫 l W = hX.stageLocalData hL 𝔫 l W') :
    hX.cascadeFunction hL 𝔫 l W = hX.cascadeFunction hL 𝔫 l W' := by
  have hreg : hX.IsStageRegular hL 𝔫 l W ↔ hX.IsStageRegular hL 𝔫 l W' := by
    rw [IsStageRegular, IsStageRegular, h]
  have hU : hX.stageMinimiser hL 𝔫 l W = hX.stageMinimiser hL 𝔫 l W' := by
    rw [stageMinimiser, stageMinimiser, h]
  have key (i : ℕ) (hi : i ≤ C.k) (c : (C.s i hi).Idx) :
      hX.cascadeTest hL 𝔫 l i hi c W = hX.cascadeTest hL 𝔫 l i hi c W' := by
    by_cases hr : hX.IsStageRegular hL 𝔫 l W'
    · simp only [cascadeTest, hreg.2 hr, hr, hU, ↓reduceIte]
    · rw [hX.cascadeTest_of_not_isStageRegular hL 𝔫 hr,
        hX.cascadeTest_of_not_isStageRegular hL 𝔫 (mt hreg.1 hr)]
  simp only [cascadeFunction, key]

/-- **The tests of the cascade are Borel functions of the data.** -/
theorem measurable_cascadeTest (m i : ℕ) (hi : i ≤ C.k) (c : (C.s i hi).Idx) :
    Measurable (hX.cascadeTest hL 𝔫 m i hi c) := by
  classical
  refine Measurable.ite (hX.measurableSet_isStageRegular hL 𝔫 m) ?_ measurable_const
  refine Finset.measurable_sup_apply fun p _ ↦ Measurable.div_const ?_ _
  exact measurable_coe_nnreal_ennreal.comp ((continuous_plaqDev p).measurable.comp
    ((SupportField.continuous_extend 1).measurable.comp (hX.measurable_stageMinimiser hL 𝔫 m)))

/-- **`χ^{(m)}_X` is a Borel function of the data.** -/
theorem measurable_cascadeFunction (m : ℕ) : Measurable (hX.cascadeFunction hL 𝔫 m) :=
  Finset.measurable_prod _ fun i _ ↦ measurable_softProduct
    (fun c ↦ hX.measurable_cascadeTest hL 𝔫 m i _ c) _

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
