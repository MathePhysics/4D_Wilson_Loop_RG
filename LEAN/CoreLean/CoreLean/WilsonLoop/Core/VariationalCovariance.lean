module

public import CoreLean.WilsonLoop.Core.AverageCovariance
public import CoreLean.WilsonLoop.Core.CubeTest

@[expose] public section

/-!
# The gauge covariance of the variational problem and of the plaquette test

This file proves the consequences of the gauge covariance of the average
(`lem:average`(iii), `Core/AverageCovariance.lean`) for the variational problem on a support of
the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:problem-covariance`) and for the
problem of a cube.

## The statement of the Core

* `lem:problem-covariance`: `U ↦ U^u` maps `𝔘 ∩ 𝔙(V)` onto `𝔘 ∩ 𝔙(V^u)` and preserves
  the action, the minimality and the criticality.

## Main definitions

* `CoreLean.WilsonLoop.Data.gauge`: the gauge transform of data, with the action
  `CoreLean.WilsonLoop.Data.instMulActionGaugeTransform`.
* `CoreLean.WilsonLoop.SupportField.gaugeEquiv`: the gauge transformation of the fields on a
  support, as a bijection.

## Main results

* `CoreLean.WilsonLoop.Data.measurable_gauge`: the gauge transform of data is a Borel function of
  the transformation and the data.
* `CoreLean.WilsonLoop.stepAverage_gauge_scaleSite`: the average from `T^{(j)}` to `T^{(j+1)}`
  is covariant under the gauge transformations of `T^{(j)}` (`lem:average`(iii));
  `CoreLean.WilsonLoop.stepAverage_gauge`: so under those of the fine lattice.
* `CoreLean.WilsonLoop.isRegularData_gauge_iff`, `CoreLean.WilsonLoop.gauge_mem_constraintSet_iff`,
  `CoreLean.WilsonLoop.isMinimal_gauge_iff`: `lem:problem-covariance` on a support, for the
  minimal fields.  The covariance of the critical fields (`CoreLean.WilsonLoop.IsCritical`,
  `Core/CriticalFields.lean`) needs the covariance of upstream's operator `Qseq` and current
  `supportCurrent` on a support, which upstream proves only on the torus
  (`CoreLean.RetainedVariational.CriticalField.gauge_of_rows`, `retained_problem_covariance`);
  it is not treated here.
* `CoreLean.WilsonLoop.cubeData_gauge`, `CoreLean.WilsonLoop.mk_gauge_mem_cubeGraph_iff`: the data
  and the graph of the problem of a cube are covariant under the gauge transformations `u` of
  `T^{(j)}`, the fine lattice being transformed by `ũ(x) = u(y)` for `x ∈ B^j(y)`
  (`CubeGrid.blockConst`; the covariance of the straight extension is
  `CoreLean.WilsonLoop.straightExt_gauge` in `Core/StraightAverages.lean`).
* `CoreLean.WilsonLoop.cubeTest_gauge`: **the plaquette test is gauge invariant**,
  `f_□(V_j^u) = f_□(V_j)` for every gauge transformation `u` of `T^{(j)}`;
  `CoreLean.WilsonLoop.cubeTestProduct_gauge`,
  `CoreLean.WilsonLoop.CubeTestParams.test_gauge`, `.testProduct_gauge`: so are the test
  functions `χ_j(X)`, and `CoreLean.WilsonLoop.CubeTestParams.testProduct_stepAverage_gauge`:
  the tests of the average `M(V_j)` (the plaquette tests of a step).

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact
  and connected (`sec:group`).  The regular fields are invariant under every gauge transformation
  with values in `G`, for every gauge group (`CoreLean.WilsonLoop.gauge_mem_regularFields`).
* **Upstream's covariance.**  The covariance of the problem on the torus-level data of
  `CoreLean.WilsonLoop` (`Core/Variational.lean`) is to be replaced by upstream's: the abstract
  form is the setting `CoreLean.ProblemCov.Setting` (`CoreLean/ProblemCovariance.lean`), to be
  instantiated with the gauge action, and its instance on upstream's retained layer is
  `CoreLean.RetainedVariational.retained_problem_covariance`; the replacement waits for the
  bridge of the problem to that layer.

## References

* Core, `lem:average`(iii), `lem:problem-covariance`, `def:cube-minimiser`, and the proof of
  `thm:step-identity` (the gauge fixing: the invariance of `χ_n(Ω_n)`).
-/

open scoped ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-- The centre of the cell of `T^{(i)}` of the image `L y` of a site of `T^{(i+1)}` is the centre
of the cell of `y`. -/
theorem centre_scaleSite {S : Scales} (i : ℕ) (hi : i + 1 ≤ S.k) (y : Site (S.cellNum (i + 1))) :
    (S.cells i (by omega)).centre (fun μ ↦ ((scaleSite S.L y μ).val : ZMod (S.cellNum i))) =
      (S.cells (i + 1) hi).centre y := by
  funext μ
  have h' : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have h1 : S.L * (y μ).val < S.L * S.cellNum (i + 1) :=
    Nat.mul_lt_mul_of_pos_left (y μ).val_lt S.L_pos
  change ((S.L ^ i * (((S.L * (y μ).val : ℕ) : ZMod (S.L * S.cellNum (i + 1))).val :
      ZMod (S.cellNum i)).val : ℕ) : ZMod S.size) = ((S.L ^ (i + 1) * (y μ).val : ℕ) : ZMod S.size)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (lt_of_lt_of_eq h1 h'), pow_succ, mul_assoc]

namespace Data

variable {G : GaugeGroup N} {S : Scales}

/-- The gauge transform of data by a gauge transformation `u` of the fine lattice: on `T^{(i)}`,
`i ≤ k`, the transform by the values of `u` at the centres of the cells (`lem:average`(iii)). -/
def gauge (V : Data G S) (u : Site S.size → G.carrier) : Data G S :=
  fun i ↦ if hi : i ≤ S.k then (V i).gauge fun y ↦ u ((S.cells i hi).centre y) else V i

theorem gauge_apply_of_le (V : Data G S) (u : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k) :
    V.gauge u i = (V i).gauge fun y ↦ u ((S.cells i hi).centre y) := by
  simp [gauge, hi]

theorem gauge_apply_of_not_le (V : Data G S) (u : Site S.size → G.carrier) {i : ℕ}
    (hi : ¬ i ≤ S.k) : V.gauge u i = V i := by
  simp [gauge, hi]

@[simp]
theorem gauge_one (V : Data G S) : V.gauge 1 = V := by
  funext i
  by_cases hi : i ≤ S.k
  · rw [gauge_apply_of_le _ _ hi]
    exact GField.gauge_one _
  · rw [gauge_apply_of_not_le _ _ hi]

/-- `(V^u)^v = V^{v u}`. -/
theorem gauge_gauge (V : Data G S) (u v : Site S.size → G.carrier) :
    (V.gauge u).gauge v = V.gauge (v * u) := by
  funext i
  by_cases hi : i ≤ S.k
  · simp only [gauge_apply_of_le _ _ hi, GField.gauge_gauge]
    rfl
  · simp only [gauge_apply_of_not_le _ _ hi]

/-- The gauge action of the gauge transformations of the fine lattice on data:
`u • V = V^u`, the transform on `T^{(i)}` by the values of `u` at the centres of the cells
(`lem:average`(iii), `lem:problem-covariance`).  Declared on its own, before the `MulAction`:
`Data G S` is an abbreviation of a dependent function type, and without a direct `SMul`
instance the search for `u • V` tries `Pi.instSMul`, which times out unifying
`S.cellNum j =?= S.size`. -/
instance instSMulGaugeTransform : SMul (GaugeTransform G.carrier S.size) (Data G S) where
  smul u V := V.gauge u

/-- The gauge transformations of the fine lattice act on data: `1 • V = V` and
`(u v) • V = u • (v • V)` (`Data.gauge_one`, `Data.gauge_gauge`). -/
instance instMulActionGaugeTransform : MulAction (GaugeTransform G.carrier S.size) (Data G S) where
  one_smul V := gauge_one V
  mul_smul u v V := (gauge_gauge V v u).symm

/-- The gauge action on data is `Data.gauge`. -/
theorem smul_eq_gauge (u : GaugeTransform G.carrier S.size) (V : Data G S) :
    u • V = V.gauge u := rfl

/-- `Data.gauge` is the gauge action. -/
theorem gauge_eq_smul (V : Data G S) (u : Site S.size → G.carrier) :
    V.gauge u = GaugeTransform.ofFun u • V := rfl

/-- The background of the gauge transform of data is the gauge transform of the background. -/
theorem background_gauge (V : Data G S) (u : Site S.size → G.carrier) :
    (V.gauge u).background = V.background.gauge u := by
  unfold background
  rw [gauge_apply_of_le _ _ (Nat.zero_le _), GField.cast_gauge]
  refine congrArg _ (funext fun x ↦ congrArg u (funext fun μ ↦ ?_))
  have h : (x μ).val < S.cellNum 0 := by rw [S.cellNum_zero]; exact (x μ).val_lt
  change ((S.L ^ 0 * (((x μ).val : ZMod (S.cellNum 0))).val : ℕ) : ZMod S.size) = x μ
  rw [pow_zero, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]

/-- **The gauge transform of data is a Borel function of the transformation and the data.** -/
theorem measurable_gauge :
    Measurable fun p : (Site S.size → G.carrier) × Data G S ↦ p.2.gauge p.1 := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ≤ S.k
  · simp only [gauge, hi, ↓reduceDIte]
    have hu : Measurable fun p : (Site S.size → G.carrier) × Data G S ↦
        fun y ↦ p.1 ((S.cells i hi).centre y) :=
      Measurable.of_eval fun y ↦ (measurable_pi_apply _).comp measurable_fst
    have hV : Measurable fun p : (Site S.size → G.carrier) × Data G S ↦ p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    -- elaborated without the expected type: unifying with it unfolds `GField.gauge`
    have h := (GField.measurable_gauge (G := G) (n := S.cellNum i)).comp (hu.prodMk hV)
    exact h
  · simp only [gauge, hi, ↓reduceDIte]
    exact (measurable_pi_apply i).comp measurable_snd

end Data

/-- **`lem:average`(iii) for the average `M` from `T^{(j)}` to `T^{(j+1)}`**, for the gauge
transformations with values in `G`: `M(V^u) = M(V)^{u ∘ L}` for every gauge transformation `u`
of `T^{(j)}`, the point `y` of `T^{(j+1)}` being the point `L y` of `T^{(j)}`, the centre of its
block (`Scales.centreChild_eq_cast_scaleSite`).  The other half of (iii), that `U^u ∈ 𝒪_c` if and
only if `U ∈ 𝒪_c`, is absorbed by the total average `M`. -/
theorem stepAverage_gauge_scaleSite {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (S : Scales) (j : ℕ) (hj : j + 1 ≤ S.k) (V : GField G (S.cellNum j))
    (u : Site (S.cellNum j) → G.carrier) :
    stepAverage S hr j hj (V.gauge u) = (stepAverage S hr j hj V).gauge fun y ↦
      u ((scaleSite S.L y).cast (S.L_mul_cellNum_succ (by omega))) := by
  rw [stepAverage, stepAverage, GField.cast_gauge, blockAverage_gauge]
  congr 1
  funext y
  rw [Function.comp_apply, Site.cast_eq_natCast_val]

/-- **The average `M` from `T^{(j)}` to `T^{(j+1)}` is gauge covariant** (`lem:average`(iii)):
for a gauge transformation `u` of the fine lattice acting through the centres of the cells,
`M((V_j)^u) = (M V_j)^u` (`blockAverage_gauge`, the centres of the cells of `T^{(j+1)}` being
centres of cells of `T^{(j)}`, `centre_scaleSite`). -/
theorem stepAverage_gauge {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (S : Scales) (j : ℕ) (hj : j + 1 ≤ S.k) (V : GField G (S.cellNum j))
    (u : Site S.size → G.carrier) :
    stepAverage S hr j hj (V.gauge fun y ↦ u ((S.cells j (by omega)).centre y)) =
      (stepAverage S hr j hj V).gauge fun y ↦ u ((S.cells (j + 1) hj).centre y) := by
  rw [stepAverage_gauge_scaleSite]
  congr 1
  funext y
  rw [Site.cast_eq_natCast_val]
  exact congrArg u (centre_scaleSite j hj y)

section Problem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The data on the plaquettes of the layers of the gauge transform of data are the gauge
transforms of those of the data (`def:regular-data`, `lem:average`(iii)). -/
theorem dataPlaqField_gauge (V : Data G S) (u : Site S.size → G.carrier) :
    ∀ i (hi : i ≤ S.k), dataPlaqField hr D (V.gauge u) i hi =
      (dataPlaqField hr D V i hi).gauge fun y ↦ u ((S.cells i hi).centre y)
  | 0, hi => Data.gauge_apply_of_le V u hi
  | i + 1, hi => by
    funext μ y
    simp only [dataPlaqField, GField.gauge]
    split_ifs
    · rw [Data.gauge_apply_of_le V u hi]
      rfl
    · rw [Data.gauge_apply_of_le V u (by omega), GField.cast_gauge, blockAverage_gauge]
      simp only [GField.gauge, Function.comp_apply]
      rw [centre_scaleSite i hi, centre_scaleSite i hi]

/-- The regularity of data is gauge invariant. -/
theorem isRegularData_gauge_iff (V : Data G S) (u : Site S.size → G.carrier) (ε₁ : ℝ) :
    IsRegularData hr D W (V.gauge u) ε₁ ↔ IsRegularData hr D W V ε₁ := by
  unfold IsRegularData
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun p ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [dataPlaqField_gauge, plaqDev_gauge]

/-- `U ↦ U^u` maps `𝔙_W(V)` onto `𝔙_W(V^u)` (`lem:problem-covariance`). -/
theorem gauge_mem_fieldsWithData_iff (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ fieldsWithData hr D W (V.gauge u) ↔ U ∈ fieldsWithData hr D W V := by
  simp only [fieldsWithData, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Data.background_gauge, SupportField.extend_gauge, fieldAverage_gauge,
    Data.gauge_apply_of_le _ _ hj, GField.gauge_apply_eq_iff]

/-- `U ↦ U^u` maps the fields whose continuation lies in `𝒪_W` to those for the transformed data. -/
theorem gauge_mem_avgDomainOn_iff (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ avgDomainOn hr D W (V.gauge u) ↔ U ∈ avgDomainOn hr D W V := by
  simp only [avgDomainOn, Set.mem_ofPred_eq]
  rw [Data.background_gauge, SupportField.extend_gauge, gauge_mem_layerAvgDomain_iff]

/-- The gauge transformation of the fields on a support, as a bijection; its inverse is the
transformation by `u⁻¹`. -/
def _root_.CoreLean.WilsonLoop.SupportField.gaugeEquiv (u : Site S.size → G.carrier) :
    SupportField G W ≃ SupportField G W where
  toFun U := U.gauge u
  invFun U := U.gauge u⁻¹
  left_inv U := by
    change (U.gauge u).gauge u⁻¹ = U
    rw [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one]
  right_inv U := by
    change (U.gauge u⁻¹).gauge u = U
    rw [SupportField.gauge_gauge, mul_inv_cancel, SupportField.gauge_one]

omit [CompactSpace G.carrier] in
/-- The regular fields `𝔘_W(α)` are gauge invariant, in both directions. -/
theorem gauge_mem_regularFields_iff (hG : G.LieInput) (α : ℝ) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ regularFields D W hG α ↔ U ∈ regularFields D W hG α := by
  refine ⟨fun h ↦ ?_, fun h ↦ gauge_mem_regularFields h u⟩
  have := gauge_mem_regularFields h u⁻¹
  rwa [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at this

/-- **`lem:problem-covariance`**: `U ↦ U^u` maps `𝔘_W(α) ∩ 𝔙_W(V)` onto `𝔘_W(α) ∩ 𝔙_W(V^u)`. -/
theorem gauge_mem_constraintSet_iff (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (U : SupportField G W) (u : Site S.size → G.carrier) :
    U.gauge u ∈ constraintSet hr D W hG α (V.gauge u) ↔ U ∈ constraintSet hr D W hG α V :=
  and_congr (gauge_mem_regularFields_iff D W hG α U u)
    (gauge_mem_fieldsWithData_iff hr D W V U u)

/-- **`lem:problem-covariance`**: `U` is minimal for the data `V` if and only if `U^u` is minimal
for the data `V^u`. -/
theorem isMinimal_gauge_iff (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S)
    (U : SupportField G W) (u : Site S.size → G.carrier) :
    IsMinimal hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsMinimal hr D W hG ε₀ V U := by
  have hC := gauge_mem_constraintSet_iff hr D W hG ε₀ V
  unfold IsMinimal
  rw [hC, isMinOn_iff, isMinOn_iff, SupportField.action_gauge]
  refine and_congr_right fun _ ↦ ⟨fun h U' hU' ↦ ?_, fun h U' hU' ↦ ?_⟩
  · rw [← SupportField.action_gauge U' u]
    exact h _ ((hC U' u).2 hU')
  · have e : U' = (U'.gauge u⁻¹).gauge u :=
      ((SupportField.gaugeEquiv W u).right_inv U').symm
    rw [e] at hU'
    rw [e, SupportField.action_gauge]
    exact h _ ((hC _ u).1 hU')

end Problem

end WilsonLoop

namespace WilsonLoop

/-! ### The gauge invariance of the plaquette test -/

section CubeTest

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (c : (C.s j hj).Idx) (hG : G.LieInput) (a₀v a₁v : ℝ)

/-- **The data of a cube are gauge covariant**: `V_□(V_j^u) = V_□(V_j)^{ũ}`, the gauge
transformation acting on `T^{(i)}` by its values at the centres of the cells
(`lem:average`(iii) and the covariance of the straight extension, `straightExt_gauge`), where
`ũ = (C.cells j hj).blockConst u` equals `u(y)` on the block `B^j(y)` (Core, the proof of
`thm:step-identity`, the gauge fixing). -/
theorem cubeData_gauge (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    cubeData C hr j hj (V.gauge u) =
      (cubeData C hr j hj V).gauge ((C.cells j hj).blockConst u) := by
  funext i
  by_cases hi : i ≤ C.k
  · rw [Data.gauge_apply_of_le _ _ hi]
    simp only [cubeData, hi, ↓reduceDIte]
    rw [straightExt_gauge, fieldAverage_gauge]
  · simp [cubeData, Data.gauge, hi]

/-- The regularity of the data of a cube is gauge invariant. -/
theorem isRegularCubeData_gauge_iff (V : GField G (C.cellNum j))
    (u : Site (C.cellNum j) → G.carrier) :
    IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v (V.gauge u) ↔
      IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V := by
  unfold IsRegularCubeData
  rw [cubeData_gauge, isRegularData_gauge_iff]

/-- **`lem:problem-covariance` for the problem of a cube**: `(V_j, U) ↦ (V_j^u, U^{ũ})` maps the
graph of the problem onto itself. -/
theorem mk_gauge_mem_cubeGraph_iff (α : ℝ) (V : GField G (C.cellNum j))
    (u : Site (C.cellNum j) → G.carrier) (U : SupportField G (cubeSupport C j hj c 4)) :
    (V.gauge u, U.gauge ((C.cells j hj).blockConst u)) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α ↔
      (V, U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α := by
  simp only [cubeGraph, cubeConstraintSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [cubeData_gauge,
    gauge_mem_constraintSet_iff hr _ _ hG, gauge_mem_avgDomainOn_iff hr]

/-- **The plaquette test is gauge invariant**: `f_□(V_j^u) = f_□(V_j)` for every gauge
transformation `u` of `T^{(j)}` (Core, `def:cube-minimiser`(ii) with `lem:problem-covariance`;
the proof of `thm:step-identity`, the gauge fixing, where the Core states it for the group `𝒰`
of the transformations in the blocks).  The data of the cube are transformed by `ũ`
(`cubeData_gauge`), so `U ↦ U^{ũ}` maps the problem at `V_j` onto the problem at `V_j^u`
(`mk_gauge_mem_cubeGraph_iff`) and preserves the action and `φ` (`cubeTestValue_gauge`).  The
Core also uses the uniqueness of the minimiser of `thm:minimiser` up to `𝒢_𝐁`; the test here is
the supremum of `φ` over all the minimisers, and the covariance of the problem suffices
(`SetRel.fiberArgminSupOrTop_eq_of_equiv`). -/
theorem cubeTest_gauge (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v (V.gauge u) =
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V := by
  have hiff := isRegularCubeData_gauge_iff C hr eMc M₁ heMc j hj c a₁v V u
  by_cases h : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · rw [cubeTest_of_isRegularCubeData h, cubeTest_of_isRegularCubeData (hiff.2 h)]
    exact SetRel.fiberArgminSupOrTop_eq_of_equiv
      (SupportField.gaugeEquiv _ ((C.cells j hj).blockConst u))
      (mk_gauge_mem_cubeGraph_iff C hr eMc M₁ heMc j hj c hG a₀v V u)
      (fun U ↦ by simp only [SupportField.gaugeEquiv, Equiv.coe_fn_mk, SupportField.action_gauge])
      (fun U ↦ cubeTestValue_gauge C j hj c U _)
  · rw [cubeTest_of_not_isRegularCubeData h, cubeTest_of_not_isRegularCubeData (mt hiff.1 h)]

/-- **The test function `χ_j(X)` is gauge invariant**: `χ_j(X)(V_j^u) = χ_j(X)(V_j)` for every
gauge transformation `u` of `T^{(j)}`, each of its factors being so (`cubeTest_gauge`). -/
theorem cubeTestProduct_gauge (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    cubeTestProduct C hr eMc M₁ heMc j hj hG a₀v a₁v κ t X (V.gauge u) =
      cubeTestProduct C hr eMc M₁ heMc j hj hG a₀v a₁v κ t X V := by
  simp only [cubeTestProduct, cubeTest_gauge]

end CubeTest

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- **The plaquette test is gauge invariant** (`cubeTest_gauge`) at the numbers `P`. -/
theorem test_gauge (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j))
    (u : Site (C.cellNum j) → G.carrier) : P.test j hj c (V.gauge u) = P.test j hj c V :=
  cubeTest_gauge ..

/-- **The test function `χ_j(X)` is gauge invariant** (`cubeTestProduct_gauge`) at the numbers
`P`. -/
theorem testProduct_gauge (j : ℕ) (hj : j ≤ C.k) (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    P.testProduct j hj κ t X (V.gauge u) = P.testProduct j hj κ t X V :=
  cubeTestProduct_gauge ..

/-- **The test function `χ_{j+1}(X)` at the average is gauge invariant**:
`χ_{j+1}(X)(M(V_j^u)) = χ_{j+1}(X)(M(V_j))` for every gauge transformation `u` of `T^{(j)}`, since
`M(V_j^u) = M(V_j)^{u ∘ L}` (`lem:average`(iii), `stepAverage_gauge_scaleSite`).  In particular
the plaquette tests of a step are invariant under the gauge fixing of the step (Core, the proof
of `thm:step-identity`), with no condition on `u`. -/
theorem testProduct_stepAverage_gauge (j : ℕ) (hj : j + 1 ≤ C.k) (κ : ℝ) (t : ℝ≥0∞)
    (X : Finset (Site C.size)) (V : GField G (C.cellNum j))
    (u : Site (C.cellNum j) → G.carrier) :
    P.testProduct (j + 1) hj κ t X (stepAverage C.toScales P.hr j hj (V.gauge u)) =
      P.testProduct (j + 1) hj κ t X (stepAverage C.toScales P.hr j hj V) := by
  rw [stepAverage_gauge_scaleSite, P.testProduct_gauge]

end CubeTestParams

end WilsonLoop

end CoreLean
