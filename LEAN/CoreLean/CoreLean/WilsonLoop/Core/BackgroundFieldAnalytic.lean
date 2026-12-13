import CoreLean.ActionIdentity
import CoreLean.RetainedBackgroundField
import CoreLean.RetainedLandauBox
import CoreLean.RetainedStepMinimiser
import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
import CoreLean.WilsonLoop.Core.StepDataBridge
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# The background field of a step is analytic in the data `e^{iB}` — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) parametrises the minimiser for the moved data `V_B = e^{iB} V₀` near regular
data `V₀` with minimiser `U₀`: it is `(e^{ia₀ℋ(𝔟_B)} U₀)^{w_B}`, with `ℋ(𝔟_B)` and `w_B`
holomorphic in `B` on a polydisc, and for real `B` it is the configuration of `thm:minimiser` for
`V_B` in the axial gauge.  Upstream proves the theorem on its sequences `SeqDom`
(`RetainedVariational.retained_background_field`): for complex rows `B` on the bonds of the
layers it gives `φ(B)` and the transformation `w(B)` analytic, and for real `B` the field
`W(B) = (e^{ia₀φ(B)} U₀)^{w(B)}` is the only configuration with the data `V_B` which is regular
with upstream's `a^v_0`, critical, and in the axial gauge of the mean transports relative to `U₀`.

This file reads that theorem for our background of a step (`DomainSeq.stepBackground`, the
minimiser of the torus in the axial gauge of the mean rule) at the trivial base `V₀ = 1`,
`U₀ = 1`: for real `B` near `0` our background at the data `e^{iB}` of a layer has the four
properties of the uniqueness clause (`Core/StepDataBridge.lean`), so it is upstream's `W(ιB)`,
`ιB` the rows of `B` (`DomainSeq.layerRows`); `W` is analytic in the complex rows, so the
background is real analytic in `B` at `0`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.lieRows`: fields of `𝔤` on the lattices `T^{(j)}` as upstream's
  rows on the bonds of the layers of `D.toSeqDom`, a real linear map.
* `CoreLean.WilsonLoop.DomainSeq.layerRows`: the same for a field on one lattice `T^{(j)}`, a
  continuous real linear map.

## Main statements

* `Config.analyticAt_gauge_apply_of_analyticAt`: gauge transforms of analytic families of
  configurations by analytic families of transformations are analytic.
* `CoreLean.re_action_nonneg`: the action of a gauge field has a nonnegative real part.
* `CoreLean.RetainedVariational.regularData_one`, `one_mem_dataFibre`, `criticalField_one`,
  `minimalField_one`: the trivial data and the trivial configuration in upstream's variational
  problem on the torus.
* `CoreLean.WilsonLoop.DomainSeq.toLayer_expMul`, `toLayer_expLayer`: our data `e^{iB} V₀` on the
  bonds of the layers are upstream's moved data of the rows of `B`.
* `CoreLean.WilsonLoop.DomainSeq.exists_analyticAt_stepBackground_expLayer`: **the background of a
  step is real analytic in the data `e^{iB}` of a layer at `B = 0`**, on every sequence of
  domains with a large block size `M` and `10 M < L^{m_𝕋}`.

## Implementation notes

* **The base.**  The statement is at the trivial base `V₀ = 1`, `U₀ = 1`, which is what the
  polarisation reads (`def:polarisation`).  Upstream's theorem holds at every regular base, but it
  asks that `U₀` be minimal in the class `𝔘(a^v_0)` with upstream's own number `a^v_0`
  (`MinimalField`), while our background is minimal in the class of the numbers of
  `thm:minimiser` of the setting; at `U₀ = 1` the two agree, the action of `1` being `0`
  (`minimalField_one`).  At a non-trivial base a comparison of the two minimality classes is
  needed first.
* **Complex rows.**  The Core's statement is for complex `B` with values in `𝔤^c`, with bounds on
  the derivatives; only the real analyticity at `B = 0` is stated here.  Upstream's theorem has the
  complex statement.
* **The sequences.**  Upstream's theorem is stated for its reblocked sequence
  `WalkLocal.retainedBaseReblock`, with another block size; its regular, critical and axial
  fields and its data fibres are those of `D.toSeqDom` by definition, so no bridge is needed.
  Upstream assumes `10 M < L^{m_𝕋}`, which the Core's `def:sequence` does not state; it holds on
  the tori of the chain which admit the step (`Scales.AdmitsStep`).

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`, `def:minimal`,
  `def:axial-gauge`, `def:step-setting`, `lem:action`(i), `def:polarisation`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Analytic families of gauge transformations, the action of a gauge field -/

/-- **The gauge transforms of an analytic family of configurations by an analytic family of
gauge transformations are analytic**: the values `u(x) U(b) u(x + e_μ)⁻¹` of `U(p)^{u(p)}` on the
positive bonds are analytic in `p` where those of `U(p)` and `u(p)` are.  For a fixed
transformation this is `Config.analyticAt_gauge_apply`. -/
theorem Config.analyticAt_gauge_apply_of_analyticAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N n} {u : E → Site n → GLN} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (hu : ∀ w, AnalyticAt ℂ (fun p ↦ ((u p w : GLN) : Mat)) p₀) (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun p ↦ (((U p).gauge (u p) σ w : GLN) : Mat)) p₀ := by
  simp only [Config.gauge, Units.val_mul]
  exact ((hu w).mul (hU σ w)).mul (hu _).val_units_inv

/-- **The action of a gauge field has a nonnegative real part** (Core, `lem:action`(i)): its
plaquettes are unitary, and the action term of a unitary plaquette is `½ |U(∂p) - 1|² ≥ 0`
(`WilsonLoop.re_actionTerm_nonneg`). -/
theorem re_action_nonneg [NeZero N] {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField) :
    0 ≤ (action U).re := by
  simp only [action, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ ?_
  split_ifs
  · exact WilsonLoop.re_actionTerm_nonneg (plaq_mem_unitary hU μ ν x)
  · simp

/-! ### The trivial configuration in upstream's variational problem on the torus -/

namespace RetainedVariational

open Lattices SequenceIndex RetainedGauge

variable [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The trivial data are regular with every `ε ≥ 0`**: the data on the plaquettes are trivial
(`dataAtLevel_one`).  The supported form is `supportedRegularData_one`. -/
theorem regularData_one (S : SeqDom) {ε : ℝ} (hε : 0 ≤ ε) :
    RegularData S (1 : LBond S → GLN) ε := by
  intro j μ ν x _
  simpa [WilsonLoop.plaq_one, SupportCont.hs_zero] using hε

omit [NeZero N] in
/-- The trivial configuration has the trivial data. -/
theorem one_mem_dataFibre (S : SeqDom) :
    (1 : Config N (SequenceAverages.N0 S)) ∈ DataFibre S G 1 :=
  ⟨fun _ _ ↦ G.carrier.one_mem, layerData_one S⟩

omit [NeZero N] in
/-- **The trivial configuration is critical**: its current vanishes (`WilsonLoop.current_one`). -/
theorem criticalField_one (S : SeqDom) (hG : G.LieInput) :
    CriticalField S hG (1 : Config N (SequenceAverages.N0 S)) := by
  intro A _ _
  rw [WilsonLoop.current_one, map_zero]

/-- **The trivial configuration is a minimal field of the trivial data** for every `α ≥ 0`: it is
regular (`regular_oneC`), and its action `0` is at most the action of every gauge field
(`re_action_nonneg`).  The supported form is `supportedMinimalField_one`. -/
theorem minimalField_one (S : SeqDom) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) :
    MinimalField S hG α 1 (1 : Config N (SequenceAverages.N0 S)) := by
  refine ⟨one_mem_dataFibre S, regular_oneC S hG α hα, fun U' hU' _ ↦ ?_⟩
  rw [show (1 : Config N (SequenceAverages.N0 S)) = RelativeAverage.oneC from rfl, action_oneC,
    Complex.zero_re]
  exact re_action_nonneg hU'.1.gauge

end RetainedVariational

/-! ### The fields of `𝔤` on the bonds of the layers as upstream's rows -/

namespace WilsonLoop

open Lattices SequenceIndex RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput)

/-- **Fields of `𝔤` on the lattices `T^{(j)}` as upstream's rows on the bonds of the layers**
(`LBond D.toSeqDom → M_N(ℂ)`, the variables `B` of upstream's `thm:background-field`): the row at
the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`, read as `Data.toLayer` reads data. -/
def lieRows :
    ((j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) →ₗ[ℝ] (LBond D.toSeqDom → Mat) where
  toFun B c := LieSpace.val (B c.scale (c.1.2.2, D.lbondSite c))
  map_add' _ _ := by funext c; simp
  map_smul' _ _ := by funext c; simp

variable {D hG}

@[simp]
theorem lieRows_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (c : LBond D.toSeqDom) :
    D.lieRows hG B c = LieSpace.val (B c.scale (c.1.2.2, D.lbondSite c)) :=
  rfl

/-- The row of `B` at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`. -/
theorem lieRows_toLBond (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) {j : ℕ}
    (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.lieRows hG B (D.toLBond hj b hb) = LieSpace.val (B j b) := by
  rw [lieRows_apply, D.lbondSite_toLBond]
  rfl

/-- The rows of a field of `𝔤` lie in `𝔤`. -/
theorem lieRows_mem_lie (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (c : LBond D.toSeqDom) : D.lieRows hG B c ∈ G.lie :=
  LieSpace.val_mem _

/-- **The data `e^{iB} V₀` on the bonds of the layers are upstream's moved data**
`e^{iB(c)} V₀(c)` of the rows of `B` (`retainedBackgroundMovedData`, Core
`thm:background-field`: `V_B(c) = e^{iB(c)} V₀(c)`). -/
theorem toLayer_expMul (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S) :
    (Data.expMul hG B V₀).toLayer D =
      retainedBackgroundMovedData (V₀.toLayer D) (D.lieRows hG B) :=
  rfl

variable (D hG) in
/-- **A field of `𝔤` on the layer `j` as upstream's rows**: the rows (`lieRows`) of the field
which is `B` on `T^{(j)}` and `0` on the other lattices; a continuous real linear map. -/
def layerRows (j : ℕ) :
    (Fin 4 × Site (S.cellNum j) → LieSpace hG) →L[ℝ] (LBond D.toSeqDom → Mat) :=
  LinearMap.toContinuousLinearMap
    (D.lieRows hG ∘ₗ LinearMap.single ℝ (fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j)

theorem layerRows_apply (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRows hG j B =
      D.lieRows hG (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B) :=
  rfl

/-- **The data `e^{iB}` of the layer `j` on the bonds of the layers are upstream's moved data**
of the trivial data and the rows of `B` (`retainedBackgroundMovedData`). -/
theorem toLayer_expLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    (Data.expLayer hG j B).toLayer D = retainedBackgroundMovedData 1 (D.layerRows hG j B) :=
  toLayer_expMul _ 1

/-! ### The background of a step as upstream's background field -/

variable [NeZero N] [CompactSpace G.carrier]

variable (G) in
/-- **The background of a step is analytic in the data `e^{iB}` of a layer at `B = 0`** (Core,
`thm:background-field`(iii) at the trivial base `V₀ = 1`, `U₀ = 1`:
`U(B) = (e^{ia₀ℋ(𝔟_B)})^{w_B}` with `ℋ(𝔟_B)` and `w_B` holomorphic in `B`, the minimiser of the
data `e^{iB}` in the axial gauge for real `B`).  For a connected group there is a block size
`M_c`, depending on `L` and `G` only, such that for every sequence of domains with `L` and block
size `M = L^e ≥ M_c`, with `10 M < L^{m_𝕋}`, every layer `j` and every numbers `a^v_0, a^v_1` and
`B₃ ≥ 1` for which the data `e^{iB}` of the layer `j` are in the setting of a step for `B` near
`0` with every small constant `ε > 0`, the values on the positive bonds of the background
`U_{n+1}(e^{iB})` of the mean rule (`stepBackground`) are real analytic functions of `B` at `0`.

The proof identifies the background with upstream's background field
(`RetainedVariational.retained_background_field` at the trivial base data and field) at the
rows of `B` (`layerRows`): for real `B` near `0` both are regular with upstream's `a^v_0`,
critical, in the axial gauge and have the data `e^{iB}`
(`IsStepSetting.regularField_stepBackground`, `IsStepSetting.criticalField_stepBackground`,
`IsStepSetting.axialOnBlock_stepBackground`, `IsStepSetting.layerData_stepBackground`,
`toLayer_expLayer`), and upstream's field is the only such configuration.  Upstream's field is
`Z^w` with `Z = e^{ia₀φ(B)}` and `w` analytic in the complex rows
(`Config.analyticAt_gauge_apply_of_analyticAt`). -/
theorem exists_analyticAt_stepBackground_expLayer [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), S.L = L → Mc ≤ S.L ^ e →
      10 * S.L ^ e < S.L ^ S.mT → ∀ {a₀v a₁v B₃ : ℝ} {n : ℕ} (j : ℕ), 1 ≤ B₃ →
      (∀ᶠ ε in 𝓝[>] 0, ∀ᶠ B in 𝓝 0,
        D.IsStepSetting hr hG a₀v a₁v B₃ S.L n (Data.expLayer hG j B) ε) →
      ∀ σ w, AnalyticAt ℝ (fun B ↦ ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v
        (Data.expLayer hG j B) σ w : GLN) : Mat)) 0 := by
  -- the constants of upstream's theorem depend on `L` only, through a sequence with `L`
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨0, fun _ _ _ _ _ _ D hL ↦ absurd ⟨D.toSeqDom, hL⟩ hT⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m₁, R₂, aV0, aV1, B₃', Cpf, a₄, B_H, C₆, a₅, B₅, haV0, -, hB₃', C_d, C_d', Ccf, B₆, B₆',
      aV1', δ₂, hCd, hCd', -, -, -, haV1', -, -, -, hR₂, hthm⟩ :=
    retained_background_field T hG G.isClosed_mats G.isConnected_carrier (βd := 1 / 2)
      (δMax := 1) (by norm_num) (by norm_num) one_pos
  refine ⟨T.L * R₂ * T.L ^ m₁, fun {r} hr ⦃S⦄ ⦃e⦄ ⦃he⦄ ⦃R⦄ _ D hL hMc hWalk {a₀v a₁v B₃ n} j hB₃
    hset σ w ↦ ?_⟩
  -- upstream's hypotheses on the sequence `D.toSeqDom`
  have hm : m₁ ≤ D.toSeqDom.mM := by
    rw [← hL] at hMc
    refine (Nat.pow_le_pow_iff_right S.one_lt_L).1 (le_trans ?_ hMc)
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos S.L_pos hR₂)
  have hBig : D.toSeqDom.L * R₂ * D.toSeqDom.L ^ m₁ ≤ D.toSeqDom.L ^ D.toSeqDom.mM := by
    change S.L * R₂ * S.L ^ m₁ ≤ S.L ^ e
    rw [hL] at hMc ⊢
    exact hMc
  obtain ⟨_, hε₀⟩ := hset.exists
  obtain ⟨_, hB₀⟩ := hε₀.exists
  -- upstream's background field at the trivial data and field
  have hCd'pos : 0 < C_d' := by linarith
  set εu := aV1' / C_d' with hεu_def
  have hεu : 0 < εu := div_pos haV1' hCd'pos
  obtain ⟨d, -, hAt⟩ := hthm D.toSeqDom hL hm hBig hB₀.twentySeven_le_R hWalk 1 1 εu hεu.le
    (le_of_eq (mul_div_cancel₀ aV1' hCd'pos.ne')) (regularData_one _ hεu.le)
    (fun _ ↦ G.carrier.one_mem) (regular_oneC _ hG _ (mul_nonneg (by linarith) hεu.le))
    (minimalField_one _ hG haV0.le) (criticalField_one _ hG)
  obtain ⟨-, -, hAtB⟩ := hAt
  -- upstream's field `Z^w`, `Z = e^{ia₀φ}`, as a function of the complex rows
  set T' := WalkLocal.retainedBaseReblock D.toSeqDom m₁ hm (WalkLocal.retained_base_cells hm)
  set φ := retainedBackgroundSolution d 1
  set Z : (LBond D.toSeqDom → Mat) → Config N (SequenceAverages.N0 D.toSeqDom) :=
    fun Y ↦ AverageHolo.moveC 1 (PairConcrete.aC T' • φ Y) with hZ
  set F : (LBond D.toSeqDom → Mat) → Config N (SequenceAverages.N0 D.toSeqDom) :=
    fun Y ↦ (Z Y).gauge (principalAdmissibleTransformation T' .mean 1
      (Z Y)) with hF
  -- it is analytic at `0`
  obtain ⟨hφ, -, -, -, hw, -⟩ := hAtB 0 (fun _ ↦ (lieCSubmodule hG).zero_mem)
    (by rw [norm_zero]; exact mul_nonneg (by linarith) hεu.le)
  have hFa : ∀ σ y, AnalyticAt ℂ (fun Y ↦ ((F Y σ y : GLN) : Mat)) 0 :=
    Config.analyticAt_gauge_apply_of_analyticAt (fun σ y ↦ AverageHolo.analyticAt_moveC_apply
      (fun _ _ ↦ analyticAt_const) hφ.fun_const_smul σ y) hw
  -- a constant `ε₁` of the regularity of the data `e^{iB}` with `B₃ ε₁ ≤ a^v_0, c₂`
  have hc₂ := regAvgSmallConst_pos G hr.pos S.L_pos
  have hδ : 0 < min aV0 (regAvgSmallConst G r S.L) / B₃ :=
    div_pos (lt_min haV0 hc₂) (by linarith)
  obtain ⟨ε₁, hε₁, hε₁I⟩ := (hset.and (Ioo_mem_nhdsGT hδ)).exists
  have hB₃ε₁ : B₃ * ε₁ ≤ min aV0 (regAvgSmallConst G r S.L) := by
    have h := hε₁I.2
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  -- the rows of `B` near `0` are in the polydisc of upstream's theorem
  have hι : ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (S.cellNum j) → LieSpace hG),
      ‖D.layerRows hG j B‖ ≤ C_d * εu := by
    have hpos : 0 < C_d * εu := mul_pos (by linarith) hεu
    filter_upwards [(D.layerRows hG j).continuous.tendsto' 0 0 (map_zero _)
      |>.eventually (Metric.closedBall_mem_nhds 0 hpos)] with B hB
    simpa using hB
  -- for real `B` near `0` the background is upstream's field, by its uniqueness
  have hcast : ∀ V : Data G S, LatticeKappa.IsGField G
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0) :=
    fun V μ x ↦ by
      rw [Config.cast_apply]
      exact stepBackground_apply_mem ..
  have hEq : ∀ᶠ B in 𝓝 0, (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v
      (Data.expLayer hG j B)).cast D.size_eq_N0 = F (D.layerRows hG j B) := by
    filter_upwards [hε₁, hι] with B hs hB
    have ha₁ := hs.le_a₁v_of_one_le hB₃
    have hreal := (hAtB _ (fun c ↦ lie_subset_lieC (lieRows_mem_lie _ c)) hB).2.2.2.2.2.2.2.2.2.1
      (fun c ↦ lieRows_mem_lie _ c)
    refine hreal.2.2.2.2.2 _ ⟨fun μ x ↦ ?_, ?_⟩ ?_ ?_ ?_
    · exact hcast _ μ x
    · exact (hs.layerData_stepBackground le_rfl (by linarith) ha₁
        (hB₃ε₁.trans (min_le_right _ _)) _).trans (toLayer_expLayer j B)
    · exact retained_regularField_mono hG _ _ (hB₃ε₁.trans (min_le_left _ _))
        (hs.regularField_stepBackground le_rfl (by linarith) ha₁ _)
    · exact hs.criticalField_stepBackground le_rfl ha₁ _
    · exact inAxialGauge_oneC_of_axialOnBlock _ _ (hs.axialOnBlock_stepBackground le_rfl
        (by linarith) ha₁ (hB₃ε₁.trans (min_le_right _ _)))
  -- the conclusion, read at the real points
  refine (((hFa σ (w.cast D.size_eq_N0)).restrictScalars (𝕜 := ℝ)).comp_of_eq
    ((D.layerRows hG j).analyticAt 0) (map_zero _)).congr ?_
  filter_upwards [hEq] with B hB
  simp only [Function.comp_apply, ← hB, Config.cast_apply_cast]

end DomainSeq

end WilsonLoop

end CoreLean
