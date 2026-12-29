module

public import CoreLean.ActionIdentity
public import CoreLean.RetainedBackgroundField
public import CoreLean.RetainedLandauBox
public import CoreLean.RetainedMinimalOrbitGauge
public import CoreLean.SeqDomExponents
public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# The background field at the trivial base — `thm:background-field`(iii), `thm:minimiser`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) parametrises the minimiser for the moved data `V_B = e^{iB} V₀` near regular
data `V₀` with minimiser `U₀`: it is `W(B) = (e^{ia₀ℋ(𝔟_B)} U₀)^{w_B}`, holomorphic in `B` on a
polydisc, and for real `B` it is the configuration of `thm:minimiser` for `V_B` in the axial
gauge.  By `thm:minimiser`(ii) the regular critical configurations of the data `V_B` form one
orbit of the gauge transformations with values in `G`, so `W(B)` is the only one in the axial
gauge.  Upstream proves the theorem on its sequences `SeqDom`
(`RetainedVariational.retained_background_field`), with that uniqueness among the configurations
regular with upstream's number `a^v_0`.

This file reads upstream's theorem at the trivial base `V₀ = 1`, `U₀ = 1`, in a form which does
not mention the construction: there are numbers `M_c`, `a^v_0 > 0` and `r > 0`, depending on `L`
and `G` only, such that on every sequence with block size `M ≥ M_c` and `R ≥ 27` there is a family
of configurations `W(Y)` of the rows `Y` on the bonds of the layers, holomorphic on the complex
rows of norm at most `r`, with `W(0) = 1`, and for real rows `Y` of norm at most `r` the field
`W(Y)` is the only configuration with the data `e^{iY}` which is regular with the constant
`a^v_0`, critical, and in the axial gauge of the mean transports relative to `1`
(`AxialCriticalField`).

## Main definitions

* `CoreLean.RetainedVariational.AxialCriticalField S hG α V U₀ W`: `W` has the data `V`, is a
  regular field with the constant `α`, is critical, and is in the axial gauge of the mean
  transports relative to `U₀`.

## Main statements

* `CoreLean.Config.analyticAt_gauge_apply_of_analyticAt`: gauge transforms of analytic families of
  configurations by analytic families of transformations are analytic.
* `CoreLean.re_action_nonneg`: the action of a gauge field has a nonnegative real part.
* `CoreLean.RetainedVariational.regularData_one`, `one_mem_dataFibre`, `criticalField_one`,
  `minimalField_one`: the trivial data and the trivial configuration in upstream's variational
  problem on the torus.
* `CoreLean.RetainedVariational.axialCriticalField_one`: the trivial configuration is a regular
  critical configuration of the trivial data in the axial gauge relative to itself.
* `CoreLean.RetainedVariational.exists_axialCriticalField_gauge`: a regular critical
  configuration has an axial representative (`lem:axial-representative`).
* `CoreLean.RetainedVariational.exists_trivialBackgroundField`: **the background field at the
  trivial base**, holomorphic in the rows, and for real rows the only regular critical
  configuration in the axial gauge with the moved data.
* `CoreLean.RetainedVariational.exists_eq_of_axialCriticalField`: two regular critical
  configurations in the axial gauge with the same moved data `e^{iY}`, `Y` real and small, are
  equal.

## Implementation notes

* **The base.**  The statement is at the trivial base `V₀ = 1`, `U₀ = 1`.  Upstream's theorem
  holds at every regular base, but it asks that `U₀` be minimal in the class of upstream's own
  number `a^v_0`, which is not among the numbers it returns; at `U₀ = 1` this holds for every
  number (`minimalField_one`).
* **The constants.**  Upstream's theorem holds on the sequences with a block size `M` above a
  threshold `L R₂ L^{m₁}`; the threshold is returned here as one number `M_c`.  Its constant `r` is
  `C_d ε` at a fixed admissible `ε`.
* **The sequences.**  Upstream's theorem asks `10 M < L^{m_𝕋}`, which the Core's `def:sequence`
  does not state.  It is applied here to the sequence reblocked with a fixed block size
  `M'' = L^{m''}` above its threshold (`WalkLocal.retainedBaseReblock`), for which
  `10 M'' < L^{m_𝕋}` follows from `L^{m''+3} ≤ M` (`SeqDom.ten_mul_pow_lt_pow_mT`), and whose
  separation `R L^{m_M - m''}` is at least `R`.  The data fibres, regular, critical and axial fields
  of a reblocked sequence are those of the sequence itself by definition, so the conclusion is read
  on the given sequence.

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `def:minimal`,
  `def:axial-gauge`, `lem:axial-representative`, `lem:action`(i).
-/

@[expose] public section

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

/-! ### The regular critical configurations in the axial gauge -/

/-- **A regular critical configuration of the data `V` in the axial gauge relative to `U₀`** (Core
`def:minimal`, `def:axial-gauge`, `thm:minimiser`(ii): the configuration of the minimal orbit in
the axial gauge, `lem:axial-representative`): `W` takes its values in `G` and has the data `V` on
the bonds of the layers (`DataFibre`), it is a regular field with the constant `α`
(`RegularField`), it is critical (`CriticalField`), and the mean transports of its averages from
the parents agree with those of `U₀` on the determining blocks (`InAxialGauge`).  At the trivial
base `U₀ = 1` these transports are trivial. -/
structure AxialCriticalField (S : SeqDom) (hG : G.LieInput) (α : ℝ) (V : LBond S → GLN)
    (U₀ W : Config N (SequenceAverages.N0 S)) : Prop where
  mem_dataFibre : W ∈ DataFibre S G V
  regularField : RegularField S hG W α
  criticalField : CriticalField S hG W
  inAxialGauge : InAxialGauge S .mean U₀ W

omit [NeZero N] in
/-- `AxialCriticalField` is monotone in the constant of the regularity. -/
theorem AxialCriticalField.mono {S : SeqDom} {hG : G.LieInput} {α β : ℝ} {V : LBond S → GLN}
    {U₀ W : Config N (SequenceAverages.N0 S)} (h : AxialCriticalField S hG α V U₀ W)
    (hαβ : α ≤ β) : AxialCriticalField S hG β V U₀ W :=
  ⟨h.mem_dataFibre, retained_regularField_mono hG S W hαβ h.regularField, h.criticalField,
    h.inAxialGauge⟩

omit [NeZero N] in
/-- **The trivial configuration is a regular critical configuration of the trivial data in the
axial gauge relative to itself**, for every constant `α ≥ 0` (`one_mem_dataFibre`,
`regular_oneC`, `criticalField_one`). -/
theorem axialCriticalField_one (S : SeqDom) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) :
    AxialCriticalField S hG α 1 RelativeAverage.oneC 1 :=
  ⟨one_mem_dataFibre S, regular_oneC S hG α hα, criticalField_one S hG,
    fun _ _ _ _ _ _ ↦ rfl⟩

/-- **The axial representative of a regular critical configuration** (Core
`lem:axial-representative`, with the criticality of the gauge transforms): on a sequence with
`L ≤ R M` whose regular fields with the constant `α` have axial charts and keep their criticality
under the gauge transformations with values in `G` (`RetainedMinimalOrbitGaugeAt`, upstream's
`retained_minimal_orbit_gauge_chart`), every regular critical configuration `W` of the data `V`
has a transform `W^g` by a gauge transformation with values in `G` which is a regular critical
configuration of the data `V` in the axial gauge relative to any regular `U₀` (upstream's
`minimal_orbit_axial`). -/
theorem exists_axialCriticalField_gauge (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    {S : SeqDom} {α : ℝ} (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hChart : RetainedMinimalOrbitGaugeAt hG S α) {V : LBond S → GLN}
    {U₀ W : Config N (SequenceAverages.N0 S)} (hU₀ : RegularField S hG U₀ α)
    (hWF : W ∈ DataFibre S G V) (hWR : RegularField S hG W α) (hWC : CriticalField S hG W) :
    ∃ g : Site (SequenceAverages.N0 S) → GLN, (∀ x, g x ∈ G.carrier) ∧
      AxialCriticalField S hG α V U₀ (W.gauge g) := by
  obtain ⟨g, hAx, hgF, hgR⟩ := minimal_orbit_axial hG hComplex hRM hChart hU₀ hWR hWF
  exact ⟨g, hAx.1, hgF, hgR, hChart.critical _ hWR hWC g hAx.1, hAx.2.2⟩

/-! ### The background field at the trivial base -/

/-- **The background field at the trivial base** (Core, `thm:background-field`(iii) at `V₀ = 1`,
`U₀ = 1`, with `thm:minimiser`(ii) and `lem:axial-representative`): for a closed connected group
and every `L` there are numbers `M_c`, `a^v_0 > 0` and `r > 0` such that on every sequence with
`L`, block size `M = L^{m_M} ≥ M_c` and `R ≥ 27` there is a family `W(Y)` of configurations of the
rows `Y` on the bonds of the layers with

* `W` holomorphic at every row `Y` with values in `𝔤^c` and `‖Y‖ ≤ r` (on the positive bonds);
* `W(0) = 1` (the Core's `ℋ(0) = 0`, `w_0 = id`);
* for every row `Y` with values in `𝔤` and `‖Y‖ ≤ r`, `W(Y)` is a regular critical configuration
  of the moved data `e^{iY}` (`retainedBackgroundMovedData 1 Y`) in the axial gauge relative to
  `1`, with the constant `a^v_0` (`AxialCriticalField`), and it is the only one.

This is upstream's `retained_background_field` at the trivial data and field
(`regularData_one`, `minimalField_one`, `criticalField_one`), at a fixed admissible constant `ε`
of the data, on the sequence reblocked with a fixed block size (see the implementation notes):
`W(Y) = (e^{ia₀φ(Y)})^{w(Y)}` with `φ` and `w` holomorphic; `W(0) = 1` by the uniqueness
(`axialCriticalField_one`). -/
theorem exists_trivialBackgroundField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 r : ℝ), 0 < aV0 ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      27 ≤ S.R →
      ∃ W : (LBond S → Mat) → Config N (SequenceAverages.N0 S),
        (∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lieC) → ‖Y‖ ≤ r →
          ∀ σ x, AnalyticAt ℂ (fun Y' ↦ ((W Y' σ x : GLN) : Mat)) Y) ∧ W 0 = 1 ∧
        ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
          AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC
              (W Y) ∧
            ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
              RelativeAverage.oneC W' → W' = W Y := by
  -- the constants of upstream's theorem depend on `L` only, through a sequence with `L`
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨0, 1, 1, one_pos, one_pos, fun S hL ↦ absurd ⟨S, hL⟩ hT⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m₁, R₂, aV0, aV1, B₃', Cpf, a₄, B_H, C₆, a₅, B₅, haV0, -, hB₃', -, C_d, C_d', Ccf, B₆,
      B₆', aV1', δ₂, hCd, hCd', -, -, -, haV1', -, -, -, hR₂, hthm⟩ :=
    retained_background_field T hG hGc hconn (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num)
      one_pos
  -- a fixed admissible constant `ε` of the trivial data
  have hCd'pos : 0 < C_d' := by linarith
  set ε := aV1' / C_d'
  have hε : 0 < ε := div_pos haV1' hCd'pos
  -- a fixed block size `L^{m''}` above upstream's threshold `L R₂ L^{m₁}`
  have hL1 : 1 < T.L := by have := T.three_le_L; omega
  set m'' := m₁ + 1 + R₂
  have hthr : T.L * R₂ * T.L ^ m₁ ≤ T.L ^ m'' := by
    have h := (Nat.lt_pow_self hL1 : R₂ < T.L ^ R₂).le
    calc T.L * R₂ * T.L ^ m₁ = T.L ^ (m₁ + 1) * R₂ := by ring
      _ ≤ T.L ^ (m₁ + 1) * T.L ^ R₂ := Nat.mul_le_mul_left _ h
      _ = T.L ^ m'' := by rw [← pow_add]
  refine ⟨T.L ^ (m'' + 3), aV0, C_d * ε, haV0, mul_pos (by linarith) hε,
    fun S hL hMc hR ↦ ?_⟩
  have hm'' : m'' ≤ S.mM := by
    rw [hL] at hMc
    have := (Nat.pow_le_pow_iff_right hL1).1 hMc
    omega
  -- upstream's theorem on the sequence reblocked with the block size `L^{m''}`
  set S'' := WalkLocal.retainedBaseReblock S m'' hm'' (WalkLocal.retained_base_cells hm'')
  have hR'' : 27 ≤ S''.R :=
    hR.trans (Nat.le_mul_of_pos_right _ (pow_pos (by rw [hL]; omega) _))
  have hWalk : 10 * S''.L ^ S''.mM < S''.L ^ S''.mT :=
    S.ten_mul_pow_lt_pow_mT (by rw [hL]; rwa [hL] at hMc)
  have hm₁ : m₁ ≤ m'' := by omega
  obtain ⟨d, -, hAt⟩ := hthm S'' hL hm₁ (by change S.L * R₂ * S.L ^ m₁ ≤ S.L ^ m''; rwa [hL])
    hR'' hWalk 1 1 ε hε.le
    (le_of_eq (mul_div_cancel₀ aV1' hCd'pos.ne')) (regularData_one _ hε.le)
    (fun _ ↦ G.carrier.one_mem) (regular_oneC _ hG _ (mul_nonneg (by linarith) hε.le))
    (minimalField_one _ hG haV0.le) (criticalField_one _ hG)
  obtain ⟨-, -, hAtY⟩ := hAt
  -- the field `Z^w`, `Z = e^{ia₀φ}`, as a function of the rows
  set T' := WalkLocal.retainedBaseReblock S'' m₁ hm₁ (WalkLocal.retained_base_cells hm₁)
  set φ := retainedBackgroundSolution d 1
  set Z : (LBond S → Mat) → Config N (SequenceAverages.N0 S) :=
    fun Y ↦ AverageHolo.moveC 1 (PairConcrete.aC T' • φ Y)
  set W : (LBond S → Mat) → Config N (SequenceAverages.N0 S) :=
    fun Y ↦ (Z Y).gauge (principalAdmissibleTransformation T' .mean 1 (Z Y))
  have hAxW : ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ C_d * ε →
      AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC (W Y) ∧
        ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
          RelativeAverage.oneC W' → W' = W Y := by
    intro Y hY hYr
    have hreal := (hAtY Y (fun c ↦ GaugeGroup.lie_subset_lieC (hY c)) hYr).2.2.2.2.2.2.2.2.2.1 hY
    obtain ⟨-, -, -, hmin, hcrit, huniq⟩ := hreal
    have hax := (hAtY Y (fun c ↦ GaugeGroup.lie_subset_lieC (hY c)) hYr).2.2.2.2.2.2.2.1
    exact ⟨⟨hmin.1, hmin.2.1, hcrit, hax⟩, fun W' hW' ↦ huniq W' hW'.mem_dataFibre
      hW'.regularField hW'.criticalField hW'.inAxialGauge⟩
  refine ⟨W, ?_, ?_, hAxW⟩
  · intro Y hY hYr
    obtain ⟨hφ, -, -, -, hw, -⟩ := hAtY Y hY hYr
    exact Config.analyticAt_gauge_apply_of_analyticAt (fun σ x ↦
      AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) hφ.fun_const_smul σ x) hw
  · -- `W(0) = 1`: the trivial configuration has the four properties at `Y = 0`
    have h0 : retainedBackgroundMovedData (1 : LBond S → GLN) 0 = 1 := by
      funext c
      simp [retainedBackgroundMovedData]
    have h := (hAxW 0 (fun _ ↦ G.zero_mem_lie) (by rw [norm_zero]; positivity)).2 1
    rw [h0] at h
    exact (h (axialCriticalField_one S hG haV0.le)).symm

/-- **The regular critical configuration of the data `e^{iY}` in the axial gauge is unique**
(Core, `thm:minimiser`(ii) with `lem:axial-representative`, near the trivial data): for a closed
connected group and every `L` there are numbers `M_c`, `a^v_0 > 0` and `r > 0` such that on every
sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`, two regular critical configurations in the
axial gauge relative to `1` with the constant `a^v_0` and the moved data `e^{iY}`, for a row `Y`
with values in `𝔤` and `‖Y‖ ≤ r`, are equal (`exists_trivialBackgroundField`). -/
theorem exists_eq_of_axialCriticalField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 r : ℝ), 0 < aV0 ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      27 ≤ S.R → ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
        ∀ W W' : Config N (SequenceAverages.N0 S),
          AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC W →
          AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC W' →
            W = W' := by
  obtain ⟨Mc, aV0, r, haV0, hr, h⟩ := exists_trivialBackgroundField hG hGc hconn L
  refine ⟨Mc, aV0, r, haV0, hr, fun S hL hMc hR Y hY hYr W W' hW hW' ↦ ?_⟩
  obtain ⟨F, -, -, hF⟩ := h S hL hMc hR
  exact ((hF Y hY hYr).2 W hW).trans ((hF Y hY hYr).2 W' hW').symm

end RetainedVariational

end CoreLean
