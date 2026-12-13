import CoreLean.RetainedDivergenceFixedFieldNorm
import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# The Landau-gauge background field at the trivial base — `thm:background-field`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`, `eq:moved-minimiser`)
writes the minimiser of the moved data `e^{iY}` near the trivial data as
`W(Y) = (e^{ia₀𝓗(𝔟_Y)})^{w_Y}`: the configuration `U(Y) = e^{ia₀𝓗(𝔟_Y)}` is in the Landau gauge
(`thm:background-field`(ii), `R D^* 𝓗 = 0`), critical, with the relative average `X(𝓗) = 𝔟_Y`, the
constraint of the data; and `w_Y` takes its values in `G` for real `Y`.  The Supplement reads its
polarisations at `U(τ) = e^{ia₀𝓗_k(τB)}` (`S-sec:symbols`, the paragraph before `S-lem:top-taylor`),
which, unlike the minimiser in the axial gauge, commutes with the translations of the lattice
(`S-lem:top-taylor`(i)).

This file reads upstream's `RetainedVariational.retained_background_field` at the trivial base for
this Landau-gauge configuration, as `Core/TrivialBackgroundField.lean` reads it for the axial
minimiser, and makes it a definite object.

## Main definitions

* `CoreLean.RetainedVariational.LandauCriticalField S hG Y A`: the form `A` takes its values in `𝔤`,
  is in the Landau gauge relative to `1`, `e^{ia₀A}` is critical, and the relative average of `A`
  is the constraint `𝔟_Y` of the moved data `e^{iY}`.
* `CoreLean.RetainedVariational.IsTrivialLandauFamily S hG φ`: `φ` is holomorphic at `0`,
  `φ(0) = 0`, and `φ(Y)` is a Landau critical field of the data `e^{iY}` for the real rows `Y` near
  `0`.
* `CoreLean.RetainedVariational.trivialLandauField S hG`: a trivial Landau family, chosen;
  `trivialLandauConfig S hG Y = e^{ia₀ 𝓗(Y)}` its configuration.

## Main statements

* `CoreLean.RetainedVariational.landauFieldNorm_zero`, `setOf_landauFieldNorm_lt_mem_nhds`: the
  field norm of upstream's Landau theorems vanishes at `0` and its sublevel sets are neighbourhoods
  of `0`.
* `CoreLean.RetainedVariational.exists_pos_retainedBackgroundFieldTheorem`: upstream's
  `retained_background_field` with the radius `a₅` of its critical configurations positive
  (upstream's proof has it, its statement does not export it).
* `CoreLean.RetainedVariational.landauCriticalField_retainedBaseReblock_iff`: the Landau critical
  fields of a reblocked sequence are those of the sequence.
* `CoreLean.RetainedVariational.landauCriticalField_retainedBackgroundSolution`,
  `eq_retainedBackgroundSolution_of_landauCriticalField`: upstream's background solution is a
  Landau critical field of the data `e^{iY}`, and the only one in a ball (Core `thm:critical`(i),
  (ii)).
* `CoreLean.RetainedVariational.exists_trivialLandauField`: **the Landau-gauge background field at
  the trivial base**: holomorphic, a Landau critical field of the data `e^{iY}` for real `Y`, the
  only one near `0`, and `e^{ia₀φ(Y)}` is a `G`-valued gauge transform of the unique regular
  critical configuration of the data `e^{iY}` in the axial gauge.
* `CoreLean.RetainedVariational.exists_trivialLandauField_spec`: the chosen family
  `trivialLandauField` has these properties near `0`, and every trivial Landau family agrees with it
  near `0` on the real rows: **the definition does not depend on the choice**.

## Implementation notes

* **The choice.**  `trivialLandauField` is chosen among the trivial Landau families, which are
  required to be Landau critical fields only for the real rows near `0`.  Upstream's uniqueness of
  the Landau critical solution (the second clause of `RetainedCriticalConfigurationsConclusion`)
  makes any two of them agree on the real rows near `0`, which is all that the polarisations read.
* **The constraint.**  The relative average `X(A) = Q A + 𝖢(A)` is upstream's `relativeAverage`,
  which is its linearising constraint on the layer bonds of the torus; the constraint of the data is
  upstream's principal constraint `retainedBackgroundConstraint 1 Y`.  It lies in `𝔤` for real `Y`
  (`retained_nearby_critical_data_chart`), which is what upstream's first clause needs to give
  `X(φ(Y)) = 𝔟_Y`.
* **The sequences.**  As in `Core/TrivialBackgroundField.lean`, upstream's theorem is applied on the
  sequence reblocked with a fixed block size, which removes its hypothesis `10 M < L^{m_𝕋}`.
* **The radius `a₅`.**  The relative average and the uniqueness come from the two clauses of
  upstream's `RetainedCriticalConfigurationsConclusion`, which say something only if their radius
  `a₅` is positive.  Upstream's `retained_background_field` does not export `0 < a₅`, although its
  proof has it; `exists_pos_retainedBackgroundFieldTheorem` states the theorem with it.

## References

* Core, `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `thm:landau-gauge`,
  `thm:minimiser`(ii), `def:axial-gauge`.
* Supplement, `S-sec:symbols`, `S-lem:top-taylor`, `S-lem:level-lift`(i).
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The field norm of the Landau theorems -/

/-- The field norm of upstream's Landau theorems vanishes at `0`. -/
@[simp]
theorem landauFieldNorm_zero {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) : landauFieldNorm V w 0 = 0 := by
  refine le_antisymm ?_ (landauFieldNorm_nonneg V w hw 0)
  simpa using landauFieldNorm_smul_le V w 0 0

/-- **The sublevel sets of the unweighted field norm are neighbourhoods of `0`**: the norm is
continuous (`landauFieldNorm_one_continuous`) and vanishes at `0`. -/
theorem setOf_landauFieldNorm_lt_mem_nhds {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    {a : ℝ} (ha : 0 < a) :
    {A : Form1 N (SequenceAverages.N0 S) | landauFieldNorm V (fun _ ↦ 1) A < a} ∈ 𝓝 0 :=
  (landauFieldNorm_one_continuous V).continuousAt.preimage_mem_nhds
    (by rw [landauFieldNorm_zero V _ fun _ ↦ zero_le_one]; exact Iio_mem_nhds ha)

/-! ### Landau critical fields -/

/-- **A Landau critical field of the data `e^{iY}` at the trivial base** (Core,
`thm:background-field`(ii) with `thm:landau-gauge`: the form `𝓗(𝔟_Y)` of
`U(Y) = e^{ia₀𝓗(𝔟_Y)}`): the form `A` takes its values in `𝔤`, it is in the Landau gauge relative to
`1` (`InLandauGauge`, `R D^* A = 0`), the configuration `e^{ia₀A}` is critical, and the relative
average `X(A) = QA + 𝖢(A)` of `A` (`relativeAverage`) is the constraint `𝔟_Y` of the moved data
`e^{iY}` (`retainedBackgroundConstraint`). -/
structure LandauCriticalField (S : SeqDom) (hG : G.LieInput) (Y : LBond S → Mat)
    (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  mem_lie : ∀ μ x, A μ x ∈ G.lie
  inLandauGauge : InLandauGauge S hG Set.univ RelativeAverage.oneC A
  criticalField : CriticalField S hG (AverageHolo.moveC RelativeAverage.oneC (aC S • A))
  relativeAverage_eq : relativeAverage S RelativeAverage.oneC A = retainedBackgroundConstraint 1 Y

/-- **Upstream's background-field theorem with a positive radius of its critical configurations**
(Core `thm:background-field`, with the radius of `thm:critical`): upstream's
`retained_background_field`, with the radius `a₅` of the clauses of
`RetainedCriticalConfigurationsConclusion` positive.

The statement is true: upstream's proof of `retained_background_field` has `ha₅ : 0 < a₅`, from
`retained_background_common_starting_chart` (`RetainedNearbyCriticalUniform.lean`), whose `a₅` it
uses, but its statement does not export it.  Without it the two clauses of the critical
configurations, the relative average `X(𝓗(b)) = b` and the uniqueness of the Landau critical
solution, may be vacuous.  Exporting `0 < a₅ ∧` in the statement of `retained_background_field`
closes this proof. -/
theorem exists_pos_retainedBackgroundFieldTheorem (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {βd δMax : ℝ}
    (hβd : 0 < βd) (hβd' : βd < 1) (hδMax : 0 < δMax) :
    ∃ (m₁ R₂ : ℕ) (aV0 aV1 B₃ Cpf a₄ B_H C₆ a₅ B₅ : ℝ),
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < a₅ ∧
      RetainedBackgroundFieldTheorem hG T.L m₁ R₂ aV0 aV1 B₃ Cpf a₄ B_H C₆ a₅ B₅ βd δMax := by
  sorry

/-- **The Landau critical fields of a reblocked sequence are those of the sequence**: the Landau
gauge, the criticality, the relative average and the constraint read the block size and the
separation of the sequence not at all. -/
theorem landauCriticalField_retainedBaseReblock_iff {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {hG : G.LieInput} {Y : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} :
    LandauCriticalField (retainedBaseReblock S m hm hC) hG Y A ↔ LandauCriticalField S hG Y A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

omit [NeZero N] in
/-- **The layer norm of the constraint `𝔟_Y` is at most `C‖Y‖`** (Core `thm:background-field`(i),
the bound of the constraint of the moved data `e^{iY}V₀`): the unweighted layer norm
`retainedLinearisingLayerNorm` of the principal constraint, which the radius of
`RetainedCriticalConfigurationsConclusion` bounds, from the constraint chart
`RetainedBackgroundConstraintAt`.  It parallels upstream's `retained_background_nearby_layer_norm`,
which bounds the layer norm of the layer data instead. -/
theorem retainedLinearisingLayerNorm_retainedBackgroundConstraint_le {S : SeqDom}
    {V₀ : LBond S → GLN} {r Ccf : ℝ} (hCcf : 0 ≤ Ccf)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf) {Y : LBond S → Mat} (hY : ‖Y‖ ≤ r) :
    retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
        (fun c ↦ retainedBackgroundConstraint V₀ Y c.val) ≤ Ccf * ‖Y‖ := by
  refine Real.sSup_le ?_ (mul_nonneg hCcf (norm_nonneg Y))
  rintro z ⟨c, rfl⟩
  simpa [retainedAverageLayerWeight] using (hChart.2.1 Y hY).2.2 c.val

/-- **Upstream's background solution is a Landau critical field of the data `e^{iY}`** (Core,
`thm:background-field`(ii) from `thm:critical`(i)): if the constraint `𝔟_Y` of the moved data lies
in `𝔤` and its layer norm is at most the radius `a₅` of the critical configurations, the first
clause of `RetainedCriticalConfigurationsConclusion` at `𝔟_Y` says that `𝓗(𝔟_Y)` takes its values
in `𝔤`, is in the Landau gauge, is critical, and has the relative average `𝔟_Y`. -/
theorem landauCriticalField_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG (1 : Config N (SequenceAverages.N0 T)) α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {Y : LBond T → Mat}
    (hb : ∀ c, retainedBackgroundConstraint 1 Y c ∈ G.lie)
    (hnb : retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
      (fun c ↦ retainedBackgroundConstraint (1 : LBond T → GLN) Y c.val) ≤ a₅) :
    LandauCriticalField T hG Y (retainedBackgroundSolution d 1 Y) := by
  obtain ⟨-, hLie, hR, hX, hcrit, -⟩ := hd.1 _ (fun c ↦ hb c.val) hnb
  exact ⟨hLie, hR, hcrit, funext fun c ↦ congrFun hX ⟨c, Set.mem_univ _, Set.mem_univ _⟩⟩

/-- **The Landau critical field of the data `e^{iY}` is unique in a ball** (Core,
`thm:critical`(ii)): a Landau critical field of the data `e^{iY}` whose field norm is at most the
radius `a₅` of the critical configurations is upstream's background solution `𝓗(𝔟_Y)`, by the
second clause of `RetainedCriticalConfigurationsConclusion`. -/
theorem eq_retainedBackgroundSolution_of_landauCriticalField {T : SeqDom} {hG : G.LieInput}
    {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG (1 : Config N (SequenceAverages.N0 T)) α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {Y : LBond T → Mat}
    {A : Form1 N (SequenceAverages.N0 T)} (hA : LandauCriticalField T hG Y A)
    (hAn : landauFieldNorm 1 (fun _ ↦ 1) A ≤ a₅) :
    A = retainedBackgroundSolution d 1 Y := by
  have h := hd.2.1 A hA.mem_lie hA.inLandauGauge hAn hA.criticalField
  rwa [show retainedLinearisingConstraint Set.univ 1 A =
    fun c ↦ retainedBackgroundConstraint (1 : LBond T → GLN) Y c.val from
      funext fun c ↦ congrFun hA.relativeAverage_eq c.val] at h

/-- **The Landau-gauge background field at the trivial base** (Core, `thm:background-field`(ii),
(iii) at `V₀ = 1`, `U₀ = 1`, with `thm:minimiser`(ii)): for a closed connected group and every `L`
there are numbers `M_c`, `a^v_0 > 0` and `r > 0` such that on every sequence with `L`, block size
`M = L^{m_M} ≥ M_c` and `R ≥ 27` there is a family `φ(Y)` of forms of the rows `Y` with

* `φ` holomorphic at every row `Y` with values in `𝔤^c` and `‖Y‖ ≤ r`, and `φ(0) = 0`;
* for every row `Y` with values in `𝔤` and `‖Y‖ ≤ r`, `φ(Y)` is a Landau critical field of the data
  `e^{iY}` (`LandauCriticalField`), and `e^{ia₀φ(Y)}` has a transform by a gauge transformation with
  values in `G` which is the only regular critical configuration of the data `e^{iY}` in the axial
  gauge relative to `1` with the constant `a^v_0`;
* in a neighbourhood of `0`, `φ(Y)` is the only Landau critical field of the data `e^{iY}`, for
  every such `Y`.

The neighbourhood of the uniqueness depends on the sequence: it is a ball of the field norm of
the reblocked sequence, not the ball `‖A‖_{∞,*} ≤ a₅`, uniform in the sequence, of Core
`thm:critical`(ii).  It is used only to show that the chosen family `trivialLandauField` does not
depend on the choice (`exists_trivialLandauField_spec`), for which any neighbourhood suffices.

This is upstream's `retained_background_field` at the trivial data and field, on the sequence
reblocked with a fixed block size, as in `exists_trivialBackgroundField`: `φ = 𝓗(𝔟_Y)` is
upstream's `retainedBackgroundSolution`.  The relative average `X(φ(Y)) = 𝔟_Y` and the uniqueness
are the two clauses of upstream's `RetainedCriticalConfigurationsConclusion`, the first applying
since `𝔟_Y` lies in `𝔤` (`retained_nearby_critical_data_chart`) and is small
(`retainedLinearisingLayerNorm_retainedBackgroundConstraint_le`). -/
theorem exists_trivialLandauField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 r : ℝ), 0 < aV0 ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      27 ≤ S.R →
      ∃ φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S),
        (∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lieC) → ‖Y‖ ≤ r → AnalyticAt ℂ φ Y) ∧ φ 0 = 0 ∧
        (∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
          LandauCriticalField S hG Y (φ Y) ∧
          ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
            AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC
              ((AverageHolo.moveC RelativeAverage.oneC (aC S • φ Y)).gauge w) ∧
            ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
              RelativeAverage.oneC W' →
                W' = (AverageHolo.moveC RelativeAverage.oneC (aC S • φ Y)).gauge w) ∧
        ∃ 𝒰 ∈ 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ Y : LBond S → Mat,
          (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r → ∀ A ∈ 𝒰, LandauCriticalField S hG Y A → A = φ Y := by
  -- the constants of upstream's theorem depend on `L` only, through a sequence with `L`
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨0, 1, 1, one_pos, one_pos, fun S hL ↦ absurd ⟨S, hL⟩ hT⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m₁, R₂, aV0, aV1, B₃', Cpf, a₄, B_H, C₆, a₅, B₅, haV0, -, hB₃', ha₅, C_d, C_d', Ccf, B₆,
      B₆', aV1', δ₂, hCd, hCd', hCcf, -, -, haV1', -, -, -, hR₂, hthm⟩ :=
    exists_pos_retainedBackgroundFieldTheorem T hG hGc hconn (βd := 1 / 2) (δMax := 1)
      (by norm_num) (by norm_num) one_pos
  have hL3 := T.three_le_L
  obtain ⟨cRef, rData, hcRef, hrData, hData⟩ :=
    retained_nearby_critical_data_chart hG hGc (SequenceAverages.hS T) (by
      change 1 ≤ (T.L - 1) / 2; omega)
  -- a fixed admissible constant `ε` of the trivial data
  have hCd'pos : 0 < C_d' := by linarith
  set ε := aV1' / C_d'
  have hε : 0 < ε := div_pos haV1' hCd'pos
  -- the radius: inside the domain of the background field, of the data chart, and of the clauses
  -- of the critical configurations
  set r := min (C_d * ε) (min (a₅ / Ccf) (rData / Ccf))
  have hr : 0 < r :=
    lt_min (mul_pos (by linarith) hε) (lt_min (div_pos ha₅ hCcf) (div_pos hrData hCcf))
  have hrd : r ≤ C_d * ε := min_le_left _ _
  have hra : Ccf * r ≤ a₅ := by
    rw [mul_comm, ← le_div_iff₀ hCcf]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrr : Ccf * r ≤ rData := by
    rw [mul_comm, ← le_div_iff₀ hCcf]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- a fixed block size `L^{m''}` above upstream's threshold `L R₂ L^{m₁}`
  have hL1 : 1 < T.L := by omega
  set m'' := m₁ + 1 + R₂
  have hthr : T.L * R₂ * T.L ^ m₁ ≤ T.L ^ m'' := by
    have h := (Nat.lt_pow_self hL1 : R₂ < T.L ^ R₂).le
    calc T.L * R₂ * T.L ^ m₁ = T.L ^ (m₁ + 1) * R₂ := by ring
      _ ≤ T.L ^ (m₁ + 1) * T.L ^ R₂ := Nat.mul_le_mul_left _ h
      _ = T.L ^ m'' := by rw [← pow_add]
  refine ⟨T.L ^ (m'' + 3), aV0, r, haV0, hr, fun S hL hMc hR ↦ ?_⟩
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
  obtain ⟨d, hConcl, hAt⟩ := hthm S'' hL hm₁
    (by change S.L * R₂ * S.L ^ m₁ ≤ S.L ^ m''; rwa [hL])
    hR'' hWalk 1 1 ε hε.le
    (le_of_eq (mul_div_cancel₀ aV1' hCd'pos.ne')) (regularData_one _ hε.le)
    (fun _ ↦ G.carrier.one_mem) (regular_oneC _ hG _ (mul_nonneg (by linarith) hε.le))
    (minimalField_one _ hG haV0.le) (criticalField_one _ hG)
  obtain ⟨hChart, hφ0, hAtY⟩ := hAt
  set φ := retainedBackgroundSolution d 1
  -- the constraint `𝔟_Y` lies in `𝔤` and is small, by the data chart on the sequence `S''`
  have hRM'' : 2 * S''.L ≤ S''.R * S''.L ^ S''.mM := by
    have : S.L ≤ S.L ^ m'' := Nat.le_self_pow (by omega) _
    change 2 * S.L ≤ S''.R * S.L ^ m''
    nlinarith
  have hSize := nearby_level_size S'' (by change 2 ≤ m''; omega) hWalk
  have hb : ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
      ∀ c, retainedBackgroundConstraint (1 : LBond S → GLN) Y c ∈ G.lie := by
    intro Y hY hYr
    have hV : ∀ c, retainedBackgroundMovedData (1 : LBond S → GLN) Y c ∈ G.carrier :=
      fun c ↦ G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hY c)) G.carrier.one_mem
    have hN := (retained_background_nearby_layer_norm (S := S'') 1 hCcf.le hChart Y
      (hYr.trans hrd)).trans ((mul_le_mul_of_nonneg_left hYr hCcf.le).trans hrr)
    obtain ⟨hEq, -, hLie⟩ := hData S'' (by change (S.L - 1) / 2 = (T.L - 1) / 2; rw [hL]) hSize
      hRM'' 1 0 le_rfl hcRef.le (regular_oneC S'' hG 0 le_rfl) _ hV
      (by rw [layerData_one]; exact (hChart.2.1 Y (hYr.trans hrd)).1.1)
      (by rw [layerData_one]; exact hN)
    rw [layerData_one] at hEq hLie
    intro c
    change principalConstraintField S'' _ 1 c ∈ G.lie
    rw [congrFun hEq c]
    exact hLie c
  have hreal : ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
      LandauCriticalField S hG Y (φ Y) := fun Y hY hYr ↦
    (landauCriticalField_retainedBaseReblock_iff _ _).1
      ((landauCriticalField_retainedBaseReblock_iff _ _).1
        (landauCriticalField_retainedBackgroundSolution hConcl (hb Y hY hYr)
          ((retainedLinearisingLayerNorm_retainedBackgroundConstraint_le hCcf.le hChart
            (hYr.trans hrd)).trans ((mul_le_mul_of_nonneg_left hYr hCcf.le).trans hra))))
  refine ⟨φ, fun Y hY hYr ↦ (hAtY Y hY (hYr.trans hrd)).1, hφ0,
    fun Y hY hYr ↦ ⟨hreal Y hY hYr, ?_⟩, {A | landauFieldNorm (S := WalkLocal.retainedBaseReblock
      S'' m₁ hm₁ (WalkLocal.retained_base_cells hm₁)) 1 (fun _ ↦ 1) A < a₅},
    setOf_landauFieldNorm_lt_mem_nhds _ ha₅, fun Y hY hYr A hAU hA ↦
      eq_retainedBackgroundSolution_of_landauCriticalField hConcl
        ((landauCriticalField_retainedBaseReblock_iff _ _).2
          ((landauCriticalField_retainedBaseReblock_iff _ _).2 hA)) hAU.le⟩
  -- the axial representative, from the background field
  obtain ⟨-, -, -, -, -, -, -, hax, -, hrealY, -⟩ :=
    hAtY Y (fun c ↦ GaugeGroup.lie_subset_lieC (hY c)) (hYr.trans hrd)
  obtain ⟨hw, -, -, hmin, hcrit, huniq⟩ := hrealY hY
  exact ⟨_, hw, ⟨hmin.1, hmin.2.1, hcrit, hax⟩, fun W' hW' ↦ huniq W' hW'.mem_dataFibre
    hW'.regularField hW'.criticalField hW'.inAxialGauge⟩

/-! ### The chosen Landau family -/

/-- **A trivial Landau family** on a sequence (Core, `thm:background-field`(ii) at `V₀ = 1`,
`U₀ = 1`): a family `φ` of forms of the rows on the bonds of the layers, holomorphic at `0`, with
`φ(0) = 0`, such that for the real rows `Y` near `0` the form `φ(Y)` is a Landau critical field of
the data `e^{iY}` (`LandauCriticalField`).  Upstream's background solution is one
(`exists_trivialLandauField`), and any two agree on the real rows near `0`
(`exists_trivialLandauField_spec`). -/
def IsTrivialLandauFamily (S : SeqDom) (hG : G.LieInput)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
    ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) → LandauCriticalField S hG Y (φ Y)

open scoped Classical in
/-- **The Landau-gauge background field at the trivial base** `Y ↦ 𝓗(𝔟_Y)` (Core,
`thm:background-field`(ii), `eq:moved-minimiser`): a trivial Landau family of the sequence
(`IsTrivialLandauFamily`), chosen; `0` on the sequences which have none.  On the sequences with a
large block size it is a trivial Landau family, and on the real rows near `0` it does not depend on
the choice (`exists_trivialLandauField_spec`). -/
def trivialLandauField (S : SeqDom) (hG : G.LieInput) :
    (LBond S → Mat) → Form1 N (SequenceAverages.N0 S) :=
  if h : ∃ φ, IsTrivialLandauFamily S hG φ then h.choose else 0

/-- **The configuration in the Landau gauge** `U(Y) = e^{ia₀𝓗(𝔟_Y)}` of the data `e^{iY}` at the
trivial base (Core, `eq:moved-minimiser` at `U₀ = 1`; the configuration `U(τ)` of the Supplement,
`S-sec:symbols`, before `S-lem:top-taylor`). -/
def trivialLandauConfig (S : SeqDom) (hG : G.LieInput) (Y : LBond S → Mat) :
    Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC RelativeAverage.oneC (aC S • trivialLandauField S hG Y)

/-- **The chosen Landau family** (Core, `thm:background-field`(ii), (iii) at `V₀ = 1`, `U₀ = 1`):
for a closed connected group and every `L` there are a block size `M_c` and a number `a^v_0 > 0`
such that on every sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`

* `trivialLandauField` is a trivial Landau family;
* every trivial Landau family agrees with it on the real rows near `0`, so that it does not depend
  on the choice there;
* for the real rows `Y` near `0`, `U(Y) = e^{ia₀𝓗(𝔟_Y)}` (`trivialLandauConfig`) has a transform
  by a gauge transformation with values in `G` which is the only regular critical configuration of
  the data `e^{iY}` in the axial gauge relative to `1` with the constant `a^v_0`.

The uniqueness is that of the Landau critical solution in a ball (`exists_trivialLandauField`): a
trivial Landau family is continuous at `0`, so its values lie in the ball near `0`. -/
theorem exists_trivialLandauField_spec (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 : ℝ), 0 < aV0 ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      IsTrivialLandauFamily S hG (trivialLandauField S hG) ∧
      (∀ φ, IsTrivialLandauFamily S hG φ →
        ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) → φ Y = trivialLandauField S hG Y) ∧
      ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
        ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
          AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC
            ((trivialLandauConfig S hG Y).gauge w) ∧
          ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
            RelativeAverage.oneC W' → W' = (trivialLandauConfig S hG Y).gauge w := by
  obtain ⟨Mc, aV0, r, haV0, hr, h⟩ := exists_trivialLandauField hG hGc hconn L
  refine ⟨Mc, aV0, haV0, fun S hL hMc hR ↦ ?_⟩
  obtain ⟨φ₀, han, h0, hreal, 𝒰, h𝒰, huniq⟩ := h S hL hMc hR
  have hball : ∀ᶠ Y in 𝓝 (0 : LBond S → Mat), ‖Y‖ ≤ r := by
    filter_upwards [Metric.closedBall_mem_nhds 0 hr] with Y hY
    simpa using hY
  have hfam₀ : IsTrivialLandauFamily S hG φ₀ :=
    ⟨han 0 (fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie) (by simpa using hr.le), h0, by
      filter_upwards [hball] with Y hY hYl using (hreal Y hYl hY).1⟩
  -- every trivial Landau family is `φ₀` on the real rows near `0`
  have hagree : ∀ φ, IsTrivialLandauFamily S hG φ →
      ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) → φ Y = φ₀ Y := by
    rintro φ ⟨hφa, hφ0, hφL⟩
    have ht : Tendsto φ (𝓝 0) (𝓝 0) := by
      simpa only [hφ0] using hφa.continuousAt.tendsto
    filter_upwards [hball, hφL, ht.eventually (p := (· ∈ 𝒰)) h𝒰] with Y hY hYL hYU hYl
      using huniq Y hYl hY _ hYU (hYL hYl)
  have hex : ∃ φ, IsTrivialLandauFamily S hG φ := ⟨φ₀, hfam₀⟩
  have hspec : IsTrivialLandauFamily S hG (trivialLandauField S hG) := by
    unfold trivialLandauField
    split_ifs
    exact Exists.choose_spec _
  refine ⟨hspec, fun φ hφ ↦ ?_, ?_⟩
  · filter_upwards [hagree φ hφ, hagree _ hspec] with Y h1 h2 hY using (h1 hY).trans (h2 hY).symm
  · filter_upwards [hagree _ hspec, hball] with Y h1 hY hYl
    rw [trivialLandauConfig, h1 hYl]
    exact (hreal Y hYl hY).2

end CoreLean.RetainedVariational
