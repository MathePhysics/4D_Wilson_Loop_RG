module

public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.GaugeFixingBridge
public import CoreLean.WilsonLoop.Core.LinearisedFormBridge
public import CoreLean.WilsonLoop.Core.StepDataMonoClass

/-!
# The minimal configuration of the moved data in upstream's step, and ours

The density of upstream's step (`CoreLean/StepDensity.lean`, `FluctStep.dens_eq`) reads, for a
fluctuation `A`, a minimal configuration `U_n` of the *moved data* `movedData S n U_{n+1} B'`, the
data of the old sequence with the field `e^{iB'} V^{(n)}` at the scale `n` (Core
`def:step-setting`(iii), `eq:fluctuation-coordinates`; `Continuum Limit
Drafts/BALABAN_CORE.tex`), and the gauge-fixing function `gaugeFix` at `B'`.  Our fluctuation
integral reads the moved minimiser `U_j(A)` (`chainMovedMinimiser`) and `torusGaugeFixing`.  This
file proves that on the tori of the chain, at the regular configurations of a level and small
fluctuations, `U_j(A)` is such a minimal configuration, in the class `𝔘(a^v_0)` of upstream's
numbers, and that the two gauge-fixing functions agree.

## Main statements

* `CoreLean.RetainedGauge.layerData_injective_of_Ω_one_eq_empty`,
  `CoreLean.RetainedVariational.MinimalField.of_Ω_one_eq_empty`: on a sequence without coarse
  domains a field is determined by its data, hence minimal.
* `CoreLean.RetainedUnit.movedData_eq_layerData_oldSeq`: where `Ω_n` is the torus, upstream's moved
  data are the averages of every field whose average of the order `n` is the moved field.
* `CoreLean.WilsonLoop.DomainSeq.oldSeq_torus_toSeqDom`: the old sequence of a step on the torus is
  the torus sequence of the order below.
* `CoreLean.WilsonLoop.exists_toConfig_torusMovedField_cast_eq_moveC`: the moved field of a small
  fluctuation is upstream's, for every setting of the coordinates of the step.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_minimalField_of_mem_chainRegularLevel`: the
  regular configurations of every level `0 ≤ j ≤ n + 1` are upstream's minimal fields.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_meanDomain_torusMovedField`: the field of a small
  fluctuation lies in the domain of the mean transports.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_minimalField_movedData_and_gaugeFix_eq`:
  **`U_j(A)` is a minimal field for upstream's moved data, and `gaugeFix` is `torusGaugeFixing`**.

## Implementation notes

* **The level `0`.**  The step `0 → 1` has no older step, and upstream's data of a step do not
  exist for the torus sequence of the order `0`.  Its fields are determined by their data, so that
  minimality is empty there and only the regularity counts.
* **The numbers of upstream's step.**  The threshold of the fluctuations depends on the number
  `r_M` of upstream's settings of the coordinates, the regular constant does not.

## References

* Core, `def:step-setting`(iii), `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`,
  `eq:gauge-fixing-function`, `def:axial-gauge`, `def:minimal`, `thm:minimiser`(i), (ii),
  `thm:background-field`(iii).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge
  RetainedVariational RetainedGaugedBound RetainedInteriorParentChain RetainedInteriorStraddling
  GaugeGroup

variable {N : ℕ}

/-! ### The fields of a sequence without coarse domains -/

/-- **The averages on a sequence without coarse domains determine the configuration** (Core,
`def:average`, `eq:layers`): if `Ω_1 = ∅`, every bond of the fine lattice is a bond of the layer
`Γ_0`, at which the average of the order `0` is the configuration. -/
theorem RetainedGauge.layerData_injective_of_Ω_one_eq_empty {S : SeqDom} (hΩ : S.Ω 1 = ∅) :
    Function.Injective (layerData S : Config N (SequenceAverages.N0 S) → _) := by
  intro U U' h
  funext μ x
  have hx : IsLayerBond S (0, S.ef x, μ) :=
    ⟨Nat.zero_le _, S.ef_mem_TL0 x, .inl (by rw [S.Ω_zero]; trivial), by simp [hΩ], by simp [hΩ]⟩
  have hcrd : crd S 0 (S.ef x) = x := levelCoordinates S (Nat.zero_le _) x
  have := congrFun h ⟨_, hx⟩
  change U μ (crd S 0 (S.ef x)) = U' μ (crd S 0 (S.ef x)) at this
  rwa [hcrd] at this

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero N] in
/-- **On a sequence without coarse domains every regular field is minimal** for its own data (Core,
`def:minimal`): it is the only field with these data (`layerData_injective_of_Ω_one_eq_empty`). -/
theorem RetainedVariational.MinimalField.of_Ω_one_eq_empty {S : SeqDom} (hΩ : S.Ω 1 = ∅) {a : ℝ}
    {U : Config N (SequenceAverages.N0 S)} (hU : RegularField S hG U a) :
    MinimalField S hG a (layerData S U) U :=
  ⟨⟨hU.1, rfl⟩, hU, fun U' hU' _ ↦ by rw [layerData_injective_of_Ω_one_eq_empty hΩ hU'.2]⟩

omit [NeZero N] in
/-- The minimality of a field for its own data, on two equal sequences of domains. -/
theorem RetainedVariational.minimalField_layerData_cast_iff {S S' : SeqDom} (h : S = S') {n : ℕ}
    (e : n = SequenceAverages.N0 S) (e' : n = SequenceAverages.N0 S') {a : ℝ} {U : Config N n} :
    MinimalField S hG a (layerData S (U.cast e)) (U.cast e) ↔
      MinimalField S' hG a (layerData S' (U.cast e')) (U.cast e') := by
  subst h
  rfl

namespace RetainedUnit

omit [NeZero N] in
/-- **The old data where the domain of the scale `n` is the whole torus** are the field of the scale
`n` only (Core, `def:step-setting`): the old sequence has no layers below `n`, so that they do not
read the data of the sequence itself. -/
theorem oldData_congr_of_Ω_eq_univ {S : SeqDom} {n : ℕ} (hΩ : S.Ω n = Set.univ)
    (V V' : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Vn : Config N (nn (hS S) S.mT S.k n)) :
    oldData S n V Vn = oldData S n V' Vn := by
  funext c
  unfold oldData
  split_ifs with hc
  · refine absurd ?_ c.property.2.2.2.1
    change _ ∈ (oldSeq S n).Ω (c.scale + 1)
    rw [oldSeq_Ω_le S hc]
    exact S.Ω_anti hc (hΩ ▸ Set.mem_univ _)
  · rfl

omit [NeZero N] in
/-- **The moved data of a step on the torus are the data of every field whose average is the moved
field** (Core, `def:step-setting`(iii), `eq:fluctuation-coordinates`): if `Ω_n` is the torus and
`M^n(U') = e^{iB} M^n(U)`, upstream's data `movedData S n U B` are the averages of `U'` on the
bonds of the layers of the old sequence. -/
theorem movedData_eq_layerData_oldSeq {S : SeqDom} {n : ℕ} (hΩ : S.Ω n = Set.univ)
    {U U' : Config N (SequenceAverages.N0 S)} {B : Form1 N (nn (hS S) S.mT S.k n)}
    (h : averaged S U' n = AverageHolo.moveC (averaged S U n) B) :
    movedData S n U B = layerData (oldSeq S n) U' := by
  rw [layerData_oldSeq, h, movedData, oldData_congr_of_Ω_eq_univ hΩ]

end RetainedUnit

namespace WilsonLoop

open RetainedUnit

/-- **The old sequence of a step on the torus is the torus sequence of the order below** (Core,
`def:step-setting`): upstream's `oldSeq` of the torus sequence of the order `p`, at `n ≤ p`. -/
theorem DomainSeq.oldSeq_torus_toSeqDom {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {p : ℕ} (hp : p ≤ S.k) {n : ℕ} (hn : n ≤ p) :
    oldSeq (torus S e he R p hp).toSeqDom n = (torus S e he R n (hn.trans hp)).toSeqDom := by
  rw [← truncate_torus hp hn, toSeqDom_truncate]
  rfl

variable [CompactSpace G.carrier] {L : ℕ}

variable (hG) in
/-- **The field of a fluctuation of the step on the torus is upstream's moved field, for small
fluctuations** (Core, `eq:fluctuation-coordinates`, `def:step-setting`(iii),
`thm:fluctuation-coordinates`): there is a number `β > 0`, depending on `L`, `G` and `r` only, and
for every number `r_M > 0` of upstream's settings of the coordinates a threshold `c > 0` with the
following property.  Let `U` be a regular configuration of the level `n + 1` of a torus with the
scale factor `L` and `2L ≤ RM`, with a constant `0 ≤ α ≤ β`, and `σ` a setting of upstream's step
with the bonds `𝖼(𝒪)`, `𝖻(𝒪)` and the reference configuration `V^{(n)}`, the average of `U`.  Then
for a fluctuation `A` with `g ‖A(b)‖ ≤ t ≤ c` and the form `X` of upstream's lattice equal to `A` on
`𝖻^*` and to zero elsewhere, the field `torusMovedField g (M^{n+1} U) A` is `e^{iB'(gX)} V^{(n)}`.

This is `toConfig_torusMovedField_cast_eq_Psi` with the setting of `exists_castsTo_torusReference`
and the smallness of `C(gX)` from `norm_Cmap_ofReal_smul_le`. -/
theorem exists_toConfig_torusMovedField_cast_eq_moveC {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ rM > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 2 * S.L ≤ R * S.L ^ e →
      ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → α ≤ β → ∀ {n : ℕ} (hn : n + 1 ≤ S.k),
      ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      ∀ {σ : CoordSetting G (r0 (hS (torusStepSeqDom S e he R n hn)) rM)
          (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
          (torusStepSeqDom S e he R n hn).k n},
        (∀ c, c ∈ σ.cset ↔ c ∈ cO (torusStepSeqDom S e he R n hn) n) →
        (∀ b, b ∈ σ.bset ↔ b ∈ bO (torusStepSeqDom S e he R n hn) n) →
        σ.Vref = averaged (torusStepSeqDom S e he R n hn)
          (U.toConfig.cast (DomainSeq.torus S e he R (n + 1) hn).size_eq_N0) n →
      ∀ {g t : ℝ}, 0 ≤ g → 0 ≤ t → t ≤ c → ∀ A ∈ fluctDomain hG g t,
      ∀ {X : Form1 N (nn (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
          (torusStepSeqDom S e he R n hn).k n)},
        Form1.cast ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) X =
          lieForm hG (torusStepSets S e he R n hn).starBonds A →
        (torusMovedField hr hG S e he R a₀v a₁v n hn g (fieldAverage S hr (n + 1) hn U)
            A).toConfig.cast ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn (by omega)) =
          AverageHolo.moveC (averaged (torusStepSeqDom S e he R n hn)
            (U.toConfig.cast (DomainSeq.torus S e he R (n + 1) hn).size_eq_N0) n)
            (Bprime σ ((g : ℂ) • X)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨1, one_pos, fun {S} hS ↦ absurd hS S.L_pos.ne'⟩⟩
  obtain ⟨β, hβ, hset⟩ := exists_castsTo_torusReference hG hr L
  refine ⟨β, hβ, fun rM hrM ↦ ?_⟩
  set K := 1 + 2 * Lr ((L - 1) / 2) ^ 3 * Cul ((L - 1) / 2) rM
  have hK : 0 < K := by
    have := Lr_pos ((L - 1) / 2)
    unfold K Cul
    positivity
  have ha : 0 < min (a7 ((L - 1) / 2) rM) (unitFixedRadius r L) :=
    lt_min (a7_pos hrM) (unitFixedRadius_pos hr.pos hL)
  refine ⟨_, div_pos ha hK, fun {S} hS e he R _ hRM a₀v a₁v α hα hαβ n hn U hU σ hc hb hVref g t hg
    ht htc A hA X hX ↦ ?_⟩
  subst hS
  obtain ⟨hV, hσ⟩ := hset rfl hRM hα hαβ hn U hU
  have hC := (norm_Cmap_ofReal_smul_le σ hn hrM _ hX hg ht hA).trans ((le_div_iff₀' hK).1 htc)
  rw [toConfig_torusMovedField_cast_eq_Psi (hσ hc hb hVref) hV hrM hX
    (hC.trans (min_le_left _ _)) (hC.trans (min_le_right _ _)), Psi, hVref]

namespace ZeroCouplingSetting

/-- **The regular configurations of the levels are upstream's minimal fields** (Core,
`def:minimal`, `thm:minimiser`(i)), in the class of a radius `a^v_0` at which upstream's data of a
step exist. For `𝔤 ≠ 0` and `B₃ ≥ 1`, in `blockRegime` there is `c > 0` such that on every torus
of the chain and at every level `0 ≤ j ≤ n + 1`, every configuration of `chainRegularLevel n m ρ j`,
`0 ≤ ρ ≤ c`, is minimal in `𝔘(a^v_0)` among the fields with its averages, for the torus sequence
of the order `j`.

At the levels `j + 1` it is the configuration of upstream's data of a step
(`eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime`). At level `0` it is the
only field with its averages (`MinimalField.of_Ω_one_eq_empty`). -/
theorem eventually_minimalField_of_mem_chainRegularLevel_blockRegime
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ c > (0 : ℝ), ∀ ρ, 0 ≤ ρ → ρ ≤ c →
      ∀ (n m j : ℕ) (hj : j ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m ρ j hj,
      MinimalField (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          hj).toSeqDom G.lieInput_of_compactSpace aV0
        (layerData _ (U.toConfig.cast (DomainSeq.size_eq_N0 _)))
        (U.toConfig.cast (DomainSeq.size_eq_N0 _)) := by
  filter_upwards [eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime hData hB₃]
    with P ⟨c, hc, h⟩
  have h3 := P.three_le_L
  have haV0 : 0 < aV0 := hData.aV0_pos P.odd_L (by have := P.fortyNine_le_L; omega)
  refine ⟨min (c / 2) aV0, lt_min (half_pos hc) haV0, fun ρ hρ hρc n m j hj U hU ↦ ?_⟩
  rcases j with _ | j
  · refine MinimalField.of_Ω_one_eq_empty ?_ (retained_regularField_mono _ _ _
      (hρc.trans (min_le_right _ _))
      ((restrict_univ_mem_regularFields_iff G.lieInput_of_compactSpace hρ U).1 hU.2))
    rw [DomainSeq.toSeqDom_torus_Ω, ite_eq_right (by omega)]
  · obtain ⟨D, -, -, hDU⟩ := h ρ (2 * ρ) hρ le_rfl
      (by linarith [hρc.trans (min_le_left _ _)]) n m j (Nat.le_of_succ_le_succ hj) U hU
    have hD := D.minimal
    rw [← hD.1.2, hDU] at hD
    exact hD

/-- Restrict the block estimate for Core `thm:minimiser` to `regime`. -/
theorem eventually_minimalField_of_mem_chainRegularLevel
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ c > (0 : ℝ), ∀ ρ, 0 ≤ ρ → ρ ≤ c →
      ∀ (n m j : ℕ) (hj : j ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m ρ j hj,
      MinimalField (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          hj).toSeqDom G.lieInput_of_compactSpace aV0
        (layerData _ (U.toConfig.cast (DomainSeq.size_eq_N0 _)))
        (U.toConfig.cast (DomainSeq.size_eq_N0 _)) :=
  (eventually_minimalField_of_mem_chainRegularLevel_blockRegime hData hB₃).filter_mono
    (regime_le_blockRegime G L)

/-- **The field of a small fluctuation lies in the domain of the mean** (Core, `def:group-mean`,
`lem:moved-transports`(iii), `thm:fluctuation-coordinates`(i)): for every setting there is `c > 0`
such that on every torus of the chain, at every level `j ≤ n`, for every regular configuration `U`
of the level `j + 1` with the constant `c` and every fluctuation with `g ‖A(b)‖ ≤ t ≤ c`, the field
`torusMovedField g (M^{j+1} U) A` lies in the domain of the mean transports at every point of
`T^{(j)}`.  It is a small move of the average `M^j U`
(`exists_torusMovedField_eq_move_of_mem_chainRegularLevel`), whose plaquettes are small
(`Scales.meanDomain_move_of_plaqDev_le`). -/
theorem exists_meanDomain_torusMovedField (P : ZeroCouplingSetting G L) :
    ∃ c > (0 : ℝ), ∀ (n m j : ℕ) (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t →
      t ≤ c → ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t, ∀ z,
        (P.chainScales n m).MeanDomain hj (GaugeGroup.meanRadiusOf P.r)
          (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A).toConfig z := by
  have hrm := GaugeGroup.meanRadiusOf_pos P.isLogRadius.pos
  -- the size of the plaquettes and of the move
  set κ : ℝ := Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2)
  have hκ : 0 ≤ κ := by positivity
  set c₀ := GaugeGroup.meanRadiusOf P.r / (5 * (κ + 1))
  have hc₀ : 0 < c₀ := by positivity
  have hκc : κ * (c₀ + 4 * c₀) ≤ GaugeGroup.meanRadiusOf P.r := by
    rw [show κ * (c₀ + 4 * c₀) = GaugeGroup.meanRadiusOf P.r * (κ / (κ + 1)) by
      simp only [c₀]; field_simp; ring]
    exact mul_le_of_le_one_right hrm.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨_, -, hmove⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨c, hc, hmove⟩ := hmove c₀ hc₀
  refine ⟨c, hc, fun n m j hj g t hg ht htc U hU A hA z ↦ ?_⟩
  obtain ⟨B, hB, -, hBc, hdata, hWB⟩ :=
    hmove n m j hj g t hg ht htc U hU A hA
  rw [DomainSeq.torus_isRegularData_univ_iff, Data.ofLayer_same] at hdata
  rw [hWB]
  exact Scales.meanDomain_move_of_plaqDev_le hj G.lieInput_of_compactSpace hc₀.le
    (fun _ ↦ plaqDev_le_of_forall_mem_plaquettesIn (D := Finset.univ) hc₀.le
      (fun q hq ↦ hdata q (mem_plaquettesIn.1 hq).1) (Finset.subset_univ _)) hB hBc
    (by rw [← mul_assoc]; exact hκc)
    ((GaugeGroup.meanRadiusOf_le_inv_1024 _).trans (by norm_num)) z

/-- **The minimal configuration and the gauge-fixing function of upstream's step at a small
fluctuation are ours** (Core, `def:step-setting`(iii), `eq:fluctuation-coordinates`,
`eq:gauge-fixing-function`, `def:minimal`, `thm:background-field`(iii)): for a connected group with
`𝔤 ≠ 0` and numbers `a^v_0`, `a^v_1`, `B₃ ≥ 1`, `ε_BF` at which upstream's data of a step exist, in
`blockRegime` there is `ρ₀ > 0` such that for every regular constant `0 < ρ ≤ ρ₀` and every number
`r_M > 0` of upstream's settings of the coordinates there is a threshold `ε > 0` with the following
property.  On every torus of the chain and at every level `j ≤ n`, let `U` be a configuration of
`chainRegularLevel n m ρ (j + 1)` and `σ` a setting of upstream's step of the order `j` with the
bonds `𝖼(𝒪)`, `𝖻(𝒪)` and the reference configuration `V^{(j)}`, the average of `U`.  Let `A` be a
fluctuation with `g ‖A(b)‖ ≤ t ≤ ε` and `X` the form of upstream's lattice equal to `A` on `𝖻^*` and
to zero elsewhere.  Then

* the moved minimiser `U_j(A)` (`chainMovedMinimiser`) is a minimal field of the old sequence in
  `𝔘(a^v_0)` for upstream's moved data at the form `B'(gX)`;
* upstream's gauge-fixing function at `B'(gX)` is `𝐆(Γ_{j+1}, e^{iB'(gA)} V^{(j)})`
  (`torusGaugeFixing`).

Upstream's exponent of the density of a step (`StepGeometry.dExp`, `FluctStep.dens_eq`) is given
with `gaugeFix` and any minimal field for these data.

*The minimal field.*  `U_j(A)` is a regular configuration of the level `j`
(`eventually_mapsTo_chainRegularLevel_blockRegime`), hence minimal for its averages
(`eventually_minimalField_of_mem_chainRegularLevel_blockRegime`). Its average of order `j`
is the moved field (`eventually_fieldAverage_chainMovedMinimiser_blockRegime`).

*The gauge-fixing function.* `U` is in the axial gauge of the mean transports, and the moved
field lies in the domain of the mean
(`gaugeFix_averaged_eq_torusGaugeFixing`, `exists_meanDomain_torusMovedField`). -/
theorem eventually_minimalField_movedData_and_gaugeFix_eq_blockRegime [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (n m j : ℕ) (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∀ {σ : CoordSetting G (r0 (hS (P.levelSeqDom n m j hj)) rM) (hS (P.levelSeqDom n m j hj))
          (P.levelSeqDom n m j hj).mT (P.levelSeqDom n m j hj).k j},
        (∀ c, c ∈ σ.cset ↔ c ∈ cO (P.levelSeqDom n m j hj) j) →
        (∀ b, b ∈ σ.bset ↔ b ∈ bO (P.levelSeqDom n m j hj) j) →
        σ.Vref = averaged (P.levelSeqDom n m j hj)
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) j →
      ∀ {g t : ℝ}, 0 ≤ g → t ≤ ε → ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
      ∀ {X : Form1 N (nn (hS (P.levelSeqDom n m j hj)) (P.levelSeqDom n m j hj).mT
          (P.levelSeqDom n m j hj).k j)},
        Form1.cast ((P.levelTorus n m j hj).nn_toSeqDom_eq_L_mul_cellNum
            (Nat.succ_le_succ hj)) X =
          lieForm G.lieInput_of_compactSpace (torusStepSets (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j (Nat.succ_le_succ hj)).starBonds A →
        MinimalField (oldSeq (P.levelSeqDom n m j hj) j) G.lieInput_of_compactSpace aV0
            (movedData (P.levelSeqDom n m j hj) j
              (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) (Bprime σ ((g : ℂ) • X)))
            ((P.chainMovedMinimiser n m j (Nat.succ_le_succ hj) g U A).toConfig.cast
              (P.size_eq_N0_levelSeqDom hj)) ∧
          gaugeFix (P.levelSeqDom n m j hj) j σ.Vref (Bprime σ ((g : ℂ) • X)) =
            (torusGaugeFixing P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g
              (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U)
              A : ℝ) := by
  filter_upwards [eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime hData hB₃,
    eventually_minimalField_of_mem_chainRegularLevel_blockRegime hData hB₃,
    eventually_mapsTo_chainRegularLevel_blockRegime,
    eventually_fieldAverage_chainMovedMinimiser_blockRegime,
    eventually_le_pow_e_blockRegime G L L]
    with P ⟨c₁, hc₁, hstep⟩ ⟨c₂, hc₂, hmin⟩ ⟨α₀, hα₀, hmaps⟩ ⟨c₃, hc₃, havg⟩ hLe
  have hL := P.odd_L.pos
  have hreg := regAvgSmallConst_pos G P.isLogRadius.pos hL
  obtain ⟨c₄, hc₄, hmean⟩ := P.exists_meanDomain_torusMovedField
  obtain ⟨β, hβ, hψ⟩ :=
    exists_toConfig_torusMovedField_cast_eq_moveC G.lieInput_of_compactSpace P.isLogRadius L
  refine ⟨min (min (min (c₁ / 2) c₂) (min α₀ c₃)) (min (min c₄ β) (regAvgSmallConst G P.r L)),
    lt_min (lt_min (lt_min (half_pos hc₁) hc₂) (lt_min hα₀ hc₃)) (lt_min (lt_min hc₄ hβ) hreg),
    fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  simp only [le_min_iff] at hρ₀
  obtain ⟨⟨⟨hρ₁, hρ₂⟩, hρα, hρ₃⟩, ⟨hρ₄, hρβ⟩, hρr⟩ := hρ₀
  obtain ⟨ε₁, hε₁, hmaps⟩ := hmaps ρ hρ hρα
  obtain ⟨c₅, hc₅, hψ⟩ := hψ rM hrM
  refine ⟨min (min ε₁ c₃) (min c₄ c₅), lt_min (lt_min hε₁ hc₃) (lt_min hc₄ hc₅),
    fun n m j hj U hU σ hc hb hVref g t hg ht A hA X hX ↦ ?_⟩
  have hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  have hjk : j ≤ (P.chainScales n m).k := Nat.le_of_succ_le hj'
  replace hA := fluctDomain_mono (le_max_left t 0) hA
  have ht₀ : 0 ≤ max t 0 := le_max_right _ _
  have htε : max t 0 ≤ min (min ε₁ c₃) (min c₄ c₅) :=
    max_le ht (lt_min (lt_min hε₁ hc₃) (lt_min hc₄ hc₅)).le
  simp only [le_min_iff] at htε
  obtain ⟨⟨ht₁, ht₃⟩, ht₄, ht₅⟩ := htε
  have hRM : 2 * (P.chainScales n m).L ≤ P.R * (P.chainScales n m).L ^ P.e :=
    (P.chainScales n m).two_mul_L_le_mul_pow (by have := P.twentySeven_le_R; omega) hLe
  -- the moved field in both formalisations
  have hW := hψ (S := P.chainScales n m) rfl hRM hρ.le hρβ hj' U hU hc hb hVref hg ht₀ ht₅ A hA hX
  constructor
  · -- the moved minimiser is a regular configuration of the level `j` with the moved field as data
    have hUn := hmaps n m j hj' g _ hg ht₁ U hU A hA
    have hsmall := DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ
      G.lieInput_of_compactSpace hρ.le hUn.2 hjk
    have hav := hsmall.averaged_eq_toConfig_fieldAverage P.isLogRadius hj' hρ.le hρr
      (DomainSeq.torus_Ω_of_le le_rfl)
    rw [havg n m j hj' g _ hg ht₀ ht₃ U (torusRegularLevel_mono hρ₃ _ hU) A hA] at hav
    have hΩ : (P.levelSeqDom n m j hj).Ω j = Set.univ :=
      (DomainSeq.toSeqDom_torus_Ω _ _ j).trans (ite_eq_left j.le_succ)
    rw [movedData_eq_layerData_oldSeq hΩ (hav.trans hW)]
    exact (minimalField_layerData_cast_iff
      (DomainSeq.oldSeq_torus_toSeqDom hj' j.le_succ).symm _ _).1 (hmin ρ hρ.le hρ₂ n m j hjk _ hUn)
  · obtain ⟨D, -, -, hDU⟩ := hstep ρ (2 * ρ) hρ.le le_rfl (by linarith) n m j hj U hU
    have hax := D.axial
    rw [hDU] at hax
    rw [hVref]
    exact gaugeFix_averaged_eq_torusGaugeFixing hax hW
      (hmean n m j hj' g _ hg ht₀ ht₄ U (torusRegularLevel_mono hρ₄ _ hU) A hA)

/-- Restrict the block estimate for Core `thm:fluctuation-coordinates` to `regime`. -/
theorem eventually_minimalField_movedData_and_gaugeFix_eq [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (n m j : ℕ) (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∀ {σ : CoordSetting G (r0 (hS (P.levelSeqDom n m j hj)) rM) (hS (P.levelSeqDom n m j hj))
          (P.levelSeqDom n m j hj).mT (P.levelSeqDom n m j hj).k j},
        (∀ c, c ∈ σ.cset ↔ c ∈ cO (P.levelSeqDom n m j hj) j) →
        (∀ b, b ∈ σ.bset ↔ b ∈ bO (P.levelSeqDom n m j hj) j) →
        σ.Vref = averaged (P.levelSeqDom n m j hj)
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) j →
      ∀ {g t : ℝ}, 0 ≤ g → t ≤ ε → ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
      ∀ {X : Form1 N (nn (hS (P.levelSeqDom n m j hj)) (P.levelSeqDom n m j hj).mT
          (P.levelSeqDom n m j hj).k j)},
        Form1.cast ((P.levelTorus n m j hj).nn_toSeqDom_eq_L_mul_cellNum
            (Nat.succ_le_succ hj)) X =
          lieForm G.lieInput_of_compactSpace (torusStepSets (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j (Nat.succ_le_succ hj)).starBonds A →
        MinimalField (oldSeq (P.levelSeqDom n m j hj) j) G.lieInput_of_compactSpace aV0
            (movedData (P.levelSeqDom n m j hj) j
              (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) (Bprime σ ((g : ℂ) • X)))
            ((P.chainMovedMinimiser n m j (Nat.succ_le_succ hj) g U A).toConfig.cast
              (P.size_eq_N0_levelSeqDom hj)) ∧
          gaugeFix (P.levelSeqDom n m j hj) j σ.Vref (Bprime σ ((g : ℂ) • X)) =
            (torusGaugeFixing P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g
              (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U)
              A : ℝ) :=
  (eventually_minimalField_movedData_and_gaugeFix_eq_blockRegime hData hB₃).filter_mono
    (regime_le_blockRegime G L)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
