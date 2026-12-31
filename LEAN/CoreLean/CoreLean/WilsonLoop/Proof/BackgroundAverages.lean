module

public import CoreLean.WilsonLoop.Core.AxialStraightAverages
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.HistoryRegularOperation
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.MinimiserSupport
public import CoreLean.WilsonLoop.Core.StepTestsMeanDomain
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The averages of the background of a flat term — [WL] `lem:background-averages`, first half

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:background-averages`,
compares the background `U_n` of a field of the term without large-field regions of `ϱ_n` with the
backgrounds of the earlier orders: with `V*_i = M^i(U_n)`, the background of the flat term of the
order `i ≤ n` at `V*_i` is `U_n`.  This file proves the part of the lemma which does not use the
descent of the test functions:

* the test function `χ_n` does not vanish, every cube contributes to it as the label is flat, and so
  the plaquettes of `V_n` are at most `2 (1 + κ_s) ε_n`;
* the fine plaquettes of `U_n` are at most `2 (1 + κ_s) B₃ ε_n (a₀/a_n)²` (Core
  `thm:minimiser`(i)), hence at most `(5/2) B₃ ε_n (a₀/a_n)²` as `κ_s ≤ 1/4`, and
  those of `V*_i`, `i < n`, at most `c_* ε_i` with `c_* = 5 (1 + β₀) B₃ L⁻²`;
* `U_n` is minimal for `V*_i`, and is the background `U_i(V*_i)` (Core `prop:comparison`(i)).

The descent of the test functions (`χ_i = 1` at `V*_i`), the history of `V*_i` and the sharp bound
`2 B₃ ε_n` of the fine plaquettes are in `Proof/BackgroundHistory.lean`, and the lemma on the runs
in `Proof/BackgroundAveragesRun.lean`.

## Main definitions

* `ChainRunSetting.TestedField`: a field of a term of the run, at which its test function does not
  vanish (Core `def:density`(iv)); `ChainRunSetting.TermField.toTestedField`: a field at which the
  integrand does not vanish is one, and the statements for these fields keep their names.
* `PreCouplingConstants.flatAverageConst`: the constant `c_*`.
* `PreCouplingConstants.flatDataFactor`: the factor `max (1, c_*/(2L²))` of `ε̂_i`.

## Main statements

* `Label.NoLargeFields.isRegularData`: data of a flat label are regular as soon as the plaquettes
  of the datum of its order are small; `Label.NoLargeFields.eqOnLayers`: a flat label reads the
  datum of its order only.
* `HistoryTests.plaqDev_le_of_labelTest_ne_zero`: where the test function of a flat label does not
  vanish, the plaquettes are at most `2 (1 + κ_s) ε_n`.
* `HistoryTests.MinimiserSetting.restrict_backgroundField_eq_axialMinimiser`:
  `prop:comparison`(i) for the background of a label and a label with smaller domains, whose
  data `V*_i` are regular by `.isRegularData_averages_backgroundField`.
* `ChainRunSetting.TestedField.plaqDev_backgroundField_le`,
  `.plaqDev_averages_le`, `.plaqDev_averages_le_flatAverageConst`: the bounds of the plaquettes.
* `ChainRunSetting.TestedField.isRegularData_averages`,
  `PreCouplingConstants.eventually_flatData_le`: the hypotheses of Core `lem:old-tests` at the
  order `i` with `ε̂_i`.
* `ChainRunSetting.TestedField.isMinimal_restrict_backgroundField`,
  `ChainRunSetting.TestedField.backgroundField_averages_eq`: `U_n` is the background `U_i(V*_i)`.

## Implementation notes

* **No label formed by a step.**  The bounds start from the nonvanishing of `χ_n` itself, so they
  hold also when the last operation in the formation of the label is an `𝐑`-operation.
* **Small `γ`.**  Only `PreCouplingConstants.eventually_flatData_le` asks `γ` small.  The other
  statements hold on every chain run: the numbers of the step `n - 1` give `ε_n ≤ c₈`
  (`TestedField.toReal_ε_le_c₈`), and `10 B₃ L² c₈ ≤ a^v_1` by the choice of `c₈`.
* **The data of the order `i`.**  The background of a flat label of the order `i` reads `V_i` only,
  so the statements are for all data with `V_i = M^i(U_n)`.  They hold for `i = n` as well, and for
  `i = 0`, where `U_n` is its own background.

## References

* [WL] `lem:background-averages`, `eq:deviation-scaling`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:minimiser`, `prop:regular-averages`(ii),
  `prop:comparison`(i), `prop:history-regular`, `lem:old-tests`, `def:admissible`.
-/

@[expose] public section

open Finset Filter

open scoped Topology ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The data of a flat label -/

namespace Label.NoLargeFields

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The domains of a label lie in those of a flat label of a larger order**, which are the torus
up to its order: beyond their own order they are empty. -/
theorem Ω_subset (h : ℓ.NoLargeFields) {i : ℕ} (hi : i ≤ n) (ℓ' : Label C i) (j : ℕ) :
    ℓ'.Ω j ⊆ ℓ.Ω j := by
  rcases le_or_gt j i with hj | hj
  · rw [h.Ω_eq_univ (hj.trans hi)]
    exact subset_univ _
  · rw [ℓ'.Ω_of_lt j hj]
    exact empty_subset _

/-- **A flat label reads the datum of its order only** (Core, `def:density`): the layers below the
order have no bonds, as `Ω_{j+1}` is the torus for `j < n`. -/
theorem eqOnLayers (h : ℓ.NoLargeFields) {W : Finset (Site C.size)} {V V' : Data G C.toScales}
    (hV : V n = V' n) : V.EqOnLayers ℓ.toDomainSeq W V' where
  layer j hj b hb _ _ := by
    obtain ⟨hb₁, hb₂, -⟩ := ℓ.toDomainSeq.mem_layerBonds.1 hb
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · exact absurd ((h.Ω_eq_univ (Nat.succ_le_of_lt hjn)).superset (mem_univ _)) hb₂
    · rw [hV]
    · have hΩ : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j hjn
      simp [hΩ] at hb₁

/-- **The data of a flat label are regular as soon as the plaquettes of the datum of its order are
small** (Core, `def:regular-data`): every plaquette of the data is one of the layer `n`, and has its
corners in `Ω_n = 𝕋`. -/
theorem isRegularData [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    (h : ℓ.NoLargeFields) {W : Finset (Site C.size)} {V : Data G C.toScales} {ε : ℝ}
    (hV : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (plaqDev (V n) p : ℝ) ≤ ε) :
    IsRegularData hr ℓ.toDomainSeq W V ε := by
  intro j hj p hp _
  obtain ⟨hlt, ⟨x, hx, hxΩ⟩, hout⟩ := ℓ.toDomainSeq.mem_layerPlaquettes.1 hp
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · exact absurd ((h.Ω_eq_univ (Nat.succ_le_of_lt hjn)).superset (mem_univ x)) (hout x hx)
  · have hΩ : ℓ.toDomainSeq.Ω j = univ := h.Ω_eq_univ le_rfl
    rw [plaqDev_dataPlaqField_of_subset _ _ _ hj (hΩ ▸ subset_univ _)]
    exact hV p hlt.ne
  · have hΩ : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j hjn
    exact absurd (hΩ ▸ hxΩ) (notMem_empty x)

end Label.NoLargeFields

variable [CompactSpace G.carrier] [NeZero N]

/-! ### The test function of a flat label -/

/-- **The plaquettes of the block field of a flat label where its test function does not vanish**
([WL] `lem:background-averages`, the first paragraph of the proof; the top layer argument of Core
`prop:history-regular` with `prop:regular-averages`(ii)): the label has no relic regions and
`Ω_n = 𝕋`, so every cube of `𝗌_n` contributes to `χ_n`, `f_□(V_n) < (1 + κ_s) ε_n` for every cube,
and the plaquettes of `V_n` are at most `2 (1 + κ_s) ε_n`
(`HistoryTests.plaqDev_le_of_regionTest_ne_zero`).  The label need not be formed by a step. -/
theorem HistoryTests.plaqDev_le_of_labelTest_ne_zero {C : CubeSystem} {H : HistoryTests C G}
    {n : ℕ} {ℓ : Label C n} (hℓ : ℓ.NoLargeFields) (hn : n ≠ 0)
    (hP : H.cubeTest.ParameterBounds) (hR : 7 ≤ C.R n) (hκ : 0 < H.κs) (hε : H.ε n ≠ 0)
    (hε' : H.ε n ≠ ∞) {V : GField G (C.cellNum n)} (hV : H.labelTest ℓ V ≠ 0)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    (plaqDev V p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε n).toReal) := by
  have hrel : ℓ.relicsAt n = ∅ := subset_empty.1 (hℓ.relics_eq_empty ▸ ℓ.relicsAt_subset n)
  rw [H.labelTest_of_relicsAt_eq_empty ℓ hrel] at hV
  exact H.plaqDev_le_of_regionTest_ne_zero hP hn hR hκ hε hε' hV hp
    (z := (C.cells n ℓ.ord_le).centre p.1) (mem_insert_self _ _)
    (CubeGrid.mem_inner.2 (hℓ.Ω_eq_univ le_rfl ▸ subset_univ _))

/-! ### The background of a label for its own averages -/

namespace HistoryTests.MinimiserSetting

variable {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
  {n i : ℕ} {ℓ : Label C n} {ℓ' : Label C i}
  {V : Data G C.toScales} {ε : ℝ}
include hS

/-- **The averages of the background of a label are regular data of a label with smaller domains**
(Core, `lem:two-minimisers`(i), for the background of a label; for a general field see
`isRegularData_averages_extend_of_mem_regularFields`), with the constant `2 L² B₃ ε`. -/
theorem isRegularData_averages_backgroundField (hn : n ≠ 0) (hΩ : ∀ j, ℓ'.Ω j ⊆ ℓ.Ω j)
    (hW : ℓ'.supportPlus ⊆ ℓ.supportPlus) (hε₀ : 0 ≤ ε) (hε : ε ≤ H.cubeTest.a₁v)
    (hsmall : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    IsRegularData H.cubeTest.hr ℓ'.toDomainSeq ℓ'.supportPlus
      (Data.averages H.cubeTest.hr (ℓ.backgroundField H.cubeTest H.𝔱 V))
      (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε))) := by
  have ha : 2 * H.cubeTest.a₁v ≤ H.cubeTest.a₀v := by
    rw [hS.cubeTest_eq]
    exact K.two_mul_a₁v_le_a₀v
  have hyp := hS.minimiserHyp_supportPlus ℓ'
  have := hyp.a₀v_le
  have := hyp.a₁v_nonneg
  exact isRegularData_averages_extend_of_mem_regularFields H.cubeTest.hr ℓ'.toDomainSeq
    hyp.two_mul_L_le hyp.hasCollar ℓ.toDomainSeq hΩ hW H.cubeTest.hG
    (mul_nonneg K.B₃_nonneg hε₀) (by linarith)
    (hS.background_mem_constraintSet hn ℓ hε₀ hε hV).1 _

/-- **The background of a label is, on a label with smaller domains, the minimiser for its own
averages** (Core, `prop:comparison`(i) with the uniqueness of `thm:minimiser`(ii) in the axial
gauge, `MinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages`): at an order `n ≥ 1`, for data
regular with a constant `ε` with `2 L² B₃ ε ≤ a^v_1`. -/
theorem restrict_backgroundField_eq_axialMinimiser (hn : n ≠ 0) (hΩ : ∀ j, ℓ'.Ω j ⊆ ℓ.Ω j)
    (hW : ℓ'.supportPlus ⊆ ℓ.supportPlus) (hε₀ : 0 ≤ ε) (hε : ε ≤ H.cubeTest.a₁v)
    (hsmall : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    SupportField.restrict ℓ'.supportPlus (ℓ.backgroundField H.cubeTest H.𝔱 V) =
      axialMinimiser H.cubeTest.hr ℓ'.toDomainSeq ℓ'.supportPlus H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
        H.cubeTest.a₁v (Data.averages H.cubeTest.hr (ℓ.backgroundField H.cubeTest H.𝔱 V)) := by
  have hyp := hS.minimiserHyp_supportPlus ℓ
  have hyp' := hS.minimiserHyp_supportPlus ℓ'
  refine hyp.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages hyp.hasCollar
    hyp'.toMinimiserUniquenessHyp hyp'.hasCollar hW hΩ (hV.mono hε) ?_
    ((hS.isRegularData_averages_backgroundField hn hΩ hW hε₀ hε hsmall hV).mono hsmall)
  rw [Label.backgroundField_eq, SupportField.restrict_extend,
    Label.background_of_ord_ne_zero _ _ hn,
    hyp.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq]

end HistoryTests.MinimiserSetting

/-! ### The constants of the averages -/

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L) (B₃ : ℝ)

/-- **The constant `c_* = 5 (1 + β₀) B₃ L⁻²`** of [WL] `lem:background-averages`: the plaquettes of
the averages of a flat background at an earlier order `i` are at most `c_* ε_i`.  It does not depend
on `γ`. -/
def flatAverageConst : ℝ :=
  5 * (1 + C.β₀) * B₃ * ((L : ℝ) ^ 2)⁻¹

/-- **The factor `max (1, c_*/(2L²))`** of [WL] `lem:background-averages`: `ε̂_i` is this multiple
of `ε_i`, the number of Core `lem:old-tests` at which the averages of a flat background are
regular. -/
def flatDataFactor : ℝ :=
  max 1 (C.flatAverageConst B₃ / (2 * (L : ℝ) ^ 2))

theorem one_le_flatDataFactor : 1 ≤ C.flatDataFactor B₃ :=
  le_max_left _ _

/-- `c_* ≤ 2 L² max (1, c_*/(2L²))`. -/
theorem flatAverageConst_le_mul_flatDataFactor :
    C.flatAverageConst B₃ ≤ 2 * (L : ℝ) ^ 2 * C.flatDataFactor B₃ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 C.odd_L.pos
  exact (div_le_iff₀' (by positivity)).1 (le_max_right _ _)

variable {B₃} in
/-- `c_* ≥ 0` for `B₃ ≥ 0`.  With `flatAverageConst_le_mul_flatDataFactor` it places `c_*` in
`[0, 2 L² max (1, c_*/(2L²))]`. -/
theorem flatAverageConst_nonneg (hB : 0 ≤ B₃) : 0 ≤ C.flatAverageConst B₃ := by
  have := C.β₀_pos
  unfold flatAverageConst
  positivity

end PreCouplingConstants

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ}

/-! ### The background of a flat term and its averages -/

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **A field of a term of `ϱ^h_n`** of the run, for a step `1 ≤ n ≤ k` (Core, `def:density`(iv)):
a term of the density and a field at which its test function `χ_n(Ω_n)` does not vanish.  The Core
asks also that the data have a history for the formation of the label; the statements below do not
use it.  The integrand may vanish at the field; the fields at which it does not are those of
`TermField` (`TermField.toTestedField`). -/
structure TestedField (Z : PC.ChainRunSetting G P eMc O Hc) where
  /-- The order of the density. -/
  n : ℕ
  /-- The order is at most `k`. -/
  n_le : n ≤ Z.k
  /-- The order is at least `1`. -/
  one_le : 1 ≤ n
  /-- The index of the term. -/
  i : (Z.density n n_le).Index
  /-- The field. -/
  y : ((Z.density n n_le).term i).Field
  /-- The test function of the term does not vanish at the field. -/
  testFunction_ne_zero : ((Z.density n n_le).term i).testFunction Z.runData.c y ≠ 0

namespace TestedField

variable {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TestedField)

/-- The term of the field. -/
def term : CoreTerm Z.setting.cubeSystem G z.n :=
  (Z.density z.n z.n_le).term z.i

/-- The term has an axial background (`RunData.hasAxialBackground_term_run`). -/
theorem hasAxialBackground : z.term.HasAxialBackground Z.runData.c Z.runData.c.𝔱 :=
  Z.runData.hasAxialBackground_term_run _ _ z.n z.n_le z.i

/-- The datum of the order of the term is the block field. -/
theorem data_self : z.term.data z.y z.n = z.term.toBlock z.y :=
  (Z.runData.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) z.n z.n_le z.i).data_self _

/-- The order of the term is `m + 1`, for a step `m < k` whose numbers satisfy the hypotheses of
`lem:old-tests`. -/
theorem exists_oldTestsNumbers :
    ∃ m, z.n = m + 1 ∧ Z.runData.c.historyTests.OldTestsNumbers Z.runData.O m := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 z.one_le)
  exact ⟨m, hm, Z.hasPlaquetteHistories.2.oldTestsNumbers m (hm.ge.trans z.n_le)⟩

include z in
/-- The numbers of the run are in the setting of `thm:minimiser`, as the run has a step. -/
theorem minimiserSetting :
    Z.runData.c.historyTests.MinimiserSetting Z.runData.c.minimiser Z.runData.c.hr Z.runData.c.hG
      Z.runData.c.eMc :=
  (Z.isStepNumbers 0 (z.one_le.trans z.n_le)).minimiserSetting

/-- **`ε_n ≤ c₈` at the order of a term**, `n = k` included: `ε_n ≤ 2 ε_{n-1} ≤ c₈` by the numbers
of the step `n - 1`. -/
theorem toReal_ε_le_c₈ : (Z.runData.c.ε z.n).toReal ≤ Z.runData.O.c₈ := by
  obtain ⟨m, hm, h⟩ := z.exists_oldTestsNumbers
  rw [hm]
  exact h.toReal_ε_succ_le.trans h.two_mul_toReal_ε_le

/-- `10 B₃ L² ε_n ≤ a^v_1` at the order of a term, by the choice of `c₈`. -/
theorem ten_mul_ε_le_a₁v :
    10 * Z.runData.c.minimiser.B₃ * (L : ℝ) ^ 2 * (Z.runData.c.ε z.n).toReal ≤
      Z.runData.c.a₁v := by
  have hB := Z.runData.c.minimiser.B₃_nonneg
  exact (mul_le_mul_of_nonneg_left z.toReal_ε_le_c₈ (by positivity)).trans
    Z.isRunData.isOldTestsConstants.isC₈Choice.ten_mul_B₃_mul_le

/-- `2 (1 + κ_s) ε_n ≤ (5/2) ε_n` at the order of a term, as `κ_s ≤ 1/4`. -/
theorem two_mul_one_add_κs_mul_ε_le :
    2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal ≤
      5 / 2 * (Z.runData.c.ε z.n).toReal := by
  obtain ⟨_, -, h⟩ := z.exists_oldTestsNumbers
  have hκ : Z.runData.c.κs ≤ 1 / 4 := h.κs_le
  gcongr
  linarith

/-- **The plaquettes of the block field of a flat term** ([WL] `lem:background-averages`, the first
paragraph of the proof): `|V_n(∂p) - 1| ≤ 2 (1 + κ_s) ε_n` at a field of the term, as `χ_n` does not
vanish there. -/
theorem plaqDev_data_le (hZ : z.term.label.NoLargeFields)
    {p : Site (Z.setting.cubeSystem.cellNum z.n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    (plaqDev (z.term.data z.y z.n) p : ℝ) ≤
      2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal := by
  obtain ⟨m, hm, h⟩ := z.exists_oldTestsNumbers
  have hR : 7 ≤ Z.setting.cubeSystem.R z.n := by
    rw [hm]
    exact (by norm_num : 7 ≤ 50).trans h.fifty_le_R
  rw [z.data_self, mul_assoc]
  exact HistoryTests.plaqDev_le_of_labelTest_ne_zero (H := Z.runData.c.historyTests) hZ
    (Nat.one_le_iff_ne_zero.1 z.one_le) z.minimiserSetting.parameterBounds hR h.κs_pos
    (hm ▸ h.ε_succ_ne_zero) (hm ▸ h.ε_succ_ne_top) z.testFunction_ne_zero hp

/-- `|V_n(∂p) - 1| ≤ (5/2) ε_n` at a field of a flat term, as `κ_s ≤ 1/4`
(`plaqDev_data_le`). -/
theorem plaqDev_data_le_five_halves (hZ : z.term.label.NoLargeFields)
    {p : Site (Z.setting.cubeSystem.cellNum z.n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    (plaqDev (z.term.data z.y z.n) p : ℝ) ≤ 5 / 2 * (Z.runData.c.ε z.n).toReal :=
  (z.plaqDev_data_le hZ hp).trans z.two_mul_one_add_κs_mul_ε_le

/-- **The data of a flat term are regular with the constant `2 (1 + κ_s) ε_n`**
(`plaqDev_data_le`). -/
theorem isRegularData_data (hZ : z.term.label.NoLargeFields) :
    IsRegularData Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
      (z.term.data z.y) (2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal) :=
  hZ.isRegularData fun _ hp ↦ z.plaqDev_data_le hZ hp

/-- The data of a flat term are regular with the constant `(5/2) ε_n` ([WL]
`lem:background-averages`, the second paragraph of the proof), as `κ_s ≤ 1/4`. -/
theorem isRegularData_data_five_halves (hZ : z.term.label.NoLargeFields) :
    IsRegularData Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
      (z.term.data z.y) (5 / 2 * (Z.runData.c.ε z.n).toReal) :=
  hZ.isRegularData fun _ hp ↦ z.plaqDev_data_le_five_halves hZ hp

/-- `(5/2) ε_n ≤ a^v_1` and `5 L² B₃ ε_n ≤ a^v_1` at the order of a term. -/
theorem flatData_small :
    5 / 2 * (Z.runData.c.ε z.n).toReal ≤ Z.runData.c.a₁v ∧
      2 * ((L : ℝ) ^ 2 * (Z.runData.c.minimiser.B₃ * (5 / 2 * (Z.runData.c.ε z.n).toReal))) ≤
        Z.runData.c.a₁v := by
  have h := z.ten_mul_ε_le_a₁v
  have hε : 0 ≤ (Z.runData.c.ε z.n).toReal := ENNReal.toReal_nonneg
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast PC.odd_L.pos)
  have hBL : 1 ≤ Z.runData.c.minimiser.B₃ * (L : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le Z.runData.c.minimiser.one_le_B₃ hL
  have := le_mul_of_one_le_left hε hBL
  constructor <;> nlinarith

/-- The background of a term of the run is that of its label at its data. -/
theorem backgroundField_eq :
    z.term.backgroundField z.y =
      z.term.label.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱 (z.term.data z.y) := by
  rw [Label.backgroundField_eq, ← z.hasAxialBackground z.one_le z.y]
  rfl

/-- **The fine plaquettes of the background of a flat term** ([WL] `lem:background-averages`; Core
`thm:minimiser`(i)): `|U_n(∂p) - 1| ≤ 2 (1 + κ_s) B₃ ε_n (a₀/a_n)²` at every plaquette, in the units
of `plaq_backgroundConfig_le`.  The lemma asserts the sharper `2 B₃ ε_n`, which its proof derives
through the descent of the test functions. -/
theorem plaqDev_backgroundField_le (hZ : z.term.label.NoLargeFields)
    (p : Site Z.setting.cubeSystem.size × Fin 4 × Fin 4) :
    (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤
      2 * (1 + Z.runData.c.κs) * P.K.B₃ * (Z.runData.c.ε z.n).toReal *
        (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 := by
  obtain ⟨_, -, h⟩ := z.exists_oldTestsNumbers
  have hκ : 0 < Z.runData.c.κs := h.κs_pos
  have hε : 0 ≤ 2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal := by positivity
  have hU := (z.minimiserSetting.background_mem_constraintSet (Nat.one_le_iff_ne_zero.1 z.one_le)
    z.term.label hε (z.two_mul_one_add_κs_mul_ε_le.trans z.flatData_small.1)
    (z.isRegularData_data hZ)).1
  rw [z.backgroundField_eq, Label.backgroundField_eq]
  refine (plaqDev_extend_le_of_mem_regularFields _ _
    (mul_nonneg Z.runData.c.minimiser.B₃_nonneg hε) hU _ z.term.label.ord_le ?_).trans_eq ?_
  · have hΩ : z.term.label.toDomainSeq.Ω z.n = univ := hZ.Ω_eq_univ le_rfl
    rw [hΩ, hZ.supportPlus_eq_univ, inter_univ]
    exact subset_univ _
  · have hK : P.K.B₃ = Z.runData.c.minimiser.B₃ := Z.hasPreCouplingNumbers.B₃_eq.symm
    rw [hK]
    ring

/-- The fine plaquettes of the background of a flat term are at most `(5/2) B₃ ε_n (a₀/a_n)²` ([WL]
`lem:background-averages`, the second paragraph of the proof), as `κ_s ≤ 1/4`
(`plaqDev_backgroundField_le`). -/
theorem plaqDev_backgroundField_le_five_halves (hZ : z.term.label.NoLargeFields)
    (p : Site Z.setting.cubeSystem.size × Fin 4 × Fin 4) :
    (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤
      5 / 2 * P.K.B₃ * (Z.runData.c.ε z.n).toReal *
        (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 := by
  refine (z.plaqDev_backgroundField_le hZ p).trans ?_
  gcongr ?_ * _
  rw [mul_right_comm, mul_right_comm (5 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_right z.two_mul_one_add_κs_mul_ε_le P.K.B₃_nonneg

/-- **The plaquettes of the averages of the background of a flat term** ([WL]
`lem:background-averages`; Core `prop:regular-averages`(ii)): for `i ≤ n` those of
`V*_i = M^i(U_n)` are at most `5 B₃ ε_n L^{-2(n-i)}`. -/
theorem plaqDev_averages_le (hZ : z.term.label.NoLargeFields) {i : ℕ} (hi : i ≤ z.n)
    (p : Site (Z.setting.cubeSystem.cellNum i) × Fin 4 × Fin 4) :
    (plaqDev (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) p : ℝ) ≤
      5 * P.K.B₃ * (Z.runData.c.ε z.n).toReal * (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i) := by
  have hε : 0 ≤ (Z.runData.c.ε z.n).toReal := ENNReal.toReal_nonneg
  have hB := P.K.B₃_nonneg
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast PC.odd_L.pos)
  rw [Data.averages_apply_of_le _ _ (hi.trans z.term.label.ord_le)]
  refine (plaqDev_fieldAverage_le_two_mul_pow_of_le Z.runData.c.hr (R := univ)
    z.term.label.ord_le (fun _ _ _ _ ↦ mem_univ _) hi (by positivity) ?_
    (fun x ν ρ _ ↦ z.plaqDev_backgroundField_le_five_halves hZ (x, ν, ρ)) p
    (subset_univ _)).trans_eq ?_
  · refine le_trans (Z.runData.c.minimiser.le_regAvgSmallConst_of_two_mul_le ?_)
      (regAvgSmallConst_le_regAvgUniformConst G Z.runData.c.hr.pos.le PC.odd_L.pos)
    have hK : Z.runData.c.minimiser.B₃ = P.K.B₃ := Z.hasPreCouplingNumbers.B₃_eq
    have h := z.flatData_small.2
    rw [hK] at h
    have := le_mul_of_one_le_left (mul_nonneg hB hε) hL
    linarith
  · change 2 * _ * (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i) = _
    ring

/-- `√m L^{-2m} ≤ L^{-2}` for `L ≥ 2`, with equality at `m = 1`. -/
private theorem sqrt_mul_inv_sq_pow_le {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    √(m : ℝ) * ((x ^ 2)⁻¹) ^ m ≤ (x ^ 2)⁻¹ := by
  have hx0 : 0 < x ^ 2 := by positivity
  have h := mul_sqrt_le_pow (L := x ^ 2) (by nlinarith) le_rfl m
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hx0 m), inv_mul_eq_div, le_div_iff₀ hx0]
  linarith

/-- **The plaquettes of the averages of the background of a flat term at an earlier order** ([WL]
`lem:background-averages`): for `i < n` those of `V*_i = M^i(U_n)` are at most `c_* ε_i`, with
`c_* = 5 (1 + β₀) B₃ L⁻²`, as `ε_n ≤ (1 + β₀) √m ε_i` and `√m L^{-2m} ≤ L⁻²`, `m = n - i`. -/
theorem plaqDev_averages_le_flatAverageConst (hZ : z.term.label.NoLargeFields) {i : ℕ}
    (hi : i < z.n) (p : Site (Z.setting.cubeSystem.cellNum i) × Fin 4 × Fin 4) :
    (plaqDev (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) p : ℝ) ≤
      PC.flatAverageConst P.K.B₃ * (Z.runData.c.ε i).toReal := by
  have hB := P.K.B₃_nonneg
  have hβ := PC.β₀_pos
  have hεi : 0 ≤ (Z.runData.c.ε i).toReal := ENNReal.toReal_nonneg
  have hε : (Z.runData.c.ε z.n).toReal ≤
      (1 + PC.β₀) * √((z.n - i : ℕ) : ℝ) * (Z.runData.c.ε i).toReal := by
    rw [Z.isRunData.toReal_ε, Z.isRunData.toReal_ε]
    exact Z.setting.couplingThreshold_ref_le_mul_sqrt PC.A₀_pos.le PC.p₀_nonneg hi z.n_le
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast (by norm_num : 2 ≤ 3).trans PC.three_le_L
  calc _ ≤ 5 * P.K.B₃ * (Z.runData.c.ε z.n).toReal * (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i) :=
        z.plaqDev_averages_le hZ hi.le p
    _ ≤ 5 * P.K.B₃ * ((1 + PC.β₀) * √((z.n - i : ℕ) : ℝ) * (Z.runData.c.ε i).toReal) *
          (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i) := by gcongr
    _ = 5 * (1 + PC.β₀) * P.K.B₃ * (√((z.n - i : ℕ) : ℝ) * (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i)) *
          (Z.runData.c.ε i).toReal := by ring
    _ ≤ 5 * (1 + PC.β₀) * P.K.B₃ * ((L : ℝ) ^ 2)⁻¹ * (Z.runData.c.ε i).toReal := by
        gcongr
        exact sqrt_mul_inv_sq_pow_le hL _

/-- **The averages of the background of a flat term are regular data at an earlier order** ([WL]
`lem:background-averages`: "Core `lem:old-tests` applies as regards regularity with
`ε̂ = max (1, c_*/(2L²)) ε_i`"): for a flat label of the order `i < n`, on every set `W`, the data
with `V_i = M^i(U_n)` are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` of `lem:old-tests`
(`HistoryTests.newDataConstant`), which is at least `c_* ε_i`. -/
theorem isRegularData_averages (hZ : z.term.label.NoLargeFields) {i : ℕ} (hi : i < z.n)
    {ℓ : Label Z.setting.cubeSystem i} (hℓ : ℓ.NoLargeFields)
    {W : Finset (Site Z.setting.cubeSystem.size)} {V : Data G Z.setting.cubeSystem.toScales}
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    IsRegularData Z.runData.c.hr ℓ.toDomainSeq W V
      (Z.runData.c.historyTests.newDataConstant
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) := by
  refine hℓ.isRegularData fun p _ ↦ ?_
  rw [hV]
  refine (z.plaqDev_averages_le_flatAverageConst hZ hi p).trans ?_
  have hεi : 0 ≤ (Z.runData.c.ε i).toReal := ENNReal.toReal_nonneg
  have hF := zero_le_one.trans (PC.one_le_flatDataFactor P.K.B₃)
  have hκ : 0 ≤ Z.runData.c.historyTests.κs := z.exists_oldTestsNumbers.choose_spec.2.κs_pos.le
  calc _ ≤ 2 * (L : ℝ) ^ 2 * PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal := by
        gcongr
        exact PC.flatAverageConst_le_mul_flatDataFactor P.K.B₃
    _ ≤ (1 + Z.runData.c.historyTests.κs) *
          (2 * (L : ℝ) ^ 2 * PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
    _ = 2 * (L : ℝ) ^ 2 * (1 + Z.runData.c.historyTests.κs) *
          (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal) := by ring

/-! ### The background is the background of the earlier orders for its averages -/

section Minimality

variable {i : ℕ} {ℓ : Label Z.setting.cubeSystem i} {V : Data G Z.setting.cubeSystem.toScales}

/-- On a flat label of an order `i ≤ n`, the background `U_n` of a flat term is the minimiser in the
axial gauge for its averages, which are regular with the constant `a^v_1`. -/
theorem restrict_backgroundField_eq_axialMinimiser (hZ : z.term.label.NoLargeFields)
    (hi : i ≤ z.n) (ℓ : Label Z.setting.cubeSystem i) :
    IsRegularData Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus
        (Data.averages Z.runData.c.hr (z.term.backgroundField z.y)) Z.runData.c.a₁v ∧
      SupportField.restrict ℓ.supportPlus (z.term.backgroundField z.y) =
        axialMinimiser Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus Z.runData.c.hG Z.runData.c.𝔱
          Z.runData.c.a₀v Z.runData.c.a₁v
          (Data.averages Z.runData.c.hr (z.term.backgroundField z.y)) := by
  have hn := Nat.one_le_iff_ne_zero.1 z.one_le
  have hW : ℓ.supportPlus ⊆ z.term.label.supportPlus :=
    hZ.supportPlus_eq_univ.symm ▸ subset_univ _
  have hε : 0 ≤ 5 / 2 * (Z.runData.c.ε z.n).toReal := by positivity
  have hd := z.isRegularData_data_five_halves hZ
  obtain ⟨h₁, h₂⟩ := z.flatData_small
  rw [z.backgroundField_eq]
  exact ⟨(z.minimiserSetting.isRegularData_averages_backgroundField hn (hZ.Ω_subset hi ℓ) hW hε h₁
      h₂ hd).mono h₂,
    z.minimiserSetting.restrict_backgroundField_eq_axialMinimiser hn (hZ.Ω_subset hi ℓ) hW hε h₁ h₂
      hd⟩

/-- **The background of a flat term is minimal for its averages** ([WL] `lem:background-averages`:
"`U_{k+1}` lies in the minimal orbit of the data `V*_i`"; Core `prop:comparison`(i),
`thm:minimiser`(ii)): for a flat label of an order `i ≤ n` and data with `V_i = M^i(U_n)`, the
background `U_n` of a field of the term is a minimal configuration in
`𝔘(a^v_0) ∩ 𝔙(V)`. -/
theorem isMinimal_restrict_backgroundField (hZ : z.term.label.NoLargeFields) (hi : i ≤ z.n)
    (hℓ : ℓ.NoLargeFields)
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    IsMinimal Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus Z.runData.c.hG Z.runData.c.a₀v V
      (SupportField.restrict ℓ.supportPlus (z.term.backgroundField z.y)) := by
  obtain ⟨hreg, h⟩ := z.restrict_backgroundField_eq_axialMinimiser hZ hi ℓ
  rw [isMinimal_congr (fieldsWithData_congr
    ((hℓ.eqOnLayers hV).eqOnProblem_of_univ ℓ.containsΩOneBonds_supportPlus)), h]
  exact (z.minimiserSetting.minimiserHyp_supportPlus ℓ).isMinimal_axialMinimiser _ hreg

/-- **The background of a flat term is the background of the earlier orders for its averages** ([WL]
`lem:background-averages`: "whose configuration in the axial gauge is the background `U_i(V*_i)`";
Core `prop:comparison`(i), `def:axial-gauge`): for a flat label of an order `i ≤ n` and data with
`V_i = M^i(U_n)`, `U_i(V) = U_n`.  At `i = 0` the background is the datum
`V₀ = U_n` itself. -/
theorem backgroundField_averages_eq (hZ : z.term.label.NoLargeFields) (hi : i ≤ z.n)
    (hℓ : ℓ.NoLargeFields)
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    ℓ.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱 V = z.term.backgroundField z.y := by
  rw [Label.backgroundField_congr_of_univ _ _ (hℓ.eqOnLayers hV)]
  rcases eq_or_ne i 0 with h0 | h0
  · rw [Label.backgroundField_of_ord_eq_zero _ _ h0, Data.background_averages]
  · have hyp := (z.minimiserSetting.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
    rw [Label.backgroundField_eq, Label.background_of_ord_ne_zero _ _ h0]
    have h := (congrFun (hyp.measurableAxialMinimiser_eq Z.runData.c.𝔱) _).trans
      (z.restrict_backgroundField_eq_axialMinimiser hZ hi ℓ).2.symm
    refine (congrArg (fun U : SupportField G ℓ.supportPlus ↦ U.extend _) h).trans ?_
    rw [Data.background_averages, SupportField.extend_restrict]

end Minimality

end TestedField

/-! ### The fields of the support

The fields of a term at which its integrand does not vanish (`TermField`) are fields at which the
test function does not vanish, so the statements above hold for them. -/

namespace TermField

variable {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TermField)

/-- **A field of the support of a term is a field of the term**: `χ_n(Ω_n)` does not vanish where
the integrand does not (`mem_history`). -/
def toTestedField : Z.TestedField where
  n := z.n
  n_le := z.n_le
  one_le := z.one_le
  i := z.i
  y := z.y
  testFunction_ne_zero := z.mem_history.2

/-- `TestedField.exists_oldTestsNumbers` at a field of the support. -/
theorem exists_oldTestsNumbers :
    ∃ m, z.n = m + 1 ∧ Z.runData.c.historyTests.OldTestsNumbers Z.runData.O m :=
  z.toTestedField.exists_oldTestsNumbers

include z in
/-- `TestedField.minimiserSetting` at a field of the support. -/
theorem minimiserSetting :
    Z.runData.c.historyTests.MinimiserSetting Z.runData.c.minimiser Z.runData.c.hr Z.runData.c.hG
      Z.runData.c.eMc :=
  z.toTestedField.minimiserSetting

/-- `TestedField.toReal_ε_le_c₈` at a field of the support. -/
theorem toReal_ε_le_c₈ : (Z.runData.c.ε z.n).toReal ≤ Z.runData.O.c₈ :=
  z.toTestedField.toReal_ε_le_c₈

/-- `TestedField.ten_mul_ε_le_a₁v` at a field of the support. -/
theorem ten_mul_ε_le_a₁v :
    10 * Z.runData.c.minimiser.B₃ * (L : ℝ) ^ 2 * (Z.runData.c.ε z.n).toReal ≤
      Z.runData.c.a₁v :=
  z.toTestedField.ten_mul_ε_le_a₁v

/-- `TestedField.two_mul_one_add_κs_mul_ε_le` at a field of the support. -/
theorem two_mul_one_add_κs_mul_ε_le :
    2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal ≤
      5 / 2 * (Z.runData.c.ε z.n).toReal :=
  z.toTestedField.two_mul_one_add_κs_mul_ε_le

/-- `TestedField.plaqDev_data_le` at a field of the support. -/
theorem plaqDev_data_le (hZ : z.term.label.NoLargeFields)
    {p : Site (Z.setting.cubeSystem.cellNum z.n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    (plaqDev (z.term.data z.y z.n) p : ℝ) ≤
      2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal :=
  z.toTestedField.plaqDev_data_le hZ hp

/-- `TestedField.plaqDev_data_le_five_halves` at a field of the support. -/
theorem plaqDev_data_le_five_halves (hZ : z.term.label.NoLargeFields)
    {p : Site (Z.setting.cubeSystem.cellNum z.n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    (plaqDev (z.term.data z.y z.n) p : ℝ) ≤ 5 / 2 * (Z.runData.c.ε z.n).toReal :=
  z.toTestedField.plaqDev_data_le_five_halves hZ hp

/-- `TestedField.isRegularData_data` at a field of the support. -/
theorem isRegularData_data (hZ : z.term.label.NoLargeFields) :
    IsRegularData Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
      (z.term.data z.y) (2 * (1 + Z.runData.c.κs) * (Z.runData.c.ε z.n).toReal) :=
  z.toTestedField.isRegularData_data hZ

/-- `TestedField.isRegularData_data_five_halves` at a field of the support. -/
theorem isRegularData_data_five_halves (hZ : z.term.label.NoLargeFields) :
    IsRegularData Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
      (z.term.data z.y) (5 / 2 * (Z.runData.c.ε z.n).toReal) :=
  z.toTestedField.isRegularData_data_five_halves hZ

/-- `TestedField.flatData_small` at a field of the support. -/
theorem flatData_small :
    5 / 2 * (Z.runData.c.ε z.n).toReal ≤ Z.runData.c.a₁v ∧
      2 * ((L : ℝ) ^ 2 * (Z.runData.c.minimiser.B₃ * (5 / 2 * (Z.runData.c.ε z.n).toReal))) ≤
        Z.runData.c.a₁v :=
  z.toTestedField.flatData_small

/-- `TestedField.backgroundField_eq` at a field of the support. -/
theorem backgroundField_eq :
    z.term.backgroundField z.y =
      z.term.label.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱 (z.term.data z.y) :=
  z.toTestedField.backgroundField_eq

/-- `TestedField.plaqDev_backgroundField_le` at a field of the support. -/
theorem plaqDev_backgroundField_le (hZ : z.term.label.NoLargeFields)
    (p : Site Z.setting.cubeSystem.size × Fin 4 × Fin 4) :
    (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤
      2 * (1 + Z.runData.c.κs) * P.K.B₃ * (Z.runData.c.ε z.n).toReal *
        (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 :=
  z.toTestedField.plaqDev_backgroundField_le hZ p

/-- `TestedField.plaqDev_backgroundField_le_five_halves` at a field of the support. -/
theorem plaqDev_backgroundField_le_five_halves (hZ : z.term.label.NoLargeFields)
    (p : Site Z.setting.cubeSystem.size × Fin 4 × Fin 4) :
    (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤
      5 / 2 * P.K.B₃ * (Z.runData.c.ε z.n).toReal *
        (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 :=
  z.toTestedField.plaqDev_backgroundField_le_five_halves hZ p

/-- `TestedField.plaqDev_averages_le` at a field of the support. -/
theorem plaqDev_averages_le (hZ : z.term.label.NoLargeFields) {i : ℕ} (hi : i ≤ z.n)
    (p : Site (Z.setting.cubeSystem.cellNum i) × Fin 4 × Fin 4) :
    (plaqDev (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) p : ℝ) ≤
      5 * P.K.B₃ * (Z.runData.c.ε z.n).toReal * (((L : ℝ) ^ 2)⁻¹) ^ (z.n - i) :=
  z.toTestedField.plaqDev_averages_le hZ hi p

/-- `TestedField.plaqDev_averages_le_flatAverageConst` at a field of the support. -/
theorem plaqDev_averages_le_flatAverageConst (hZ : z.term.label.NoLargeFields) {i : ℕ}
    (hi : i < z.n) (p : Site (Z.setting.cubeSystem.cellNum i) × Fin 4 × Fin 4) :
    (plaqDev (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) p : ℝ) ≤
      PC.flatAverageConst P.K.B₃ * (Z.runData.c.ε i).toReal :=
  z.toTestedField.plaqDev_averages_le_flatAverageConst hZ hi p

/-- `TestedField.isRegularData_averages` at a field of the support. -/
theorem isRegularData_averages (hZ : z.term.label.NoLargeFields) {i : ℕ} (hi : i < z.n)
    {ℓ : Label Z.setting.cubeSystem i} (hℓ : ℓ.NoLargeFields)
    {W : Finset (Site Z.setting.cubeSystem.size)} {V : Data G Z.setting.cubeSystem.toScales}
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    IsRegularData Z.runData.c.hr ℓ.toDomainSeq W V
      (Z.runData.c.historyTests.newDataConstant
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) :=
  z.toTestedField.isRegularData_averages hZ hi hℓ hV

variable {i : ℕ} {ℓ : Label Z.setting.cubeSystem i} {V : Data G Z.setting.cubeSystem.toScales}

/-- `TestedField.restrict_backgroundField_eq_axialMinimiser` at a field of the support. -/
theorem restrict_backgroundField_eq_axialMinimiser (hZ : z.term.label.NoLargeFields)
    (hi : i ≤ z.n) (ℓ : Label Z.setting.cubeSystem i) :
    IsRegularData Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus
        (Data.averages Z.runData.c.hr (z.term.backgroundField z.y)) Z.runData.c.a₁v ∧
      SupportField.restrict ℓ.supportPlus (z.term.backgroundField z.y) =
        axialMinimiser Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus Z.runData.c.hG Z.runData.c.𝔱
          Z.runData.c.a₀v Z.runData.c.a₁v
          (Data.averages Z.runData.c.hr (z.term.backgroundField z.y)) :=
  z.toTestedField.restrict_backgroundField_eq_axialMinimiser hZ hi ℓ

/-- `TestedField.isMinimal_restrict_backgroundField` at a field of the support. -/
theorem isMinimal_restrict_backgroundField (hZ : z.term.label.NoLargeFields) (hi : i ≤ z.n)
    (hℓ : ℓ.NoLargeFields)
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    IsMinimal Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus Z.runData.c.hG Z.runData.c.a₀v V
      (SupportField.restrict ℓ.supportPlus (z.term.backgroundField z.y)) :=
  z.toTestedField.isMinimal_restrict_backgroundField hZ hi hℓ hV

/-- `TestedField.backgroundField_averages_eq` at a field of the support. -/
theorem backgroundField_averages_eq (hZ : z.term.label.NoLargeFields) (hi : i ≤ z.n)
    (hℓ : ℓ.NoLargeFields)
    (hV : V i = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) :
    ℓ.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱 V = z.term.backgroundField z.y :=
  z.toTestedField.backgroundField_averages_eq hZ hi hℓ hV

end TermField

end ParameterConstants.ChainRunSetting

/-! ### The numbers of the earlier orders for small `γ` -/

/-- **The numbers `ε̂_i = max (1, c_*/(2L²)) ε_i` satisfy the hypotheses of Core `lem:old-tests` for
small `γ`** ([WL] `lem:background-averages`: "for small `γ` this fixed multiple satisfies
`ε̂ ≤ c₈` and `C₁₂ e^{-¼ δ₂ M₂ R_{i+1}} ε̂ ≤ ϑ_i`"): on every chain run of the constants `C` at `γ`,
at every step `i < k`.  The multiple is fixed before `γ`; `ε_i` is small with the coupling, and the
tail beats the constant `max (1, c_*/(2L²)) A₀/A₁`. -/
theorem PreCouplingConstants.eventually_flatData_le {L : ℕ} (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc), ∀ i < Z.k,
        C.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
          ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
            (C.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i := by
  set F := C.flatDataFactor P.K.B₃
  have hF : 0 ≤ F := zero_le_one.trans (C.one_le_flatDataFactor _)
  filter_upwards [(ParameterConstants.TubeSetting.eventually_couplingThreshold_ref C.A₀ C.p₀
      (eventually_const_mul_le_nhds_zero F O.c₈_pos)).atConstants C,
    (ParameterConstants.TubeSetting.eventually_exp_mul_log_rpow_le 0
      (mul_nonneg O.C₁₂_nonneg hF) (div_pos O.δ₂_pos (by norm_num : (0 : ℝ) < 4))
      (div_pos C.A₁_pos C.A₀_pos)).atConstants C] with γ hsmall htail hγ Z i hi
  have hO : Z.runData.O = O := Z.hasPreCouplingNumbers.O_eq
  have ht := htail hγ Z.setting i _ (Z.setting.log_ref_le_two_mul_M₂_mul_R_succ hi)
  rw [Real.rpow_zero, mul_one, mul_right_comm, ← OldTestsConstants.tailBound_eq_mul_exp_neg_mul]
    at ht
  rw [hO, Z.isRunData.toReal_ε, Z.isRunData.ϑ_eq]
  refine ⟨hsmall hγ Z.setting i, ENNReal.ofReal_le_ofReal ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (Z.setting.couplingThreshold_ref_pos C.A₀_pos _ i).le

end WilsonLoop

end CoreLean
