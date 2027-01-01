module

public import CoreLean.WilsonLoop.Proof.BackgroundAverages
public import CoreLean.WilsonLoop.Proof.BackgroundHistory
public import CoreLean.WilsonLoop.Proof.CommonTopStep
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# The averages of the background of a flat term along the run — [WL] `lem:background-averages`

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:background-averages`: let `U_n` be the background of
a field of the term without large-field regions of `ϱ_n`, and `V*_i = M^i(U_n)`.  Then `V*_i` is a
field of the term without large-field regions of `ϱ_i`, every factor of its test function equals one
there for `i < n`, `U_n` is the background `U_i(V*_i)` of that term, and the fine plaquettes of
`U_n` are at most `2 B₃ ε_n L^{-2n}`.  This file joins the two halves of the lemma, the background
of a flat term (`Proof/BackgroundAverages.lean`) and the descent of the tests
(`Proof/BackgroundHistory.lean`), and proves the lemma on every chain run for small `γ`.

## The integrand at the averages

A field of a term in the sense of the Core (`def:density`(iv)) has a history along the formation of
the term, and `χ_i ≠ 0` there.  These hold where the integrand does not vanish
(`TubeSetting.hasHistorySupport_historyDensity`), so it is enough that the integrand of some flat
term is positive at `V*_i`.  By induction on `i` one term is continuous on the region
`TubeSetting.topReach`, which contains `V*_i`, and positive at the averages `V*_i` of all flat
backgrounds of the orders `m ≥ i`: a step carries the positivity at the fields `V^{(i)}` of a set of
block fields to the set (`ChainRunSetting.exists_isCommonPositiveTopAt_succ`), and the field
`V^{(i)}` of `V*_{i+1}` is `V*_i` (`HistoryTests.IsFlatBackground.torusReference_averages`).

## Main definitions

* `ParameterConstants.ChainRunSetting.flatAverages`: the averages of the order `j` of all flat
  backgrounds of the orders `m ≥ j`.
* `ParameterConstants.ChainRunSetting.IsPositiveAtFlatAverages`: a flat term continuous on
  `topReach j` and positive on `flatAverages j`.
* `ParameterConstants.ChainRunSetting.TestedField.HasBackgroundAverages`: the assertions of the
  lemma for a field of a term.

## Main statements

* `ChainRunSetting.IsPositiveAtFlatAverages.exists_child`: such a term is the origin of one of the
  next order.
* `ChainRunSetting.hasCommonPositiveTop_flatAverages`: one flat term of `ϱ^h_j` is positive on
  `flatAverages j`.
* `ChainRunSetting.hasContinuousPositiveTopTerm_of_isFlatBackground`: a flat term of `ϱ^h_i` is
  continuous on `topReach i` and positive at the averages of a flat background.
* `ChainRunSetting.exists_integrand_ne_zero_of_isFlatBackground`: the averages are fields of the
  flat terms of the run.
* `ChainRunSetting.TestedField.isFlatBackground`: the background of a flat term is a flat
  background.
* `PreCouplingConstants.eventually_hasBackgroundAverages`: **[WL] `lem:background-averages`**.

## References

* [WL], `lem:background-averages` and its proof.
* Core (`BALABAN_CORE.tex`), `def:density`(iv), `def:history`, `lem:step-term`, `thm:minimiser`,
  `prop:comparison`(i), `lem:old-tests`.
-/

@[expose] public section

open Finset Filter

open scoped ComplexOrder Topology ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-! ### The integrands of the run at the averages of a flat background -/

section FlatBackground

variable [ConnectedSpace G.carrier] (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n ≤ Z.k)
  {ε : ℕ → ℝ} {U : GField G Z.setting.cubeSystem.size}
  (h : Z.runData.c.historyTests.IsFlatBackground Z.runData.O n hn ε U)
  (hχ : Z.runData.c.historyTests.regionTest n hn univ
    (Data.averages Z.runData.c.historyTests.cubeTest.hr U n) ≠ 0)
include h hχ

/-- **The averages of a flat background lie in the region which the fluctuations of the flat terms
reach** (`TubeSetting.topReach`): their plaquettes are strictly below the levels
`ε' = 2 L² (1 + κ_s) max {ε_i, δ̄_i}` of the steps of the run
(`HistoryTests.IsFlatBackground.plaqDev_averages_lt`). -/
theorem averages_mem_topReach_of_isFlatBackground {i : ℕ} (hi : i ≤ n) :
    Data.averages Z.runData.c.historyTests.cubeTest.hr U i ∈
      Z.setting.topReach Z.runData Z.run.β Z.run.x i (hi.trans hn) := by
  cases i with
  | zero => exact Set.mem_univ _
  | succ i =>
    refine Z.setting.mem_topReach_succ_of_plaqDev_ne _ _ _ (hi.trans hn) fun σ hσ j _ p _ ↦ ?_
    rw [(Z.runData.isConstruction_of_mem_stepData hσ).2.2.ε_eq j]
    exact (h.plaqDev_averages_lt (Z.isStepNumbers i (hi.trans hn)).minimiserSetting
      Z.isRunData.isOldTestsConstants hχ hi (le_max_left _ _) p).ne

end FlatBackground

/-! ### One flat term for all flat backgrounds of the later orders -/

section CommonIndex

variable (Z : PC.ChainRunSetting G P eMc O Hc)

/-- The averages `V*_j = M^j(U)` of all flat backgrounds `U` of all orders `m ≥ j` of the run at
whose average of the order `m` the test `χ_m(𝕋)` does not vanish ([WL] `lem:background-averages`).
The numbers `ε` of the flat background may depend on `U`. -/
def flatAverages (j : ℕ) : Set (GField G (Z.setting.cubeSystem.cellNum j)) :=
  {V | ∃ (m : ℕ) (hm : m ≤ Z.k) (ε : ℕ → ℝ) (U : GField G Z.setting.cubeSystem.size), j ≤ m ∧
    Z.runData.c.historyTests.IsFlatBackground Z.runData.O m hm ε U ∧
    Z.runData.c.historyTests.regionTest m hm univ
      (Data.averages Z.runData.c.historyTests.cubeTest.hr U m) ≠ 0 ∧
    Data.averages Z.runData.c.historyTests.cubeTest.hr U j = V}

variable {Z} in
/-- **A flat term positive at the averages of all later flat backgrounds** ([WL]
`lem:background-averages`): the term `i` of `ϱ^h_j` is without large-field regions and, in its
block coordinate, continuous on `topReach j` and positive on `flatAverages j`. -/
def IsPositiveAtFlatAverages {j : ℕ} (hj : j ≤ Z.k) (i : (Z.density j hj).Index) : Prop :=
  (Z.density j hj).IsCommonPositiveTopAt hj
    (Z.setting.topReach Z.runData Z.run.β Z.run.x j hj) (Z.flatAverages j) i

variable [ConnectedSpace G.carrier]

variable {Z} in
/-- **A flat term positive at the averages of all later flat backgrounds has a child of the same
kind** ([WL] `lem:background-averages`, `eq:carried-step`; Core `lem:step-term`): the field
`V^{(j)}` of `V*_{j+1}` is `V*_j`, so that the step carries the positivity on `flatAverages j` to
`flatAverages (j + 1)`. -/
theorem IsPositiveAtFlatAverages.exists_child {j : ℕ} {hj : j + 1 ≤ Z.k}
    {i : (Z.density j (Nat.le_of_succ_le hj)).Index}
    (hi : IsPositiveAtFlatAverages (Nat.le_of_succ_le hj) i) :
    ∃ p, Z.parent hj p = i ∧ Z.HasFlatFreshTerm hj p ∧ IsPositiveAtFlatAverages hj p := by
  have hS := (Z.isStepNumbers j hj).minimiserSetting
  have hO := Z.isRunData.isOldTestsConstants
  refine Z.exists_isCommonPositiveTopAt_succ hj _ ?_
    (Density.IsCommonPositiveTopAt.mono hi subset_rfl ?_)
  · rintro _ ⟨m, hm, ε, U, hjm, h, hχ, rfl⟩
    rw [h.torusReference_averages hS hjm, h.labelTest_eq_one hS hO hχ hjm]
    exact ⟨h.regionTest_ne_zero hS hO hχ hjm,
      h.continuousAt_regionTest hS hO hχ (Nat.le_of_succ_le hjm) _, one_ne_zero,
      averages_mem_topReach_of_isFlatBackground Z hm h hχ (Nat.le_of_succ_le hjm)⟩
  · rintro _ ⟨_, ⟨m, hm, ε, U, hjm, h, hχ, rfl⟩, rfl⟩
    exact ⟨m, hm, ε, U, Nat.le_of_succ_le hjm, h, hχ, (h.torusReference_averages hS hjm).symm⟩

/-- **One flat term is positive at the averages of all flat backgrounds of the later orders**
([WL] `lem:background-averages`; Core `lem:step-term`): at every order `j ≤ k` a single term of
`ϱ^h_j` without large-field regions is, in its block coordinate, continuous on `topReach j` and
positive on `flatAverages j`.  By induction on `j`: the term of `ϱ₀` is positive at every field,
and the step carries the property to a term made from the given one
(`IsPositiveAtFlatAverages.exists_child`). -/
theorem hasCommonPositiveTop_flatAverages (j : ℕ) (hj : j ≤ Z.k) :
    (Z.density j hj).HasCommonPositiveTop hj
      (Z.setting.topReach Z.runData Z.run.β Z.run.x j hj) (Z.flatAverages j) := by
  induction j with
  | zero => exact Density.hasCommonPositiveTop_initial _ _ _ _
  | succ j ih =>
    have ⟨_, hi⟩ := ih (Nat.le_of_succ_le hj)
    have ⟨p, _, _, hp⟩ := IsPositiveAtFlatAverages.exists_child (hj := hj) hi
    exact ⟨p, hp⟩

end CommonIndex

section FlatBackground

variable [ConnectedSpace G.carrier] (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n ≤ Z.k)
  {ε : ℕ → ℝ} {U : GField G Z.setting.cubeSystem.size}
  (h : Z.runData.c.historyTests.IsFlatBackground Z.runData.O n hn ε U)
  (hχ : Z.runData.c.historyTests.regionTest n hn univ
    (Data.averages Z.runData.c.historyTests.cubeTest.hr U n) ≠ 0)
include h hχ

/-- **A flat term of the run is positive at the averages of a flat background** ([WL]
`lem:background-averages`; Core `lem:step-term`): at every order `i ≤ n` some term of `ϱ^h_i`
without large-field regions is, in its block coordinate, continuous on `topReach i` and positive at
`V*_i`.  This is `hasCommonPositiveTop_flatAverages` at one field. -/
theorem hasContinuousPositiveTopTerm_of_isFlatBackground {i : ℕ} (hi : i ≤ n) :
    (Z.density i (hi.trans hn)).HasContinuousPositiveTopTerm (hi.trans hn)
      (Z.setting.topReach Z.runData Z.run.β Z.run.x i (hi.trans hn))
      (Data.averages Z.runData.c.historyTests.cubeTest.hr U i) :=
  Density.hasCommonPositiveTop_singleton.1 <|
    (Z.hasCommonPositiveTop_flatAverages i (hi.trans hn)).mono subset_rfl <|
      Set.singleton_subset_iff.2 ⟨n, hn, ε, U, hi, h, hχ, rfl⟩

/-- **The averages of a flat background are fields of the flat terms of the run** ([WL]
`lem:background-averages`: "for every `i ≤ k` the field `V^*_i` is a field of the term without
large-field regions of `ϱ_i`"): at every order `i ≤ n` some term of `ϱ^h_i` without large-field
regions has a field with the block field `V*_i` at which its integrand does not vanish.  This field
is one of the term in the sense of Core `def:density`(iv): it lies in the history set of the term,
where the data of the term have a history along the formation of the term itself, and the test
function of the term does not vanish at it. -/
theorem exists_integrand_ne_zero_of_isFlatBackground {i : ℕ} (hi : i ≤ n) :
    ∃ i₀, ((Z.density i (hi.trans hn)).term i₀).label.NoLargeFields ∧
      ∃ y, ((Z.density i (hi.trans hn)).term i₀).toBlock y =
          Data.averages Z.runData.c.historyTests.cubeTest.hr U i ∧
        ((Z.density i (hi.trans hn)).term i₀).integrand y ≠ 0 ∧
        y ∈ ((Z.density i (hi.trans hn)).term i₀).history ∧
        ((Z.density i (hi.trans hn)).term i₀).testFunction Z.runData.c y ≠ 0 ∧
        ((Z.density i (hi.trans hn)).term i₀).formation.HasHistory Z.runData.c.historyNumbers
          (((Z.density i (hi.trans hn)).term i₀).data y) := by
  obtain ⟨i₀, hℓ, hf, -, hpos⟩ := hasContinuousPositiveTopTerm_of_isFlatBackground Z hn h hχ hi
  have hs := Z.setting.hasHistorySupport_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory (hi.trans hn)
    (fun j hj ↦ Z.isStepNumbers j (hj.trans_le (hi.trans hn))) i₀ _ hpos.ne'
  exact ⟨i₀, Label.noLargeFields_iff_eq_top.2 hℓ, _, DensityTerm.toBlock_blockEquiv_symm _ _ _,
    hpos.ne', hs.1, hs.2,
    Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x (hi.trans hn) i₀ _ hs.1⟩

end FlatBackground

/-! ### The background of a flat term is a flat background -/

namespace TestedField

variable {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TestedField)

/-- **The background of a flat term has the block field as its average** (Core, `thm:minimiser`(i),
`def:regular-fields`(ii); [WL] `lem:background-averages`: `V*_{k+1} = V_{k+1}`): `M^n(U_n) = V_n` at
a field of the term, as every bond of the order `n` is one of the layer `n`. -/
theorem averages_backgroundField_self (hZ : z.term.label.NoLargeFields) :
    Data.averages Z.runData.c.hr (z.term.backgroundField z.y) z.n = z.term.toBlock z.y := by
  have hU := (z.minimiserSetting.background_mem_constraintSet (Nat.one_le_iff_ne_zero.1 z.one_le)
    z.term.label (by positivity) z.flatData_small.1 (z.isRegularData_data_five_halves hZ)).2
  rw [Data.averages_apply_of_le _ _ z.term.label.ord_le, z.backgroundField_eq,
    Label.backgroundField_eq, ← z.data_self]
  have hW (x) : x ∈ z.term.label.supportPlus := hZ.supportPlus_eq_univ ▸ mem_univ x
  have hΩ : z.term.label.toDomainSeq.Ω z.n = univ := hZ.Ω_eq_univ le_rfl
  have hΩ' : z.term.label.toDomainSeq.Ω (z.n + 1) = ∅ := z.term.label.Ω_of_lt _ z.n.lt_succ_self
  funext μ x
  exact hU z.n z.term.label.ord_le (μ, x)
    (z.term.label.toDomainSeq.mem_layerBonds.2 (by simp [hΩ, hΩ'])) (hW _) (hW _)

/-- **`χ_n(𝕋)` does not vanish at `M^n(U_n) = V_n`** at a field of a flat term. -/
theorem regionTest_averages_ne_zero (hZ : z.term.label.NoLargeFields) :
    Z.runData.c.historyTests.regionTest z.n z.n_le univ
      (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) z.n) ≠ 0 := by
  have hχ : Z.runData.c.historyTests.labelTest z.term.label (z.term.toBlock z.y) ≠ 0 :=
    z.testFunction_ne_zero
  rwa [HistoryTests.labelTest_of_relicsAt_eq_empty _ _
    (subset_empty.1 (hZ.relics_eq_empty ▸ z.term.label.relicsAt_subset z.n)),
    hZ.Ω_eq_univ le_rfl, ← z.averages_backgroundField_self hZ] at hχ

/-- **The background of a flat term is a flat background** ([WL] `lem:background-averages`, the
first paragraphs of the proof), with the numbers `ε̂_i = max (1, c_*/(2L²)) ε_i`, if these satisfy
the hypotheses `ε̂_i ≤ c₈` and `C₁₂ e^{-¼ δ₂ M₂ R_{i+1}} ε̂_i ≤ ϑ_i` of Core `lem:old-tests`, as
they do for small `γ` (`PreCouplingConstants.eventually_flatData_le`). -/
theorem isFlatBackground (hZ : z.term.label.NoLargeFields)
    (hε : ∀ i < z.n, PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
      ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i) :
    Z.runData.c.historyTests.IsFlatBackground Z.runData.O z.n z.n_le
      (fun i ↦ PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)
      (z.term.backgroundField z.y) where
  numbers i hi := Z.hasPlaquetteHistories.2.oldTestsNumbers i (hi.trans_le z.n_le)
  usesMeanTransports := (Z.isStepNumbers 0 (z.one_le.trans z.n_le)).usesMeanTransports
  ε_le i _ := by
    refine ENNReal.le_ofReal_iff_toReal_le ((Z.isRunData.ε_eq i).trans_ne ENNReal.ofReal_ne_top)
      (mul_nonneg (zero_le_one.trans (PC.one_le_flatDataFactor _)) ENNReal.toReal_nonneg) |>.2 ?_
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (PC.one_le_flatDataFactor _)
  le_c₈ i hi := (hε i hi).1
  tailBound_mul_le i hi := (hε i hi).2
  isRegularData _ hi := z.isRegularData_averages hZ hi (Label.noLargeFields_iff_eq_top.2 rfl) rfl
  backgroundField_eq _ hi :=
    z.backgroundField_averages_eq hZ hi (Label.noLargeFields_iff_eq_top.2 rfl) rfl

/-! ### The lemma -/

/-- **The assertions of [WL] `lem:background-averages`** for a field of a term of the order `n`,
with the background `U_n` and the averages `V*_i = M^i(U_n)`. -/
structure HasBackgroundAverages : Prop where
  /-- `V*_n = V_n`. -/
  averages_self :
    Data.averages Z.runData.c.hr (z.term.backgroundField z.y) z.n = z.term.toBlock z.y
  /-- `V*_i` is a field of a term without large-field regions of `ϱ^h_i`, `i ≤ n` (Core
  `def:density`(iv)): its integrand and its test function do not vanish there, and the data have a
  history along the formation of this term. -/
  exists_field : ∀ i (hi : i ≤ z.n), ∃ i₀,
    ((Z.density i (hi.trans z.n_le)).term i₀).label.NoLargeFields ∧
      ∃ y, ((Z.density i (hi.trans z.n_le)).term i₀).toBlock y =
          Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i ∧
        ((Z.density i (hi.trans z.n_le)).term i₀).integrand y ≠ 0 ∧
        y ∈ ((Z.density i (hi.trans z.n_le)).term i₀).history ∧
        ((Z.density i (hi.trans z.n_le)).term i₀).testFunction Z.runData.c y ≠ 0 ∧
        ((Z.density i (hi.trans z.n_le)).term i₀).formation.HasHistory Z.runData.c.historyNumbers
          (((Z.density i (hi.trans z.n_le)).term i₀).data y)
  /-- Every factor of the test function `χ_i` equals one at `V*_i`, `i < n`: it is one on every set
  of sites. -/
  regionTest_eq_one : ∀ i (hi : i < z.n) (X : Finset (Site Z.setting.cubeSystem.size)),
    Z.runData.c.historyTests.regionTest i (hi.le.trans z.n_le) X
      (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) i) = 1
  /-- `U_n` is minimal for the data `V*_i` of a flat label of the order `i ≤ n`. -/
  isMinimal : ∀ i ≤ z.n, ∀ ℓ : Label Z.setting.cubeSystem i, ℓ.NoLargeFields →
    IsMinimal Z.runData.c.hr ℓ.toDomainSeq ℓ.supportPlus Z.runData.c.hG Z.runData.c.a₀v
      (Data.averages Z.runData.c.hr (z.term.backgroundField z.y))
      (SupportField.restrict ℓ.supportPlus (z.term.backgroundField z.y))
  /-- `U_i(V*_i) = U_n` for a flat label of the order `i ≤ n`. -/
  backgroundField_eq : ∀ i ≤ z.n, ∀ ℓ : Label Z.setting.cubeSystem i, ℓ.NoLargeFields →
    ℓ.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱
      (Data.averages Z.runData.c.hr (z.term.backgroundField z.y)) = z.term.backgroundField z.y
  /-- `|U_n(∂p) - 1| ≤ 2 B₃ ε_n (a₀/a_n)²` at every fine plaquette, with `(a₀/a_n)² = L^{-2n}`. -/
  plaqDev_le : ∀ p : Site Z.setting.cubeSystem.size × Fin 4 × Fin 4,
    (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤ 2 * P.K.B₃ * (Z.runData.c.ε z.n).toReal *
      (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2

/-- **[WL] `lem:background-averages`** for a flat term of a run whose numbers `ε̂_i` satisfy the
hypotheses of Core `lem:old-tests` below its order. -/
theorem hasBackgroundAverages [ConnectedSpace G.carrier] (hZ : z.term.label.NoLargeFields)
    (hε : ∀ i < z.n, PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
      ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i) :
    z.HasBackgroundAverages := by
  have h := z.isFlatBackground hZ hε
  have hS := z.minimiserSetting
  have hO := Z.isRunData.isOldTestsConstants
  have hχ := z.regionTest_averages_ne_zero hZ
  exact
    { averages_self := z.averages_backgroundField_self hZ
      exists_field := fun _ hi ↦ exists_integrand_ne_zero_of_isFlatBackground Z z.n_le h hχ hi
      regionTest_eq_one := fun _ hi X ↦ h.regionTest_eq_one hS hO hχ hi X
      isMinimal := fun _ hi _ hℓ ↦ z.isMinimal_restrict_backgroundField hZ hi hℓ rfl
      backgroundField_eq := fun _ hi _ hℓ ↦ z.backgroundField_averages_eq hZ hi hℓ rfl
      plaqDev_le := fun p ↦ by
        rw [← Z.hasPreCouplingNumbers.B₃_eq]
        exact h.plaqDev_le hS hO hχ (Nat.one_le_iff_ne_zero.1 z.one_le) p }

end TestedField

end ParameterConstants.ChainRunSetting

/-- **[WL] `lem:background-averages`** (the averages of the background): for the constants `C`
chosen before `γ` and all small `γ`, at every field of a term without large-field regions of a chain
run, of any order `1 ≤ n ≤ k`, the averages `V*_i = M^i(U_n)` of its background have the assertions
of the lemma (`ChainRunSetting.TestedField.HasBackgroundAverages`).  Of the fields of a term (Core
`def:density`(iv)) only `χ_n ≠ 0` is asked: neither the history of the data nor a nonzero integrand
is needed at the given field.  At a field of the support `z : Z.TermField` it applies to
`z.toTestedField`. -/
theorem PreCouplingConstants.eventually_hasBackgroundAverages [ConnectedSpace G.carrier] {L : ℕ}
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TestedField),
        z.term.label.NoLargeFields → z.HasBackgroundAverages := by
  filter_upwards [C.eventually_flatData_le P eMc O Hc] with γ h hγ Z z hZ
  exact z.hasBackgroundAverages hZ fun i hi ↦ h hγ Z i (hi.trans_le z.n_le)

end CoreLean.WilsonLoop
