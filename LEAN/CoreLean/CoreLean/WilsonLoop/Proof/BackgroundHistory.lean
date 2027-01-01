module

public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.StepTopLayer
public import CoreLean.WilsonLoop.Core.StepOuterWeightContinuity
public import CoreLean.WilsonLoop.Core.TrivialStepWeight
public import CoreLean.WilsonLoop.Core.TrivialTerm
public import CoreLean.WilsonLoop.Proof.InductiveStepData

/-!
# The averages of a flat background pass the tests and have a history — `lem:background-averages`

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:background-averages`: let `U` be the background of
a field of the term without large-field regions of the order `n = k + 1`, and `V*_i = M^i(U)`.
Every factor of the test function `χ_i` equals one at `V*_i` for `i < n`, the fine plaquettes of
`U` satisfy `|U(∂p) - 1| ≤ 2 B₃ ε_n L^{-2n}`, and the data `V*` have a history.  This file proves
these assertions (the last two paragraphs of the proof of the lemma, "Descending from `i = k` to
`0`") from the regularity of the averages and the identity `U_i(V*_i) = U` of the backgrounds, the
subject of the first paragraphs of that proof.

## The argument

At a step `i + 1` whose region `Ω_{i+1}` is the torus, suppose that the plaquette factors of the
step do not vanish at `V*_i` and that the evaluation field `V^{(i)}` of the step is `V*_i`.  Core
`lem:old-tests`(iii) then compares `V*_i` itself with the reference fields of the cubes, so that
`f'_{□'}(V*_i) ≤ C₁₂ e^{-¼ δ₂ M₂ R_{i+1}} ε̂ ≤ ϑ_i`; the deviation factors are one, the tests of the
step pass, and `lem:old-tests`(i) gives `χ_i = 1`.  The plaquette factors of the step `i` are those
of `χ_i`, since `M(V*_{i-1}) = V*_i`, and the argument descends.

## Main definitions

* `Label.Formation.IsFlat`: every step of the formation has `Λ_{j+1} = 𝕋`.
* `HistoryTests.IsFlatBackground`: the hypotheses on a fine field `U` below the order `n`.

## Main statements

* `OldTestsConstants.Holds.deviation_le_of_stepEvaluationField_eq`: `lem:old-tests`(iii) at a field
  which is its own evaluation field.
* `OldTestsConstants.Holds.deviationTestProduct_eq_one`, `.stepTestsPass_of_region_eq_univ`,
  `.regionTest_eq_one`: one step of the descent.
* `HistoryTests.IsFlatBackground.regionTest_eq_one`, `.labelTest_eq_one`, `.stepTestsPass`: the
  descent.
* `HistoryTests.OldTestsNumbers.two_mul_ε_succ_lt_newDataConstant`: the bound of the plaquettes
  from a test at the order `i + 1` lies strictly below the level of the step `i`.
* `HistoryTests.IsFlatBackground.plaqDev_le`: the bound of the fine plaquettes.
* `HistoryTests.IsFlatBackground.hasHistory`: the averages have a history.
* `HistoryTests.IsFlatBackground.torusReference_averages`, `.plaqDev_averages_lt`,
  `.continuousAt_regionTest`: `V^{(i)} = V*_i` at the block field `V*_{i+1}`, the plaquettes of the
  averages lie strictly below the levels of the steps, and the test functions are continuous there.
  `Proof/BackgroundAveragesRun.lean` derives from them that at every order the integrand of some
  flat term of the run does not vanish at the average.

## Implementation notes

* A label without large-field regions is `Label.top` (`Label.noLargeFields_iff_eq_top`), so that
  the background, the test function and the sequence of domains of such a label depend on its order
  only (`Label.NoLargeFields.eq`), whether a step or an operation formed it.
* The flat choice of a step is the choice `(𝕋, ∅, 𝕋)` of the index `Label.univStepTermIndex`.  The
  tests of a step read its region `Ω_{n+1}` only, so the lemmas on one step ask `Ω_{n+1} = 𝕋`.

## References

* [WL], `lem:background-averages` and its proof.
* Core (`BALABAN_CORE.tex`), `lem:old-tests`, `def:step-regions`, `def:history`,
  `eq:evaluation-field`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### Flat steps -/

/-- The cubes of `𝗌_{n+1}` in `𝕋^{∼-1}` are all the cubes. -/
@[simp]
theorem CubeSystem.innerCubes_univ {n : ℕ} {hk : n < C.k} :
    C.innerCubes hk (univ : Finset (C.r (n + 1) hk).Idx) = univ :=
  eq_univ_of_forall fun c ↦ by simp

namespace Label

variable {n : ℕ} {ℓ ℓ' : Label C n} {hk : n < C.k}

/-- **Labels of one order without large-field regions are equal** (`noLargeFields_iff_eq_top`). -/
theorem NoLargeFields.eq (h : ℓ.NoLargeFields) (h' : ℓ'.NoLargeFields) : ℓ = ℓ' :=
  (noLargeFields_iff_eq_top.1 h).trans (noLargeFields_iff_eq_top.1 h').symm

/-- **The background without large-field regions depends on the order and the data only** ([WL]
`lem:background-averages`): it is the same after a step and after an operation. -/
theorem NoLargeFields.backgroundField_eq (h : ℓ.NoLargeFields) (h' : ℓ'.NoLargeFields)
    (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (V : Data G C.toScales) :
    ℓ.backgroundField P 𝔱 V = ℓ'.backgroundField P 𝔱 V := by
  rw [h.eq h']

/-- **A step forms a label without large-field regions exactly for `Λ_{n+1} = 𝕋`**. -/
theorem noLargeFields_step_iff {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} :
    (ℓ.step σ hLR).NoLargeFields ↔ σ.newΛ = univ := by
  rw [NoLargeFields, step_Λ_succ, ← (C.r (n + 1) hk).unionSites_inj, unionSites_univ]

/-- **The flat step** `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` forms a label without large-field
regions. -/
theorem NoLargeFields.step_univ (h : ℓ.NoLargeFields) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step (univStepTermIndex h : ℓ.StepTermIndex hk).choice hLR).NoLargeFields :=
  noLargeFields_step_iff.2 (StepTermIndex.newΛ_choice _)

/-- At `Ω_{n+1} = 𝕋` the tests of a step are taken at every cube. -/
theorem stepTestRegion_of_eq_univ {Ω : ℓ.newRegions hk} (hΩ : Ω.1 = univ) :
    ℓ.stepTestRegion Ω = univ := by
  rw [stepTestRegion, hΩ, univ_subset_iff.1 (subset_enlargeIter 2 univ), unionSites_univ]

namespace Formation

/-- **A flat formation**: every step has `Λ_{j+1} = 𝕋`, with any operations between the steps
(which find no component to treat, `IsFlat.noLargeFields`). -/
def IsFlat : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Prop
  | _, _, .zero => True
  | _, _, .step f _ σ _ => f.IsFlat ∧ σ.newΛ = univ
  | _, _, .operation f _ _ => f.IsFlat

/-- A flat formation forms a label without large-field regions. -/
theorem IsFlat.noLargeFields {f : ℓ.Formation} (hf : f.IsFlat) : ℓ.NoLargeFields := by
  induction f with
  | zero => exact noLargeFields_iff_Z_eq_empty.2 (Z_zero _)
  | step f hk σ hLR _ => exact noLargeFields_step_iff.2 hf.2
  | operation f ρ hLR ih =>
    exact noLargeFields_iff_eq_top.2 (rLabel_eq_top (noLargeFields_iff_eq_top.1 (ih hf)) ρ hLR)

/-- **The label without large-field regions of the order `n` has a flat formation**, by `n` flat
steps. -/
theorem exists_isFlat {n : ℕ} (hn : n ≤ C.k) (hLR : ∀ j < n, 27 < 8 * C.L * C.R (j + 1)) :
    ∃ f : (top C n hn).Formation, f.IsFlat := by
  induction n with
  | zero =>
    rw [← eq_top_of_ord_zero (Label.zero C)]
    exact ⟨.zero, trivial⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hn) fun j hj ↦ hLR j (hj.trans n.lt_succ_self)
    have h := hf.noLargeFields.step_univ (hk := hn) (hLR n n.lt_succ_self)
    rw [← noLargeFields_iff_eq_top.1 h]
    exact ⟨f.step hn _ _, hf, StepTermIndex.newΛ_choice _⟩

end Formation

end Label

/-! ### The averages of a fine field as data -/

namespace Data

variable {S : Scales} {r : ℝ} (hr : G.IsLogRadius r) (U : GField G S.size)

/-- **`M(M^i(U)) = M^{i+1}(U)`** for the data of the averages of a fine field. -/
theorem stepAverage_averages {i : ℕ} (hi : i + 1 ≤ S.k) :
    stepAverage S hr i hi (averages hr U i) = averages hr U (i + 1) := by
  rw [averages_apply_of_le hr U hi, averages_apply_of_le hr U (Nat.le_of_succ_le hi),
    fieldAverage_succ_eq_stepAverage]

/-- **The data after a step from the averages of a fine field are these averages.** -/
@[simp]
theorem afterStep_averages {i : ℕ} (hi : i + 1 ≤ S.k) :
    afterStep hr i hi (averages hr U) (averages hr U i) = averages hr U := by
  rw [afterStep, withStep, Function.update_eq_self, stepAverage_averages, Function.update_eq_self]

end Data

/-! ### One step of the descent -/

namespace OldTestsConstants.Holds

variable {H : HistoryTests C G} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **`lem:old-tests`(iii) at a field which is its own evaluation field** ([WL]
`lem:background-averages`, "Part (iii) … requires no deviation bound"): if the plaquette factors of
the step do not vanish at `V_n` and `V^{(n)} = V_n` on the bonds of the test of a cube `□'` of
`𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`, then `f'_{□'}(V_n) ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`. -/
theorem deviation_le_of_stepEvaluationField_eq (h : O.Holds H eM₁ R₂ B₃)
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    (hV : ∀ b ∈ deviationBonds n hk c,
      H.stepEvaluationField ℓ σ hLR W.sites V Vn b.1 b.2 = Vn b.1 b.2) :
    H.deviation n hk c Vn ≤ ENNReal.ofReal (O.tailBound C (n + 1) * ε) := by
  have htest :
      H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤ := by
    intro htop
    refine H.plaquetteTestProduct_ne_zero_iff.1 hP c
      (Label.mem_inner_stepTestRegion_of_mem_innerCubes hc) ?_
    rw [htop, ENNReal.top_div_of_ne_top hnum.ε_succ_ne_top, softChi_top]
  rw [H.deviation_of_test_ne_top htest]
  refine Finset.sup_le fun b hb ↦ ?_
  rw [← bondDeviation_congr (hV b hb) rfl]
  exact h.bondDeviation_reference_le_of_mem_innerCubes hnum hP hreg hc hb

variable (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n) (hσ : σ.region.1 = univ)
  (hP : H.plaquetteTestProduct n hk univ Vn ≠ 0) (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε)
  (hV : H.stepEvaluationField ℓ σ hLR W.sites V Vn = Vn)
include h hnum hσ hP hreg hV

/-- **`f'_{□'}(V_n) ≤ ϑ_n` at every cube `□'` of `𝗌_{n+1}`** for a flat step and a field which is
its own evaluation field ([WL] `lem:background-averages`). -/
theorem deviation_le_ϑ (c : (C.s (n + 1) hk).Idx) : H.deviation n hk c Vn ≤ H.ϑ n := by
  have hP' : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 := by
    rwa [Label.stepTestRegion_of_eq_univ hσ]
  refine (h.deviation_le_of_stepEvaluationField_eq hnum hP'
    (h.oldTestsNewRegular hnum hP' hreg) ?_ fun b _ ↦ by rw [hV]).trans hreg.tailBound_mul_le
  rw [hσ, CubeSystem.innerCubes_univ]
  exact mem_univ c

/-- **The deviation factors of a flat step are one** at a field which is its own evaluation field:
their thresholds are `2 ϑ_n`, and `f'_{□'}(V_n) ≤ ϑ_n` (`deviation_le_ϑ`). -/
theorem deviationTestProduct_eq_one : H.deviationTestProduct n hk univ Vn = 1 :=
  prod_eq_one fun c _ ↦ softChi_eq_one hnum.κs_pos <| ENNReal.div_le_of_le_mul <| by
    rw [one_mul]
    exact (h.deviation_le_ϑ hnum hσ hP hreg hV c).trans (le_mul_of_one_le_left' one_le_two)

/-- **The tests of a flat step pass** at a field which is its own evaluation field, if the
plaquette factors do not vanish. -/
theorem stepTestsPass_of_region_eq_univ : H.StepTestsPass ℓ σ Vn := by
  rw [HistoryTests.StepTestsPass, Label.stepTestRegion_of_eq_univ hσ,
    h.deviationTestProduct_eq_one hnum hσ hP hreg hV]
  exact ⟨hP, one_ne_zero⟩

/-- **One step of the descent** ([WL] `lem:background-averages`): every factor of the test function
`χ_n` equals one, on every set `X` of sites (`lem:old-tests`(i); `χ₀ = 1`). -/
theorem regionTest_eq_one (X : Finset (Site C.size)) : H.regionTest n hk.le X Vn = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact H.regionTest_zero ..
  · rw [H.regionTest_of_ne_zero hn]
    refine prod_eq_one fun c _ ↦ h.softChi_plaquetteTest_eq_one hn hnum
      (h.stepTestsPass_of_region_eq_univ hnum hσ hP hreg hV) ?_
    rw [hσ, univ_subset_iff.1 (subset_enlarge univ), unionSites_univ]
    exact mem_inner.2 (subset_univ _)

end OldTestsConstants.Holds

/-! ### The history of data along a flat formation -/

/-- **Data have a history along a flat formation** (Core, `def:history`) if each is the average of
the one before, the tests of the steps pass on the torus and the test functions `χ_i(𝕋)` do not
vanish.  The operations of the formation find no component, and their clause holds with the data
themselves. -/
theorem Label.Formation.IsFlat.hasHistory {H : HistoryNumbers C G} {n : ℕ} {ℓ : Label C n}
    {f : ℓ.Formation} (hf : f.IsFlat) {V : Data G C.toScales}
    (hM : ∀ i (hi : i < C.k), i < n → stepAverage C.toScales H.cubeTest.hr i hi (V i) = V (i + 1))
    (hχ : ∀ i (hi : i ≤ C.k), i ≤ n → H.regionTest i hi univ (V i) ≠ 0)
    (hD : ∀ i (hi : i < C.k), i < n → H.deviationTestProduct i hi univ (V i) ≠ 0) :
    f.HasHistory H V := by
  induction f with
  | zero => trivial
  | @step n ℓ f hk σ hLR ih =>
    have hold := ih hf.1 (fun i hi h ↦ hM i hi (h.trans n.lt_succ_self))
      (fun i hi h ↦ hχ i hi (h.trans n.le_succ)) fun i hi h ↦ hD i hi (h.trans n.lt_succ_self)
    have hℓ := hf.1.noLargeFields
    refine (hasHistory_step ..).2 ⟨V n, fun _ _ ↦ rfl, fun b _ ↦ by
      rw [hM n hk n.lt_succ_self], by rwa [Function.update_eq_self], ?_, ?_⟩
    · rw [H.labelTest_of_relicsAt_eq_empty ℓ (by simp [relicsAt, hℓ.relics_eq_empty]),
        hℓ.Ω_eq_univ le_rfl]
      exact hχ n hk.le n.le_succ
    · rw [HistoryTests.StepTestsPass,
        stepTestRegion_of_eq_univ (StepChoice.region_eq_univ hf.2)]
      refine ⟨?_, hD n hk n.lt_succ_self⟩
      have := hχ (n + 1) hk le_rfl
      rwa [H.regionTest_of_ne_zero n.succ_ne_zero, ← hM n hk n.lt_succ_self] at this
  | @operation n ℓ f ρ hLR ih =>
    have hf' : f.IsFlat := hf
    have hℓ := hf'.noLargeFields
    have hρ : ρ.treated = ∅ := subset_empty.1 <| ρ.treated_subset.trans_eq <|
      largeComponents_eq_empty_of_Z_eq_empty (hℓ.Z_eq_empty le_rfl)
    refine (hasHistory_operation ..).2 ⟨⟨V, ih hf' hM hχ hD, ?_, fun _ _ _ _ ↦ rfl⟩,
      fun X hX ↦ absurd (hρ ▸ hX) (notMem_empty _),
      fun Y hY ↦ absurd (hρ ▸ (mem_sdiff.1 hY).1) (notMem_empty _)⟩
    rw [H.labelTest_of_relicsAt_eq_empty ℓ (by simp [relicsAt, hℓ.relics_eq_empty]),
      hℓ.Ω_eq_univ le_rfl]
    exact hχ n ℓ.ord_le le_rfl

/-! ### The descent -/

namespace HistoryTests

/-- **A fine field which is the background of its averages below the order `n`** ([WL]
`lem:background-averages`, the first paragraphs of the proof), with numbers `ε̂_i`: the hypotheses
of Core `lem:old-tests` at every flat step `i + 1 ≤ n`, for the data `V*_i = M^i(U)`.

For the background `U` of a field of the flat term of the order `n` the numbers are
`ε̂_i = max(1, c_*/(2L²)) ε_i` with `c_* = 5 (1 + β₀) B₃ L^{-2}`, the regularity is Core
`prop:regular-averages`(ii), and the identity of the backgrounds is Core `prop:comparison`(i) with
the uniqueness of the minimiser in the axial gauge. -/
structure IsFlatBackground (H : HistoryTests C G) (O : OldTestsConstants) (n : ℕ) (hn : n ≤ C.k)
    (ε : ℕ → ℝ) (U : GField G C.size) : Prop where
  /-- The hypotheses of `lem:old-tests` on the numbers of the steps. -/
  numbers : ∀ i < n, H.OldTestsNumbers O i
  /-- The minimisers are in the axial gauge of the mean transports. -/
  usesMeanTransports : H.UsesMeanTransports
  /-- `ε_i ≤ ε̂_i`. -/
  ε_le : ∀ i < n, H.ε i ≤ ENNReal.ofReal (ε i)
  /-- `ε̂_i ≤ c₈`. -/
  le_c₈ : ∀ i < n, ε i ≤ O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{i+1}} ε̂_i ≤ ϑ_i`. -/
  tailBound_mul_le : ∀ i < n, ENNReal.ofReal (O.tailBound C (i + 1) * ε i) ≤ H.ϑ i
  /-- The averages are regular data of the flat sequence of the order `i`, with the constant
  `2 L² (1 + κ_s) ε̂_i`. -/
  isRegularData : ∀ i (hi : i < n),
    IsRegularData H.cubeTest.hr (Label.top C i (hi.le.trans hn)).toDomainSeq univ
      (Data.averages H.cubeTest.hr U) (H.newDataConstant (ε i))
  /-- `U` is the background `U_i(V*_i)` of the flat label of the order `i`, `1 ≤ i ≤ n` (at the
  order `0` the background of a label is its datum). -/
  backgroundField_eq : ∀ i (hi : i < n),
    (Label.top C (i + 1) (Nat.succ_le_of_lt (hi.trans_le hn))).backgroundField H.cubeTest H.𝔱
      (Data.averages H.cubeTest.hr U) = U

omit [CompactSpace G.carrier] in
/-- **`2 (1 + κ_s) ε_{i+1} < ε'`** for `ε' = 2 L² (1 + κ_s) a` and `a ≥ ε_i` (Core `lem:old-tests`,
[WL] `lem:background-averages`): `ε_{i+1} ≤ 2 ε_i` and `L ≥ 3`.  This is the strict form of
`OldTestsParams.two_mul_ε_succ_le_newDataConstant`, without the data of a step. -/
theorem OldTestsNumbers.two_mul_ε_succ_lt_newDataConstant {H : HistoryTests C G}
    {O : OldTestsConstants} {i : ℕ} (h : H.OldTestsNumbers O i) {a : ℝ}
    (ha : (H.ε i).toReal ≤ a) :
    2 * ((1 + H.κs) * (H.ε (i + 1)).toReal) < H.newDataConstant a := by
  have hε := h.toReal_ε_pos
  have hκ := h.κs_pos
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hsq : (2 : ℝ) < (C.L : ℝ) ^ 2 := by nlinarith only [hL]
  unfold newDataConstant
  calc
    _ ≤ 2 * ((1 + H.κs) * (2 * (H.ε i).toReal)) := by gcongr; exact h.toReal_ε_succ_le
    _ = 2 * 2 * (1 + H.κs) * (H.ε i).toReal := by ring
    _ < 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * (H.ε i).toReal := by gcongr
    _ ≤ 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * a := by gcongr

namespace IsFlatBackground

variable {H : HistoryTests C G} {O : OldTestsConstants} {n : ℕ} {hn : n ≤ C.k} {ε : ℕ → ℝ}
  {U : GField G C.size}

/-- The hypotheses below an order hold below every smaller order. -/
theorem mono (h : H.IsFlatBackground O n hn ε U) {m : ℕ} (hmn : m ≤ n) :
    H.IsFlatBackground O m (hmn.trans hn) ε U where
  numbers i hi := h.numbers i (hi.trans_le hmn)
  usesMeanTransports := h.usesMeanTransports
  ε_le i hi := h.ε_le i (hi.trans_le hmn)
  le_c₈ i hi := h.le_c₈ i (hi.trans_le hmn)
  tailBound_mul_le i hi := h.tailBound_mul_le i (hi.trans_le hmn)
  isRegularData i hi := h.isRegularData i (hi.trans_le hmn)
  backgroundField_eq i hi := h.backgroundField_eq i (hi.trans_le hmn)

/-- **The hypotheses of `lem:old-tests` on the data at a flat step**, on the full support. -/
theorem oldTestsRegular (h : H.IsFlatBackground O n hn ε U) {i : ℕ} (hi : i < n) {ℓ : Label C i}
    (hℓ : ℓ.NoLargeFields) {hk : i < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (i + 1)) {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} :
    H.OldTestsRegular O ℓ σ hLR (Data.averages H.cubeTest.hr U i) (Data.averages H.cubeTest.hr U)
      (DomainSeq.Support.univ _ eM₁ heM₁ R₂) (ε i) where
  enlarge_subset := subset_univ _
  ε_le := h.ε_le i hi
  le_c₈ := h.le_c₈ i hi
  tailBound_mul_le := h.tailBound_mul_le i hi
  usesMeanTransports := h.usesMeanTransports
  isRegularData := by
    change IsRegularData _ ℓ.toDomainSeq univ _ _
    rw [Function.update_eq_self, Label.noLargeFields_iff_eq_top.1 hℓ]
    exact h.isRegularData i hi

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **`U` is the minimal configuration `U_{i+1}` of a flat step from its averages**, and
**`V^{(i)} = V*_i`** ([WL] `lem:background-averages`, "Since `V^{(i)} = M^i(U_{k+1}) = V_i^*`"). -/
theorem stepEvaluationField_eq (h : H.IsFlatBackground O n hn ε U)
    (hS : H.MinimiserSetting K hr hG eMc) {i : ℕ} (hi : i < n) {ℓ : Label C i} {hk : i < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (i + 1)} (hσ : σ.newΛ = univ) :
    H.stepEvaluationField ℓ σ hLR univ (Data.averages H.cubeTest.hr U)
      (Data.averages H.cubeTest.hr U i) = Data.averages H.cubeTest.hr U i := by
  have hflat : (ℓ.step σ hLR).NoLargeFields := Label.noLargeFields_step_iff.2 hσ
  have hU : (ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 (Data.averages H.cubeTest.hr U) = U := by
    rw [Label.noLargeFields_iff_eq_top.1 hflat]
    exact h.backgroundField_eq i hi
  have hmin : H.stepMinimiser ℓ σ hLR univ (Data.averages H.cubeTest.hr U)
      (Data.averages H.cubeTest.hr U i) = U := by
    rw [stepMinimiser, Data.afterStep_averages, ← hflat.supportPlus_eq_univ, stepBackgroundField,
      ← (hS.minimiserHyp_supportPlus _).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq,
      ← Label.background_of_ord_ne_zero _ _ i.succ_ne_zero, ← Label.backgroundField_eq, hU]
  rw [H.stepEvaluationField_eq, hmin, Data.averages_apply_of_le]

/-- **`V^{(i)} = V*_i` at the block field `V*_{i+1}`** ([WL] `lem:background-averages`), for the
field `V^{(i)}` of the flat step as a function of the block field (`torusReference`). -/
theorem torusReference_averages (h : H.IsFlatBackground O n hn ε U)
    (hS : H.MinimiserSetting K hr hG eMc) {i : ℕ} (hi : i < n) :
    H.torusReference (hi.trans_le hn) (Data.averages H.cubeTest.hr U (i + 1)) =
      Data.averages H.cubeTest.hr U i := by
  have hℓ : (Label.top C i (hi.le.trans hn)).NoLargeFields := Label.noLargeFields_iff_eq_top.2 rfl
  have hLR := (h.numbers i hi).lt_eight_mul_L_mul_R
  refine Eq.trans ?_ (h.stepEvaluationField_eq hS hi (hk := hi.trans_le hn) (hLR := hLR)
    (Label.univStepTermIndex hℓ).newΛ_choice)
  refine (DomainSeq.evaluationField_torus_congr H.cubeTest.hr ?_ rfl _ _ _ _ i _ ?_).symm
  · rw [Label.toDomainSeq_step]
    exact hℓ.stepSeq_eq rfl
  · rw [Data.afterStep_averages, Function.update_self]

variable (h : H.IsFlatBackground O n hn ε U) (hS : H.MinimiserSetting K hr hG eMc)
  (hO : K.IsOldTestsConstants hr hG eMc O)
include h hS hO

/-- One step of the descent for the averages: if `χ_{i+1}` does not vanish at `V*_{i+1}`, then
`χ_i = 1` at `V*_i`, and the deviation factors of the step `i + 1` are one there. -/
private theorem descent_step {i : ℕ} (hi : i < n)
    (hP : H.regionTest (i + 1) (hi.trans_le hn) univ (Data.averages H.cubeTest.hr U (i + 1)) ≠ 0) :
    (∀ X, H.regionTest i (hi.trans_le hn).le X (Data.averages H.cubeTest.hr U i) = 1) ∧
      H.deviationTestProduct i (hi.trans_le hn) univ (Data.averages H.cubeTest.hr U i) = 1 := by
  have hk := hi.trans_le hn
  have hℓ : (Label.top C i hk.le).NoLargeFields := Label.noLargeFields_iff_eq_top.2 rfl
  have hσ := (Label.univStepTermIndex hℓ : (Label.top C i hk.le).StepTermIndex hk).newΛ_choice
  have hP' : H.plaquetteTestProduct i hk univ (Data.averages H.cubeTest.hr U i) ≠ 0 := by
    rwa [H.regionTest_of_ne_zero i.succ_ne_zero, ← Data.stepAverage_averages _ _ hk] at hP
  have hnum := h.numbers i hi
  have hH := hS.holds hO h.usesMeanTransports.usesAxialOrMeanTransports
  have hreg := h.oldTestsRegular hi hℓ (hk := hk) (Label.univStepTermIndex hℓ).choice
    hnum.lt_eight_mul_L_mul_R (heM₁ := hS.eM₁_le) (R₂ := K.R₂)
  have hV := h.stepEvaluationField_eq hS hi (hLR := hnum.lt_eight_mul_L_mul_R) hσ
  exact ⟨hH.regionTest_eq_one hnum rfl hP' hreg hV,
    hH.deviationTestProduct_eq_one hnum rfl hP' hreg hV⟩

variable (hχ : H.regionTest n hn univ (Data.averages H.cubeTest.hr U n) ≠ 0)
include hχ

/-- The test functions do not vanish at the averages, up to the order `n`. -/
theorem regionTest_ne_zero {i : ℕ} (hi : i ≤ n) :
    H.regionTest i (hi.trans hn) univ (Data.averages H.cubeTest.hr U i) ≠ 0 := by
  induction hi using Nat.decreasingInduction with
  | self => exact hχ
  | of_succ i hi ih => exact (h.descent_step hS hO hi ih).1 univ ▸ one_ne_zero

/-- **Every factor of `χ_i` equals one at `V*_i`** for `i < n` ([WL] `lem:background-averages`),
on every set `X` of sites, if `χ_n(𝕋)` does not vanish at `V*_n`. -/
theorem regionTest_eq_one {i : ℕ} (hi : i < n) (X : Finset (Site C.size)) :
    H.regionTest i (hi.trans_le hn).le X (Data.averages H.cubeTest.hr U i) = 1 :=
  (h.descent_step hS hO hi (h.regionTest_ne_zero hS hO hχ hi)).1 X

/-- **The deviation factors of the step `i + 1` equal one at `V*_i`** for `i < n`. -/
theorem deviationTestProduct_eq_one {i : ℕ} (hi : i < n) :
    H.deviationTestProduct i (hi.trans_le hn) univ (Data.averages H.cubeTest.hr U i) = 1 :=
  (h.descent_step hS hO hi (h.regionTest_ne_zero hS hO hχ hi)).2

/-- **The test function `χ_i` of every label of the order `i < n` equals one at `V*_i`** ([WL]
`lem:background-averages`), whatever its region and its relics. -/
theorem labelTest_eq_one {i : ℕ} (hi : i < n) (ℓ : Label C i) :
    H.labelTest ℓ (Data.averages H.cubeTest.hr U i) = 1 :=
  h.regionTest_eq_one hS hO hχ hi _

/-- **The tests of a flat step `i + 1 ≤ n` pass at `V*_i`**. -/
theorem stepTestsPass {i : ℕ} (hi : i < n) {ℓ : Label C i} {hk : i < C.k} {σ : ℓ.StepChoice hk}
    (hσ : σ.region.1 = univ) : H.StepTestsPass ℓ σ (Data.averages H.cubeTest.hr U i) := by
  rw [StepTestsPass, Label.stepTestRegion_of_eq_univ hσ]
  refine ⟨?_, (h.deviationTestProduct_eq_one hS hO hχ hi).symm ▸ one_ne_zero⟩
  have := h.regionTest_ne_zero hS hO hχ hi
  rwa [H.regionTest_of_ne_zero i.succ_ne_zero, ← Data.stepAverage_averages _ _ hk] at this

/-- **The plaquettes of the averages lie strictly below the levels of the steps** ([WL]
`lem:background-averages`; Core `prop:regular-averages`(ii), `lem:old-tests`): for `i < n` and
`a ≥ ε_i` those of `V*_{i+1}` are below `ε' = 2 L² (1 + κ_s) a`.  They are at most
`2 (1 + κ_s) ε_{i+1}`, as `χ_{i+1}` does not vanish, and `ε_{i+1} ≤ 2 ε_i`, `L ≥ 3`. -/
theorem plaqDev_averages_lt {i : ℕ} (hi : i < n) {a : ℝ} (ha : (H.ε i).toReal ≤ a)
    (p : Site (C.cellNum (i + 1)) × Fin 4 × Fin 4) :
    (plaqDev (Data.averages H.cubeTest.hr U (i + 1)) p : ℝ) < H.newDataConstant a := by
  have hnum := h.numbers i hi
  obtain ⟨y, μ, ν⟩ := p
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
      CoreLean.SupportCont.hs_zero]
    exact H.newDataConstant_pos (add_pos zero_lt_one hnum.κs_pos) (hnum.toReal_ε_pos.trans_le ha)
  refine lt_of_le_of_lt ?_ (hnum.two_mul_ε_succ_lt_newDataConstant ha)
  exact plaqDev_le_of_regionTest_ne_zero hS.parameterBounds i.succ_ne_zero
    ((by norm_num : 7 ≤ 50).trans hnum.fifty_le_R) hnum.κs_pos hnum.ε_succ_ne_zero
    hnum.ε_succ_ne_top (h.regionTest_ne_zero hS hO hχ hi) hμν
    (DomainSeq.centre_mem_plaqCornerSites (hi.trans_le hn) y μ ν).1 (mem_inner.2 (subset_univ _))

/-- **The test functions are continuous at the averages** (Core, `def:soft-test`, `thm:minimiser`),
up to the order `n`: the plaquettes of `V*_{i+1}` are below `ε' < a^v_1` (`plaqDev_averages_lt`),
where the plaquette tests are continuous (`MinimiserSetting.continuousAt_test`). -/
theorem continuousAt_regionTest {i : ℕ} (hi : i ≤ n) (X : Finset (Site C.size)) :
    ContinuousAt (H.regionTest i (hi.trans hn) X) (Data.averages H.cubeTest.hr U i) := by
  cases i with
  | zero =>
    exact continuousAt_const.congr (.of_forall fun V ↦ (H.regionTest_zero _ X V).symm)
  | succ i =>
    have hnum := h.numbers i hi
    have hℓ : (Label.top C i (Nat.le_of_succ_le (hi.trans hn))).NoLargeFields :=
      Label.noLargeFields_iff_eq_top.2 rfl
    have hreg := h.oldTestsRegular hi hℓ (hk := hi.trans hn) (Label.univStepTermIndex hℓ).choice
      hnum.lt_eight_mul_L_mul_R (heM₁ := hS.eM₁_le) (R₂ := K.R₂)
    have hP := hreg.toOldTestsParams
    have h0 := hP.newDataConstant_nonneg hnum
    have hlt := h.plaqDev_averages_lt hS hO hχ hi
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.ε_le i hi)).trans_eq
        (ENNReal.toReal_ofReal (hP.pos hnum).le))
    have ha : H.newDataConstant (ε i) < H.cubeTest.a₁v := by
      have h4 := hO.isC₈Choice.four_mul_B₃_mul_newDataConstant_le hS.L_eq hnum hP
      rw [hS.a₁v_eq]
      nlinarith [K.one_le_B₃, K.a₁v_pos]
    exact H.continuousAt_regionTest hnum.κs_pos hnum.ε_succ_ne_zero fun c _ ↦
      hS.continuousAt_test c (H.isRegularData_cubeData_of_plaqSmallOn h0 fun p _ ↦ (hlt p).le) ha

/-- **The fine plaquettes of the flat background** ([WL] `lem:background-averages`, last
assertion): `|U(∂p) - 1| ≤ 2 B₃ ε_n (a₀/a_n)²`, where `(a₀/a_n)² = L^{-2n}`, for every fine
plaquette `p` and `n ≥ 1`, from `lem:old-tests`(ii) at the last step. -/
theorem plaqDev_le (hn₀ : n ≠ 0) (p : Site C.size × Fin 4 × Fin 4) :
    (plaqDev U p : ℝ) ≤
      2 * K.B₃ * (H.ε n).toReal * (C.toScales.spacing 0 / C.toScales.spacing n) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hm := m.lt_succ_self
  have hnum := h.numbers m hm
  have hℓ : (Label.top C m (Nat.le_of_succ_le hn)).NoLargeFields :=
    Label.noLargeFields_iff_eq_top.2 rfl
  have hflat := hℓ.step_univ (hk := hn) hnum.lt_eight_mul_L_mul_R
  have hb := hS.plaqDev_backgroundField_step_le hO h.usesMeanTransports
    (DomainSeq.Support.univ _ K.eM₁ hS.eM₁_le K.R₂) hnum
    (h.stepTestsPass hS hO hχ hm (σ := (Label.univStepTermIndex hℓ).choice) rfl)
    (h.oldTestsRegular hm hℓ _ hnum.lt_eight_mul_L_mul_R) (by rw [Data.afterStep_averages])
    (subset_univ _) (x := p.1) (μ := p.2.1) (ν := p.2.2)
    (hflat.supportPlus_eq_univ ▸ subset_univ _)
    ((subset_univ _).trans_eq (hflat.Ω_eq_univ le_rfl).symm)
  rwa [Label.noLargeFields_iff_eq_top.1 hflat, h.backgroundField_eq m hm] at hb

end IsFlatBackground

/-- **The averages of a flat background have a history** ([WL] `lem:background-averages`, "Finally
`V_0^*` has a history and `M(V_i^*) = V_{i+1}^*`"): at every order `i ≤ n` the data `V*` have a
history for every flat formation of a label of the order `i`, by steps and operations. -/
theorem IsFlatBackground.hasHistory [NeZero N] {H : HistoryNumbers C G} {O : OldTestsConstants}
    {n : ℕ} {hn : n ≤ C.k} {ε : ℕ → ℝ} {U : GField G C.size} {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (h : H.toHistoryTests.IsFlatBackground O n hn ε U)
    (hS : H.toHistoryTests.MinimiserSetting K hr hG eMc) (hO : K.IsOldTestsConstants hr hG eMc O)
    (hχ : H.regionTest n hn univ (Data.averages H.cubeTest.hr U n) ≠ 0) {i : ℕ} (hi : i ≤ n)
    {ℓ : Label C i} {f : ℓ.Formation} (hf : f.IsFlat) :
    f.HasHistory H (Data.averages H.cubeTest.hr U) :=
  hf.hasHistory (fun _ hj _ ↦ Data.stepAverage_averages _ _ hj)
    (fun _ _ hj ↦ h.regionTest_ne_zero hS hO hχ (hj.trans hi))
    fun _ _ hj ↦ (h.deviationTestProduct_eq_one hS hO hχ (hj.trans_le hi)).symm ▸ one_ne_zero

end HistoryTests

end CoreLean.WilsonLoop
