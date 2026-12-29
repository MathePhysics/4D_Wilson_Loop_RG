module

public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.RIntegratedCoreTerm
public import CoreLean.WilsonLoop.Core.ROperationTestBound

/-!
# The operation with the first class integrated out keeps the domination by the tests

A part of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) on a term `τ_t`, with the old fields of the first class integrated out, is the
term `rCoreTerm` of `Core/RIntegratedCoreTerm.lean`.  If the integrand of `τ_t` is dominated by the
tests of a fresh density (`CoreTerm.HasFreshTests`), the new integrand is dominated by the new test
function `χ_n(Ω'_n)` ("`Φ` is bounded" at the next order, `def:density`(iv)).  The new integrand
contains the densities `w^r_X/𝒩^r_X` of the boxes of the first class, which are bounded only at the
fields of `prop:box-denominator` (`Label.HasBoxDensityBound`,
`MinimiserConstants.HasBoxDensityThresholds`); where the old integrand and the factors `Π^Θ_X` do
not vanish, the new field is such a field.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.isBoxTested_rBlock`: the new field over an old field at
  which the old integrand and the factors of the operation do not vanish is a field of
  `prop:box-denominator`.
* `DensityTerm.ComponentForm.ROperationData.isBigO_integrand_rCoreTerm`: the new term is dominated
  by its test function.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_history_rCoreTerm`: for the integrals
  of the construction, almost every field at which the new test function does not vanish lies in the
  new history set.

## References

* Core, `def:r-operation`, `lem:r-term`, `eq:box-density`, `lem:box-tests`, `thm:r-operation`(v),
  `def:density`(iv).
-/

@[expose] public section

open Asymptotics Finset MeasureTheory

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice} {k : ℝ}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}

/-- **The operation reads the densities of the boxes at fields of `prop:box-denominator`** (Core,
`lem:r-term`, `lem:box-tests`): the tests of the proposition do not vanish at the new field `V_n`
over an old field at which the integrand, the tests of a fresh density and the factors `Π^Θ_X` do
not vanish. -/
theorem isBoxTested_rBlock (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (hβ : D.density (D.rBlock y) β ≠ 0) (hΦ : t.integrand (D.oldPoint y β) ≠ 0)
    (htest : t.freshTest c P.toOperationParams (D.oldPoint y β) ≠ 0)
    (hw₁ : t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) ≠ 0)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.treated) :
    t.label.IsBoxTested P X 𝔫 (D.rBlock y) := by
  have hold (b : Fin 4 × Site (C.cellNum n))
      (hb : ∀ Y ∈ ρ.treated, b ∉ t.label.treatedBoxBonds P Y) :
      t.toBlock (D.oldPoint y β) b.1 b.2 = D.rBlock y b.1 b.2 := D.toBlock_oldPoint_eq hD y β hβ hb
  refine hρ.isBoxTested hX (fun b hbX hb ↦ (ht _ hΦ X (hρ X hX) b hbX hb).trans
      (hold b fun Y hY hbY ↦ ?_))
    (CoreTerm.boxTestFactorAt_ne_zero_of_operationGaugeFactor_ne_zero
      (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL 𝔫 hX hw₁)) hold ?_
  · rcases eq_or_ne X Y with rfl | hXY
    · exact hb hbY
    · exact disjoint_left.1 ((hρ X hX).disjoint_treatedBoxBonds_bondsWithin (hρ Y hY) hXY) hbY hbX
  · rw [h𝔫]
    exact c.historyTests.regionTest_sdiff_oldNbhd_ne_zero (hρ X hX) (left_ne_zero_of_mul htest)
      (right_ne_zero_of_mul htest)

/-- **The part of `𝐑` on a term, the first class integrated out, is dominated by its test function**
(Core, `def:r-operation`, `lem:box-tests`, `thm:r-operation`(v), `def:density`(iv)), for a term
dominated by the tests of a fresh density, a choice which treats small and old components, stages
reading the tests of the constants, a bound `k` of the densities of the boxes of the first class at
the fields of `prop:box-denominator`, and a bound `m` of the integrals of the density of the law of
the old fields (`lawDensity`: the masses of the integrals over the first class against the measure
of `τ_t`, `lintegral_lawDensity_le`). -/
theorem isBigO_integrand_rCoreTerm (h : t.HasFreshTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : t.HasStageField P 𝔫) (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (hk : t.label.HasBoxDensityBound P 𝔫 r s ρ.first k) {m : ℝ≥0}
    (hm : ∀ y : f.RSpace P hL ρ, ∫⁻ β, D.lawDensity y β ∂D.coordMeasure ρ ≤ m) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c := by
  obtain ⟨M, hM₀, hM⟩ := h.isBigO.exists_pos
  rw [isBigOWith_top] at hM
  obtain ⟨B, hB⟩ := t.bddAbove_range_rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated
  set K := max k 0 ^ #ρ.first
  have hK : 0 ≤ K := pow_nonneg (le_max_right _ _) _
  refine isBigO_top.2 ⟨M * B * K * m,
    fun (y : f.RSpace P hL ρ) ↦ ?_⟩
  set χ := c.historyTests.labelTest (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) (D.rBlock y)
  have hχ : 0 ≤ χ := (c.historyTests.labelTest_mem_Icc _ _).1
  have hB₀ : 0 ≤ B := (t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treatable ρ.treated
    (D.basePoint y)).trans
    (hB ⟨_, rfl⟩)
  change ‖D.rIntegrand hL 𝔫 r s t.integrand y‖ ≤ _ * ‖χ‖
  rw [Real.norm_of_nonneg hχ, mul_right_comm]
  refine D.norm_rIntegrand_le (hm y) (fun β hβ ↦ ?_) (by positivity)
  replace hβ := D.density_ne_zero_of_lawDensity_ne_zero hβ
  set x := D.oldPoint y β
  have hrhs : 0 ≤ M * B * K * χ := by positivity
  by_cases hΦ : t.integrand x = 0
  · simpa [hΦ] using hrhs
  by_cases hw₁ : t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x = 0
  · simpa [rFactor, x, hw₁] using hrhs
  have hfresh := t.freshTest_mem_Icc (c := c) P.toOperationParams x
  have hMx := hM x
  rw [Real.norm_of_nonneg hfresh.1] at hMx
  have hbox : t.label.rBoxDensity P 𝔫 r s ρ.first (D.rBlock y) ≤ K :=
    Label.rBoxDensity_le (le_max_right k 0) fun X hX ↦ (hk X hX _
      (isBoxTested_rBlock h𝔫 hρ ht hD hβ hΦ (h.freshTest_ne_zero x hΦ) hw₁
        (ρ.first_subset hX))).trans (le_max_left _ _)
  have hnew := c.historyTests.le_labelTest_rLabel hρ (C.lt_L_mul_R_of_le_L hL n)
    (V := D.rBlock y) (V' := t.toBlock x) fun b hb ↦ (D.toBlock_oldPoint_eq hD y β hβ
      fun X hX hbX ↦ hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX)).symm
  have hw₀ : 0 ≤ ∏ X ∈ ρ.first, t.label.componentTest X c.historyTests (D.rBlock y) :=
    prod_nonneg fun X _ ↦ (t.label.componentTest_mem_Icc X _ _).1
  have hI := relicIndicator_mem_Icc (D := D) (𝔫 := 𝔫) (r := r) (s := s) (y := y)
  have hw := mul_le_of_le_one_left hw₀ hI.2
  calc ‖t.integrand x‖ * D.rFactor hL 𝔫 r s y β
      ≤ M * t.freshTest c P.toOperationParams x *
          ((∏ X ∈ ρ.first, t.label.componentTest X c.historyTests (D.rBlock y)) * K * B) := by
        rw [rFactor, h𝔫]
        have h₀ := hI.1
        have h₁ := t.label.rBoxDensity_nonneg P 𝔫 r s ρ.first (D.rBlock y)
        have h₂ := t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treatable ρ.treated x
        have h₃ := hB ⟨x, rfl⟩
        gcongr
        exact mul_nonneg hM₀.le hfresh.1
    _ = M * B * K * (t.freshTest c P.toOperationParams x *
          ∏ X ∈ ρ.first, t.label.componentTest X c.historyTests (D.rBlock y)) := by ring
    _ ≤ M * B * K * χ := mul_le_mul_of_nonneg_left hnew (by positivity)

/-! ### For the integrals of the construction -/

/-- The old fields which the integrals of the construction over the first class give lie over the
field `V_n` on the slabs. -/
theorem IsConstruction.isOverSlab_first (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (X : ρ.first) :
    (D.firstIntegral X.2).IsOverSlab :=
  hc.isOverSlab ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρS (ρ.first_subset X.2))
    (hρ X (ρ.first_subset X.2))

/-- One number bounds the masses of the integrals of the construction over a first class. -/
theorem IsConstruction.exists_forall_mass_le (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∃ m : ℝ≥0, ∀ X : ρ.first, ∀ W, (D.firstIntegral X.2).mass W ≤ m := by
  choose m hm using fun X : ρ.first ↦ hc.exists_mass_le
    ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρS (ρ.first_subset X.2)) (hρ X (ρ.first_subset X.2))
  exact ⟨univ.sup m, fun X W ↦ (hm X W).trans (ENNReal.coe_le_coe.2 (le_sup (mem_univ X)))⟩

/-- **The part of `𝐑` on a term of the construction is dominated by its test function** (Core,
`thm:r-operation`(v), `lem:box-tests`, `def:density`(iv)): `isBigO_integrand_rCoreTerm` for the
integrals of the construction, for a term whose densities `weightAt` are bounded
(`ComponentForm.HasBoundedWeight`, not a clause of the Core). -/
theorem IsConstruction.isBigO_integrand_rCoreTerm (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (h : t.HasFreshTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : t.HasStageField P 𝔫) (hk : t.label.HasBoxDensityBound P 𝔫 r s ρ.first k)
    (hw : f.HasBoundedWeight) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c :=
  let ⟨_, hm⟩ := hc.exists_forall_mass_le hρS hρ
  let ⟨_, hw⟩ := hw
  D.isBigO_integrand_rCoreTerm h h𝔫 hρ ht (hc.isOverSlab_first hρS hρ) hk
    (D.lintegral_lawDensity_le hw hm)

/-- **The part of `𝐑` on a term of the construction lives on its history set, where its test
function does not vanish**: `hasHistorySupport_rCoreTerm` for the integrals of the construction. -/
theorem IsConstruction.hasHistorySupport_rCoreTerm (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (h : t.HasHistorySupport c)
    (hb : t.HasBoxTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasHistorySupport c :=
  D.hasHistorySupport_rCoreTerm h hb h𝔫 hρ (hc.isOverSlab_first hρS hρ)

/-- **Almost every field of the part of `𝐑` on a term of the construction at which its test function
does not vanish lies in its history set** (Core, `def:density`(iv), the last sentence):
`ae_history_rCoreTerm` for the integrals of the construction, at which the density `weightAt` of
the measure of `τ_t` (`def:density`(iv) and the remark after it) does not vanish at almost every old
field over almost every such field at which the density of the integrals does not.  The clause
`IsConstruction.mass_ne_zero` gives the masses of the integrals for every term `τ_t` with this
property; the clause `hw` on the densities of `τ_t` holds if they are `1`. -/
theorem IsConstruction.ae_history_rCoreTerm (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hae : ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 → x ∈ t.history)
    (hw : ∀ᵐ y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure,
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c y ≠ 0 → ∀ᵐ β ∂D.coordMeasure ρ,
        D.density (D.rBlock y) β ≠ 0 → f.weightAt (D.oldPoint y β) ≠ 0) :
    ∀ᵐ y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure,
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c y ≠ 0 →
        y ∈ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).history := by
  refine D.ae_history_rCoreTerm hρ (fun X ↦ ?_) (hc.isOverSlab_first hρS hρ) hae ?_
  · obtain ⟨A, hA, -⟩ := hc.exists_isChangeOfVariables ⟨X, ρ.first_subset_largeComponents X.2⟩
      (hρS (ρ.first_subset X.2)) (hρ X (ρ.first_subset X.2))
    exact ⟨A, hA⟩
  · have h (X : ρ.first) := (D.quasiMeasurePreserving_restrict_offBoxBonds
      (hL := hL) (r := r) hρ X.2).mono_left (D.rMeasure_absolutelyContinuous hL 𝔫 r s ρ) |>.ae
        (hc.mass_ne_zero ρ hρ hρS ⟨X, ρ.first_subset_largeComponents X.2⟩ X.2)
    filter_upwards [ae_all_iff.2 h, hw] with y hy hyw hχ
    exact lintegral_lawDensity_ne_zero (fun X ↦ hy X _ rfl (by rwa [h𝔫])) (hyw hχ)

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
