module

public import CoreLean.WilsonLoop.Core.FailedTestPair
public import CoreLean.WilsonLoop.Core.StepComponentFields
public import CoreLean.WilsonLoop.Core.StepRegularFactor
public import CoreLean.WilsonLoop.Core.StepZetaFactors
public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The action of a component of the new term of a step

At the fields of a component `𝒳` of the region `Z_{n+1}` of the new term of a step and at a pair
`(𝖯, 𝖰)` whose factor in `ζ(Ω^c_{n+1})` does not vanish, the number `a_𝒳` of `𝒳` is at least the sum of the
numbers `a_Z` of the components `Z` of `Z_n` in `𝒳` and of the action at the failed tests, up to the
summands of the gauge fixing near these tests (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`lem:step-component-factor`, `eq:step-component-action` and "The failed tests of the plaquettes and of the
deviation").

## Main statements

* `CoreLean.WilsonLoop.Label.invCouplingSq_eq_of_mem_failedTestBox`: the coupling function near a failed test.
* `CoreLean.WilsonLoop.CoreTerm.compDeviation_eq_deviation_outAt`: the test of the deviation near a failed test.
* `CoreLean.WilsonLoop.CoreTerm.exists_gaugePoints_componentAction`: the bound.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **The two layers of cubes about a failed test lie in `Λ_n^{∼-1}`** (Core, `lem:component-configurations`(i)). -/
theorem failedTestBox_subset_innerΛ {c : (C.s (n + 1) hk).Idx} (hc : sCube hk c ∈ ℓ.D₁ hk) :
    failedTestBox hk c ⊆ ℓ.innerΛ n hk.le := by
  refine subset_shrinkSites_of_distGE (r := 1) ?_
  have hside : (1 + 1) * (C.r n hk.le).side ≤ 2 * (C.r (n + 1) hk).side := by
    rw [C.r_side, C.r_side]
    exact Nat.mul_le_mul_left 2 (C.M_mul_R_mul_pow_le (Nat.le_succ n) hk)
  refine (distGE_unionSites (g := C.r (n + 1) hk) (r := 2) (X := enlargeIter 2 {sCube hk c}) (Y := ℓ.Zp hk)
    fun q hq q' hq' hqq ↦ mem_compl.1 hc ?_).mono hside Subset.rfl fun x hx ↦ ?_
  · obtain ⟨q₀, hq₀, h0⟩ := mem_enlargeIter.1 hq
    obtain rfl := mem_singleton.1 hq₀
    exact mem_enlargeIter.2 ⟨q', hq', (h0.trans hqq).symm⟩
  · exact mem_unionSites.2 (mem_meet.2 ⟨(C.pi n hk.le).cubeOf x, parent_cubeOf (C.pi_side_dvd_r_succ hk) x, _,
      cubeOf_mem_largeCubes hx, near_refl 1 _⟩)

/-- **The coupling function of a nested label is nonnegative**, whatever the couplings are: at most one of the cut-off functions is neither zero nor one at a point, so that the coupling function lies between two of the
numbers `g_j⁻²` (Core, `eq:coupling-function`). -/
theorem IsNested.invCouplingSq_nonneg (h : ℓ.IsNested) {φ : ℕ → Site C.size → ℝ} (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) (g : ℕ → ℝ) (x : Site C.size) {m : ℕ} (hm : m ≤ n) :
    0 ≤ invCouplingSq g φ m x := by
  have hn := ℓ.ord_le
  induction m with
  | zero => exact inv_nonneg.2 (sq_nonneg _)
  | succ m ih =>
    have hc := hφ (m + 1) (by omega) (by omega) hm
    rw [invCouplingSq_succ]
    by_cases hx : x ∈ ℓ.Λ (m + 1)
    · rw [invCouplingSq_of_forall_eq_one _ _ _ fun i hi ↦ (hφ (i + 1) (by have := mem_range.1 hi; omega) (by omega) (by have := mem_range.1 hi; omega)).eq_one x
        (h (i + 1) (by have := mem_range.1 hi; omega) (ℓ.toDomainSeq.Ω_anti (by have := mem_range.1 hi; omega) (ℓ.Λ_subset_Ω _ hx)))]
      have h1 := mul_nonneg (inv_nonneg.2 (sq_nonneg (g m))) (sub_nonneg.2 (hc.le_one x))
      have h2 := mul_nonneg (inv_nonneg.2 (sq_nonneg (g (m + 1)))) (hc.nonneg x)
      linarith only [h1, h2]
    · rw [hc.eq_zero x hx, mul_zero, sub_zero]
      exact ih (by omega)

/-- **The coupling function near a failed test is `g_n⁻²`** (Core, the proof of `lem:step-component-factor`: the boxes "carry the weight
`g_n^{-2}` by (i) and `eq:coupling-function`"). -/
theorem invCouplingSq_eq_of_mem_failedTestBox (hnest : ℓ.IsNested) {g : ℕ → ℝ} {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (φ j)) {c : (C.s (n + 1) hk).Idx} (hc : sCube hk c ∈ ℓ.D₁ hk) {x : Site C.size}
    (hx : x ∈ failedTestBox hk c) (hx0 : φ (n + 1) x = 0) : invCouplingSq g φ (n + 1) x = (g n ^ 2)⁻¹ := by
  rw [invCouplingSq_succ, hx0, mul_zero, sub_zero]
  refine invCouplingSq_of_forall_eq_one _ _ _ fun i hi ↦ ?_
  have hi := mem_range.1 hi
  refine (hφ (i + 1) (by have := hk; omega) (by omega) (by omega)).eq_one x ?_
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · exact hnest (i + 1) h (ℓ.toDomainSeq.Ω_anti (by omega) (ℓ.Λ_subset_Ω n (failedTestBox_subset_Λ hc hx)))
  · obtain rfl : i + 1 = n := by omega
    exact failedTestBox_subset_innerΛ hc hx

end Label

namespace CoreTerm

open DensityTerm.ComponentForm Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {q : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx}

/-- The set `□'^{∼4}` of a cube lies in the two layers of cubes about it. -/
theorem cubeSupport_subset_failedTestBox (hR : 50 ≤ C.R (n + 1)) (d : (C.s (n + 1) hk).Idx) : cubeSupport C (n + 1) hk d 4 ⊆ failedTestBox hk d :=
  ((cubeSupport_subset_failedTestNbhd d hR).trans (failedTestNbhd_subset_deviationHull hk d)).trans (deviationHull_subset_failedTestBox hk d)

/-- **The block field of the new term near a failed test is the average of `V^{out}_n`** (Core, the proof of `lem:component-configurations`(iii)). -/
theorem stepTermToBlock_eqOn_cubeSupport (hR : 50 ≤ C.R (n + 1)) (hq : q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X))
    {d : (C.s (n + 1) hk).Idx} (hd : d ∈ q.1 ∪ q.2) (y : t.stepTermField c f T Ω R Λ) :
    EqOnBondsIn ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk d 4)) (t.stepTermToBlock c f T Ω R Λ y)
      (stepAverage C.toScales c.hr n hk (stepTermOutField y)) := fun b hb ↦ by
  have hdis := disjoint_failedTestBox_of_mem_zetaPairs hq hd
  have hb' : b ∉ (t.label.stepCoordinateSets T.hLR Ω).coarse := fun h ↦ by
    rw [stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets, stepSeq_Ω_succ] at h
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
    rcases Scales.mem_bondsMeeting.1 h with h | h
    · exact disjoint_left.1 hdis (cubeSupport_subset_failedTestBox hR d (mem_pointsIn.1 h1)) h
    · exact disjoint_left.1 hdis (cubeSupport_subset_failedTestBox hR d (mem_pointsIn.1 h2)) h
  exact GField.glue_of_notMem hb'

/-- **The test of the deviation of a cube of a contributing pair is that of the field `V^{out}_n`.** -/
theorem compDeviation_eq_deviation_outAt (hR : 50 ≤ C.R (n + 1)) (hq : q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X))
    {d : (C.s (n + 1) hk).Idx} (hd : d ∈ q.1 ∪ q.2) {V : GField G (C.cellNum (n + 1))} {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    (hV : EqOnBondsIn ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk d 4)) V (stepAverage C.toScales c.hr n hk (outAt f Ω φ v)))
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG) :
    compDeviation T R Λ X V φ v A d = c.historyTests.deviation n hk d (outAt f Ω φ v) := by
  have hdis := disjoint_failedTestBox_of_mem_zetaPairs hq hd
  have e := c.historyTests.cubeTest.test_congr hV
  by_cases h : c.historyTests.cubeTest.test (n + 1) hk d V = ⊤
  · exact (ite_eq_left h).trans (ite_eq_left (e.symm.trans h)).symm
  refine (ite_eq_right h).trans (Eq.trans ?_ (ite_eq_right fun h' ↦ h (e.trans h')).symm)
  refine bondsDeviation_congr (fun b hb ↦ ?_) fun b hb ↦ c.historyTests.cubeTest.cubeReferenceField_apply_congr _ hV
    (deviationBonds_subset_bondsWithin d hb)
  obtain ⟨h1, h2⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin d hb)
  refine ite_eq_right ?_
  rw [C.mem_stepBonds, not_or]
  exact ⟨disjoint_left.1 hdis (cubeSupport_subset_failedTestBox hR d h1), disjoint_left.1 hdis (cubeSupport_subset_failedTestBox hR d h2)⟩

/-- **The plaquettes of `V^{out}_n` near a failed test** are bounded by the regularity of the data of the step, at the orders `n ≥ 1`. -/
theorem plaqSmallOn_outAt (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hq : q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X))
    {d : (C.s (n + 1) hk).Idx} (hd : d ∈ q.1 ∪ q.2) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    (hreg : IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X)) (hn : 1 ≤ n) :
    C.PlaqSmallOn n hk.le (failedTestBox hk d) (c.historyTests.newDataConstant T.ε) (outAt f Ω φ v) := by
  intro p hp
  obtain ⟨h1, h2⟩ := mem_plaquettesIn.1 hp
  have hD₁ : sCube hk d ∈ t.label.D₁ hk := (mem_union.1 hd).elim (fun h ↦ ((mem_zetaPairs.1 hq).1 d h).2)
    fun h ↦ t.label.D₂_subset_D₁ hk (t.label.D₃_subset_D₂ hk ((mem_zetaPairs.1 hq).2.1 d h).2)
  have hcor : DomainSeq.plaqCornerSites n hk.le p ⊆ failedTestBox hk d := Scales.plaqCorners_subset_pointsIn_iff.1 h2
  have hΩn : failedTestBox hk d ⊆ (t.label.stepSeq T.hLR Ω).Ω n := by
    rw [stepSeq_Ω_of_ne _ (by omega)]
    exact (failedTestBox_subset_Λ hD₁).trans (t.label.Λ_subset_Ω n)
  have hself := mem_plaqCorners_self p.1 p.2.1 p.2.2
  have hbase : (C.cells n hk.le).centre p.1 ∈ failedTestBox hk d := mem_pointsIn.1 (h2 hself)
  have hdis : Disjoint (failedTestBox hk d) ((t.label.stepSeq T.hLR Ω).Ω (n + 1)) := by
    rw [stepSeq_Ω_succ]
    exact disjoint_failedTestBox_of_mem_zetaPairs hq hd
  have hcorner : (C.cells n hk.le).centre p.1 ∈ DomainSeq.plaqCornerSites n hk.le p := mem_insert_self _ _
  have hlayer : p ∈ (t.label.stepSeq T.hLR Ω).layerPlaquettes n hk.le :=
    (t.label.stepSeq T.hLR Ω).mem_layerPlaquettes.2 ⟨h1, ⟨_, hcorner, hΩn hbase⟩, fun x hx ↦ disjoint_left.1 hdis (hcor hx)⟩
  have hW : DomainSeq.plaqCornerSites n hk.le p ⊆ (T.W Ω).sites :=
    hcor.trans (hΩn.trans (((t.label.stepSeq T.hLR Ω).Ω_anti hn).trans (T.W Ω).Ω_one_subset))
  have hpX : DomainSeq.plaqCornerSites n hk.le p ⊆ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X :=
    hcor.trans ((failedTestBox_subset_of_mem_zetaPairs hq hd).trans (unionSites_compCubes hX).le)
  have h3 := hreg n le_rfl p hlayer hW hpX
  have h4 : plaqDev (outAt f Ω φ v) p = plaqDev (dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) (lowerData f Ω φ v) n hk.le) p :=
    plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ by
      rw [dataPlaqField_apply_of_mem _ _ _ _ (Or.inl (hΩn (mem_pointsIn.1 (h2 (mem_bondsIn.1 hb).1)))), lowerData, Function.update_self])
  rw [h4]
  exact h3

variable (f Ω) in
open Classical in
/-- **The point of the old term over the fields of a component of the new term**: the fields `φ` of the components of `Z_n`, and the field `v` on the bonds
with no end in `Ω_{n+1}`, continued by the identity. -/
def oldPoint (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier) : t.Field :=
  f.fibrePoint φ fun b ↦ if h : b.1 ∈ t.label.stepOutBonds Ω then v ⟨b.1, h⟩ else 1

/-- The block field of the old point is `V^{out}_n` on the bonds with no end in `Ω_{n+1}`. -/
theorem toBlock_oldPoint {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.stepBonds hk (Ω : Finset _)) : t.toBlock (oldPoint f Ω φ v) b.1 b.2 = outAt f Ω φ v b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  rw [oldPoint, toBlock_fibrePoint]
  by_cases h : (μ, x) ∈ t.haarBonds
  · have h' : (μ, x) ∈ t.label.stepOutBonds Ω := t.label.mem_stepOutBonds.2 ⟨h, hb⟩
    exact (GField.glue_of_mem h).trans ((dite_eq_left h').trans (GField.glue_of_mem h').symm)
  · exact (GField.glue_of_notMem h).trans (GField.glue_of_notMem fun h' ↦ h (t.label.mem_stepOutBonds.1 h').1).symm

/-- **The data of the new term are data of the components of `Z_n`** at the old point. -/
theorem isComponentData_stepTermData (hf : f.StateLocal) (Z : t.label.largeComponents) (y : t.stepTermField c f T Ω R Λ) :
    t.label.IsComponentData Z.1 (t.data (oldPoint f Ω (stepTermFibre y) (stepTermVout y))) (t.stepTermData c f T Ω R Λ y) := by
  intro k hkn b hb
  rcases hkn.lt_or_eq with hkn | rfl
  · have h1 : t.stepTermData c f T Ω R Λ y k = f.fibreData (stepTermFibre y) k := Data.withStep_of_lt hkn
    rw [h1, oldPoint, hf.data_fibrePoint, Function.update_of_ne hkn.ne]
  · have h1 : t.stepTermData c f T Ω R Λ y k = stepTermOutField y := Data.withStep_self
    -- the bond has no end in the new domain
    have hbS : b ∉ C.stepBonds hk (Ω : Finset _) := fun hbS ↦ by
      have hZ := Label.unionSites_subset_Z_of_mem_largeComponents Z.2
      have hd := CubeGrid.disjoint_enlargeSites_of_distGE ((t.label.distGE_Z_of_mem_newRegions Ω.2).mono le_rfl Subset.rfl hZ) (CubeSystem.two_mul_r_side_le hk)
      have hw := Scales.mem_bondsWithin.1 (Scales.mem_bondsWithin_enlargeSites_of_mem_bondsMeeting (g := C.r k t.label.ord_le)
        (Nat.le_of_dvd (C.r k t.label.ord_le).side_pos (C.cells_side_dvd_r _)) (mem_inter.1 hb).2)
      exact (C.mem_stepBonds.1 hbS).elim (fun h ↦ disjoint_left.1 hd h hw.1) fun h ↦ disjoint_left.1 hd h hw.2
    rw [h1, hf.data_self, toBlock_oldPoint hbS]

variable {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ a η : ℝ} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {g : ℕ → ℝ} {φ' : Site C.size → ℝ}

open Classical in
/-- **The action of a component of the new term** (Core, the proof of `lem:step-component-factor`, `eq:step-component-action` and "The failed tests of the
plaquettes and of the deviation"): for a pair of `𝒳` there is a set `𝖯₀` of points of the gauge fixing in `𝒳`, at most `(3MR_{n+1})⁴` for each cube of `𝗋_{n+1}` which
contains a cube of the pair, such that at each field `y` of the new term whose data of the layers up to `n` are regular in `𝒳` and at which the factor of the pair does not vanish
`a_𝒳` with the summands of the gauge fixing at `𝖯₀` is at least the sum of the numbers `a_Z` of the components of `Z_n` in `𝒳` and of `g_n⁻² λ_f/9⁴` for each
of these cubes. -/
theorem exists_gaugePoints_componentAction [ConnectedSpace G.carrier] (num : FailedTestNumbers c Q c₀ Cα δ γ₀ C₄ a η n) (hγ₀ : 0 ≤ γ₀)
    (hη : c.historyTests.newDataConstant T.ε ≤ η) (hf : f.StateLocal)
    (hcut : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) (hφ' : (stepLabel T Ω R Λ).IsCutoff (n + 1) hk φ')
    (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    (hq : q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X)) :
    ∃ P₀ ⊆ (t.label.gaugePointsOff hk q.1 (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X),
      #P₀ ≤ (3 * (C.M * C.R (n + 1))) ^ 4 * #((q.1 ∪ q.2).image (sCube hk)) ∧ ∀ (y : t.stepTermField c f T Ω R Λ)
      (_ : IsLowerRegular T (stepTermFibre y) (stepTermVout y) ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X))
      (_ : t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n)
      (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d (t.stepTermToBlock c f T Ω R Λ y))
      (compDeviation T R Λ X (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
      (c.historyTests.gaugeFactor hk T.g (stepTermOutField y)) (compCubes (.ofCascade Ω R Λ) T.hLR X) q.1 q.2 ≠ 0),
      ∑ Z : OldIn T Ω R Λ X, t.label.componentFactorExponent Z.1.1 c heM₁ (2 * a) (invCouplingSq g t.action.cutoff n)
          (t.data (oldPoint f Ω (stepTermFibre y) (stepTermVout y))) +
        ENNReal.ofReal ((g n ^ 2)⁻¹ * (failedTestAction c γ₀ n / 9 ^ 4 * #((q.1 ∪ q.2).image (sCube hk))) -
          (g n ^ 2)⁻¹ * c.𝔱.gaugeFixingFunction n hk P₀ (stepTermOutField y)) ≤
        (stepLabel T Ω R Λ).componentFactorExponent X c heM₁ (2 * a) (invCouplingSq g (Function.update t.action.cutoff (n + 1) φ') (n + 1))
          (t.stepTermData c f T Ω R Λ y) := by
  set φ := Function.update t.action.cutoff (n + 1) φ' with hφ
  have hφs : φ (n + 1) = φ' := Function.update_self ..
  have hφo : ∀ j ≤ n, φ j = t.action.cutoff j := fun j hj ↦ Function.update_of_ne (by omega) ..
  have hcut' : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (φ j) := fun j hj h1 h2 ↦ hφo j h2 ▸ hcut j hj h1 h2
  have hnest := t.formation.isNested
  obtain ⟨P₀, hP₀, hcard, H⟩ := exists_gaugePoints_mul_card_le (G := G) (σ := .ofCascade Ω R Λ) (hLR := T.hLR) (P := q.1) (Q := q.2) hX hq
  refine ⟨P₀, hP₀, hcard, fun y hreg hz ↦ ?_⟩
  set V := t.stepTermData c f T Ω R Λ y with hVdef
  have hVn : V n = stepTermOutField y := Data.withStep_self
  -- the coupling functions
  have hw₀ : ∀ x, 0 ≤ invCouplingSq g φ (n + 1) x := fun x ↦
    (step_isNested (.ofCascade Ω R Λ) T.hLR hnest).invCouplingSq_nonneg (fun j hj h1 h2 ↦ by
      rcases eq_or_ne j (n + 1) with rfl | h
      · exact hφs ▸ hφ'
      · have h3 := hcut' j hj h1 (by omega)
        have e1 : (stepLabel T Ω R Λ).Λ j = t.label.Λ j := step_Λ_of_ne _ _ h
        have e2 : (stepLabel T Ω R Λ).innerΛ j hj = t.label.innerΛ j hj := step_innerΛ_of_ne _ _ hj h
        exact ⟨h3.nonneg, h3.le_one, fun x hx ↦ h3.eq_zero x (e1 ▸ hx), fun x hx ↦ h3.eq_one x (e2 ▸ hx)⟩) g x le_rfl
  have hw : ∀ d ∈ q.1 ∪ q.2, ∀ x ∈ failedTestBox hk d, invCouplingSq g φ (n + 1) x = (g n ^ 2)⁻¹ := fun d hd x hx ↦ by
    refine invCouplingSq_eq_of_mem_failedTestBox hnest hcut' ((mem_union.1 hd).elim (fun h ↦ ((mem_zetaPairs.1 hq).1 d h).2)
      fun h ↦ t.label.D₂_subset_D₁ hk (t.label.D₃_subset_D₂ hk ((mem_zetaPairs.1 hq).2.1 d h).2)) hx ?_
    rw [hφs]
    refine hφ'.eq_zero x fun h ↦ disjoint_left.1 (disjoint_failedTestBox_of_mem_zetaPairs hq hd) hx ?_
    have h' := (stepLabel T Ω R Λ).Λ_subset_Ω _ h
    rwa [step_Ω_succ] at h'
  have hwZ : ∀ x ∈ t.label.Z n, invCouplingSq g t.action.cutoff n x = invCouplingSq g φ (n + 1) x := fun x hx ↦ by
    rw [invCouplingSq_succ_eq_of_mem_Z (.ofCascade Ω R Λ) T.hLR (φ := φ) (hφs ▸ hφ') hx, invCouplingSq_eq, invCouplingSq_eq]
    refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
    rw [hφo (j + 1) (mem_range.1 hj)]
  -- the action at the failed tests
  have hfail : ENNReal.ofReal ((g n ^ 2)⁻¹ * (failedTestAction c γ₀ n / 9 ^ 4 * #((q.1 ∪ q.2).image (sCube hk))) -
      (g n ^ 2)⁻¹ * c.𝔱.gaugeFixingFunction n hk P₀ (stepTermOutField y)) ≤
      infRegionAction ((stepLabel T Ω R Λ).componentConfigs X c heM₁ (2 * a) V) (invCouplingSq g φ (n + 1))
        (plaquettesIn ((C.pi (n + 1) hk).unionSites X) \
          (univ.image fun Z : OldIn T Ω R Λ X ↦ Z.1.1).biUnion fun Z ↦ plaquettesIn ((C.pi n t.label.ord_le).unionSites Z)) := by
    refine le_iInf₂ fun U hU ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 := H c.𝔱 (stepTermOutField y) (𝒦 := (stepLabel T Ω R Λ).componentConfigs X c heM₁ (2 * a) V) (m := failedTestAction c γ₀ n)
      (fun d hd U hU ↦ by
        have hav := stepTermToBlock_eqOn_cubeSupport num.fifty_le_R hq hd y
        have h2 := failedTestAction_le (V := V) (g := T.g) num hX hq (by rw [hVn]; exact hz) hd rfl
          (by rw [hVn]; exact compDeviation_eq_deviation_outAt num.fifty_le_R hq hd hav _) (by rw [hVn]; exact hav)
          (fun hn p hp ↦ by rw [hVn]; exact (plaqSmallOn_outAt hX hq hd hreg hn p hp).trans hη) hU
        rwa [hVn] at h2)
      (le_min (by positivity) (by positivity)) (inv_nonneg.2 (sq_nonneg (g n))) hw (fun x _ ↦ hw₀ x) (univ.image fun Z : OldIn T Ω R Λ X ↦ Z.1.1)
      (fun Z hZ ↦ by
        obtain ⟨Z', -, rfl⟩ := mem_image.1 hZ
        exact Z'.1.2) U hU
    linarith only [h1]
  have hsum := sum_componentFactorExponent_add_le_step (.ofCascade Ω R Λ) T.hLR (c := c) (heM₁ := heM₁) (a := 2 * a) X
    (univ.image fun Z : OldIn T Ω R Λ X ↦ Z.1.1)
    (fun Z hZ ↦ by
      obtain ⟨Z', -, rfl⟩ := mem_image.1 hZ
      exact ⟨Z'.1.2, fun x hx ↦ by
        have h1 := stepComp_inl T (Ω := Ω) (R := R) (Λ := Λ) hx
        rw [Z'.2] at h1
        rw [h1]
        exact mem_unionSites_compAt (Z_subset_step_Z _ T.hLR (unionSites_subset_Z_of_mem_largeComponents Z'.1.2 hx))⟩)
    (w := invCouplingSq g t.action.cutoff n) (w' := invCouplingSq g φ (n + 1))
    (fun Z hZ x hx ↦ by
      obtain ⟨Z', -, rfl⟩ := mem_image.1 hZ
      exact hwZ x (unionSites_subset_Z_of_mem_largeComponents Z'.1.2 hx)) (fun x _ ↦ hw₀ x) V
  refine le_trans (add_le_add (le_of_eq ?_) hfail) hsum
  rw [sum_image fun (Z : OldIn T Ω R Λ X) _ (Z' : OldIn T Ω R Λ X) _ h ↦ Subtype.ext (Subtype.ext h)]
  exact sum_congr rfl fun Z _ ↦ componentFactorExponent_congr (isComponentData_stepTermData hf Z.1 y)

end CoreTerm

end CoreLean.WilsonLoop

end

end
