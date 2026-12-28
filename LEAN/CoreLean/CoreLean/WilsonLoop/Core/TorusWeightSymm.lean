module

public import CoreLean.WilsonLoop.Core.GridTestsSymm
public import CoreLean.WilsonLoop.Core.TrivialStepTerm

@[expose] public section

/-!
# The weight of the step over the whole torus under the symmetries of the grid

Core (`BALABAN_CORE.tex`), `lem:collected-terms`(iii) (the measure of the term without large fields), `eq:step-weight`: the weight `HistoryTests.torusWeight` with
which the term without large fields of a step is the image of the old one is invariant under the symmetries `h` of `T^{(n+1)}` which preserve the grid `𝗋_{n+1}`,
`W(gV) = W(V)` with the symmetry `g` of `T^{(n)}` induced by `h` (`HistoryTests.torusWeight_pullback`). The products of the tests are invariant by
`GridTestsSymm`; the size of the fluctuation reads the minimiser on the torus, which is mapped to the minimiser (`torusFluct_pullback`); the gauge fixing weight
reads the mean transports, which commute with `g` where the plaquettes are small, and that is where the products of the tests do not vanish
(`gaugeFixingWeight_pullback`); the factor `ζ` is a constant (`stepZeta_univ`).
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The gauge fixing weight -/

section GaugeFixing

variable {S : Scales} {n : ℕ} (hk : n + 1 ≤ S.k)

theorem Scales.meanDomain_of_forall_plaqDev_le {V : GField G (S.cellNum n)} {α ρ : ℝ} (hα0 : 0 ≤ α) (hV : ∀ q : Site (S.cellNum n) × Fin 4 × Fin 4, q.2.1 < q.2.2 → (plaqDev V q : ℝ) ≤ α)
    (hα : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ ρ) (hρ : ρ ≤ 1 / 2) (z : Site (S.cellNum n)) : S.MeanDomain hk ρ V.toConfig z :=
  S.meanDomain_of_plaqBoundHS hk (GField.isGaugeField_toConfig _) (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le (W := univ) hk (subset_univ _) fun p _ =>
    plaqDev_le_of_forall_mem_plaquettesIn (D := univ) hα0 (fun q hq => hV q (mem_plaquettesIn.1 hq).1) (subset_univ _)) hα0 hα hρ

variable {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (h : LatticeSymm (S.cellNum (n + 1)))

/-- **The gauge fixing weight on the whole lattice is invariant** at the fields with small plaquettes. -/
theorem gaugeFixingWeight_pullback {V : GField G (S.cellNum n)} {α : ℝ} (hα0 : 0 ≤ α)
    (hV : ∀ q : Site (S.cellNum n) × Fin 4 × Fin 4, q.2.1 < q.2.2 → (plaqDev V q : ℝ) ≤ α)
    (hα : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ min (GaugeGroup.meanRadiusOf r) (1 / 4096)) (g ε : ℝ) :
    (TransportRule.mean S hr hG).gaugeFixingWeight n hk g ε univ ((S.symmAt n.le_succ hk h).pullback V) =
      (TransportRule.mean S hr hG).gaugeFixingWeight n hk g ε univ V := by
  have h2 := GaugeGroup.meanRadiusOf_le_inv_1024 r
  have hV' : ∀ q : Site (S.cellNum n) × Fin 4 × Fin 4, q.2.1 < q.2.2 → (plaqDev ((S.symmAt n.le_succ hk h).pullback V) q : ℝ) ≤ α := fun q hq => by
    rw [LatticeSymm.plaqDev_pullback_eq]
    exact hV _ (LatticeSymm.imagePlaq_lt _ hq)
  have ht : ∀ z, (TransportRule.mean S hr hG).transport n hk ((S.symmAt n.le_succ hk h).pullback V) z =
      (TransportRule.mean S hr hG).transport n hk V ((S.symmAt n.le_succ hk h).site z) := fun z =>
    TransportRule.mean_transport_pullback hr hG hk h ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _)
      (fun w _ => S.meanDomain_of_forall_plaqDev_le hk hα0 hV hα ((min_le_right _ _).trans (by norm_num)) w)
      ((S.meanDomain_of_forall_plaqDev_le hk hα0 hV' hα ((min_le_right _ _).trans (by norm_num)) z).mono (min_le_left _ _))
  have hs : ∀ z, z ∈ S.offCentrePoints n hk univ ↔ (S.symmAt n.le_succ hk h).siteEquiv z ∈ S.offCentrePoints n hk univ := fun z => by
    have h3 : S.blockCentre n hk ((S.symmAt n.le_succ hk h).siteEquiv z) = (S.symmAt n.le_succ hk h).siteEquiv (S.blockCentre n hk z) := Scales.blockCentre_symmAt_site hk h z
    have h4 : ∀ w, w ∈ S.offCentrePoints n hk univ ↔ S.blockCentre n hk w ≠ w := fun w => by simp only [Scales.offCentrePoints, mem_filter, mem_univ, true_and]
    rw [h4, h4, h3, (S.symmAt n.le_succ hk h).siteEquiv.injective.ne_iff]
  have hc : (TransportRule.mean S hr hG).axialCutoff n hk ε univ ((S.symmAt n.le_succ hk h).pullback V) = (TransportRule.mean S hr hG).axialCutoff n hk ε univ V :=
    Finset.prod_equiv (S.symmAt n.le_succ hk h).siteEquiv hs fun z _ => congrArg _ (ht z)
  have hf : (TransportRule.mean S hr hG).gaugeFixingFunction n hk univ ((S.symmAt n.le_succ hk h).pullback V) =
      (TransportRule.mean S hr hG).gaugeFixingFunction n hk univ V :=
    Finset.sum_equiv (S.symmAt n.le_succ hk h).siteEquiv hs fun z _ => congrArg (fun U : G.carrier => 1 - (ntr ((U : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)).re) (ht z)
  unfold TransportRule.gaugeFixingWeight
  rw [hc, hf]

end GaugeFixing

namespace HistoryTests

variable {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}

/-! ### The size of the fluctuation -/

omit [CompactSpace G.carrier] in
theorem bondAngle_inv (U V : G.carrier) : bondAngle U⁻¹ V⁻¹ = bondAngle U V :=
  congrArg (fun x => 2 * Real.arcsin (x / 2)) (norm_inv_mul_inv_inv_sub_one U V)

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {heMc : eMc ≤ C.mT} {h : LatticeSymm (C.cellNum (n + 1))}

/-- **The reference field of the torus is transported.** -/
theorem torusReference_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hm : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc) (V' : GField G (C.cellNum (n + 1))) :
    H.torusReference hk (h.pullback V') = (C.symmAt n.le_succ hk h).pullback (H.torusReference hk V') := by
  obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  obtain rfl : 𝔱 = _ := hm
  have hΩ : ∀ j, (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk).Ω j = if j ≤ n + 1 then univ else ∅ := fun _ => rfl
  have HI : DomainSeq.IsImageProblem hk h (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) univ (Function.update (1 : Data G C.toScales) (n + 1) V')
      (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) univ (Function.update (1 : Data G C.toScales) (n + 1) (h.pullback V')) :=
    { Ω := fun j x => by
        rw [hΩ]
        split_ifs
        · exact iff_of_true (mem_univ _) (mem_univ _)
        · exact iff_of_false (notMem_empty _) (notMem_empty _)
      sites := fun x => iff_of_true (mem_univ _) (mem_univ _)
      empty := ite_eq_right (by omega)
      data := fun j hj => by
        rcases eq_or_ne j (n + 1) with rfl | hne
        · rw [Function.update_self, Function.update_self]
          exact congrArg (fun s : LatticeSymm (C.cellNum (n + 1)) => s.pullback V') (refineSymm_self (g := C.cells (n + 1) hk) h).symm
        · rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact (LatticeSymm.pullback_trivial _).symm }
  have hfit : K.Fits (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) :=
    MinimiserConstants.fits_of_le hF.L_eq heMc hF.mul_le (by norm_num) (hF.le_eM₂.trans ((Nat.le_add_right _ 2).trans C.eM₂_add_two_le)) _
  have hyp := hK.minimiserHyp hfit (DomainSeq.Support.univ _ _ (DomainSeq.FitsBlock.eM₁_le_add hfit) _)
  exact (congrArg (fieldAverage C.toScales hr n hk.le) (HI.axialMinimiser_extend hyp hyp)).trans (fieldAverage_pullback_refineSymm C.toScales hr n.le_succ hk h _)

theorem torusFluct_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hm : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc) (V : GField G (C.cellNum n)) (b : Fin 4 × Site (C.cellNum n)) :
    H.torusFluct hk ((C.symmAt n.le_succ hk h).pullback V) b = H.torusFluct hk V ((C.symmAt n.le_succ hk h).imageBond b) := by
  unfold torusFluct
  rw [stepAverage_pullback H.cubeTest.hr hk h V, torusReference_pullback hP hm hK hF]
  exact (C.symmAt n.le_succ hk h).pullback_apply₂ (fun U V : G.carrier => ENNReal.ofReal (bondAngle U V)) (fun U V => congrArg _ (bondAngle_inv U V)) _ _ b

/-- **The test of the fluctuation is invariant.** -/
theorem torusPass_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hm : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc) (hh : h ∈ C.gridIsometries hk) (V : GField G (C.cellNum n)) :
    H.torusPass hk ((C.symmAt n.le_succ hk h).pullback V) = H.torusPass hk V := by
  obtain ⟨σ, hσ⟩ := C.exists_symm_s hh
  have h1 : ∀ c, fluctuationTest hk (H.torusFluct hk ((C.symmAt n.le_succ hk h).pullback V)) c = fluctuationTest hk (H.torusFluct hk V) (σ.site c) := fun c => by
    have hB := Scales.mem_stepStarBonds_iff_imageBond hk h (isPreimage_cubeSupport hσ c 2)
    refine le_antisymm (Finset.sup_le fun b hb => (torusFluct_pullback hP hm hK hF V b).le.trans (le_sup (f := H.torusFluct hk V) ((hB b).1 hb)))
      (Finset.sup_le fun b hb => ?_)
    have h2 := torusFluct_pullback (h := h) (hk := hk) hP hm hK hF V ((C.symmAt n.le_succ hk h).preBond b)
    rw [LatticeSymm.imageBond_preBond] at h2
    refine h2.ge.trans (le_sup (f := H.torusFluct hk ((C.symmAt n.le_succ hk h).pullback V)) ((hB _).2 ?_))
    change (C.symmAt n.le_succ hk h).imageBond _ ∈ _
    rw [LatticeSymm.imageBond_preBond]
    exact hb
  exact Fintype.prod_equiv σ.siteEquiv _ _ fun c => by rw [h1]; rfl

/-! ### The factor `ζ` -/

omit [NeZero N] in
/-- **On the whole torus the factor `ζ` does not depend on the fields.** -/
theorem stepZeta_univ (ℓ : Label C n) (g : ℝ) (V V' : GField G (C.cellNum n)) (W W' : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g univ V W = H.stepZeta ℓ hk g univ V' W' := by
  have hrf : refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ = univ := eq_univ_of_forall fun c => mem_refine.2 (mem_univ _)
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  have hg : ℓ.gaugePointsOff hk P univ = ∅ := filter_eq_empty_iff.2 fun y _ => not_not.2 (mem_unionSites.2 (mem_univ _))
  have hs : ∀ X : Finset (C.s (n + 1) hk).Idx, X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ = ∅ := fun X => by rw [hrf]; exact sdiff_eq_empty_iff_subset.2 (subset_univ X)
  have ho : C.toScales.offCentrePoints n hk ∅ = ∅ := by simp only [Scales.offCentrePoints, notMem_empty, false_and, filter_false]
  have ha : ∀ V : GField G (C.cellNum n), H.𝔱.axialCutoff n hk (H.ε n).toReal ∅ V = 1 := fun V => by
    unfold TransportRule.axialCutoff
    rw [ho]
    exact prod_empty
  have hf : ∀ V : GField G (C.cellNum n), H.𝔱.gaugeFixingFunction n hk ∅ V = 0 := fun V => by
    unfold TransportRule.gaugeFixingFunction
    rw [ho]
    exact sum_empty
  have ht : ∀ (κ : ℝ) (t : ℝ≥0∞) (f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞), softTerm κ t f ∅ ∅ = softTerm κ t f' ∅ ∅ := fun _ _ _ _ => rfl
  unfold zetaTerm
  dsimp only
  rw [hs, hs, hs, hs, hg, ha, ha, hf, hf, ht _ _ _ (fun c => H.cubeTest.test (n + 1) hk c W'), ht _ _ (fun c => H.deviation n hk c V) (fun c => H.deviation n hk c V')]

/-! ### The weight -/

/-- **The weight of the step over the whole torus is invariant** under the symmetries which preserve the grid `𝗋_{n+1}`; `hsmall` is the bound on the plaquettes
where the products of the tests do not vanish (`lem:old-tests`(i)). -/
theorem torusWeight_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hm : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ min (GaugeGroup.meanRadiusOf r) (1 / 4096))
    (hsmall : ∀ V : GField G (C.cellNum n), H.regionTest (n + 1) hk univ (stepAverage C.toScales H.cubeTest.hr n hk V) ≠ 0 → H.deviationTestProduct n hk univ V ≠ 0 →
      ∀ q : Site (C.cellNum n) × Fin 4 × Fin 4, q.2.1 < q.2.2 → (plaqDev V q : ℝ) ≤ α)
    (ℓ : Label C n) (g : ℝ) (hh : h ∈ C.gridIsometries hk) (V : GField G (C.cellNum n)) :
    H.torusWeight ℓ hk g ((C.symmAt n.le_succ hk h).pullback V) = H.torusWeight ℓ hk g V := by
  have hU : (C.r (n + 1) hk).unionSites univ = univ := eq_univ_of_forall fun x => mem_unionSites.2 (mem_univ _)
  have hpt : (C.cells (n + 1) hk).pointsIn univ = univ := eq_univ_of_forall fun z => mem_filter.2 ⟨mem_univ _, mem_univ _⟩
  unfold torusWeight groupedWeight
  rw [hU, hpt, stepAverage_pullback H.cubeTest.hr hk h V, regionTest_pullback hP hK hF hh, deviationTestProduct_pullback hP hm hK hF hh, torusPass_pullback hP hm hK hF hh,
    stepZeta_univ ℓ g _ V _ (stepAverage C.toScales H.cubeTest.hr n hk V)]
  by_cases h1 : H.regionTest (n + 1) hk univ (stepAverage C.toScales H.cubeTest.hr n hk V) = 0
  · simp only [h1, zero_mul]
  by_cases h2 : H.deviationTestProduct n hk univ V = 0
  · simp only [h2, mul_zero, zero_mul]
  have h3 : H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal univ ((C.symmAt n.le_succ hk h).pullback V) = H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal univ V := by
    rw [hm]
    exact gaugeFixingWeight_pullback hk hr hG h hα0 (hsmall V h1 h2) hα g _
  rw [h3]

end HistoryTests

end CoreLean.WilsonLoop
