module

public import CoreLean.WilsonLoop.Core.ChainOuterWeight

/-!
# The factor of the measure of a component along the steps

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (4): the density of a component `X` of the second class is formed from its factor in the measure of the term of the order `n`, and this is at every field at most the product of the
weights of the steps in `X` and of the factor of the old region `Z_h ∩ X` at the field of the term of the order `h`. The operations between do not treat the component.

* `CoreTerm.outerSquareSum_le`: the square sum of the fluctuation field over the outer bonds of a step in `X` is at most that of the outer variables.
* `StepFrame.UntreatedChain.testedWeight_le`: the bound along the chain, for the factors with the tests of the densities.
* `StepFrame.UntreatedChain.weight_formed_le`: the bound after the last step, without the tests of the last density.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace CoreTerm

variable {j : ℕ} {t : CoreTerm C G j} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : j < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (j + 1) hk).Idx} {Λ : Finset (C.r (j + 1) hk).Idx}

/-- **The fluctuation field of a step on the bonds `𝖡^out_X`** of a later label: its square sum is at most that of the outer variables of the component `Y` of the new term, if `Y` is `Z_{j+1} ∩ X`. -/
theorem outerSquareSum_le (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hjn : j < n) (Y : (stepLabel T Ω R Λ).largeComponents)
    (hY : (C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.stepTermField c f T Ω R Λ) :
    ℓ.outerSquareSum X j hjn (t.stepFluct c f T Ω R Λ y) ≤ ∑ u : OuterIn T Ω R Λ Y.1, ‖stepTermAout y u.1‖ ^ 2 := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = stepTermAout y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 × Site (C.cellNum j) → ℝ, F = fun b ↦ hs2 (GaugeGroup.LieSpace.val (C.fluctOnBonds j hk _ A b)) := ⟨_, rfl⟩
  have hF1 : ∀ b, hs2 (t.stepFluct c f T Ω R Λ y (j + 1) b.1 ((C.cells j hk.le).centre b.2)) = F b := fun b ↦ by
    rw [hF, CoreTerm.stepFluct, Function.update_self, fluctForm_centre, ← hA]
  have hinj : Function.Injective fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1 := fun u u' h ↦ Subtype.ext (Scales.bondOfUnitBond_injective h)
  have hsq : ∀ u : OuterIn T Ω R Λ Y.1, F (C.bondOfUnitBond j hk _ u.1) = ‖A u.1‖ ^ 2 := fun u ↦ by
    rw [hF]
    dsimp only
    rw [Scales.fluctOnBonds_bondOfUnitBond, ← real_inner_self_eq_norm_sq, GaugeGroup.LieSpace.inner_def, traceForm_self]
  have hsub : (ℓ.componentOuterBonds X j hjn).filter (fun b ↦ F b ≠ 0) ⊆ univ.image fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1 := fun b hb ↦ by
    obtain ⟨hbS, hb0⟩ := mem_filter.1 hb
    have hbT : C.unitBond j hk b ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ := by
      by_contra h
      exact hb0 (by rw [hF]; dsimp only; rw [Scales.fluctOnBonds_of_notMem _ h]; simp [hs2, ntr])
    have hbu : C.bondOfUnitBond j hk _ ⟨_, hbT⟩ = b := (C.unitBond j hk).symm_apply_apply b
    -- the bond meets `Y` and the component of its end
    have hbY : b ∈ C.bondsMeeting j hk.le ((C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y.1) := hY ▸ (mem_inter.1 hbS).2
    have hsZ : stepSite Ω R Λ (.inr (.inr ⟨_, hbT⟩)) ∈ (stepLabel T Ω R Λ).Z (j + 1) := stepSite_mem_Z T hΛ _
    have hbs : b ∈ C.bondsMeeting j hk.le ((C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites ((stepLabel T Ω R Λ).compAt (stepSite Ω R Λ (.inr (.inr ⟨_, hbT⟩))))) := by
      have h1 := Label.mem_unionSites_compAt hsZ
      have h2 : stepSite Ω R Λ (.inr (.inr ⟨_, hbT⟩)) = (C.cells j hk.le).centre (b.2 + unit _ b.1) ∨ stepSite Ω R Λ (.inr (.inr ⟨_, hbT⟩)) = (C.cells j hk.le).centre b.2 := by
        simp only [stepSite, hbu]
        split_ifs
        exacts [.inl rfl, .inr rfl]
      rcases h2 with h2 | h2
      · exact Scales.mem_bondsMeeting.2 (.inr (h2 ▸ h1))
      · exact Scales.mem_bondsMeeting.2 (.inl (h2 ▸ h1))
    exact mem_image.2 ⟨⟨⟨_, hbT⟩, Label.eq_of_mem_bondsMeeting_largeComponents j.le_succ (Label.compAt_mem_largeComponents hsZ) Y.2 hbs hbY⟩, mem_univ _, hbu⟩
  calc _ = ∑ b ∈ (ℓ.componentOuterBonds X j hjn).filter (fun b ↦ F b ≠ 0), F b := (sum_congr rfl fun b _ ↦ hF1 b).trans (sum_filter_ne_zero _).symm
    _ ≤ ∑ b ∈ univ.image fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1, F b := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by rw [hF]; exact hs2_nonneg _
    _ = ∑ u : OuterIn T Ω R Λ Y.1, F (C.bondOfUnitBond j hk _ u.1) := sum_image fun u _ u' _ h ↦ hinj h
    _ = _ := by rw [sum_congr rfl fun u _ ↦ hsq u, hA]

end CoreTerm

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **One step**: the factor of the component after a step is at most the weight of the step times the factor of the old component, with the tests of its density. -/
theorem weight_step_le (hL : 28 ≤ C.L) {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hh : P.oldOrder n ≤ j) (hjn : j < n)
    (hext : ℓ.ExtendsIn (d.formed a).1.label ((C.pi n ℓ.ord_le).unionSites X)) (Y : (d.formed a).1.label.largeComponents)
    (hY : (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ∃ Z : t.1.label.largeComponents, (C.pi j t.1.label.ord_le).unionSites Z.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X ∧
      ((d.formed a).2.weight Y ((d.formed a).1.toBlock y) (((d.formed a).2.split y).2 Y) : ℝ≥0∞) ≤
        (ENNReal.ofReal (Φ.c.historyTests.𝔱.gaugeFixingWeight j hk (Φ.s.g j) (Φ.c.historyTests.ε j).toReal (ℓ.stepGaugePoints X hjn) ((d.formed a).1.data y j)) *
          ENNReal.ofReal (Real.exp (-((WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) / 8) * ℓ.outerSquareSum X j hjn ((d.formed a).1.fluct y)))) *
          t.1.testedWeight Φ.c t.2 Z (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) := by
  have := d.isWide
  have hΛ := d.isRegionStep.newΛ_eq
  have hf := d.isRegionStep.stateLocal
  obtain ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, huniq, hcomp, hcubes, -⟩ := hX.exists_oldIn hΛ hh hjn hext Y hY
  have hγ : WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM = WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM :=
    congrArg (fun K : StepConsts G ↦ WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) d.consts_eq
  have hγ0 : 0 < WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM := WalkFamilies.gammaGap_pos _ _ _
  refine ⟨⟨Z, hZm⟩, hZ, ?_⟩
  have h1 := weight_stepNewTerm_le (hΛ := hΛ) (A₀ := d.A₀) (hγr := d.γr_nonneg) (hSb := d.innerSet_subset) (m := d.m) (γw := WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) (hM := d.M_le) (hf := hf) (t' := d.t') hL Y y
  have h2 : ∏ Z' : OldIn d.T p.region p.R p.newΛ Y.1, t.1.testedWeight Φ.c t.2 Z'.1 (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) = t.1.testedWeight Φ.c t.2 ⟨Z, hZm⟩ (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) :=
    Fintype.prod_eq_single (⟨⟨Z, hZm⟩, hZin⟩ : OldIn d.T p.region p.R p.newΛ Y.1) fun Z' hZ' ↦ absurd (huniq Z') hZ'
  refine h1.trans ((mul_le_mul' h2.le le_rfl).trans ((mul_comm _ _).trans_le (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))) le_rfl)))
  · refine (hX.zetaVal_le hext hh hcubes _ _ _ _).trans (le_of_eq ?_)
    rw [d.isRegionStep.g_eq]
    exact congrArg _ (stepTermData_self y).symm
  · have h3 : outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) = ∑ u : OuterIn d.T p.region p.R p.newΛ Y.1, ‖stepTermAout y u.1‖ ^ 2 :=
      Finset.sum_subtype (p := fun u ↦ stepComp d.T p.region p.R p.newΛ (.inr (.inr u)) = Y.1) _ (fun u ↦ by simp) _
    have h4 : 0 ≤ outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h5 := (outerSquareSum_le (T := d.T) (R := p.R) hΛ hjn Y hY y).trans_eq h3.symm
    rw [← hγ, neg_mul, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left h5 (by linarith only [hγ0])).trans (mul_le_mul_of_nonneg_right (by linarith only [hγ0]) h4)

/-- The Gaussian weights of the steps up to the order `j` at the old field are those at the field of the new term. -/
theorem outerGauss_oldPoint {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {γ : ℝ}
    (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ℓ.outerGauss X γ h j (t.1.fluct (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))) = ℓ.outerGauss X γ h j ((d.formed a).1.fluct y) := by
  have := d.isWide
  have hfib : (t.2.split (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))).2 = (t.2.split (t.1.stepTermBase Φ.c t.2 d.T p.region p.R p.newΛ y)).2 := by
    rw [oldPoint, stepTermBase, split_fibrePoint, split_fibrePoint]
  refine Label.outerGauss_congr fun m hm ↦ ?_
  refine (congrFun (d.isRegionStep.stateLocal.fluct_eq _ _ hfib) (m + 1)).trans ?_
  change _ = t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ y (m + 1)
  rw [CoreTerm.stepFluct, Function.update_of_ne (by omega)]

/-- **The factor of the component along the chain** (Core, the proof of `lem:second-class-factor`, step (4)), with the tests of the densities: at most the weights of the steps times the factor of the old region at the field of the term of the order `h`. -/
theorem testedWeight_le (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    {κ : ℕ → ℝ≥0∞} (hκ : ∀ m (hm : m < C.k) (hmn : m < n), h ≤ m → ∀ V, ENNReal.ofReal (Φ.c.historyTests.𝔱.gaugeFixingWeight m hm (Φ.s.g m) (Φ.c.historyTests.ε m).toReal (ℓ.stepGaugePoints X hmn) V) ≤ κ m)
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.1.Field) :
    t.1.testedWeight Φ.c t.2 Y y ≤ (∏ m ∈ Ico h j, κ m) * ℓ.outerGauss X (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) h j (t.1.fluct y) * t₀.1.testedWeight Φ.c t₀.2 Y₀ (b y) := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    rw [Ico_self, prod_empty, Label.outerGauss_self, one_mul, one_mul]
    exact le_rfl
  | @step j t b hk Dc p d a ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hjn' : j < n := hjn
    revert y
    intro (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ)
    obtain ⟨Z, hZ, hle⟩ := weight_step_le hL d a hX (hh.trans hhj) hjn' hext Y hY y
    have hfirst : (d.formed a).1.testedWeight Φ.c (d.formed a).2 Y y ≤ ((d.formed a).2.weight Y ((d.formed a).1.toBlock y) (((d.formed a).2.split y).2 Y) : ℝ≥0∞) := by
      unfold testedWeight
      split_ifs
      exacts [zero_le, le_rfl]
    have hih := ih hjn'.le (Label.ExtendsIn.of_step (hLR := d.T.hLR) hext) Z hZ (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))
    refine (hfirst.trans hle).trans ((mul_le_mul' (mul_le_mul' (hκ j hk hjn' hhj _) le_rfl) hih).trans (le_of_eq ?_))
    rw [outerGauss_oldPoint d a y, prod_Ico_succ_top hhj, Label.outerGauss_succ hhj hjn']
    ring
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    have h1 := ROperationData.testedWeight_rNewTerm_le_mul (c := Φ.c) (hF := hF) (𝒜 := 𝒜) (hS := hS') hρ h8 Y hYm hYt y (θ := 1) (by
      rw [one_mul]
      exact ENNReal.coe_le_coe.2 (ROperationData.weight_rNewTerm_le hw Y hYt y))
    rw [one_mul] at h1
    refine h1.trans ((ih hjn (Label.ExtendsIn.of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL j) hext hS) ⟨Y.1, hYm⟩ hYs (D.basePoint y)).trans (le_of_eq (congrArg (fun z ↦ _ * z * _) ?_)))
    exact Label.outerGauss_congr fun m hm ↦ (congrFun (D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y) (m + 1)).symm

/-- **The factor of the component after the last step** (Core, the proof of `lem:second-class-factor`, step (4)), without the tests of the last density: at most the weights of all steps times the factor of the old region with the tests of its density. -/
theorem weight_formed_le (hc : Φ.UntreatedChain hL K S t₀ t b) {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ)
    {P : OperationParams} {X : Finset (C.pi (j + 1) (d.formed a).1.label.ord_le).Idx} (hX : (d.formed a).1.label.IsSmallOld P X) (hSX : S = (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) (hh : P.oldOrder (j + 1) ≤ h)
    (hXm : X ∈ (d.formed a).1.label.largeComponents)
    {κ : ℕ → ℝ≥0∞} (hκ : ∀ m (hm : m < C.k) (hmn : m < j + 1), h ≤ m → ∀ V, ENNReal.ofReal (Φ.c.historyTests.𝔱.gaugeFixingWeight m hm (Φ.s.g m) (Φ.c.historyTests.ε m).toReal ((d.formed a).1.label.stepGaugePoints X hmn) V) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = (d.formed a).1.label.Z h ∩ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ((d.formed a).2.weight X ((d.formed a).1.toBlock y) (((d.formed a).2.split y).2 ⟨X, hXm⟩) : ℝ≥0∞) ≤
      (∏ m ∈ Ico h (j + 1), κ m) * (d.formed a).1.label.outerGauss X (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) h (j + 1) ((d.formed a).1.fluct y) *
        t₀.1.testedWeight Φ.c t₀.2 Y₀ (b (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))) := by
  have hext : (d.formed a).1.label.ExtendsIn (d.formed a).1.label ((C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  obtain ⟨Z, hZ, hle⟩ := weight_step_le hL d a hX (hh.trans hc.le) j.lt_succ_self hext ⟨X, hXm⟩ (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXm)).symm y
  have h1 := hc.testedWeight_le hX hSX hh j.le_succ (Label.ExtendsIn.of_step (hLR := d.T.hLR) hext) hκ Z hZ Y₀ hY₀ (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))
  refine hle.trans ((mul_le_mul' (mul_le_mul' (hκ j hk j.lt_succ_self hc.le _) le_rfl) h1).trans (le_of_eq ?_))
  rw [outerGauss_oldPoint d a y, prod_Ico_succ_top hc.le, Label.outerGauss_succ hc.le j.lt_succ_self]
  ring

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
