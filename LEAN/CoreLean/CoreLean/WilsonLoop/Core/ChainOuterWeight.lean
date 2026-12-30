module

public import CoreLean.WilsonLoop.Core.TreatedMeasure
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The integral over the outer variables of the steps in an old component

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, steps (4), (5), with the mass `m_X` of `lem:component-cost`: let `X` be a small and old component of a term which is formed from a term of the order `h` by steps and by operations none of which
acts on it. The Gaussian weight of the outer variables `A'_j`, `h ≤ j < n`, of `X` times a function of the field of the order `h` has an integral over the fields of `X` of at most the integral of this function over the fields of `Z_h ∩ X`, times
the Gaussian integrals of the steps. The densities of the steps do not occur here: the lumped term of an operation contains them.

* `Label.outerGauss`: the weight `exp(-(γ/8) ∑_j ∑_b tr A'_j(b)²)` over the bonds `𝖡^out_X` of the steps.
* `CoreTerm.sum_outerIn_le`: the square sum of the outer variable of a step in `X` is at most that of the fluctuation field over `𝖡^out_X`.
* `StepFrame.UntreatedChain.leastMass_outerGauss_le`: the bound of the integral.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### The weight -/

namespace Label

variable {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (γ : ℝ)

/-- The square sum `∑_b tr A'_m(b)²` over the bonds `𝖡^out_X` of the step `m + 1`, at the fluctuation fields `F`. -/
def outerSquareSum (m : ℕ) (hm : m < n) (F : ScaleForms N C.size) : ℝ :=
  ∑ b ∈ ℓ.componentOuterBonds X m hm, hs2 (F (m + 1) b.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre b.2))

/-- **The Gaussian weight of the outer variables in `X`** (Core, the proof of `lem:second-class-factor`, step (4)): `exp(-(γ/8) ∑_m ∑_b tr A'_m(b)²)` over the steps of the orders `h + 1, …, j`. -/
def outerGauss (h j : ℕ) (F : ScaleForms N C.size) : ℝ≥0∞ :=
  ∏ m : Fin n, if h ≤ m ∧ m < j then ENNReal.ofReal (Real.exp (-(γ / 8) * ℓ.outerSquareSum X m m.2 F)) else 1

variable {ℓ X γ}

theorem outerGauss_self (h : ℕ) (F : ScaleForms N C.size) : ℓ.outerGauss X γ h h F = 1 :=
  prod_eq_one fun m _ ↦ ite_eq_right (by omega)

theorem outerGauss_succ {h j : ℕ} (hhj : h ≤ j) (hj : j < n) (F : ScaleForms N C.size) :
    ℓ.outerGauss X γ h (j + 1) F = ℓ.outerGauss X γ h j F * ENNReal.ofReal (Real.exp (-(γ / 8) * ℓ.outerSquareSum X j hj F)) := by
  have h1 : ENNReal.ofReal (Real.exp (-(γ / 8) * ℓ.outerSquareSum X j hj F)) = ∏ m : Fin n, if m = ⟨j, hj⟩ then ENNReal.ofReal (Real.exp (-(γ / 8) * ℓ.outerSquareSum X m m.2 F)) else 1 := by
    rw [prod_ite_eq' univ (⟨j, hj⟩ : Fin n), ite_eq_left (mem_univ _)]
  rw [h1, outerGauss, outerGauss, ← prod_mul_distrib]
  refine prod_congr rfl fun m _ ↦ ?_
  rcases lt_trichotomy (m : ℕ) j with h2 | h2 | h2
  · have h3 : m ≠ ⟨j, hj⟩ := fun h ↦ h2.ne (congrArg Fin.val h)
    rw [ite_eq_right h3, mul_one]
    exact ite_congr (propext (and_congr_right fun _ ↦ by omega)) (fun _ ↦ rfl) fun _ ↦ rfl
  · have h3 : m = ⟨j, hj⟩ := Fin.ext h2
    rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_right (by omega), one_mul]
  · have h3 : m ≠ ⟨j, hj⟩ := fun h ↦ h2.ne' (congrArg Fin.val h)
    rw [ite_eq_right h3, mul_one, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The weight of the first steps reads the fluctuation fields of their orders only. -/
theorem outerGauss_congr {h j : ℕ} {F F' : ScaleForms N C.size} (hF : ∀ m < j, F (m + 1) = F' (m + 1)) : ℓ.outerGauss X γ h j F = ℓ.outerGauss X γ h j F' := by
  refine prod_congr rfl fun m _ ↦ ?_
  split_ifs with h1
  · rw [outerSquareSum, outerSquareSum, hF m h1.2]
  · rfl

end Label

/-! ### One step -/

namespace CoreTerm

variable {j : ℕ} {t : CoreTerm C G j} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : j < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (j + 1) hk).Idx} {Λ : Finset (C.r (j + 1) hk).Idx}

/-- **The outer variables of a step in a component** `Y` of the new term, which is `Z_{j+1} ∩ X` for a component `X` of a later label: their square sum is at most that of the fluctuation field over the bonds `𝖡^out_X` of the step. -/
theorem sum_outerIn_le (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) (hjn : j < n)
    (hext : ℓ.ExtendsIn (stepLabel T Ω R Λ) ((C.pi n ℓ.ord_le).unionSites X)) (Y : (stepLabel T Ω R Λ).largeComponents)
    (hY : (C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.stepTermField c f T Ω R Λ) :
    ∑ u : OuterIn T Ω R Λ Y.1, ‖stepTermAout y u.1‖ ^ 2 ≤ ℓ.outerSquareSum X j hjn (t.stepFluct c f T Ω R Λ y) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = stepTermAout y := ⟨_, rfl⟩
  have hinj : Function.Injective fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1 := fun u u' h ↦ Subtype.ext (Scales.bondOfUnitBond_injective h)
  have hsub : (univ.image fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1) ⊆ ℓ.componentOuterBonds X j hjn := fun b hb ↦ by
    obtain ⟨u, -, hu⟩ := mem_image.1 hb
    have hbu : C.unitBond j hk b = u.1.1 := by rw [← hu, Scales.unitBond_bondOfUnitBond]
    have hstar : b ∈ C.stepStarBonds j hk ((stepLabel T Ω R Λ).Ω (j + 1)) := by
      have h1 := u.1.2
      rw [← hbu] at h1
      rw [Label.step_Ω_succ]
      exact (Scales.mem_unitStarBondsOut.1 h1).1
    -- an end of the bond lies in the component
    have hsite : stepSite Ω R Λ (.inr (.inr u.1)) ∈ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
      rw [← hY]
      exact (Label.compAt_eq_iff Y.2).1 u.2
    have hbZ : b ∈ C.bondsMeeting j hk.le (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) := by
      rw [← hu]
      simp only [stepSite] at hsite
      split_ifs at hsite
      exacts [Scales.mem_bondsMeeting.2 (.inr hsite), Scales.mem_bondsMeeting.2 (.inl hsite)]
    have hbX : b ∈ C.bondsMeeting j hk.le ((C.pi n ℓ.ord_le).unionSites X) := Scales.bondsMeeting_mono inter_subset_right hbZ
    -- the bond meets `Ω_{j+1}` of the later label
    have hbΩ : b ∈ C.bondsMeeting j hk.le (ℓ.Ω (j + 1)) := by
      have key : ∀ x, x ∈ (stepLabel T Ω R Λ).Ω (j + 1) → (∀ S, x ∈ S → b ∈ C.bondsMeeting j hk.le S) → b ∈ C.bondsMeeting j hk.le (ℓ.Ω (j + 1)) := fun x hx hS ↦ by
        by_cases hxΩ : x ∈ ℓ.Ω (j + 1)
        · exact hS _ hxΩ
        have hxZ : x ∈ ℓ.Z n := ℓ.Z_mono hjn (ℓ.compl_Ω_subset_Z (j + 1) (mem_compl.2 hxΩ))
        have h1 := Label.eq_of_mem_bondsMeeting_largeComponents hjn.le (Label.compAt_mem_largeComponents hxZ) hX (hS _ (Label.mem_unionSites_compAt hxZ)) hbX
        have hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X := h1 ▸ Label.mem_unionSites_compAt hxZ
        exact absurd (mem_inter.1 ((hext.sets (j + 1) le_rfl).1.symm.subset (mem_inter.2 ⟨hx, hxX⟩))).1 hxΩ
      rcases Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ hstar) with h | h
      · exact key _ h fun S hS ↦ Scales.mem_bondsMeeting.2 (.inl hS)
      · exact key _ h fun S hS ↦ Scales.mem_bondsMeeting.2 (.inr hS)
    exact mem_inter.2 ⟨Scales.mem_stepStarBonds_of_mem_bondsMeeting (((stepLabel T Ω R Λ).isUnion_Ω (j + 1) le_rfl).of_dvd (C.cells_side_dvd_pi hk)) hstar hbΩ, hbZ⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 × Site (C.cellNum j) → ℝ, F = fun b ↦ hs2 (val (C.fluctOnBonds j hk _ A b)) := ⟨_, rfl⟩
  have hF1 : ∀ b, hs2 (t.stepFluct c f T Ω R Λ y (j + 1) b.1 ((C.cells j hk.le).centre b.2)) = F b := fun b ↦ by
    rw [hF, stepFluct, Function.update_self, fluctForm_centre, ← hA]
  have hF0 : ∀ b, 0 ≤ F b := fun b ↦ by
    rw [hF]
    exact hs2_nonneg _
  have hsq : ∀ u : OuterIn T Ω R Λ Y.1, ‖A u.1‖ ^ 2 = F (C.bondOfUnitBond j hk _ u.1) := fun u ↦ by
    rw [hF]
    dsimp only
    rw [Scales.fluctOnBonds_bondOfUnitBond, ← real_inner_self_eq_norm_sq, GaugeGroup.LieSpace.inner_def, traceForm_self]
  calc ∑ u : OuterIn T Ω R Λ Y.1, ‖stepTermAout y u.1‖ ^ 2 = ∑ u : OuterIn T Ω R Λ Y.1, F (C.bondOfUnitBond j hk _ u.1) := sum_congr rfl fun u _ ↦ by rw [← hA, hsq u]
    _ = ∑ b ∈ univ.image fun u : OuterIn T Ω R Λ Y.1 ↦ C.bondOfUnitBond j hk _ u.1, F b := (sum_image fun u _ u' _ h ↦ hinj h).symm
    _ ≤ ∑ b ∈ ℓ.componentOuterBonds X j hjn, F b := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hF0 b
    _ = _ := (sum_congr rfl fun b _ ↦ hF1 b).symm

end CoreTerm

/-! ### The chain -/

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The integral over the outer variables** (Core, the proof of `lem:second-class-factor`, step (4), with the mass `m_X` of `lem:component-cost`): the Gaussian weight of the outer variables of `X` times a function `q` of the field of the order `h` has at
most the least constant of `q` on the fields of the old region, times the numbers `κ_m` which bound the Gaussian integrals. -/
theorem leastMass_outerGauss_le (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X)) {γ : ℝ} (hγ : 0 < γ) {κ : ℕ → ℝ≥0∞}
    (hκ : ∀ m, h ≤ m → m < n → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) {Q Q₀ : ROperationParams} (hQ : Q = Q₀ ∨ h < j)
    (q : t₀.1.Field → ℝ≥0∞) :
    leastMass t.2 Q Y (fun x ψ ↦ ℓ.outerGauss X γ h j (t.1.fluct (t.2.replace Y x ψ)) * q (b (t.2.replace Y x ψ))) ≤
      (∏ m ∈ Ico h j, κ m) * leastMass t₀.2 Q₀ Y₀ fun x ψ ↦ q (t₀.2.replace Y₀ x ψ) := by
  subst hSX
  induction hc generalizing Q with
  | refl =>
    obtain rfl : Q = Q₀ := hQ.resolve_right (lt_irrefl _)
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    rw [Ico_self, prod_empty, one_mul]
    refine leastMass_mono _ Q Y fun x ψ ↦ ?_
    rw [Label.outerGauss_self, one_mul]
    rfl
  | @step j t b hk Dc p d a ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hjn' : j < n := hjn
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, huniq, hcomp, hcubes, hcard⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn' hext' Y hY
    obtain ⟨ob, hob⟩ : ∃ ob : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ → t.1.Field, ob = fun y ↦ oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y) := ⟨_, rfl⟩
    have hstep := leastMass_stepNewForm_le (hΛ := hΛ) (w := d.weights) (hF := d.measurable_F) (hS := d.measurableSet_S) (𝒜 := d.𝒜) Y ⟨⟨Z, hZm⟩, hZin⟩ huniq hγ Q Q₀
      (d := fun x ψ ↦ ℓ.outerGauss X γ h (j + 1) (t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ ((stepNewForm (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) hΛ).replace Y x ψ)) *
        q (b (ob ((stepNewForm (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) hΛ).replace Y x ψ))))
      (d₀ := fun x φ ↦ ℓ.outerGauss X γ h j (t.1.fluct (t.2.replace ⟨Z, hZm⟩ x φ)) * q (b (t.2.replace ⟨Z, hZm⟩ x φ))) (κ := 1) one_ne_zero (fun x x' φ h ↦ by simp only [h]) fun x y ψ hy _ ↦ ?_
    · rw [hob] at hstep
      refine hstep.trans ?_
      have hih := ih (Q := Q₀) hjn'.le hext'.of_step ⟨Z, hZm⟩ hZ (.inl rfl)
      have hk' := hκ j hhj hjn' (Fintype.card (OuterIn d.T p.region p.R p.newΛ Y.1)) ((card_outerIn_le hΛ Y).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)))
      rw [one_mul, prod_Ico_succ_top hhj, mul_comm (∏ m ∈ Ico h j, κ m), mul_assoc]
      exact mul_le_mul' hk' hih
    · -- the weight of the step
      have hrep : t.2.replace ⟨Z, hZm⟩ (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) (stepTermFibre y ⟨Z, hZm⟩) = oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y) := by
        rw [DensityTerm.ComponentForm.replace, oldPoint, split_fibrePoint, Function.update_eq_self]
        rfl
      dsimp only
      rw [← hy, hob, hrep, one_mul, Label.outerGauss_succ hhj hjn']
      have hfib : (t.2.split (t.1.stepTermBase Φ.c t.2 d.T p.region p.R p.newΛ y)).2 = (t.2.split (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))).2 := by
        rw [oldPoint, stepTermBase, split_fibrePoint, split_fibrePoint]
      have h1 : ℓ.outerGauss X γ h j (t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ y) = ℓ.outerGauss X γ h j (t.1.fluct (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))) :=
        Label.outerGauss_congr fun m hm ↦ by rw [stepFluct, Function.update_of_ne (by omega), hf.fluct_eq _ _ hfib]
      rw [h1, mul_right_comm]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (sum_outerIn_le hΛ hX.mem_largeComponents hjn' hext' Y hY y) (div_pos hγ (by norm_num)).le
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    have hfree : t.1.label.componentBonds Y.1 ∩ t.1.label.toDomainSeq.layerBonds j t.1.label.ord_le = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
      obtain ⟨h1, h2⟩ := mem_inter.1 he
      refine (Label.mem_componentBonds.1 h1).2 ?_
      rw [Label.haarBonds_eq_innerBonds _ hrel]
      exact Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 h2).1
    refine (D.leastMass_rNewForm_of_notMem_le Y hYm hYt hfree Q Q₀
      (d₀ := fun x φ ↦ ℓ.outerGauss X γ h j (t.1.fluct (t.2.replace ⟨Y.1, hYm⟩ x φ)) * q (b (t.2.replace ⟨Y.1, hYm⟩ x φ))) (fun x x' φ h ↦ by simp only [h]) fun x y ψ hy hyY ↦ ?_).trans
      (ih (Q := Q₀) hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs (.inl rfl))
    have hrep : t.2.replace ⟨Y.1, hYm⟩ (D.basePoint y) ψ.1 = D.basePoint y := by
      have h1 := D.split_basePoint_snd_of_notMem hL y hYm fun h ↦ hYt (ρ.first_subset h)
      have h2 : ψ.1 = (t.2.split (D.basePoint y)).2 ⟨Y.1, hYm⟩ := (congrArg (fun z : t.2.RField P' ρ Y.1 ↦ z.1) hyY.symm).trans h1.symm
      rw [h2]
      exact t.2.replace_self _ _
    dsimp only
    rw [hrep]
    refine le_of_eq (congrArg₂ (· * ·) ?_ (congrArg (fun z ↦ q (b (D.basePoint z))) hy))
    exact congrArg (ℓ.outerGauss X γ h j) ((congrArg _ hy).trans (D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y))

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
