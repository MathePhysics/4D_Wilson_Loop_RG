module

public import CoreLean.WilsonLoop.Core.NestedLabels
public import CoreLean.WilsonLoop.Core.StepAction
public import CoreLean.WilsonLoop.Core.StepNewIntegrand
public import CoreLean.WilsonLoop.Core.SupportRestriction

@[expose] public section

/-!
# The exponent of the new term

Core, the proof of `thm:step-density`: the exponent of the new term (`eq:density` at the order `n + 1`) is the exponent of the old term at the new background,
with `c_{n+1} A(φ_{n+1}, ·)` and the polymers of the step, up to a constant.

* `HistoryTests.MinimiserSetting.minimalOrbit_cubeTest`: `thm:minimiser` on a support, at the numbers of the tests.
* `CoreTerm.backgroundField_stepTermData`: the background of the new label at the new data is the background of the step.
* `CoreTerm.exponentAt_congr`: the exponent of a density term reads the fluctuation and boundary fields of the scales `j ≤ n` only.
* `CoreTerm.exponent_stepNewTerm_eq`: the exponent of the new term.

## Implementation notes

* **The support of the step.**  `hW` asks that the support of the step contains the set `W⁺` of the new label.  At the orders `n ≥ 1` the two are equal; at the
  order `0` the support contains `Ω₁^∼`, formed with the cubes of `𝗋₁`, and the restriction gives the background (`lem:support`,
  `DomainSeq.extend_axialMinimiser_eq`).
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **`thm:minimiser` on a support at the numbers of the tests**, for the sequences with the block size of the labels, with the bounds on the numbers. -/
theorem HistoryTests.MinimiserSetting.minimalOrbit_cubeTest {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc) {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {heM₁ : K.eM₁ ≤ C.mT + C.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) :
    MinimalOrbit H.cubeTest.hr D W.sites H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ ∧ 0 ≤ H.cubeTest.a₁v ∧ 0 ≤ H.cubeTest.a₀v ∧
      H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L := by
  have h1 := hS.isMinimalOrbit.minimalOrbit (hS.fits hS.eMc_le_eM (by norm_num) D) W
  have h2 : K.a₀v ≤ regAvgSmallConst G r C.L := hS.L_eq ▸ K.a₀v_le_regAvgSmallConst
  have h3 : ∀ P : CubeTestParams C G, P = K.cubeTestParams hr hG C eMc hS.eMc_le_mT →
      MinimalOrbit P.hr D W.sites P.hG P.a₀v P.a₁v K.B₃ ∧ 0 ≤ P.a₁v ∧ 0 ≤ P.a₀v ∧ P.a₀v ≤ regAvgSmallConst G P.r C.L := by
    rintro _ rfl
    exact ⟨h1, K.a₁v_pos.le, K.a₀v_pos.le, h2⟩
  exact h3 _ hS.cubeTest_eq

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}

/-- **The exponent of a density term reads the fluctuation fields and the boundary fields of the scales `j ≤ n` only** (Core, `def:other-terms`(ii), (iii)). -/
theorem exponentAt_congr {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (x : t.Field) (U : GField G C.size) {F h : ScaleForms N C.size}
    (hF : ∀ i ≤ n, F i = t.fluct x i) (hh : ∀ i ≤ n, h i = t.formation.boundaryFields c.boundaryParams U i) :
    t.action.eval D t.label (C.spacing 0) c.hG U.toConfig F (t.pending x) h + t.action.relicPart t.label (C.spacing 0) c.hG U.toConfig F (t.pending x) h =
      t.exponentAt c D x U := by
  have hb : t.action.boundaryPart t.label (C.spacing 0) c.hG U.toConfig F (t.pending x) h =
      t.action.boundaryPart t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x) (t.formation.boundaryFields c.boundaryParams U) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun X hX => ?_
    obtain ⟨ρ, hb, -⟩ := ht.boundary j
    have h1 : (fun i : Fin (j + 1) => h (i + 1)) = fun i : Fin (j + 1) => t.formation.boundaryFields c.boundaryParams U (i + 1) :=
      funext fun i => hh _ (by have := i.isLt; have := j.isLt; omega)
    rw [h1]
    exact (hb.scale_local X hX F (t.fluct x) (fun i hi => hF i (hi.trans j.isLt)) (t.pending x)).2 _ _ _
  have hc : t.action.relicPart t.label (C.spacing 0) c.hG U.toConfig F (t.pending x) h =
      t.action.relicPart t.label (C.spacing 0) c.hG U.toConfig (t.fluct x) (t.pending x) (t.formation.boundaryFields c.boundaryParams U) := by
    refine sum_congr rfl fun r _ => ?_
    obtain ⟨ρ, hb, -⟩ := ht.relic r.1 r.2
    have hr := (t.label.relic_scale r.1 r.2).2
    have h1 : (fun i : Fin r.1.1 => h (i + 1)) = fun i : Fin r.1.1 => t.formation.boundaryFields c.boundaryParams U (i + 1) :=
      funext fun i => hh _ (by have := i.isLt; omega)
    rw [h1]
    exact (hb.scale_local _ (Set.mem_singleton _) F (t.fluct x) (fun i hi => hF i (hi.trans hr)) (t.pending x)).2 _ _ _
  rw [exponentAt, TermAction.eval, TermAction.eval, hb, hc]

variable {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hT : T.HasReferenceFamilies}

/-- **The background of the new label at the new data is the background of the step** (Core, `def:density`(i) at the order `n + 1`, `lem:support`), where
`W ∈ 𝒲`. -/
theorem backgroundField_stepTermData (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    {y : t.stepTermField c f T Ω R Λ} (hy : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    (stepLabel T Ω R Λ).backgroundField c.cubeTest c.historyTests.𝔱 (t.stepTermData c f T Ω R Λ y) = (fieldStep hT y).background := by
  have hs := T.minimiserSetting
  obtain ⟨h1, h2, h3, h4⟩ := hs.minimalOrbit_cubeTest (T.W Ω)
  have h5 : (stepLabel T Ω R Λ).toDomainSeq = t.label.stepSeq T.hLR Ω := Label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  have hb : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc :=
    (congrArg (fun l => K.R₂ * l ^ K.eM₁) hs.L_eq).trans_le hs.R₂_mul_M₁_le
  have hM : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos hs.eMc_add_two_le
  have hL2 : 2 ≤ C.L := hs.L_eq ▸ K.one_lt_L
  have hM4 : 4 ≤ C.M := le_trans (Nat.pow_le_pow_left hL2 2) ((Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)).trans hM)
  -- the set `W⁺` is a support
  have h6 := (hs.minimalOrbit_cubeTest ((stepLabel T Ω R Λ).supportPlusSupport (R₂ := K.R₂) hs.eM₁_le
    ((K.eM₁_le_of_mul_le (hs.L_eq ▸ hs.R₂_mul_M₁_le)).trans ((Nat.le_add_right _ 2).trans hs.eMc_add_two_le))
    (hb.trans ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans hM)))).1
  have hnear : ∀ x z, z ∈ (stepLabel T Ω R Λ).toDomainSeq.Ω 1 → Blocks.dinf x z ≤ 8 * C.L → x ∈ (stepLabel T Ω R Λ).supportPlus := fun x z hz h =>
    (stepLabel T Ω R Λ).mem_supportPlus_of_dinf_le hz (h.trans (by
      calc 8 * C.L = 2 * (4 * C.L) := by ring
        _ ≤ 2 * (C.M * C.L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hM4)))
  have hWL : (stepLabel T Ω R Λ).toDomainSeq.ContainsLayerBlocks (stepLabel T Ω R Λ).supportPlus :=
    DomainSeq.containsLayerBlocks_of_mem_of_dinf_le C.two_mul_L_le_mul_pow_eM fun x z hz h => hnear x z hz (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
  -- the problem on the support of the step, for the sequence of the new label
  have h7 : ∀ D : DomainSeq C.toScales C.eM C.eM_le_mT 27, t.label.stepSeq T.hLR Ω = D →
      MinimalOrbit c.cubeTest.hr D (T.W Ω).sites c.cubeTest.hG c.cubeTest.a₀v c.cubeTest.a₁v K.B₃ ∧
        IsRegularData c.cubeTest.hr D (T.W Ω).sites (t.stepTermData c f T Ω R Λ y) c.cubeTest.a₁v ∧
          stepBackgroundField c.cubeTest.hr D (T.W Ω).sites c.cubeTest.hG c.historyTests.𝔱 c.cubeTest.a₀v c.cubeTest.a₁v (t.stepTermData c f T Ω R Λ y) =
            (fieldStep hT y).background := by
    rintro _ rfl
    exact ⟨h1, IsRegularData.mono hy hε, ((T.componentFibre hT f (stepTermFibre y)).background_fibreStep (σ := .ofCascade Ω R Λ) hy).symm⟩
  obtain ⟨h8, h9, h10⟩ := h7 _ h5.symm
  rw [← h10]
  refine (congrArg (fun U : SupportField G (stepLabel T Ω R Λ).supportPlus => U.extend (t.stepTermData c f T Ω R Λ y).background)
    (Label.background_eq_axialMinimiser (P := c.cubeTest) (𝔱 := c.historyTests.𝔱) n.succ_ne_zero hWL h6 h2 h3 h4 (t.stepTermData c f T Ω R Λ y))).trans ?_
  exact DomainSeq.extend_axialMinimiser_eq C.two_mul_L_le_mul_pow_eM hW hnear h6 h8 h2 h9

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {I : t.stepTermField c f T Ω R Λ → ℂ} {hI : Measurable I} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}
  (ρ : CollectionRadii) (φ : Site C.size → ℝ) (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e β βc : ℝ)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj))

open Classical in
/-- **The exponent of the new term** (Core, the proof of `thm:step-density`; `eq:density` at the order `n + 1`): at a field with `W ∈ 𝒲`, for the background
`U_{n+1}` of the step, the exponent of the new term and a constant are the exponent of the old term at `U_{n+1}`, with `c_{n+1} A(φ_{n+1}, U_{n+1})`, and the sum of
the polymers `P(X)`. -/
theorem exponent_stepNewTerm_eq {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v)
    (hcol : t.action.IsCollection t.label ρ) (hw : ∀ j : Fin n, (t.action.R (j + 1) (t.label.succ_le_k j)).width ≤ 3) {y : t.stepTermField c f T Ω R Λ}
    (hy : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y))
    (Eg : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk))
    (hEc : ∀ V, V = (fieldStep hT y).background.toConfig ∨ V = 1 → ∀ X ∈ domains (C.pi (n + 1) hk).num,
      (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) → ∀ z,
      Ec hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z = Eg X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedInto h' hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ V) z else 0)
    (Pt : Finset (C.pi (n + 1) hk).Idx → ℂ)
    (hB : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), (B hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ (fieldStep hT y).background.toConfig)
        (t.stepFluct c f T Ω R Λ y) (t.pending (t.stepTermBase c f T Ω R Λ y)) 1
        fun i ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background (i + 1)) =
      newBoundaryTerm Pt (E hk + Eg) (Rn hk) (C.spacing 0) c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
          ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
          (fieldStep hT y).background.toConfig X +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X
            (PairOn.ofCurrent (C.spacing 0) c.hG _ (fieldStep hT y).background.toConfig) else 0)
    (hv : ∀ X ∈ domains (C.pi (n + 1) hk).num, X ∉ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n) →
      newBoundaryTerm Pt (E hk + Eg) (Rn hk) (C.spacing 0) c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
          ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
        (fieldStep hT y).background.toConfig X = 0) :
    t.exponentAt c D (t.stepTermBase c f T Ω R Λ y) (fieldStep hT y).background +
        (((D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ - β - βc : ℝ) : ℂ) * weightedAction φ (fieldStep hT y).background.toConfig +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, Pt X =
      (stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B e) S hS).exponent c (D.extend n β βc E Ec) y +
        ((e : ℂ) - t.action.const +
          (∑ z ∈ (C.cells (n + 1) hk).pointsIn ((stepLabel T Ω R Λ).innerΛ (n + 1) hk),
              (E hk + Eg).sumIn (C.spacing 0) c.hG ((stepLabel T Ω R Λ).Λ (n + 1)) 1 z +
            ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).innerΛ (n + 1) hk),
              Rn hk X (PairOn.ofCurrent (C.spacing 0) c.hG _ 1) -
            ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
              ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((stepLabel T Ω R Λ).Ω (n + 1))),
                (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X
                  (PairOn.ofCurrent (C.spacing 0) c.hG _ 1) else 0)) := by
  have hbg := backgroundField_stepTermData (hT := hT) hW hε hy
  -- the exponent of the new term at the background of the step
  have h1 : (stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B e) S hS).exponent c (D.extend n β βc E Ec) y =
      (t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B e).eval (D.extend n β βc E Ec) (stepLabel T Ω R Λ) (C.spacing 0) c.hG (fieldStep hT y).background.toConfig
          (t.stepFluct c f T Ω R Λ y) (t.pending (t.stepTermBase c f T Ω R Λ y))
          ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background) +
        t.action.relicPart t.label (C.spacing 0) c.hG (fieldStep hT y).background.toConfig (t.stepFluct c f T Ω R Λ y) (t.pending (t.stepTermBase c f T Ω R Λ y))
          ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background) := by
    rw [← hbg]
    rfl
  -- the exponent of the old term
  have h2 := exponentAt_congr ht (t.stepTermBase c f T Ω R Λ y) (fieldStep hT y).background (F := t.stepFluct c f T Ω R Λ y)
    (h := (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background)
    (fun i hi => stepFluct_of_ne y (by omega)) (fun i hi => Label.Formation.boundaryFields_step_of_ne _ hk _ T.hLR _ (by omega))
  have h3 := t.action.eval_add_polymers_eq D (.ofCascade Ω R Λ) T.hLR ρ φ Rn B e β βc E Ec (C.spacing 0) c.hG hcol t.formation.isNested hw
    (fieldStep hT y).background.toConfig (t.stepFluct c f T Ω R Λ y) (t.pending (t.stepTermBase c f T Ω R Λ y))
    ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background) Eg hEc Pt hB hv
  rw [h1, ← h2]
  linear_combination h3

end CoreTerm

end WilsonLoop

end CoreLean

end
