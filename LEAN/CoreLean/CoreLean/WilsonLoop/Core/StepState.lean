module

public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.Core.FinerGeometry

@[expose] public section

/-!
# The state of the term after a step

The state of the new term (Core, `lem:step-term` and the proof of `thm:step-density`, "The operation and the history"): the data of the new sequence, the
background of the new label at these data, the old fluctuation fields together with the outer variable, "which is the fluctuation field at scale `n + 1`
on the bonds of `𝖻^*(Ω_{n+1})` not in `𝖻^*(Λ_{n+1})`", the old pending variables, and the boundary fields of the formation at the new background.

* `CoreTerm.fluctForm`: a field on bonds of the unit lattice as a form on the fine sites, recorded at the centres of the cells.
* `CoreTerm.stepFluct`: the fluctuation fields of the new term; `CoreTerm.stepFluct_eq_zero`: they vanish at the bonds with both ends in `Λ_i`.
* `CoreTerm.stepNewTerm`: the new term with the densities `w` of the components, an integrand, an action, and a history set.
* `CoreTerm.stateLocal_stepNewTerm`: the state of the new term is local with respect to its component form.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- The centre of a neighbouring cube is the centre of the cube moved by the side. -/
theorem centre_add_unit_eq {m : ℕ} [NeZero m] (g : CubeGrid m) (u : g.Idx) (μ : Fin 4) :
    g.centre (u + unit _ μ) = g.centre u + g.side • unit m μ := by
  rw [centre_add_unit]
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [pt, unit]
  · simp [pt, unit, h]

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

section Form

variable {n : ℕ} (hk : n < C.k) {hG' : G.LieInput} (S : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))))

open Classical in
/-- **A field on bonds of the unit lattice of `T^{(n+1)}` as a form on the fine sites**: its value at a bond of `T^{(n)}` is recorded at the centre of the cell
of the first end of the bond, as in `ScaleForms`; it is zero at the other sites and at the other bonds. -/
def fluctForm (A : S → LieSpace hG') : Form1 N C.size := fun μ x =>
  if (C.cells n hk.le).centre ((C.cells n hk.le).cubeOf x) = x then val (C.fluctOnBonds n hk S A (μ, (C.cells n hk.le).cubeOf x)) else 0

omit [CompactSpace G.carrier] in
theorem fluctForm_centre (A : S → LieSpace hG') (μ : Fin 4) (y : Site (C.cellNum n)) :
    fluctForm hk S A μ ((C.cells n hk.le).centre y) = val (C.fluctOnBonds n hk S A (μ, y)) := by
  have h : (C.cells n hk.le).cubeOf ((C.cells n hk.le).centre y) = y := CubeGrid.cubeOf_centre (g := C.cells n hk.le) y
  rw [fluctForm, h, ite_eq_left rfl]

omit [CompactSpace G.carrier] in
theorem fluctForm_mem_lie (A : S → LieSpace hG') (μ : Fin 4) (x : Site C.size) : fluctForm hk S A μ x ∈ G.lie := by
  unfold fluctForm
  split_ifs
  · exact GaugeGroup.LieSpace.val_mem (C.fluctOnBonds n hk S A _)
  · exact G.zero_mem_lie

omit [CompactSpace G.carrier] in
theorem measurable_fluctForm : Measurable (fluctForm (hG' := hG') hk S) := by
  classical
  refine Measurable.of_eval fun μ => Measurable.of_eval fun x => ?_
  unfold fluctForm Scales.fluctOnBonds
  split_ifs with h1 h2
  · exact continuous_val.measurable.comp (measurable_pi_apply _)
  · exact measurable_const
  · exact measurable_const

omit [CompactSpace G.carrier] in
/-- The form of a field on outer bonds vanishes at the bonds with both ends in `Λ`. -/
theorem fluctForm_eq_zero {Ω Λ : Finset (Site C.size)} (A : C.unitStarBondsOut n hk Ω Λ → LieSpace hG') {μ : Fin 4} {x : Site C.size}
    (h1 : x ∈ Λ) (h2 : x + C.L ^ n • unit _ μ ∈ Λ) : fluctForm hk _ A μ x = 0 := by
  unfold fluctForm
  split_ifs with h
  · rw [Scales.fluctOnBonds_of_notMem, map_zero]
    intro hb
    refine (Scales.mem_unitStarBondsOut.1 hb).2 (Scales.mem_bondsWithin.2 ⟨h.symm ▸ h1, ?_⟩)
    refine (centre_add_unit_eq (C.cells n hk.le) ((C.cells n hk.le).cubeOf x) μ).symm ▸ ?_
    rw [h]
    exact h2
  · rfl

end Form

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-! ### The fluctuation fields -/

variable (c f T Ω R Λ) in
/-- **The fluctuation fields of the new term**: those of the old term, and at the scale `n + 1` the outer variable. -/
def stepFluct (y : t.stepTermField c f T Ω R Λ) : ScaleForms N C.size :=
  Function.update (t.fluct (t.stepTermBase c f T Ω R Λ y)) (n + 1) (fluctForm hk _ (stepTermAout y))

theorem measurable_stepFluct : Measurable (t.stepFluct c f T Ω R Λ) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = n + 1
  · subst h
    simp only [stepFluct, Function.update_self]
    exact (measurable_fluctForm hk _).comp measurable_stepTermAout
  · simp only [stepFluct, Function.update_of_ne h]
    exact (measurable_pi_apply i).comp (t.measurable_fluct.comp (t.measurable_stepTermBase c f T Ω R Λ))

theorem stepFluct_self (y : t.stepTermField c f T Ω R Λ) : t.stepFluct c f T Ω R Λ y (n + 1) = fluctForm hk _ (stepTermAout y) :=
  Function.update_self ..

theorem stepFluct_of_ne (y : t.stepTermField c f T Ω R Λ) {i : ℕ} (hi : i ≠ n + 1) :
    t.stepFluct c f T Ω R Λ y i = t.fluct (t.stepTermBase c f T Ω R Λ y) i :=
  Function.update_of_ne hi ..

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)

include hΛ in
/-- The fluctuation fields of the new term vanish at the bonds with both ends in `Λ_i`, if those of the old term do. -/
theorem stepFluct_eq_zero (y : t.stepTermField c f T Ω R Λ)
    (hold : ∀ i, 1 ≤ i → i ≤ n → ∀ μ, ∀ x ∈ t.label.Λ i, x + C.L ^ (i - 1) • unit _ μ ∈ t.label.Λ i →
      t.fluct (t.stepTermBase c f T Ω R Λ y) i μ x = 0) :
    ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ μ, ∀ x ∈ (stepLabel T Ω R Λ).Λ i, x + C.L ^ (i - 1) • unit _ μ ∈ (stepLabel T Ω R Λ).Λ i →
      t.stepFluct c f T Ω R Λ y i μ x = 0 := by
  intro i h1 hi μ x hx hx'
  rcases hi.eq_or_lt with rfl | hlt
  · rw [Label.step_Λ_succ, hΛ] at hx hx'
    rw [stepFluct_self]
    exact fluctForm_eq_zero hk _ hx hx'
  · have hne : i ≠ n + 1 := hlt.ne
    rw [Label.step_Λ_of_ne _ _ hne] at hx hx'
    rw [stepFluct_of_ne y hne]
    exact hold i h1 (Nat.lt_succ_iff.1 hlt) μ x hx hx'

theorem stepFluct_mem_lie (y : t.stepTermField c f T Ω R Λ) (hold : ∀ i μ x, t.fluct (t.stepTermBase c f T Ω R Λ y) i μ x ∈ G.lie) (i : ℕ) (μ : Fin 4)
    (x : Site C.size) : t.stepFluct c f T Ω R Λ y i μ x ∈ G.lie := by
  by_cases h : i = n + 1
  · subst h
    rw [stepFluct_self]
    exact fluctForm_mem_lie hk _ _ μ x
  · rw [stepFluct_of_ne y h]
    exact hold i μ x

/-! ### The new term -/

/-- **The new term** of the region `Ω_{n+1}`, the set `𝖱`, and the region `Λ_{n+1}`, with the densities `w` of the components of `Z_{n+1}`, the function `F` under
the operation, the action `𝒜`, and the history set `S`.  Its weight (`CoreTerm.weight`) is `1`: the
densities are those of the components. -/
def stepNewTerm (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
    (𝒜 : TermAction N C t.Pending) (S : Set (t.stepTermField c f T Ω R Λ)) (hS : MeasurableSet S) : CoreTerm C G (n + 1) :=
  CoreTerm.ofComponents (stepDensityTerm hΛ w F hF) t.Pending 𝒜 (t.stepTermData c f T Ω R Λ)
    (fun y ↦ (stepLabel T Ω R Λ).background c.cubeTest c.historyTests.𝔱 (t.stepTermData c f T Ω R Λ y))
    (t.stepFluct c f T Ω R Λ)
    (fun y ↦ t.pending (t.stepTermBase c f T Ω R Λ y))
    (fun y ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams
      ((stepLabel T Ω R Λ).backgroundField c.cubeTest c.historyTests.𝔱 (t.stepTermData c f T Ω R Λ y)))
    (t.measurable_stepTermData c f T Ω R Λ)
    ((Label.measurable_background _ _ _).comp (t.measurable_stepTermData c f T Ω R Λ))
    measurable_stepFluct
    (t.measurable_pending.comp (t.measurable_stepTermBase c f T Ω R Λ))
    ((Label.Formation.measurable_boundaryFields _).comp ((Label.measurable_backgroundField _ _ _).comp (t.measurable_stepTermData c f T Ω R Λ)))
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) S hS 1 measurable_one

variable {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F}
  {𝒜 : TermAction N C t.Pending} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}

theorem stepTermData_self (y : t.stepTermField c f T Ω R Λ) : t.stepTermData c f T Ω R Λ y n = stepTermOutField y := Data.withStep_self ..

theorem stepTermData_of_lt (y : t.stepTermField c f T Ω R Λ) {j : ℕ} (hj : j < n) :
    t.stepTermData c f T Ω R Λ y j = f.fibreData (stepTermFibre y) j := Data.withStep_of_lt hj

/-- The datum of the layer `n` at a bond in a component of `Z_{n+1}` outside `Ω_{n+1}` reads the fields of the component only. -/
theorem stepTermOutField_congr {Y : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hY : Y ∈ (stepLabel T Ω R Λ).largeComponents)
    {x y : t.stepTermField c f T Ω R Λ} (hφ : ∀ X, stepComp T Ω R Λ (.inl X) = Y → stepTermFibre x X = stepTermFibre y X)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = Y → stepTermVout x b = stepTermVout y b) {b : Fin 4 × Site (C.cellNum n)}
    (h1 : (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y \ (stepLabel T Ω R Λ).Ω (n + 1))
    (h2 : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y \ (stepLabel T Ω R Λ).Ω (n + 1)) :
    stepTermOutField x b.1 b.2 = stepTermOutField y b.1 b.2 := by
  rw [Label.step_Ω_succ] at h1 h2
  exact glue_rest_congr T hY hφ hv h1 h2

/-- The component form of the new term. -/
def stepNewForm : (stepNewTerm hΛ w F hF 𝒜 S hS).ComponentForm := stepComponentForm hΛ w F hF

/-- **The state of the new term is local**: along a fibre only the datum `V_{n+1}` on the Haar bonds changes, and the data below the layer `n + 1` at the bonds in a
component of `Z_{n+1}` read the fields of the component only. -/
theorem stateLocal_stepNewTerm (hf : f.StateLocal) : (stepNewForm hΛ (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS)).StateLocal where
  data_eq (x y : t.stepTermField c f T Ω R Λ) h := by
    have h1 : stepTermFibre x = stepTermFibre y := congrArg (stepPhi hΛ) h
    have h2 : stepTermVout x = stepTermVout y := congrArg (stepV hΛ) h
    have h3 : stepTermOutField x = stepTermOutField y := congrArg₂ (fun φ v => GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) h1 h2
    change t.stepTermData c f T Ω R Λ x = Function.update (t.stepTermData c f T Ω R Λ y) (n + 1) (t.stepTermToBlock c f T Ω R Λ x)
    funext j
    by_cases hj : j = n + 1
    · subst hj
      rw [Function.update_self]
      exact Data.withStep_succ ..
    · rw [Function.update_of_ne hj]
      refine (Data.withStep_of_ne_succ hj).trans (Eq.trans ?_ (Data.withStep_of_ne_succ hj).symm)
      rw [h1, h3]
  data_congr Y (x y : t.stepTermField c f T Ω R Λ) h j hj b hb1 hb2 := by
    have hφ : ∀ X, stepComp T Ω R Λ (.inl X) = Y.1 → stepTermFibre x X = stepTermFibre y X := fun X hX => stepCompField_congr hΛ (.inl X) Y hX h
    have hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = Y.1 → stepTermVout x b = stepTermVout y b := fun b hX =>
      stepCompField_congr hΛ (.inr (.inl b)) Y hX h
    change t.stepTermData c f T Ω R Λ x j b.1 b.2 = t.stepTermData c f T Ω R Λ y j b.1 b.2
    by_cases hjn : j < n
    swap
    · obtain rfl : j = n := by omega
      rw [stepTermData_self, stepTermData_self]
      exact stepTermOutField_congr Y.2 hφ hv hb1 hb2
    · rw [stepTermData_of_lt x hjn, stepTermData_of_lt y hjn]
      have hne : j + 1 ≠ n + 1 := by omega
      obtain ⟨h1, h1'⟩ := mem_sdiff.1 hb1
      obtain ⟨h2, h2'⟩ := mem_sdiff.1 hb2
      have hΩ : ∀ z, z ∉ (stepLabel T Ω R Λ).Ω (j + 1) → z ∈ t.label.Z n ∧ z ∉ t.label.Ω (j + 1) := fun z hz => by
        rw [Label.step_Ω_of_ne _ _ hne] at hz
        exact ⟨t.label.Z_mono hjn (t.label.compl_Ω_subset_Z _ (mem_compl.2 hz)), hz⟩
      obtain ⟨hz1, hn1⟩ := hΩ _ h1'
      obtain ⟨hz2, hn2⟩ := hΩ _ h2'
      have hc := Label.compAt_eq_of_dinf_le hz1 hz2 (((C.cells j (hjn.le.trans t.label.ord_le)).dinf_centre_add_unit_le b.2 b.1).trans
        ((Nat.pow_le_pow_right C.L_pos hjn.le).trans (Nat.le_of_dvd (C.pi n t.label.ord_le).side_pos (C.cells_side_dvd_pi t.label.ord_le))))
      have hX := Label.compAt_mem_largeComponents hz1
      refine hf.data_congr ⟨_, hX⟩ _ _ ?_ j hjn b (mem_sdiff.2 ⟨Label.mem_unionSites_compAt hz1, hn1⟩) (mem_sdiff.2 ⟨(congrArg (C.pi n t.label.ord_le).unionSites hc).subset (Label.mem_unionSites_compAt hz2), hn2⟩)
      rw [split_fibrePoint, split_fibrePoint]
      exact hφ _ ((stepComp_inl T (X := ⟨_, hX⟩) (Label.mem_unionSites_compAt hz1)).trans (Label.compAt_eq_of_mem Y.2 h1))
  fluct_eq (x y : t.stepTermField c f T Ω R Λ) h := by
    have h1 : stepTermFibre x = stepTermFibre y := congrArg (stepPhi hΛ) h
    have h2 : stepTermAout x = stepTermAout y := funext fun u => congrFun (congrFun h ⟨_, stepComp_mem T hΛ (.inr (.inr u))⟩) ⟨.inr (.inr u), rfl⟩
    change t.stepFluct c f T Ω R Λ x = t.stepFluct c f T Ω R Λ y
    rw [stepFluct, stepFluct, stepTermBase, stepTermBase, h1, h2]
  pending_eq (x y : t.stepTermField c f T Ω R Λ) h := by
    have h1 : stepTermFibre x = stepTermFibre y := congrArg (stepPhi hΛ) h
    change t.pending (t.stepTermBase c f T Ω R Λ x) = t.pending (t.stepTermBase c f T Ω R Λ y)
    rw [stepTermBase, stepTermBase, h1]

end CoreTerm

end WilsonLoop

end CoreLean

end
