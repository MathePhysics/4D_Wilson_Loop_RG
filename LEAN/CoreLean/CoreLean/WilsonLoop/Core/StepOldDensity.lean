module

public import CoreLean.WilsonLoop.Core.StepComponentAction
public import CoreLean.WilsonLoop.Core.StepFactors
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.TermStepIdentity

/-!
# The densities of the old components at a field of the new term

At a field of the new term of a step at which the old tests near a component `𝒳` do not vanish, the function
under the integral `𝔗_n(Z)` of a component `Z` of `Z_n` in `𝒳` is the product of `e^{-a_Z}`, of the density of `Z`
at the field `V^{out}_n`, and of the numbers of the relic regions in `Z` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-component-factor`, "The measure").

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.weight_oldPoint`: the density of `Z` reads `V^{out}_n`.
* `CoreLean.WilsonLoop.CoreTerm.regionTest_oldPoint_ne_zero`: the old tests near `Z`.
* `CoreLean.WilsonLoop.CoreTerm.massDensity_oldPoint`: the function under the integral.
* `CoreLean.WilsonLoop.CoreTerm.prod_relicsIn_eq`: the relic regions in `𝒳` are those in the components `Z`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

namespace CoreTerm

open DensityTerm.ComponentForm Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}

/-- The density of a component of `Z_n` reads the field `V^{out}_n`. -/
theorem weight_oldPoint (Z : t.label.largeComponents) :
    f.weight Z (t.toBlock (oldPoint f Ω φ v)) (φ Z) = f.weight Z (outAt f Ω φ v) (φ Z) :=
  f.weight_congr Z _ _ _ fun _ hb ↦ toBlock_oldPoint fun h ↦ t.label.notMem_bondsNear_Z_of_mem_stepBonds Ω.2 h
    (CubeSystem.bondsNear_mono (unionSites_subset_Z_of_mem_largeComponents Z.2) hb)

/-- A site within the side of a cube of `𝗋_n` of a component of `Z_n` in `𝒳` lies in `𝒳`, and at a distance of more than six sides of cubes of `𝗋_{n+1}` of
`Ω_{n+1}`. -/
theorem mem_of_dinf_le_side (X : (stepLabel T Ω R Λ).largeComponents) {Z : t.label.largeComponents} (hZ : stepComp T Ω R Λ (.inl Z) = X.1)
    {x z : Site C.size} (hz : z ∈ (C.pi n t.label.ord_le).unionSites Z.1) (hxz : dinf x z ≤ (C.r n t.label.ord_le).side) :
    x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 ∧
      ∀ w ∈ (C.r (n + 1) hk).unionSites (Ω : Finset _), 6 * (C.r (n + 1) hk).side < dinf w x := by
  have hzZ := unionSites_subset_Z_of_mem_largeComponents Z.2 hz
  have hs : (C.r n t.label.ord_le).side ≤ (C.r (n + 1) hk).side := by
    rw [C.r_side, C.r_side]
    exact C.M_mul_R_mul_pow_le (Nat.le_succ n) hk
  have hpos := (C.r (n + 1) hk).side_pos
  have hfar : ∀ w ∈ (C.r (n + 1) hk).unionSites (Ω : Finset _), 6 * (C.r (n + 1) hk).side < dinf w x := fun w hw ↦ by
    have h1 := t.label.distGE_Z_of_mem_newRegions Ω.2 w hw z hzZ
    have h2 := dinf_triangle w x z
    have h3 : 8 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 8 * (C.r (n + 1) hk).side := by rw [C.r_side]; ring
    omega
  refine ⟨?_, hfar⟩
  have hzX : z ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 := by
    have h1 := stepComp_inl T (Ω := Ω) (R := R) (Λ := Λ) hz
    rw [hZ] at h1
    rw [h1]
    exact mem_unionSites_compAt (Z_subset_step_Z _ T.hLR hzZ)
  refine mem_component_of_dinf_le ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).confinedRelics.1 (n + 1) le_rfl (by omega)) X.2 hzX
    (mem_compl.2 fun h ↦ ?_) (hxz.trans hs)
  have h1 := (stepLabel T Ω R Λ).Λ_subset_Ω _ h
  rw [step_Ω_succ] at h1
  have h2 := hfar x h1
  rw [dinf_self] at h2
  omega

omit [CompactSpace G.carrier] [NeZero N] in
/-- The points of `□^{∼4}` are within half a cube of `𝗋_n` of the centre of the cube `□` of `𝗌_n`. -/
theorem two_mul_cubeSupport_le (hL : 28 ≤ C.L) (hn : n ≤ C.k) : 2 * ((C.L + 4) * (C.M₂ * C.R n * C.L ^ n)) ≤ (C.r n hn).side := by
  have h1 : C.L ^ 2 * C.M₂ ≤ C.M := by
    change C.L ^ 2 * C.L ^ C.eM₂ ≤ C.L ^ C.eM
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have h2 : 2 * (C.L + 4) * C.M₂ ≤ C.M := by
    refine (Nat.mul_le_mul_right _ ?_).trans h1
    nlinarith only [hL]
  rw [C.r_side]
  calc 2 * ((C.L + 4) * (C.M₂ * C.R n * C.L ^ n)) = 2 * (C.L + 4) * C.M₂ * (C.R n * C.L ^ n) := by ring
    _ ≤ C.M * (C.R n * C.L ^ n) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

/-- **The old tests near a component `Z` of `Z_n` do not vanish** where those of the component `𝒳` do not. -/
theorem regionTest_oldPoint_ne_zero (hL : 28 ≤ C.L) (X : (stepLabel T Ω R Λ).largeComponents) {Z : t.label.largeComponents}
    (hZ : stepComp T Ω R Λ (.inl Z) = X.1) {V : GField G (C.cellNum (n + 1))}
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG}
    (h : (LocalWeights.oldTests (f := f) (T := T) (R := R) (Λ := Λ)).val X V φ v A ≠ 0) :
    c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd Z.1) (t.toBlock (oldPoint f Ω φ v)) ≠ 0 := by
  have h0 : (if n = 0 then (1 : ℝ) else
      ∏ d ∈ ((C.s n hk.le).inner (t.label.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)))).filter fun d ↦
        (C.r (n + 1) hk).cubeOf ((C.s n hk.le).centre d) ∈ compCubes (.ofCascade Ω R Λ) T.hLR X.1,
        softChi c.historyTests.κs (c.historyTests.cubeTest.test n hk.le d (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) / c.historyTests.ε n)) ≠ 0 :=
    fun h' ↦ h ((congrArg Real.toNNReal h').trans Real.toNNReal_zero)
  unfold HistoryTests.regionTest
  split_ifs with hn
  · exact one_ne_zero
  rw [ite_eq_right hn] at h0
  rw [CubeTestParams.testProduct_eq_softProduct, softProduct]
  have hpos := (C.r (n + 1) hk).side_pos
  refine prod_ne_zero_iff.2 fun d hd ↦ ?_
  have hd' := mem_inner.1 hd
  have hnear : ∀ x ∈ (C.s n hk.le).sites d, ∃ z ∈ (C.pi n t.label.ord_le).unionSites Z.1, 2 * dinf x z ≤ (C.r n t.label.ord_le).side :=
    fun x hx ↦ Label.mem_testNbhd.1 (mem_inter.1 (hd' hx)).2
  obtain ⟨z, hz, hdz⟩ := hnear _ ((C.s n hk.le).centre_mem_sites d)
  have hmem := prod_ne_zero_iff.1 h0 d (mem_filter.2 ⟨mem_inner.2 fun x hx ↦ mem_sdiff.2 ⟨(mem_inter.1 (hd' hx)).1, fun hxΩ ↦ ?_⟩, ?_⟩)
  · rwa [c.historyTests.cubeTest.test_congr fun b hb ↦ ?_]
    refine toBlock_oldPoint fun hbΩ ↦ ?_
    have hside := two_mul_cubeSupport_le (C := C) (n := n) hL t.label.ord_le
    have key : ∀ w ∈ cubeSupport C n hk.le d 4, w ∉ (C.r (n + 1) hk).unionSites (Ω : Finset _) := fun w hw hwΩ ↦ by
      have h2 := CubeSystem.dinf_le_of_mem_cubeSupport_four (z := (C.s n hk.le).centre d) (y := w) (by rwa [CubeGrid.cubeOf_centre])
      have h3 := dinf_triangle w ((C.s n hk.le).centre d) z
      have h4 := (mem_of_dinf_le_side X hZ (x := w) hz (by omega)).2 w hwΩ
      rw [dinf_self] at h4
      omega
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
    exact (C.mem_stepBonds.1 hbΩ).elim (key _ (mem_pointsIn.1 h1)) (key _ (mem_pointsIn.1 h2))
  · obtain ⟨z', hz', hxz⟩ := hnear x hx
    obtain ⟨q, hq, hqx⟩ := mem_enlarge.1 (mem_unionSites.1 hxΩ)
    have h2 := (mem_of_dinf_le_side X hZ (x := x) hz' (by omega)).2 ((C.r (n + 1) hk).centre q) (mem_unionSites.2 (by rwa [cubeOf_centre]))
    have h3 := near_cubeOf_iff_dinf_centre_le.1 (Near.symm hqx)
    rw [dinf_comm] at h2
    omega
  · rw [← mem_unionSites, unionSites_compCubes X.2]
    exact (mem_of_dinf_le_side X hZ hz (by omega)).1

variable {Sp : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ}

/-- **The function under the integral of the factor of an old component** at a field of the new term at which the old tests do not vanish. -/
theorem massDensity_oldPoint (hL : 28 ≤ C.L) (X : (stepLabel T Ω R Λ).largeComponents) {Z : t.label.largeComponents}
    (hZ : stepComp T Ω R Λ (.inl Z) = X.1) {V : GField G (C.cellNum (n + 1))}
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG}
    (h : (LocalWeights.oldTests (f := f) (T := T) (R := R) (Λ := Λ)).val X V φ v A ≠ 0) :
    t.massDensity c Sp f heM₁ a g Z (oldPoint f Ω φ v) (φ Z) =
      EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent Z.1 c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data (oldPoint f Ω φ v))))) *
        f.weight Z (outAt f Ω φ v) (φ Z) * ∏ q ∈ t.relicsIn Z.1, t.relicSup Sp f Z q (φ Z) := by
  have h1 : f.replace Z (oldPoint f Ω φ v) (φ Z) = oldPoint f Ω φ v := by
    have h2 : (f.split (oldPoint f Ω φ v)).2 Z = φ Z := by rw [oldPoint, split_fibrePoint]
    exact (congrArg (f.replace Z (oldPoint f Ω φ v)) h2.symm).trans (f.replace_self Z _)
  unfold massDensity
  simp only [h1, ite_eq_right (regionTest_oldPoint_ne_zero hL X hZ h), weight_oldPoint]

/-- **The relic regions in a component `𝒳` are those in the components of `Z_n` in `𝒳`.** -/
theorem prod_relicsIn_eq (X : (stepLabel T Ω R Λ).largeComponents) (F : t.label.relics → ℝ≥0∞) :
    ∏ q ∈ univ.filter (fun q : t.label.relics ↦ q.1.2 ⊆ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1), F q =
      ∏ Z : OldIn T Ω R Λ X.1, ∏ q ∈ t.relicsIn Z.1.1, F q := by
  classical
  have hZX : ∀ Z : OldIn T Ω R Λ X.1, (C.pi n t.label.ord_le).unionSites Z.1.1 ⊆ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 :=
    fun Z x hx ↦ (mem_of_dinf_le_side X Z.2 hx (by rw [dinf_self]; exact Nat.zero_le _)).1
  have hne : ∀ q : t.label.relics, q.1.2.Nonempty := fun q ↦ (t.label.relic_box q.1 q.2).nonempty
  rw [← prod_biUnion]
  · refine prod_congr (Finset.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩) fun _ _ ↦ rfl
    · obtain ⟨x, hx⟩ := hne q
      have hqn : q.1.2 ⊆ t.label.Z n := (t.label.relic_subset_Z q.2).trans (t.label.Z_mono (t.label.relic_scale q.1 q.2).2)
      have hZ := compAt_mem_largeComponents (hqn hx)
      have hqZ : q.1.2 ⊆ (C.pi n t.label.ord_le).unionSites (t.label.compAt x) := fun y hy ↦ by
        rw [← compAt_eq_of_isDinfPreconnected (t.label.relic_box q.1 q.2).isDinfPreconnected hqn hx hy]
        exact mem_unionSites_compAt (hqn hy)
      refine mem_biUnion.2 ⟨⟨⟨_, hZ⟩, ?_⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hqZ⟩⟩
      exact (stepComp_inl T (X := ⟨_, hZ⟩) (hqZ hx)).trans (compAt_eq_of_mem X.2 ((mem_filter.1 hq).2 hx))
    · obtain ⟨Z, -, hqZ⟩ := mem_biUnion.1 hq
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hqZ).2.trans (hZX Z)⟩
  · refine fun Z _ Z' _ hne' ↦ disjoint_left.2 fun q hq hq' ↦ ?_
    obtain ⟨x, hx⟩ := hne q
    refine hne' (Subtype.ext (Subtype.ext ?_))
    exact (compAt_eq_of_mem Z.1.2 ((mem_filter.1 hq).2 hx)).symm.trans (compAt_eq_of_mem Z'.1.2 ((mem_filter.1 hq').2 hx))

end CoreTerm

end CoreLean.WilsonLoop

end

end
