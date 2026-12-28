module

public import CoreLean.WilsonLoop.Core.StepDeviationFactors
public import CoreLean.WilsonLoop.Core.StepFactorProducts

@[expose] public section

/-!
# The factors of `ζ` and of the local tests over the components

The factors of `ζ(Ω^c_{n+1})` and of `χ'^{loc}_n(S_{n+1})` in the components of `Z_{n+1}` as local factors, and their products (Core, `eq:step-operation`,
`lem:step-weight-components`, the proof of `thm:step-density`).

* `CoreTerm.LocalWeights.zeta`, `CoreTerm.LocalWeights.prod_zeta`: `ζ(Ω^c_{n+1})`.
* `CoreTerm.LocalWeights.localTests`, `CoreTerm.LocalWeights.prod_localTests`: `χ'^{loc}_n(S_{n+1})`.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

variable (T R Λ) in
/-- **The factor of a component in `ζ(Ω^c_{n+1})`.** -/
def zetaVal (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) : ℝ :=
  ∑ p ∈ t.label.zetaPairs hk Ω (Label.compCubes (.ofCascade Ω R Λ) T.hLR X),
    t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n) (fun d => c.historyTests.cubeTest.test (n + 1) hk d V)
      (compDeviation T R Λ X V φ v A) (c.historyTests.gaugeFactor hk T.g (outAt f Ω φ v)) (Label.compCubes (.ofCascade Ω R Λ) T.hLR X) p.1 p.2

section ZetaVal

variable {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {V V' : GField G (C.cellNum (n + 1))} {φ φ' : f.Fields}
  {v v' : t.label.stepOutBonds Ω → G.carrier}
  {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}

theorem zetaVal_nonneg : 0 ≤ zetaVal T R Λ X V φ v A :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) (prod_nonneg fun y _ => c.historyTests.gaugeFactor_nonneg hk T.g _ y)

theorem zetaVal_le : zetaVal T R Λ X V φ v A ≤ ∑ p ∈ t.label.zetaPairs hk Ω (Label.compCubes (.ofCascade Ω R Λ) T.hLR X),
    ∏ y ∈ (t.label.gaugePointsOff hk p.1 Ω).filter (Label.cellCube hk · ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X),
      c.historyTests.gaugeFactor hk T.g (outAt f Ω φ v) y :=
  sum_le_sum fun _ _ => mul_le_of_le_one_left (prod_nonneg fun y _ => c.historyTests.gaugeFactor_nonneg hk T.g _ y)
    (mul_le_one₀ (softTerm_le_one ..) (softTerm_nonneg ..) (softTerm_le_one ..))

theorem measurable_zetaVal : Measurable fun p : StepArg c f Ω R Λ => zetaVal T R Λ X p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine Finset.measurable_sum _ fun q _ => ((measurable_softTerm (fun d => ?_) _ _).mul (measurable_softTerm (fun d => ?_) _ _)).mul
    (Finset.measurable_prod _ fun y _ => ?_)
  · exact (c.historyTests.cubeTest.measurable_test (n + 1) hk d).comp measurable_fst
  · exact measurable_compDeviation d
  · exact (c.historyTests.measurable_gaugeFactor T.g y).comp measurable_outAt

theorem zetaVal_congr (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
    (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) : zetaVal T R Λ X V φ v A = zetaVal T R Λ X V' φ' v' A' :=
  sum_congr rfl fun _ _ => Label.zetaPart_congr (fun _ hd _ => test_eq_of_bondsNear hX hM hd hV)
    (fun _ hd _ => compDeviation_eq hX hΛ hM hd hV hφ hv hA) fun _ hy hyΩ => gaugeFactor_outAt_eq hX hφ hv hy hyΩ

end ZetaVal

variable (Ω) in
/-- The cubes of `𝗌_{n+1}` of the tests of the deviation. -/
abbrev stepTestCubes (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) : Finset (C.s (n + 1) hk).Idx :=
  (C.s (n + 1) hk).inner (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newS

variable (T R Λ) in
/-- **The factor of a component in `χ'^{loc}_n(S_{n+1})`.** -/
def localTestVal (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) : ℝ :=
  localDeviationProduct hk c.historyTests.κs (c.historyTests.ϑ n) T.g (C.fluctOnBonds n hk _ A) (compField T R Λ X V φ v) (cubeRef c hk V)
    ((stepTestCubes Ω R Λ).filter (Label.sCube hk · ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X))

section LocalTestVal

variable {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {V V' : GField G (C.cellNum (n + 1))} {φ φ' : f.Fields}
  {v v' : t.label.stepOutBonds Ω → G.carrier}
  {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}

theorem measurable_localTestVal : Measurable fun p : StepArg c f Ω R Λ => localTestVal T R Λ X p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  measurable_localDeviationProduct (c.historyTests.ϑ n) T.g measurable_outerFluct measurable_compField
    (measurable_pi_iff.2 fun d => measurable_cubeRef (T := T) d) _

theorem localTestVal_congr (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
    (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) : localTestVal T R Λ X V φ v A = localTestVal T R Λ X V' φ' v' A' := by
  refine prod_congr rfl fun d hd => ?_
  have hdX := (mem_filter.1 hd).2
  refine congrArg (fun x => softChi c.historyTests.κs (x / (2 * c.historyTests.ϑ n))) (bondsDeviation_congr (fun b hb => ?_) fun b hb =>
    cubeRef_eq_of_bondsNear hX hM hdX hV hb)
  rw [fluctuatedField_apply, fluctuatedField_apply, compField_eq hX hV hφ hv, fluctOnBonds_eq_of_mem_deviationBonds hΛ hX hA hdX hb]

end LocalTestVal

namespace LocalWeights

variable (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)

/-- **The factors of `ζ(Ω^c_{n+1})`** as local factors. -/
def zeta : LocalWeights f T Ω R Λ :=
  ofReal (fun X V φ v A => zetaVal T R Λ X.1 V φ v A) (fun _ => measurable_zetaVal) (fun _ _ _ _ => ⟨_, fun _ => zetaVal_le⟩)
    fun X _ _ _ _ _ _ _ _ hV hφ hv hA => zetaVal_congr hM hΛ X.2 hV hφ hv hA

/-- **The factors of `χ'^{loc}_n(S_{n+1})`** as local factors. -/
def localTests : LocalWeights f T Ω R Λ :=
  ofReal (fun X V φ v A => localTestVal T R Λ X.1 V φ v A) (fun _ => measurable_localTestVal)
    (fun _ _ _ _ => ⟨1, fun _ => (softProduct_mem_Icc ..).2⟩) fun X _ _ _ _ _ _ _ _ hV hφ hv hA => localTestVal_congr hM hΛ X.2 hV hφ hv hA

variable {V : GField G (C.cellNum (n + 1))} {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
  {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}

/-- **The product of the factors of `ζ(Ω^c_{n+1})`** is `ζ(Ω^c_{n+1})` at the fields `V_{n+1}` and `V_n`, if `V_n` is `V^{out}_n` off `𝖻(Ω_{n+1})`, and
the tests of its deviation in the cubes which are not contained in `Ω_{n+1}` are the local ones. -/
theorem prod_zeta (hΛR : Λ ⊆ C.cascadeStart hk Ω R) {Vn : GField G (C.cellNum n)}
    (hVn : ∀ b ∉ C.stepBonds hk (Ω : Finset _), Vn b.1 b.2 = outAt f Ω φ v b.1 b.2)
    (hdev : ∀ X ∈ (stepLabel T Ω R Λ).largeComponents, ∀ d, Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X → Label.sCube hk d ∉ (Ω : Finset _) →
      compDeviation T R Λ X V φ v A d = c.historyTests.deviation n hk d Vn) :
    ((∏ X, (zeta (T := T) (f := f) hM hΛ).val X V φ v A : ℝ≥0) : ℝ) = c.historyTests.stepZeta t.label hk T.g Ω Vn V := by
  have hΛΩ : Λ ⊆ (Ω : Finset _) := fun _ h => shrink_subset _ _ (mem_sdiff.1 (hΛR h)).1
  have h1 := Label.prod_touchComponents_eq (σ := .ofCascade Ω R Λ) (hLR := T.hLR) fun X => ∑ p ∈ t.label.zetaPairs hk Ω X,
    t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n) (fun d => c.historyTests.cubeTest.test (n + 1) hk d V)
      (fun d => c.historyTests.deviation n hk d Vn) (c.historyTests.gaugeFactor hk T.g Vn) X p.1 p.2
  rw [hΛ] at h1
  rw [NNReal.coe_prod, c.historyTests.stepZeta_eq_prod _ _ _ hΛΩ Ω.2]
  refine Eq.trans (prod_congr rfl fun X _ => ?_) (h1.symm.trans (prod_coe_sort (touchComponents Λᶜ) _).symm)
  refine (Real.coe_toNNReal _ zetaVal_nonneg).trans (sum_congr rfl fun p _ => Label.zetaPart_congr (fun _ _ _ => rfl) (hdev X.1 X.2) fun y _ hyΩ => ?_)
  refine c.historyTests.gaugeFactor_congr T.g fun b hb1 hb2 => (hVn b fun h => ?_).symm
  rcases C.mem_stepBonds.1 h with h | h
  · exact hyΩ (hb1 ▸ mem_unionSites.1 h)
  · exact hyΩ (hb2 ▸ mem_unionSites.1 h)

/-- The cubes of the tests of the deviation do not lie in the region `Λ_{n+1}`. -/
theorem sCube_notMem_of_mem_stepTestCubes (hΛR : Λ ⊆ C.cascadeStart hk Ω R) {d : (C.s (n + 1) hk).Idx} (hd : d ∈ stepTestCubes Ω R Λ) :
    Label.sCube hk d ∉ Λ := fun h => by
  have h1 := hΛR h
  rcases mem_union.1 (mem_inner.1 hd (centre_mem_sites d)) with h2 | h2
  · rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)] at h2
    refine (mem_sdiff.1 h2).2 (mem_shrink.2 fun c' hc' => mem_shrink.1 (mem_sdiff.1 h1).1 c' (Nat.le_trans hc' (Nat.le_succ 1)))
  · rw [mem_unionSites, cubeOf_centre] at h2
    exact sCube_notMem_of_mem_R hΛR (mem_inter.1 h2).1 h

/-- **The product of the factors of `χ'^{loc}_n(S_{n+1})`** is `χ'^{loc}_n(S_{n+1})` at a field which is the local field in the components. -/
theorem prod_localTests (hΛR : Λ ⊆ C.cascadeStart hk Ω R) {VY : GField G (C.cellNum n)}
    (hVY : ∀ X ∈ (stepLabel T Ω R Λ).largeComponents, ∀ d ∈ stepTestCubes Ω R Λ, Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X →
      ∀ b ∈ deviationBonds n hk d, compField T R Λ X V φ v b.1 b.2 = VY b.1 b.2) :
    ((∏ X, (localTests (T := T) (f := f) hM hΛ).val X V φ v A : ℝ≥0) : ℝ) =
      localDeviationProduct hk c.historyTests.κs (c.historyTests.ϑ n) T.g (C.fluctOnBonds n hk _ A) VY (cubeRef c hk V) (stepTestCubes Ω R Λ) := by
  rw [NNReal.coe_prod]
  refine Eq.trans (prod_congr rfl fun X _ => ?_) (prod_components (T := T) hΛ (Label.sCube hk) (fun d hd => sCube_notMem_of_mem_stepTestCubes hΛR hd) _)
  refine (Real.coe_toNNReal _ (softProduct_mem_Icc ..).1).trans (prod_congr rfl fun d hd => ?_)
  refine congrArg (fun x => softChi c.historyTests.κs (x / (2 * c.historyTests.ϑ n))) (bondsDeviation_congr (fun b hb => ?_) fun _ _ => rfl)
  rw [fluctuatedField_apply, fluctuatedField_apply, hVY X.1 X.2 d (mem_filter.1 hd).1 (mem_filter.1 hd).2 b hb]

end LocalWeights

end CoreTerm

end WilsonLoop

end CoreLean

end
