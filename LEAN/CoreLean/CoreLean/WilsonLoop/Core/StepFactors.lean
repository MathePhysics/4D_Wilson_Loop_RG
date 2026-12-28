module

public import CoreLean.WilsonLoop.Core.StepLocalWeights
public import CoreLean.WilsonLoop.Core.ZetaProduct
public import CoreLean.WilsonLoop.Core.CubeTestLocality

@[expose] public section

/-!
# The local factors of the measure of the term after a step

The factors of the measure of the operation of a step which read the fields of one component of `Z_{n+1}` only (Core, `eq:step-operation`, the proofs of
`lem:step-term` and `thm:step-density`), as families of local factors (`CoreTerm.LocalWeights`):

* `CoreTerm.LocalWeights.old`: the densities of the components of `Z_n`;
* `CoreTerm.LocalWeights.oldTests`: the factors of `χ_n(Ω_n ∖ Ω^∼_{n+1})`;
* `CoreTerm.LocalWeights.region`: the factors of the indicator of the region `Λ_{n+1}`;
* `CoreTerm.LocalWeights.fluctTests`: the factors of `χ^{(n)}((Ω^{∼-1}_{n+1} ∖ 𝖱) ∖ Λ_{n+1}) χ^{(n)c}(𝖱)`;
* `CoreTerm.LocalWeights.bound`: the indicator of a bound of the outer variable.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem}

/-! ### Geometry -/

namespace Label

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {x y : Site C.size}

/-- Two sites of `Z_{n+1}` in touching cubes of `𝗋_{n+1}` lie in the same component. -/
theorem compAt_step_eq_of_touch (hx : x ∈ (ℓ.step σ hLR).Z (n + 1)) (hy : y ∈ (ℓ.step σ hLR).Z (n + 1))
    (h : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf y)) : (ℓ.step σ hLR).compAt y = (ℓ.step σ hLR).compAt x := by
  have hc : ∀ {z : Site C.size}, z ∈ (ℓ.step σ hLR).Z (n + 1) → (C.r (n + 1) hk).cubeOf z ∈ σ.newΛᶜ := fun hz =>
    mem_compl.2 fun h1 => (mem_step_Z σ hLR).1 hz (mem_unionSites.2 h1)
  rw [compAt_step_eq_iff σ hLR hx hy, ← touchComponent_eq (hc hx) (hc hy) h]
  exact self_mem_touchComponent (hc hy)

/-- A site of `Z_{n+1}` whose cube of `𝗋_{n+1}` touches that of a site of a component lies in the component. -/
theorem mem_component_of_touch {X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx} (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    (hx : x ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X) (hy : y ∈ (ℓ.step σ hLR).Z (n + 1))
    (h : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf y)) : y ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := by
  rw [← compAt_eq_of_mem hX hx, ← compAt_step_eq_of_touch (unionSites_subset_Z_of_mem_largeComponents hX hx) hy h]
  exact mem_unionSites_compAt hy

/-- The centre of a cube of `𝗌_{n+1}` in a component is a site of the component. -/
theorem centre_mem_component {X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx} (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    {c : (C.s (n + 1) hk).Idx} (hc : sCube hk c ∈ compCubes σ hLR X) :
    (C.s (n + 1) hk).centre c ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := by
  rw [← unionSites_compCubes hX, mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)]
  exact hc

end Label

theorem CubeSystem.L_add_four_le (C : CubeSystem) : C.L + 4 ≤ C.L ^ 2 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le C.three_le_L
  rw [ha]
  ring_nf
  omega

/-- The sites of `□^{∼4}` lie in cubes of `𝗋_{n+1}` which touch the cube of the centre of `□`, for a cube `□` of `𝗌_j`, `j ≤ n + 1`. -/
theorem CubeSystem.touch_of_mem_cubeSupport {n j : ℕ} {hk : n < C.k} (hj : j ≤ n + 1) {c : (C.s j (hj.trans hk)).Idx} {z : Site C.size}
    (hz : z ∈ cubeSupport C j (hj.trans hk) c 4) :
    Touch ((C.r (n + 1) hk).cubeOf ((C.s j (hj.trans hk)).centre c)) ((C.r (n + 1) hk).cubeOf z) := by
  have h1 := mem_unionSites.1 (C.cubeSupport_subset_unionSites_enlarge_cubeOf hj hk c C.L_add_four_le hz)
  obtain ⟨d, hd, hdz⟩ := mem_enlarge.1 h1
  rwa [mem_singleton.1 hd] at hdz

variable {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {x : Site C.size} {b : Fin 4 × Site (C.cellNum n)}

/-! ### The fields near a component -/

/-- **The field `V^{out}_n` near a component reads the fields of the component**, at a bond outside `Ω_{n+1}` whose ends lie in cubes of `𝗋_{n+1}`
touching that of a site of the component. -/
theorem glue_rest_eq_of_touch {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (hx : x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X)
    (h1 : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2)))
    (h1' : (C.cells n hk.le).centre b.2 ∉ (C.r (n + 1) hk).unionSites (Ω : Finset _))
    (h2 : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1))))
    (h2' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∉ (C.r (n + 1) hk).unionSites (Ω : Finset _)) :
    GField.glue (t.label.stepOutBonds Ω) v (f.rest φ) b.1 b.2 = GField.glue (t.label.stepOutBonds Ω) v' (f.rest φ') b.1 b.2 :=
  glue_rest_congr T hX hφ hv
    (mem_sdiff.2 ⟨Label.mem_component_of_touch hX hx (Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR h1') h1, h1'⟩)
    (mem_sdiff.2 ⟨Label.mem_component_of_touch hX hx (Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR h2') h2, h2'⟩)

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)

include hΛ in
/-- **The outer variable near a component reads the fields of the component**, at a bond whose ends lie in cubes of `𝗋_{n+1}` touching that of a site of
the component. -/
theorem fluctOnBonds_eq_of_touch {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u)
    (hx : x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X)
    (h1 : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2)))
    (h2 : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)))) :
    C.fluctOnBonds n hk _ A b = C.fluctOnBonds n hk _ A' b := by
  by_cases hb : C.unitBond n hk b ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ
  · rw [Scales.fluctOnBonds_of_mem _ hb, Scales.fluctOnBonds_of_mem _ hb]
    refine hA _ ?_
    have hZ := stepSite_mem_Z T hΛ (.inr (.inr ⟨_, hb⟩))
    refine (Label.compAt_step_eq_of_touch (Label.unionSites_subset_Z_of_mem_largeComponents hX hx) hZ ?_).trans (Label.compAt_eq_of_mem hX hx)
    simp only [stepSite, Scales.bondOfUnitBond_mk]
    split_ifs
    exacts [h2, h1]
  · rw [Scales.fluctOnBonds_of_notMem _ hb, Scales.fluctOnBonds_of_notMem _ hb]

/-- The ends of the bonds of the test of a cube of `𝗌_{n+1}` lie in cubes of `𝗋_{n+1}` which touch that of the cube. -/
theorem touch_of_mem_deviationBonds {d : (C.s (n + 1) hk).Idx} (hb : b ∈ deviationBonds n hk d) :
    Touch ((C.r (n + 1) hk).cubeOf ((C.s (n + 1) hk).centre d)) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2)) ∧
      Touch ((C.r (n + 1) hk).cubeOf ((C.s (n + 1) hk).centre d)) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1))) := by
  obtain ⟨h1, h2⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin d hb)
  exact ⟨CubeSystem.touch_of_mem_cubeSupport le_rfl h1, CubeSystem.touch_of_mem_cubeSupport le_rfl h2⟩

include hΛ in
/-- The outer variable at the bonds of the test of a cube of a component reads the fields of the component. -/
theorem fluctOnBonds_eq_of_mem_deviationBonds
    {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) {d : (C.s (n + 1) hk).Idx}
    (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X) (hb : b ∈ deviationBonds n hk d) :
    C.fluctOnBonds n hk _ A b = C.fluctOnBonds n hk _ A' b :=
  fluctOnBonds_eq_of_touch hΛ hX hA (Label.centre_mem_component hX hd) (touch_of_mem_deviationBonds hb).1 (touch_of_mem_deviationBonds hb).2

/-! ### The factors -/

namespace LocalWeights

/-- **Local factors from real functions** which are nonnegative, bounded in the block field, measurable, and local. -/
def ofReal (F : (stepLabel T Ω R Λ).largeComponents → GField G (C.cellNum (n + 1)) → f.Fields → (t.label.stepOutBonds Ω → G.carrier) →
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) → ℝ)
    (hm : ∀ X, Measurable fun p : GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) => F X p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hb : ∀ X φ v A, ∃ B : ℝ, ∀ V, F X V φ v A ≤ B)
    (hc : ∀ X {V V' φ φ' v v' A A'}, (∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X.1), V b.1 b.2 = V' b.1 b.2) →
      (∀ Y, stepComp T Ω R Λ (.inl Y) = X.1 → φ Y = φ' Y) → (∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X.1 → v b = v' b) →
      (∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → A u = A' u) → F X V φ v A = F X V' φ' v' A') : LocalWeights f T Ω R Λ where
  val X V φ v A := (F X V φ v A).toNNReal
  measurable_val X := measurable_real_toNNReal.comp (hm X)
  bounded X φ v A := by
    obtain ⟨B, hB⟩ := hb X φ v A
    exact ⟨B.toNNReal, fun V => Real.toNNReal_le_toNNReal (hB V)⟩
  congr X _ _ _ _ _ _ _ _ h1 h2 h3 h4 := congrArg Real.toNNReal (hc X h1 h2 h3 h4)

/-- **The densities of the components of `Z_n`** in a component of `Z_{n+1}`. -/
def old : LocalWeights f T Ω R Λ where
  val X _ φ v _ := ∏ Y with stepComp T Ω R Λ (.inl Y) = X.1, f.weight Y (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) (φ Y)
  measurable_val X := Finset.measurable_prod _ fun Y _ => (f.measurable_weight Y).comp
    (f := fun p : GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) =>
        (GField.glue (t.label.stepOutBonds Ω) p.2.2.1 (f.rest p.2.1), p.2.1 Y))
    (((GField.measurable_glue _).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (f.measurable_rest.comp (measurable_fst.comp measurable_snd)))).prodMk ((measurable_pi_apply Y).comp (measurable_fst.comp measurable_snd)))
  bounded X φ v A := ⟨_, fun _ => le_rfl⟩
  congr X V V' φ φ' v v' A A' _ hφ hv _ := by
    refine prod_congr rfl fun Y hY => ?_
    have hYX := (mem_filter.1 hY).2
    rw [hφ Y hYX]
    refine f.weight_congr Y _ _ _ fun b hb => ?_
    have hbΩ : b ∉ C.stepBonds hk (Ω : Finset _) := fun h =>
      t.label.notMem_bondsNear_Z_of_mem_stepBonds Ω.2 h (C.bondsNear_mono (Label.unionSites_subset_Z_of_mem_largeComponents Y.2) hb)
    rw [C.mem_stepBonds, not_or] at hbΩ
    obtain ⟨⟨y, hy, h1⟩, ⟨z, hz, h2⟩⟩ := hb
    have hin : ∀ {w}, w ∈ (C.pi n t.label.ord_le).unionSites Y.1 → w ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 := fun {w} hw => by
      rw [← hYX, stepComp_inl T hw]
      exact Label.mem_unionSites_compAt (Label.Z_subset_step_Z _ T.hLR (Label.unionSites_subset_Z_of_mem_largeComponents Y.2 hw))
    have hside : (C.r n t.label.ord_le).side ≤ (C.r (n + 1) hk).side := by
      rw [C.r_side, C.r_side]
      exact C.M_mul_R_mul_pow_le n.le_succ hk
    have key : ∀ {u w : Site C.size}, w ∈ (C.pi n t.label.ord_le).unionSites Y.1 → 2 * Blocks.dinf u w ≤ (C.r n t.label.ord_le).side →
        u ∉ (C.r (n + 1) hk).unionSites (Ω : Finset _) →
        u ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 \ (C.r (n + 1) hk).unionSites (Ω : Finset _) := fun {u w} hw hd hu =>
      mem_sdiff.2 ⟨Label.mem_component_of_touch X.2 (hin hw) (Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR hu)
        (near_of_dinf_le_mul_side (by rw [Blocks.dinf_comm, one_mul]; omega)), hu⟩
    exact glue_rest_congr T X.2 hφ hv (key hy h1 hbΩ.1) (key hz h2 hbΩ.2)

open Classical in
/-- **The factors of `χ_n(Ω_n ∖ Ω^∼_{n+1})`** of the cubes of `𝗌_n` in a component of `Z_{n+1}` (Core, `eq:step-operation`). -/
def oldTests : LocalWeights f T Ω R Λ :=
  ofReal (fun X _ φ v _ => if n = 0 then 1 else
      ∏ d ∈ ((C.s n hk.le).inner (t.label.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)))).filter fun d =>
        (C.r (n + 1) hk).cubeOf ((C.s n hk.le).centre d) ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1,
        softChi c.historyTests.κs (c.historyTests.cubeTest.test n hk.le d (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) / c.historyTests.ε n))
    (fun X => by
      split_ifs
      · exact measurable_const
      · refine Finset.measurable_prod _ fun d _ => (measurable_softChi _).comp (((c.historyTests.cubeTest.measurable_test n hk.le d).comp
          (f := fun p : GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
            ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) =>
              GField.glue (t.label.stepOutBonds Ω) p.2.2.1 (f.rest p.2.1)) ?_).div_const _)
        exact (GField.measurable_glue _).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (f.measurable_rest.comp (measurable_fst.comp measurable_snd))))
    (fun X φ v A => ⟨_, fun _ => le_rfl⟩)
    (fun X V V' φ φ' v v' A A' _ hφ hv _ => by
      split_ifs
      · rfl
      · refine prod_congr rfl fun d hd => ?_
        obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
        have hcΩ : (C.r (n + 1) hk).cubeOf ((C.s n hk.le).centre d) ∉ enlarge (Ω : Finset _) := fun h =>
          (mem_sdiff.1 (mem_inner.1 hd1 (centre_mem_sites d))).2 (mem_unionSites.2 h)
        have hcX : (C.s n hk.le).centre d ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 := by
          rw [← Label.unionSites_compCubes X.2, mem_unionSites]
          exact hd2
        have key : ∀ {u : Site C.size}, u ∈ cubeSupport C n hk.le d 4 →
            u ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 \ (C.r (n + 1) hk).unionSites (Ω : Finset _) := fun {u} hu => by
          have ht := CubeSystem.touch_of_mem_cubeSupport (hk := hk) n.le_succ hu
          have hu1 : u ∉ (C.r (n + 1) hk).unionSites (Ω : Finset _) := fun h => hcΩ (mem_enlarge.2 ⟨_, mem_unionSites.1 h, ht.symm⟩)
          exact mem_sdiff.2 ⟨Label.mem_component_of_touch X.2 hcX (Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR hu1) ht, hu1⟩
        rw [c.historyTests.cubeTest.test_congr (V' := GField.glue (t.label.stepOutBonds Ω) v' (f.rest φ')) fun b hb => ?_]
        obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
        exact glue_rest_congr T X.2 hφ hv (key (mem_pointsIn.1 h1)) (key (mem_pointsIn.1 h2)))

/-- **The factors of the indicator of the region `Λ_{n+1}`** (Core, after `lem:region-components`), at the threshold `s` of the second test. -/
def region (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (s : ℝ≥0∞) : LocalWeights f T Ω R Λ :=
  ofReal (fun X _ _ _ A => CubeSystem.componentIndicator hk Ω R s (Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)))
    (fun X => CubeSystem.measurable_componentIndicator fun b => (measurable_fluctMagnitude_fluctOnBonds T.g b).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun X φ v A => ⟨1, fun _ => CubeSystem.componentIndicator_le_one⟩)
    (fun X V V' φ φ' v v' A A' _ _ _ hA => by
      refine CubeSystem.componentIndicator_congr fun b _ hb => ?_
      have ht := CubeSystem.touch_bondCubes (hk := hk) b
      rw [Scales.mem_bondsMeeting, Label.unionSites_compCubes X.2] at hb
      rcases hb with h | h
      · rw [fluctMagnitude, fluctMagnitude, fluctOnBonds_eq_of_touch hΛ X.2 hA h (near_refl _ _) ht]
      · rw [fluctMagnitude, fluctMagnitude, fluctOnBonds_eq_of_touch hΛ X.2 hA h ht.symm (near_refl _ _)])

/-- **The factors of `χ^{(n)}(s ∖ Λ_{n+1}) χ^{(n)c}(𝖱)`** of the cubes of `𝗌_{n+1}` in a component of `Z_{n+1}` (Core, `eq:step-operation`), for a set
`s` of cubes. -/
def fluctTests (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (s : Finset (C.s (n + 1) hk).Idx) : LocalWeights f T Ω R Λ :=
  ofReal (fun X _ _ _ A =>
      fluctPassProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A))
          (s.filter fun d => Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1) *
        fluctFailProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A))
          (R.filter fun d => Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1))
    (fun X => by
      have h : ∀ d, Measurable fun p : GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
          ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) =>
            fluctuationTest hk (fluctMagnitude T.g (C.fluctOnBonds n hk _ p.2.2.2)) d := fun d =>
        measurable_fluctuationTest (fun b => (measurable_fluctMagnitude_fluctOnBonds T.g b).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) d
      exact (measurable_sharpProduct h _ _).mul (measurable_sharpFailProduct h _ _))
    (fun X φ v A => ⟨_, fun _ => le_rfl⟩)
    (fun X V V' φ φ' v v' A A' _ _ _ hA => by
      have h : ∀ d, Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1 →
          fluctuationTest hk (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) d = fluctuationTest hk (fluctMagnitude T.g (C.fluctOnBonds n hk _ A')) d :=
        fun d hd => fluctuationTest_congr fun b hb => by
          rw [fluctMagnitude, fluctMagnitude, fluctOnBonds_eq_of_mem_deviationBonds hΛ X.2 hA hd hb]
      refine congrArg₂ (· * ·) (prod_congr rfl fun d hd => ?_) (prod_congr rfl fun d hd => ?_)
      · rw [h d (mem_filter.1 hd).2]
      · rw [h d (mem_filter.1 hd).2])

open Classical in
/-- **The indicator of the bound `g_n ‖A'(b)‖ ≤ a`** at the bonds of a component of `Z_{n+1}`. -/
def bound (a : ℝ) : LocalWeights f T Ω R Λ :=
  ofReal (fun X _ _ _ A => if ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → T.g * ‖LieSpace.val (A u)‖ ≤ a then 1 else 0)
    (fun X => by
      have h : ∀ u, Measurable fun A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG =>
          T.g * ‖LieSpace.val (A u)‖ := fun u => (continuous_const.mul (LieSpace.continuous_val.comp (continuous_apply u)).norm).measurable
      have h1 : MeasurableSet {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG |
          ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → T.g * ‖LieSpace.val (A u)‖ ≤ a} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => measurableSet_le (h u) measurable_const
      have h2 : Measurable fun A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG =>
          if ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → T.g * ‖LieSpace.val (A u)‖ ≤ a then (1 : ℝ) else 0 :=
        Measurable.ite h1 measurable_const measurable_const
      exact h2.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun X φ v A => ⟨_, fun _ => le_rfl⟩)
    (fun X V V' φ φ' v v' A A' _ _ _ hA => by
      have h : (∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → T.g * ‖LieSpace.val (A u)‖ ≤ a) ↔
          ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → T.g * ‖LieSpace.val (A' u)‖ ≤ a :=
        ⟨fun h u hu => hA u hu ▸ h u hu, fun h u hu => (hA u hu).symm ▸ h u hu⟩
      exact if_congr h rfl rfl)

end LocalWeights

end CoreTerm

end WilsonLoop

end CoreLean

end
