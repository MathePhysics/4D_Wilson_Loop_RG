module

public import CoreLean.WilsonLoop.Core.StepBoundaryChange

@[expose] public section

/-!
# The change of variables of the step — the second part of `thm:step-identity`

The integral over the fields on the Haar distributed bonds of a label is an integral over the field
`V^{out}_n`, over `W ∈ 𝒲` and over the fluctuation `A` on `𝖻^*(Ω_{n+1})` with
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, for an integrand which vanishes off the image of the coordinates
`eq:step-field`.

## Main statements

* `GField.integral_glue_eq_integral_integral`: the splitting of the product Haar measure on a set
  `B` of bonds along a subset `D`.
* `setIntegral_lieForm_ball`: the substitution `B̃ = g A`.
* `HistoryTests.StepIdentitySetting.integral_smul_eq_integral_stepField`: the change of variables.

## References

* Core, `thm:step-identity`, proof, "The change of variables"; `thm:fluctuation-coordinates`(iii).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The splitting of the Haar measure -/

/-- **The product Haar measure on a set `B` of bonds splits along a subset `D`**: the integral over
the fields on `B`, completed by `F`, is the integral over the fields on `B \ D` and those on `D`. -/
theorem GField.integral_glue_eq_integral_integral {G : GaugeGroup N} [CompactSpace G.carrier]
    {m : ℕ} [NeZero m] {B D : Finset (Fin 4 × Site m)} (hD : D ⊆ B) (F : GField G m)
    {Ψ : GField G m → E} (hΨ : StronglyMeasurable Ψ) (hΨb : ∃ c, ∀ V, ‖Ψ V‖ ≤ c) :
    ∫ v : B → G.carrier, Ψ (GField.glue B v F) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ vo : ↥(B \ D) → G.carrier, ∫ u : D → G.carrier,
        Ψ (GField.glue D u (GField.glue (B \ D) vo F))
          ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  have key : ∀ {s t : Finset (Fin 4 × Site m)} (h : Disjoint s t),
      ∫ v : ↥(s ∪ t) → G.carrier, Ψ (GField.glue (s ∪ t) v F) ∂(Measure.pi fun _ ↦ haar G) =
        ∫ vo : s → G.carrier, ∫ u : t → G.carrier, Ψ (GField.glue t u (GField.glue s vo F))
          ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
    intro s t h
    obtain ⟨c, hc⟩ := hΨb
    have hg : ∀ p : (s → G.carrier) × (t → G.carrier),
        GField.glue (s ∪ t) (MeasurableEquiv.piFinsetUnion (fun _ ↦ G.carrier) h p) F =
          GField.glue t p.2 (GField.glue s p.1 F) := fun p ↦ by
      funext μ x
      by_cases ht : (μ, x) ∈ t
      · rw [GField.glue_of_mem ht, GField.glue_of_mem (mem_union_right s ht)]
        exact Equiv.piFinsetUnion_right (fun _ ↦ G.carrier) h ht _
      by_cases hs : (μ, x) ∈ s
      · rw [GField.glue_of_notMem ht, GField.glue_of_mem hs, GField.glue_of_mem (mem_union_left t hs)]
        exact Equiv.piFinsetUnion_left (fun _ ↦ G.carrier) h hs _
      · rw [GField.glue_of_notMem ht, GField.glue_of_notMem hs,
          GField.glue_of_notMem fun hu ↦ (mem_union.1 hu).elim hs ht]
    rw [← (measurePreserving_piFinsetUnion h fun _ ↦ haar G).integral_comp']
    simp only [hg]
    refine integral_prod (fun p : (s → G.carrier) × (t → G.carrier) ↦
      Ψ (GField.glue t p.2 (GField.glue s p.1 F))) (.of_bound
        (hΨ.comp_measurable ?_).aestronglyMeasurable c (.of_forall fun _ ↦ hc _))
    exact (GField.measurable_glue t).comp
      (measurable_snd.prodMk ((GField.measurable_glue_left F).comp measurable_fst))
  have h := key (sdiff_disjoint : Disjoint (B \ D) D)
  rwa [sdiff_union_of_subset hD] at h

/-! ### The substitution `B̃ = g A` -/

/-- **The substitution `B̃ = g A`** (Core, the proof of `thm:step-identity`): the integral over the
functions `B̃` on a set `S` of bonds with `‖B̃‖_∞ ≤ a` is `g^{dim 𝔤 · #S}` times the integral over
the functions `A` with `g ‖A‖_∞ ≤ a`.  The two sets of bonds are equal, not the same expression. -/
theorem setIntegral_lieForm_ball {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} [NeZero m]
    {S S' : Finset (Fin 4 × Site m)} (hS : S = S') {g a : ℝ} (hg : 0 < g) (ha : 0 ≤ a)
    (h : (S → LieSpace hG) → E) :
    ∫ B in {B : S → LieSpace hG | ‖lieForm hG S B‖ ≤ a}, h B =
      g ^ (#S' * Module.finrank ℝ (LieSpace hG)) • ∫ A in fluctDomain hG (β := S') g a,
        h fun b ↦ g • A ⟨b.1, hS ▸ b.2⟩ := by
  subst hS
  have hset : g • fluctDomain hG (β := S) g a = {B : S → LieSpace hG | ‖lieForm hG S B‖ ≤ a} := by
    ext B
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hg.ne', mem_fluctDomain, Set.mem_ofPred,
      norm_lieForm_le_iff ha]
    refine forall_congr' fun b ↦ ?_
    rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg.le),
      mul_inv_cancel_left₀ hg.ne']
  have hd : Module.finrank ℝ (S → LieSpace hG) = #S * Module.finrank ℝ (LieSpace hG) := by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (S → LieSpace hG)) h
    (fluctDomain hG g a) hg
  rw [hset, hd] at h1
  rw [← smul_inv_smul₀ (pow_pos hg (#S * Module.finrank ℝ (LieSpace hG))).ne'
    (∫ B in {B : S → LieSpace hG | ‖lieForm hG S B‖ ≤ a}, h B), ← h1]
  rfl

/-! ### The change of variables of a region -/

namespace HistoryTests

namespace StepIdentitySetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- The field on `𝖻(Ω_{n+1})`, given on the unit lattice of `T^{(n+1)}`, completed by a field
`Vo` of `T^{(n)}`: the field of which the coordinates of the fluctuation are read. -/
def fineField (Ω : ℓ.newRegions hk) (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  (GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine Vj
    (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm)).cast (C.L_mul_cellNum_succ (by omega))

/-- The fields on `𝖻(Ω_{n+1})` in `T^{(n)}` are those on this set in the unit lattice of `T^{(n+1)}`, by a map which preserves the product Haar
measures. -/
theorem exists_measurePreserving_fineField (Ω : ℓ.newRegions hk) :
    ∃ φ : ((ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier) ≃ᵐ (C.stepBonds hk Ω → G.carrier),
      MeasurePreserving φ (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) ∧
        ∀ Vj Vo, GField.glue (C.stepBonds hk Ω) (φ Vj) Vo = T.fineField Ω Vj Vo := by
  let e : C.stepBonds hk Ω ≃ (ℓ.stepCoordinateSets T.hLR Ω).fine :=
    (C.unitBond n hk).subtypeEquiv fun _ ↦
      (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).symm
  refine ⟨_, measurePreserving_arrowCongr' (fun _ : (ℓ.stepCoordinateSets T.hLR Ω).fine ↦ haar G)
    (fun _ : C.stepBonds hk Ω ↦ haar G) e.symm (MeasurableEquiv.refl G.carrier) fun _ ↦ .id _, fun Vj Vo ↦ ?_⟩
  funext μ x
  by_cases h : (μ, x) ∈ C.stepBonds hk Ω
  · have hf := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).2 h
    rw [C.unitBond_apply] at hf
    rw [GField.glue_of_mem h, fineField, GField.cast_apply_eq, GField.glue_of_mem hf]
    rfl
  · have hf := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).not.2 h
    rw [C.unitBond_apply] at hf
    rw [GField.glue_of_notMem h, fineField, GField.cast_apply_eq, GField.glue_of_notMem hf,
      GField.cast_apply_eq, Site.cast_symm_cast]

/-- The integral over the fields on `𝖻(Ω_{n+1})` in `T^{(n)}` is the integral over the fields on
this set in the unit lattice of `T^{(n+1)}`. -/
theorem integral_glue_stepBonds (Ω : ℓ.newRegions hk) (Vo : GField G (C.cellNum n))
    (Ψ : GField G (C.cellNum n) → E) :
    ∫ u : C.stepBonds hk Ω → G.carrier, Ψ (GField.glue (C.stepBonds hk Ω) u Vo)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier, Ψ (T.fineField Ω Vj Vo)
        ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨φ, hφ, he⟩ := T.exists_measurePreserving_fineField Ω
  rw [← hφ.integral_comp']
  exact integral_congr_ae (.of_forall fun Vj ↦ congrArg Ψ (he Vj Vo))

/-- The field on `𝖻(Ω_{n+1})` completed by `Vo` equals `Vo` off `𝖻(Ω_{n+1})`. -/
theorem fineField_mem_extensions (Ω : ℓ.newRegions hk)
    (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier) (Vo : GField G (C.cellNum n)) :
    T.fineField Ω Vj Vo ∈ GField.extensions (C.stepBonds hk Ω) Vo := fun b hb ↦ by
  have hf := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).not.2 hb
  rw [C.unitBond_apply] at hf
  rw [fineField, GField.cast_apply_eq, GField.glue_of_notMem hf, GField.cast_apply_eq,
    Site.cast_symm_cast]

/-- The field on `𝖻(Ω_{n+1})` completed by `Vo`, at a bond of `𝖻(Ω_{n+1})`. -/
theorem fineField_apply (Ω : ℓ.newRegions hk)
    (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier) (Vo : GField G (C.cellNum n))
    (b : (ℓ.stepCoordinateSets T.hLR Ω).fine) :
    T.fineField Ω Vj Vo ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 = Vj b := by
  have hb : (((C.unitBond n hk).symm b.1).1, ((C.unitBond n hk).symm b.1).2.cast
      (C.L_mul_cellNum_succ (by omega)).symm) = b.1 := (C.unitBond n hk).apply_symm_apply b.1
  have hf : (((C.unitBond n hk).symm b.1).1, ((C.unitBond n hk).symm b.1).2.cast
      (C.L_mul_cellNum_succ (by omega)).symm) ∈ (ℓ.stepCoordinateSets T.hLR Ω).fine :=
    hb.symm ▸ b.2
  rw [fineField, GField.cast_apply_eq, GField.glue_of_mem hf]
  exact congrArg Vj (Subtype.ext hb)

/-- The average of a field on `𝖻(Ω_{n+1})` completed by `Vo` is the field `(W, M(Vo))`
(`stepNewField`) at its averages `W` on `𝖼(Ω_{n+1})`. -/
theorem stepAverage_fineField (Ω : ℓ.newRegions hk)
    (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier) (Vo : GField G (C.cellNum n)) :
    stepAverage C.toScales H.cubeTest.hr n hk (T.fineField Ω Vj Vo) =
      H.stepNewField ℓ T.hLR Ω (coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets T.hLR Ω)
        (GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine Vj
          (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm))) Vo := by
  funext μ y
  rw [stepNewField]
  by_cases hμy : (μ, y) ∈ (ℓ.stepCoordinateSets T.hLR Ω).coarse
  · rw [GField.glue_of_mem hμy]
    simp only [stepAverage, fineField, GField.cast_cast, GField.cast_rfl, coarseAverage]
  · rw [GField.glue_of_notMem hμy]
    exact H.stepAverage_apply_congr_of_notMem_coarse
      (T.fineField_mem_extensions Ω Vj Vo) hμy

/-- **The change of variables of a region** (Core, the proof of `thm:step-identity`, "The change
of variables"): for a bounded Borel function `Ψ` of the gauge fields of `T^{(n)}` which vanishes at
every field off the image of the coordinates of the fluctuation with `W ∈ 𝒲` and
`‖B̃‖_∞ ≤ (π/2) C₁₂ ε_n`, and a bounded Borel function `f` of the gauge fields of `T^{(n+1)}`, the
integral of `f(M(V_n)) Ψ(V_n)` over the fields on the Haar distributed bonds is the integral over
`V^{out}_n`, `W ∈ 𝒲`, and the fluctuations `A` of
`f(W, M(V^{out}_n)) g_n^{dim 𝔤 · #𝖻^*(Ω_{n+1})} 𝒥(W, g_n A) Ψ` at the field `eq:step-field`. -/
theorem integral_smul_eq_integral_stepField (Ω : ℓ.newRegions hk)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c)
    {Ψ : GField G (C.cellNum n) → E} (hΨ : StronglyMeasurable Ψ) (hΨb : ∃ c, ∀ V, ‖Ψ V‖ ≤ c)
    (hΨ0 : ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier),
      Ψ (T.fineField Ω Vj (T.outField Ω Vout)) ≠ 0 → ∃ w ∈ T.regularSet Ω Vout,
        ∃ B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds → LieSpace H.cubeTest.hG,
          ‖lieForm H.cubeTest.hG _ B‖ ≤ H.stepRadius O n ∧
          fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)) B = Vj) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) •
          Ψ (GField.glue ℓ.haarBonds Vj T.F) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout,
        f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) •
          T.g ^ (#(ℓ.regionUnitBonds Ω) * Module.finrank ℝ (LieSpace H.cubeTest.hG)) •
            (∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
              fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
                  (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
                  (H.stepScaledFluct ℓ T.hLR Ω T.g A) •
                Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  obtain ⟨cf, hcf⟩ := hfb
  obtain ⟨cΨ, hcΨ⟩ := hΨb
  have h1 : StronglyMeasurable fun V : GField G (C.cellNum n) ↦
      f (stepAverage C.toScales H.cubeTest.hr n hk V) • Ψ V :=
    (hf.comp hM).stronglyMeasurable.smul hΨ
  rw [GField.integral_glue_eq_integral_integral (ℓ.stepBonds_subset_haarBonds Ω) T.F h1
    ⟨cf * cΨ, fun V ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcf _) (hcΨ V) (norm_nonneg _) ((abs_nonneg _).trans (hcf (stepAverage
        C.toScales H.cubeTest.hr n hk V)))⟩]
  refine integral_congr_ae (.of_forall fun Vout ↦ ?_)
  refine (T.integral_glue_stepBonds Ω (T.outField Ω Vout) fun V ↦
    f (stepAverage C.toScales H.cubeTest.hr n hk V) • Ψ V).trans ?_
  simp only [T.stepAverage_fineField]
  have hfine : Measurable fun Vj ↦ T.fineField Ω Vj (T.outField Ω Vout) :=
    (GField.continuous_cast _).measurable.comp (GField.measurable_glue_left _)
  refine (integral_smul_eq_integral_fluctCoord (hG := H.cubeTest.hG) (f := fun w ↦ f (H.stepNewField ℓ T.hLR Ω w
    (T.outField Ω Vout))) (Φ := fun Vj ↦ Ψ (T.fineField Ω Vj (T.outField Ω Vout))) C.odd_L
    (C.three_le_cellNum_succ hk) (T.isStepReferenceFamily Ω Vout) T.hyp.mul_stepRadius_le
    (.of_bound (hΨ.comp_measurable hfine).aestronglyMeasurable cΨ (.of_forall fun _ ↦ hcΨ _))
    (fun Vj h ↦ ?_)
    (hf.comp (GField.measurable_glue_left _)) ⟨cf, fun _ ↦ hcf _⟩).trans ?_
  · by_contra h0
    obtain ⟨w, hw, B, hB, he⟩ := hΨ0 Vout Vj h0
    exact h w hw B hB he
  · refine integral_congr_ae (.of_forall fun w ↦ congrArg (f _ • ·) ?_)
    exact setIntegral_lieForm_ball H.cubeTest.hG
      (ℓ.starBonds_stepCoordinateSets T.hLR Ω) T.hyp.g_pos (H.stepRadius_nonneg O n) _

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
