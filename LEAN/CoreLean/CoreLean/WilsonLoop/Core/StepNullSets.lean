module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.StepChart

@[expose] public section

/-!
# The coordinates of a step map null sets onto null sets

The proof of `lem:step-term` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The history") uses that the map from the new data and the
fluctuation field to `V_n` "is the change of variables of `thm:fluctuation-coordinates`, which maps null sets onto null sets": a property which holds
for almost every field `V_n` of the Haar distributed bonds holds, for almost every value of `V^{out}_n`, `W ∈ 𝒲`, and `A`, at the field
`eq:step-field`.

## Main statements

* `ae_fluctCoord`: the statement for the coordinates of `thm:fluctuation-coordinates`, from the image measure of the chart
  (`IsAdaptedChart.map_withDensity_chartJacobian`), whose density `𝒥` is positive.
* `GField.ae_ae_glue`: the statement for the splitting of the product Haar measure along a set of bonds.
* `HistoryTests.StepIdentitySetting.ae_stepField`: the statement for the coordinates of a step.

## References

* Core, `lem:step-term`, proof, "The history"; `thm:fluctuation-coordinates`(iii).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The coordinates of the fluctuation -/

/-- **The coordinates of the fluctuation carry null sets back to null sets** (Core, `thm:fluctuation-coordinates`(iii)): a property of almost every gauge
field `V_j` on `𝖻'` holds, for almost every `W ∈ 𝒲` and almost every `B̃` with `‖B̃‖_∞ ≤ a_8`, at `Ψ(W, B̃)`. -/
theorem ae_fluctCoord {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L m : ℕ} [NeZero (L * m)]
    {S : CoordinateSets L m} {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)} {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}
    (hL : Odd L) (hm : 3 ≤ m) (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {p : (S.fine → G.carrier) → Prop} (hp : ∀ᵐ V ∂(Measure.pi fun _ ↦ haar G), p V) :
    ∀ᵐ W ∂(Measure.pi fun _ ↦ haar G).restrict 𝒲, ∀ᵐ B ∂(volume : Measure (S.starBonds → LieSpace hG)).restrict {B | ‖lieForm hG S.starBonds B‖ ≤ a₈},
      p (fluctCoord hG r L S (Vref W) B) := by
  have : NeZero m := ⟨by omega⟩
  have hΨ := isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈'
  have h1 := ae_restrict_of_ae (s := Function.uncurry (fun W B ↦ fluctCoord hG r L S (Vref W) B) ''
    𝒲 ×ˢ {B | ‖lieForm hG S.starBonds B‖ ≤ a₈}) hp
  rw [← hΨ.map_withDensity_chartJacobian] at h1
  have h2 := (ae_withDensity_iff' hΨ.aemeasurable_chartJacobian).1 (ae_of_ae_map
    ((hΨ.continuousOn.aemeasurable (hΨ.measurableSet_base.prod hΨ.measurableSet_fiber)).mono_ac (withDensity_absolutelyContinuous _ _)) h1)
  rw [← Measure.prod_restrict] at h2
  filter_upwards [Measure.ae_ae_of_ae_prod h2, ae_restrict_mem hΨ.measurableSet_base] with W hW hW𝒲
  filter_upwards [hW, ae_restrict_mem hΨ.measurableSet_fiber] with B hB hBa
  refine hB (ENNReal.ofReal_pos.2 ?_).ne'
  rw [chartJacobian_eq_fluctJacobian hL hm hV ha₈' hW𝒲 hBa]
  exact (hV.isCoordinateSetting W hW𝒲).fluctJacobian_pos hr hL hm ha₈' hBa

/-- **The substitution `B̃ = g A` carries null sets back to null sets.** The two sets of bonds are equal, not the same expression. -/
theorem ae_lieForm_ball {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} [NeZero m] {S S' : Finset (Fin 4 × Site m)} (hS : S = S') {g a : ℝ} (hg : 0 < g)
    (ha : 0 ≤ a) {p : (S → LieSpace hG) → Prop}
    (hp : ∀ᵐ B ∂(volume : Measure (S → LieSpace hG)).restrict {B | ‖lieForm hG S B‖ ≤ a}, p B) :
    ∀ᵐ A ∂(volume : Measure (S' → LieSpace hG)).restrict (fluctDomain hG g a), p fun b ↦ g • A ⟨b.1, hS ▸ b.2⟩ := by
  subst hS
  have hball : MeasurableSet {B : S → LieSpace hG | ‖lieForm hG S B‖ ≤ a} :=
    (isClosed_le ((lieForm hG S).continuous_of_finiteDimensional.norm) continuous_const).measurableSet
  rw [ae_restrict_iff' hball, ae_iff] at hp
  rw [ae_restrict_iff' (measurableSet_fluctDomain _ _), ae_iff]
  have h0 := Measure.addHaar_preimage_smul (volume : Measure (S → LieSpace hG)) hg.ne' {B | ¬ (B ∈ {B | ‖lieForm hG S B‖ ≤ a} → p B)}
  rw [hp, mul_zero] at h0
  refine measure_mono_null (fun A hA ↦ ?_) h0
  rw [Set.mem_ofPred] at hA
  rw [Set.mem_preimage, Set.mem_ofPred]
  refine fun h ↦ hA fun hAd ↦ h ?_
  rw [Set.mem_ofPred, norm_lieForm_le_iff ha]
  intro b
  rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg hg.le]
  exact hAd b

/-! ### The splitting of the Haar measure -/

/-- **A property of almost every field on a set `B` of bonds holds at almost every pair of the fields on `B ∖ D` and on `D`.** -/
theorem GField.ae_ae_glue {G : GaugeGroup N} [CompactSpace G.carrier] {m : ℕ} [NeZero m] {B D : Finset (Fin 4 × Site m)} (hD : D ⊆ B) (F : GField G m)
    {p : GField G m → Prop} (hp : ∀ᵐ v : B → G.carrier ∂(Measure.pi fun _ ↦ haar G), p (GField.glue B v F)) :
    ∀ᵐ vo : ↥(B \ D) → G.carrier ∂(Measure.pi fun _ ↦ haar G), ∀ᵐ u : D → G.carrier ∂(Measure.pi fun _ ↦ haar G),
      p (GField.glue D u (GField.glue (B \ D) vo F)) := by
  have key : ∀ {s t : Finset (Fin 4 × Site m)} (_ : Disjoint s t),
      (∀ᵐ v : ↥(s ∪ t) → G.carrier ∂(Measure.pi fun _ ↦ haar G), p (GField.glue (s ∪ t) v F)) →
        ∀ᵐ vo : s → G.carrier ∂(Measure.pi fun _ ↦ haar G), ∀ᵐ u : t → G.carrier ∂(Measure.pi fun _ ↦ haar G),
          p (GField.glue t u (GField.glue s vo F)) := by
    intro s t h hst
    refine (Measure.ae_ae_of_ae_prod ((measurePreserving_piFinsetUnion h fun _ ↦ haar G).quasiMeasurePreserving.ae hst)).mono fun vo hvo ↦
      hvo.mono fun u hu ↦ ?_
    refine (congrArg p ?_).mp hu
    funext μ x
    by_cases ht : (μ, x) ∈ t
    · rw [GField.glue_of_mem ht, GField.glue_of_mem (mem_union_right s ht)]
      exact Equiv.piFinsetUnion_right (fun _ ↦ G.carrier) h ht _
    by_cases hs : (μ, x) ∈ s
    · rw [GField.glue_of_notMem ht, GField.glue_of_mem hs, GField.glue_of_mem (mem_union_left t hs)]
      exact Equiv.piFinsetUnion_left (fun _ ↦ G.carrier) h hs _
    · rw [GField.glue_of_notMem ht, GField.glue_of_notMem hs, GField.glue_of_notMem fun hu ↦ (mem_union.1 hu).elim hs ht]
  have h := key (sdiff_disjoint : Disjoint (B \ D) D)
  rw [sdiff_union_of_subset hD] at h
  exact h hp

/-! ### The coordinates of a step -/

namespace HistoryTests.StepIdentitySetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **A property of almost every field `V_n` holds at almost every field of the step** (Core, the proof of `lem:step-term`, "The history": the change
of variables of `thm:fluctuation-coordinates` maps null sets onto null sets): if `p` holds at almost every extension of `F` into the Haar distributed
bonds of the label, then for almost every `V^{out}_n`, almost every `W ∈ 𝒲`, and almost every `A` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` it holds at the
field `eq:step-field`. -/
theorem ae_stepField (Ω : ℓ.newRegions hk) {p : GField G (C.cellNum n) → Prop}
    (hp : ∀ᵐ Vj : ℓ.haarBonds → G.carrier ∂(Measure.pi fun _ ↦ haar G), p (GField.glue ℓ.haarBonds Vj T.F)) :
    ∀ᵐ Vout : ℓ.stepOutBonds Ω → G.carrier ∂(Measure.pi fun _ ↦ haar G), ∀ᵐ w ∂(Measure.pi fun _ ↦ haar G).restrict (T.regularSet Ω Vout),
      ∀ᵐ A ∂(volume : Measure (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)).restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)),
        p (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
  refine (GField.ae_ae_glue (ℓ.stepBonds_subset_haarBonds Ω) T.F hp).mono fun Vout hVout ↦ ?_
  obtain ⟨φ, hφ, he⟩ := T.exists_measurePreserving_fineField Ω
  have hfine : ∀ᵐ Vj ∂(Measure.pi fun _ : (ℓ.stepCoordinateSets T.hLR Ω).fine ↦ haar G), p (T.fineField Ω Vj (T.outField Ω Vout)) :=
    (hφ.quasiMeasurePreserving.ae hVout).mono fun Vj hVj ↦ (congrArg p (he Vj _)).mp hVj
  refine (ae_fluctCoord (hG := H.cubeTest.hG) C.odd_L (C.three_le_cellNum_succ hk) (T.isStepReferenceFamily Ω Vout) T.hyp.mul_stepRadius_le
    hfine).mono fun w hw ↦ ?_
  exact ae_lieForm_ball H.cubeTest.hG (ℓ.starBonds_stepCoordinateSets T.hLR Ω) T.hyp.g_pos (H.stepRadius_nonneg O n) hw

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
