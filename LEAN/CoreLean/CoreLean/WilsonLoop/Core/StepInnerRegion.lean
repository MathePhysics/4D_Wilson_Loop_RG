module

public import CoreLean.WilsonLoop.Core.StepIdentityLink
public import CoreLean.WilsonLoop.Core.DensityRTermsDomain
public import CoreLean.WilsonLoop.Core.StepZones

@[expose] public section

/-!
# The Inner Region and the Coordinate Settings of a Step

* `DomainSeq.isInner_of_shrink`: the region `Λ_{n+1}` lies in `Ω_{n+1}` with the margin of `prop:localised-action`.
* `HistoryTests.BoundaryChangeStep.exists_links`: a coordinate setting at the average of the background on the support gives the form of the unit lattice and the fluctuation coordinates of the step.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The region `Λ_{n+1}` as the region of the inner integral**: it consists of cubes of the scale `n + 1`, and its points have the distance `12Ma_n` from the complement of `Ω_{n+1}`. -/
theorem DomainSeq.isInner_of_shrink {n : ℕ} {hk : n < C.k} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {Ω Λ : Finset (C.r (n + 1) hk).Idx}
    (hΩ : D.Ω (n + 1) = (C.r (n + 1) hk).unionSites Ω) (hΛ : Λ ⊆ shrink 1 Ω) (hR : 24 ≤ C.R (n + 1)) {Λ' : Finset (scaleGrid D.toSeqDom (n + 1)).Idx}
    (hg : gset D.toSeqDom (n + 1) Λ' = C.toScales.toTorus ((C.r (n + 1) hk).unionSites Λ)) : IsInner D.toSeqDom n (gset D.toSeqDom (n + 1) Λ') := by
  have hsub : (C.r (n + 1) hk).unionSites Λ ⊆ (C.r (n + 1) hk).unionSites Ω := unionSites_mono (hΛ.trans (shrink_subset 1 Ω))
  have hO : stepO D.toSeqDom n = C.toScales.toTorus ((C.r (n + 1) hk).unionSites Ω) := congrArg C.toScales.toTorus hΩ
  refine ⟨?_, isCubeUnion_gset hk Λ', fun x hx y hy w hw => ?_⟩
  · rw [hg, hO]
    exact Scales.toTorus_mono hsub
  · by_contra hlt
    rw [hg] at hx
    rw [hO] at hw
    have ha : (0 : ℝ) ≤ gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) n := by linarith only [(norm_nonneg _).trans hy]
    have h1 : dist x w ≤ 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k n) := by
      have h2 : dist x w ≤ ‖y - x‖ + ‖y - w‖ := (dist_triangle x y w).trans_eq (congrArg₂ (· + ·) ((dist_comm x y).trans (dist_eq_norm y x)) (dist_eq_norm y w))
      have h3 : gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) n = (D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k n := by
        unfold gridSide
        push_cast
        rfl
      rw [h3] at hy hlt ha
      linarith only [h2, hy, not_le.1 hlt, ha]
    obtain ⟨a, haΛ, z, haz, hz⟩ := CoreTerm.exists_dinf_le_of_dist hx h1
    have hzΩ : z ∈ ((C.r (n + 1) hk).unionSites Ω)ᶜ := Finset.mem_compl.2 fun h => hw (hz _ h)
    have h4 := distGE_unionSites_shrink (C.r (n + 1) hk) Ω 1 a (unionSites_mono hΛ haΛ) z hzΩ
    have h5 : 24 * (C.M * C.L ^ n) ≤ (C.r (n + 1) hk).side := by
      rw [C.r_side]
      calc 24 * (C.M * C.L ^ n) ≤ C.R (n + 1) * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ hR
        _ ≤ C.R (n + 1) * (C.M * C.L ^ n) * C.L := Nat.le_mul_of_pos_right _ C.L_pos
        _ = _ := by ring
    have h6 : 1 ≤ C.M * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    omega

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {K : MinimiserConstants G H.cubeTest.r C.L} {hG : G.LieInput} {eMc : ℕ}

/-- **The settings of the bonds at the background of a step**: for a coordinate setting at the average of the background on the support, the form of the unit lattice of the step is that of the setting, and
the fluctuation coordinates of the step are those of the setting. -/
theorem exists_links (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) (hms : H.MinimiserSetting K H.cubeTest.hr hG eMc) {ε a₈ : ℝ} (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v) (hp : S.IsCoordinateStep ε a₈)
    (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) {B₃ εBF cloc ε₁ : ℝ} {mc mw RW : ℕ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD)
    {U : Config N (SequenceAverages.N0 S.seqDom)} (hU : U = S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) {ρ : ℝ} (hρ : ρ = avgHoloRadius H.cubeTest.r C.L)
    (σ' : CoordSetting G (r0 (hS S.seqDom) ρ) (hS S.seqDom) S.seqDom.mT S.seqDom.k n) (hV : σ'.Vref = averaged S.seqDom U n) (hcs : ∀ c, c ∈ σ'.cset ↔ c ∈ cO S.seqDom n)
    (hbs : ∀ b ∈ bO S.seqDom n, b ∈ σ'.bset) :
    IsFormLink S.P.hG S.size_eq S.ΩD S.unitForms U (current (PairConcrete.aC (oldSeq S.seqDom n)) S.P.hG U) σ' ∧
      ∃ τ : CoordSetting G (r0 (hS S.seqDom) (avgHoloRadius H.cubeTest.r S.seqDom.L)) (hS S.seqDom) S.seqDom.mT S.seqDom.k n,
        τ.Vref = averaged S.seqDom U n ∧ (∀ c, c ∈ τ.cset ↔ c ∈ cO S.seqDom n) ∧
          IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
            (ℓ.stepCoordinateSets S.hLR σ.region) S.stepReference.toConfig := by
  subst hρ hU
  obtain ⟨-, -, -, hreg⟩ := S.background_facts h𝔱 hst
  have hsets := S.isUnitFormSetting_backgrounds (τ := σ') hst.two_le_R₂ (mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg) hst.B₃_mul_le hreg hcs hV
  refine ⟨?_, σ', hV, hcs, S.isCoordinateLink hms hε hp hsets.2 hbs⟩
  have h1 := (ℓ.stepSeq S.hLR σ.region).isFormLink hcs hbs S.P.hG hk hsets.1 (current (C.spacing 0 : ℂ) S.P.hG S.supportBackground.toConfig) S.ΩD
  rw [(ℓ.stepSeq S.hLR σ.region).cast_current_spacing_zero] at h1
  exact h1

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
