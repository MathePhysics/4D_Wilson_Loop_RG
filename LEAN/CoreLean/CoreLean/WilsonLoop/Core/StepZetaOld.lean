module

public import CoreLean.WilsonLoop.Core.OperationAverageFailure
public import CoreLean.WilsonLoop.Core.StepFactorsTreated
public import CoreLean.WilsonLoop.Core.StepZetaFactors

/-!
# The factor of `ζ` in an old component

In a component which contains a small and old one no test of the step `j + 1` has failed, `h ≤ j < n`, so that its factor in `ζ(Ω^c_{j+1})` is at most the gauge fixing of the step at the points of
`T^{(j+1)}` in `W_j^{∼8} \ W_j^{∼5}` (Core, `BALABAN_CORE.tex`, `lem:untreated-factor`, step (4) of the proof).  The points of `D_j` outside `𝖯_j` are among them.

* `Label.IsSmallOld.eq_empty_of_mem_zetaPairs`: the only pair of the component is `(∅, ∅)`.
* `Label.IsSmallOld.zetaVal_le`: the factor of `ζ` is at most the weight of the gauge fixing.
* `Label.IsSmallOld.gaugeFixingWeight_le_stageRestWeight`: this weight is at most a power of `z_j^{-1}` times the gauge fixing at the points of `D_j` outside `𝖯_j`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Pairs

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} {ℓ' : Label C j} {hk : j < C.k} {σ : ℓ'.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (j + 1)}

/-- A cube of `W_j^{∼10}` outside `Ω_{j+1}` lies in `W_j^{∼8}`. -/
theorem IsSmallOld.mem_enlargeIter_eight (hX : ℓ.IsSmallOld P X) (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j) {c : (C.r (j + 1) hk).Idx}
    (hc : c ∈ enlargeIter 10 (ℓ.oldCubes X h.ord_le)) (hcΩ : c ∉ σ.region.1) : c ∈ enlargeIter 8 (ℓ.oldCubes X h.ord_le) := by
  by_contra hc8
  obtain ⟨h1, h2⟩ := mem_inter.1 (hX.sites_subset_inter_Ω hhj h.ord_le hc hc8 (centre_mem_sites c))
  rw [h.mem_Ω_iff le_rfl h1, step_Ω_succ, mem_unionSites, cubeOf_centre] at h2
  exact hcΩ h2

/-- **No test of the step `j + 1` has failed in an old component**: the only pair of the component `W_j^{∼10}` is `(∅, ∅)`. -/
theorem IsSmallOld.eq_empty_of_mem_zetaPairs (hX : ℓ.IsSmallOld P X) (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j)
    {p : Finset (C.s (j + 1) hk).Idx × Finset (C.s (j + 1) hk).Idx} (hp : p ∈ ℓ'.zetaPairs hk σ.region.1 (enlargeIter 10 (ℓ.oldCubes X h.ord_le))) : p = (∅, ∅) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_zetaPairs.1 hp
  have h8 : ∀ c ∈ enlargeIter 8 (ℓ.oldCubes X h.ord_le), c ∉ σ.region.1 := fun c hc ↦ mem_compl.1 ((hX.isTouchClosed_enlargeIter_oldCubes h hhj).subset hc)
  have hP : enlargeIter 4 (meet _ (C.r (j + 1) hk) p.1) ⊆ enlargeIter 8 (ℓ.oldCubes X h.ord_le) := fun c hc ↦
    hX.mem_enlargeIter_eight h hhj (h3 hc) fun hr ↦ notMem_newΩ_iff.2 (.inr (.inl hc)) ((h5 c (h3 hc)).2 hr)
  have hQ : enlargeIter 2 (meet _ (C.r (j + 1) hk) p.2) ⊆ enlargeIter 8 (ℓ.oldCubes X h.ord_le) := fun c hc ↦
    hX.mem_enlargeIter_eight h hhj (h4 hc) fun hr ↦ notMem_newΩ_iff.2 (.inl hc) ((h5 c (h4 hc)).2 hr)
  have hmem : p ∈ ℓ'.piecePairs hk (enlargeIter 8 (ℓ.oldCubes X h.ord_le)) := by
    refine mem_piecePairs.2 ⟨fun c hc ↦ mem_refine.2 (mem_inter.2 ⟨(h1 c hc).2, hP (subset_enlargeIter 4 _ (mem_refine.1 (subset_refine_meet p.1 hc)))⟩),
      fun c hc ↦ mem_refine.2 (mem_inter.2 ⟨(h2 c hc).2, hQ (subset_enlargeIter 2 _ (mem_refine.1 (subset_refine_meet p.2 hc)))⟩),
      subset_antisymm (union_subset hQ (union_subset hP inter_subset_right)) fun c hc ↦ ?_⟩
    rcases notMem_newΩ_iff.1 fun hn ↦ h8 c hc ((h5 c (enlargeIter_mono_left (by norm_num) _ hc)).1 hn) with a | a | a
    · exact mem_union_left _ a
    · exact mem_union_right _ (mem_union_left _ a)
    · exact mem_union_right _ (mem_union_right _ (mem_inter.2 ⟨a, hc⟩))
  rw [hX.piecePairs_eq h hhj] at hmem
  exact mem_singleton.1 hmem

/-- **The points of the gauge fixing of the step in an old component** are the points of `T^{(j+1)}` in `W_j^{∼8} \ W_j^{∼5}`. -/
theorem IsSmallOld.gaugePointsOff_filter (hX : ℓ.IsSmallOld P X) (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j) :
    (ℓ'.gaugePointsOff hk ∅ σ.region.1).filter (cellCube hk · ∈ enlargeIter 10 (ℓ.oldCubes X h.ord_le)) = ℓ.stepGaugePoints X h.ord_le := by
  ext y
  have hD := Finset.ext_iff.1 (hX.D₂_inter h hhj) (cellCube hk y)
  rw [mem_inter, mem_sdiff] at hD
  simp only [stepGaugePoints, gaugePointsOff, gaugePoints, mem_filter, mem_univ, true_and, mem_pointsIn, mem_sdiff, mem_oldNbhd_iff h.ord_le, mem_unionSites]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact hD.1 ⟨h1, hX.mem_enlargeIter_eight h hhj h3 h2⟩
  · intro h1
    exact ⟨⟨(hD.2 h1).1, mem_compl.1 ((hX.isTouchClosed_enlargeIter_oldCubes h hhj).subset h1.1)⟩, enlargeIter_mono_left (by norm_num) _ h1.1⟩

end Pairs

section Weight

open CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The factor of an old component in `ζ(Ω^c_{j+1})`** is at most the weight of the gauge fixing at the points of `T^{(j+1)}` in `W_j^{∼8} \ W_j^{∼5}`, at the field `V_j` of the step. -/
theorem IsSmallOld.zetaVal_le {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : ℕ} {t : CoreTerm C G j} {c : DensityConstants C G} {f : t.ComponentForm}
    {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : j < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (j + 1) hk).Idx} {Λ : Finset (C.r (j + 1) hk).Idx}
    (h : ℓ.ExtendsIn (stepLabel T Ω R Λ) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j) {X' : Finset (C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    (hX' : compCubes (.ofCascade Ω R Λ) T.hLR X' = enlargeIter 10 (ℓ.oldCubes X h.ord_le)) (V : GField G (C.cellNum (j + 1))) (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
    (A : (StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    zetaVal T R Λ X' V φ v A ≤ c.historyTests.𝔱.gaugeFixingWeight j hk T.g (c.historyTests.ε j).toReal (ℓ.stepGaugePoints X h.ord_le) (outAt f Ω φ v) := by
  refine CoreTerm.zetaVal_le.trans ?_
  rw [hX']
  refine (sum_le_sum_of_subset_of_nonneg (t := {(∅, ∅)}) (fun p hp ↦ mem_singleton.2 (hX.eq_empty_of_mem_zetaPairs h hhj hp)) fun p _ _ ↦
    prod_nonneg fun y _ ↦ c.historyTests.gaugeFactor_nonneg hk T.g _ y).trans_eq ?_
  rw [sum_singleton]
  refine (congrArg (fun S ↦ ∏ y ∈ S, c.historyTests.gaugeFactor hk T.g (outAt f Ω φ v) y) (hX.gaugePointsOff_filter h hhj)).trans ?_
  exact (c.historyTests.prod_gaugeFactor hk T.g _ _).trans (mul_assoc _ _ _)

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (𝔫 : StageNumbers C G)
include hX

omit [NeZero N] in
/-- The points of `D_j` outside `𝖯_j` lie in `W_j^{∼8} \ W_j^{∼5}`. -/
theorem IsSmallOld.stageRestPoints_subset (m : ℕ) (hm : P.oldOrder n + m < n) : ℓ.stageRestPoints P X m hm ⊆ ℓ.stepGaugePoints X hm := by
  intro y hy
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
  have h1 := mem_pointsIn.1 h1
  obtain ⟨h3, h4⟩ := mem_inter.1 h1
  refine mem_pointsIn.2 (mem_sdiff.2 ⟨?_, fun h5 ↦ h2 (mem_pointsIn.2 (mem_inter.2 ⟨h1, h5⟩))⟩)
  rw [← hX.sdiff_Ω _ (Nat.le_add_right _ _) hm]
  exact mem_sdiff.2 ⟨h3, (mem_sdiff.1 h4).2⟩

omit [NeZero N] in
/-- **The weight of the gauge fixing of the step** is at most a power of `z_j^{-1}` times the gauge fixing at the points of `D_j` outside `𝖯_j`. -/
theorem IsSmallOld.gaugeFixingWeight_le_stageRestWeight (m : ℕ) (hm : P.oldOrder n + m < n) (V : GField G (C.cellNum (P.oldOrder n + m))) :
    𝔫.𝔱.gaugeFixingWeight _ (hm.trans_le ℓ.ord_le) (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stepGaugePoints X hm) V ≤
      (gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal ^ ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X hm)))⁻¹ * ℓ.stageRestWeight P X 𝔫 m hm V := by
  have hsub := hX.stageRestPoints_subset m hm
  rw [TransportRule.gaugeFixingWeight, stageRestWeight]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (𝔫.𝔱.axialCutoff_nonneg ..)) (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G _ _) _))
  · rw [𝔫.𝔱.axialCutoff_eq_prod, 𝔫.𝔱.axialCutoff_eq_prod _ (ℓ.stageRestPoints P X m hm), ← prod_sdiff hsub]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ 𝔫.𝔱.axialCutoff_nonneg ..) (prod_le_one₀ (fun _ _ ↦ 𝔫.𝔱.axialCutoff_nonneg ..) fun _ _ ↦ 𝔫.𝔱.axialCutoff_le_one ..)
  · exact mul_le_mul_of_nonpos_left (𝔫.𝔱.gaugeFixingFunction_mono _ _ hsub V) (neg_nonpos.2 (by positivity))

end Weight

end Label

end CoreLean.WilsonLoop

end

end
