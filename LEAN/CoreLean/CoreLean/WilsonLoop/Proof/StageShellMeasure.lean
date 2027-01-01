module

public import CoreLean.WilsonLoop.Core.StageVolume
import CoreLean.WilsonLoop.Proof.StageShellIntegral

/-!
# A marked shell in the other variables of a stage integral

The volume estimate in the proof of Supplement `eq:excess-tests` is made in the coordinates of the
stages of a component: at the marked stage `i` a maximising coordinate lies in the shell
`δ ≤ g_i ‖B_i(b)‖ ≤ δ + η` about the threshold of the sharp test, and the coordinates lie in the
balls `g_k ‖B_k(b)‖ ≤ a_8`. This file bounds the integral, over gauge fields with their Haar
measures and coordinates with their Lebesgue measures, of a function with this support. The product
measure splits into the block of the coordinates of the marked stage, where the shell has the
volume bound of `LieSpace.volume_pi_exists_mem_scaled_opShell_le`, and the other variables, which
are integrated over their bounded sets.

In the source the change of variables is made in increasing order of the stages. For a marked stage
it stops at that stage; only the argument for the box goes through every stage. After the marked
stage `i` the variables are those of the level `i + 1` of the chain (`Label.stageChainIndex`), to
which the general lemma `lintegral_fieldOrCoord_le_of_exists_mem_shell` applies. The lemma
`Label.lintegral_stageOther_le_of_exists_mem_shell` is its case at the last level, where all the
stages have been changed. That the charts of the stages after `i` may be used is not implied by
the tests of the stages before `i`, and is for its user to justify.

## Main statements

* `CoreLean.WilsonLoop.lintegral_fieldOrCoord_le_of_exists_mem_shell`: a function of finitely many
  variables with values in `G` or `𝔤`, at most `K`, which vanishes unless the coordinates lie in
  their balls and one of the marked ones in the shell.
* `CoreLean.WilsonLoop.Label.prod_fieldOrCoordMeasure_stageChainIndex_ne`: the measures of the balls
  of the variables of a level of the chain other than the coordinates of a stage.
* `CoreLean.WilsonLoop.Label.lintegral_stageOther_le_of_exists_mem_shell`: the case of the variables
  of the stages other than the field on the slab, with the coordinates of one stage marked.

## Implementation notes

The integrands need not be measurable: they are bounded by a constant on a set, and the measure of
the set is computed through measurable equivalences.

The bounds are proved for any function with the stated support and any cap `K`. Their application
to the excess of the tests in `eq:excess-tests` has three further steps:

* condition on the fixed bonds of each change of variables, which is not done here;
* select the bond which attains the peak of the stage, and identify the logarithm there with the
  rescaled coordinate `P_i(b) = g_i B_i(b)`
  (`Label.IsSmallOld.exists_mem_mul_norm_stageCoordinate_eq_stageLogPeak`);
* cancel the inverse powers of the coupling in the bound, by the cap of the density of
  `MinimiserConstants.IsStageNumbers.exists_stageStepWeight_mul_box_le`. With `m = #D*_i`,
  `d = dim 𝔤` and `ω` the volume of the unit ball of `𝔤`, the factor `g_i ^ (m d)` of the density
  turns `((a_8 / g_i) ^ d ω) ^ m` into `(a_8 ^ d ω) ^ m`. It comes from the change to
  `P_i = g_i B_i` (Core `eq:stage-jacobian`, `Label.IsSmallOld.stageDensity`), while Supplement
  `eq:stage-jac` is the Jacobian in the physical coordinates `P_i`.

The last two steps are made in `MinimiserConstants.IsStageNumbers.lintegral_stageLogPeak_prefix_le`,
at the level `i + 1`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:stage-jac`, `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `lem:stage-coordinates`(iii), `eq:stage-jacobian`.
-/

public section

open Finset MeasureTheory Module

open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Marked coordinates among finitely many variables -/

section FieldOrCoord

variable {hG : G.LieInput} [CompactSpace G.carrier] {β : Type*} [DecidableEq β]

/-- **The volume of a marked shell among finitely many variables** (Supplement, the proof of
`eq:excess-tests`): the values of the variables of `A` whose coordinates lie in the balls of radii
`ρ`, equal to `R / g` on the marked bonds `M`, and one marked coordinate of which lies in the shell
`δ ≤ g ‖B_b‖ ≤ δ + η`. The marked block has the bound of
`LieSpace.volume_pi_exists_mem_scaled_opShell_le`, the other variables the measures of their
balls. -/
theorem measure_fieldOrCoord_exists_mem_shell_le (A : Finset (β ⊕ β)) (M : Finset β)
    (hM : ∀ b ∈ M, Sum.inr b ∈ A) (ρ : β → ℝ) (δ η R g : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ R) (hg : 0 < g) (hρ : ∀ b ∈ M, ρ b = R / g) :
    (Measure.pi fun i : A ↦ fieldOrCoordMeasure G hG β i.1)
        {x | (∀ i, x i ∈ fieldOrCoordBall G hG ρ i.1) ∧
          ∃ b, ∃ hb : b ∈ M, δ ≤ g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ∧
            g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ≤ δ + η} ≤
      ENNReal.ofReal ((#M : ℝ) * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        ((R / g) ^ finrank ℝ (LieSpace hG) *
          (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) ^ #M) *
        ∏ i ∈ A with ∀ b ∈ M, i ≠ Sum.inr b,
          fieldOrCoordMeasure G hG β i (fieldOrCoordBall G hG ρ i) := by
  have hdisj : Disjoint (M.map Function.Embedding.inr) {i ∈ A | ∀ b ∈ M, i ≠ Sum.inr b} := by
    rw [disjoint_left]
    simp only [mem_map, mem_filter]
    rintro _ ⟨b, hb, rfl⟩ h
    exact h.2 b hb rfl
  have hA : A = M.map Function.Embedding.inr ∪ {i ∈ A | ∀ b ∈ M, i ≠ Sum.inr b} := by
    ext i
    simp only [mem_union, mem_map, mem_filter, Function.Embedding.inr_apply]
    constructor
    · intro hi
      by_cases h : ∃ b ∈ M, Sum.inr b = i
      · exact .inl h
      · exact .inr ⟨hi, fun b hb hib ↦ h ⟨b, hb, hib.symm⟩⟩
    · rintro (⟨b, hb, rfl⟩ | h)
      exacts [hM b hb, h.1]
  -- the marked block, as a family of coordinates
  let e := MeasurableEquiv.piFinsetMap (FieldOrCoord G hG β) Function.Embedding.inr M
  have he := measurePreserving_piFinsetMap (f := Function.Embedding.inr) (s := M)
    (fieldOrCoordMeasure G hG β)
  have hsplit := measurePreserving_piFinsetUnionSplit (fieldOrCoordMeasure G hG β) hA hdisj
  let T : Set ((i : M) → FieldOrCoord G hG β (Function.Embedding.inr i.1)) :=
    {B : M → LieSpace hG | (∀ i, g * ‖val (B i)‖ ≤ R) ∧
      ∃ i, δ ≤ g * ‖val (B i)‖ ∧ g * ‖val (B i)‖ ≤ δ + η}
  let S : Set ((i : {i ∈ A | ∀ b ∈ M, i ≠ Sum.inr b}) → FieldOrCoord G hG β i.1) :=
    Set.univ.pi fun i ↦ fieldOrCoordBall G hG ρ i.1
  calc _ ≤ (Measure.pi fun i : A ↦ fieldOrCoordMeasure G hG β i.1)
        (MeasurableEquiv.piFinsetUnionSplit hA hdisj ⁻¹' ((e ⁻¹' T) ×ˢ S)) := by
        refine measure_mono ?_
        rintro x ⟨hball, b, hb, hshell⟩
        refine ⟨⟨fun i ↦ ?_, ⟨b, hb⟩, hshell⟩, fun i _ ↦ hball ⟨i.1, (mem_filter.1 i.2).1⟩⟩
        have h : ‖val (G := G) (hG := hG) (x ⟨Sum.inr i.1, hM i.1 i.2⟩)‖ ≤ ρ i.1 :=
          hball ⟨Sum.inr i.1, hM i.1 i.2⟩
        rwa [hρ i.1 i.2, le_div_iff₀' hg] at h
    _ = (Measure.pi fun _ : M ↦ (volume : Measure (LieSpace hG))) T *
          ∏ i ∈ A with ∀ b ∈ M, i ≠ Sum.inr b,
            fieldOrCoordMeasure G hG β i (fieldOrCoordBall G hG ρ i) := by
        rw [hsplit.measure_preimage_equiv, Measure.prod_prod, he.measure_preimage_equiv,
          Measure.pi_pi, prod_coe_sort _ fun i ↦
            fieldOrCoordMeasure G hG β i (fieldOrCoordBall G hG ρ i)]
        rfl
    _ ≤ _ := by
        have h := volume_pi_exists_mem_scaled_opShell_le (hG := hG) (ι := M) δ η R g hδ hη hR hg
        rw [Fintype.card_coe] at h
        gcongr
        exact h

/-- **The integral over a marked shell among finitely many variables** (Supplement, the proof of
`eq:excess-tests`): let `w` be a function of the variables of `A`, gauge fields and coordinates,
which is at most `K` and vanishes unless the coordinates lie in the balls of radii `ρ`, equal to
`R / g` on the marked bonds `M`, and a marked coordinate lies in the shell `δ ≤ g ‖B_b‖ ≤ δ + η`.
Then its integral is at most `K` times `#M d (η / δ) ((R / g) ^ d ω) ^ #M`, `d = dim 𝔤` and `ω` the
volume of the unit ball of the inner product space `𝔤`, times the measures of the balls of the
other variables. The function need not be measurable.

The set `A` is arbitrary: for a marked stage `i` it may be the variables of the intermediate level
`i + 1` of the chain, where the change of variables of the source stops. -/
theorem lintegral_fieldOrCoord_le_of_exists_mem_shell (A : Finset (β ⊕ β)) (M : Finset β)
    (hM : ∀ b ∈ M, Sum.inr b ∈ A) (ρ : β → ℝ) (δ η R g : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ R) (hg : 0 < g) (hρ : ∀ b ∈ M, ρ b = R / g) (K : ℝ≥0∞)
    (w : ((i : A) → FieldOrCoord G hG β i.1) → ℝ≥0∞)
    (hw : ∀ x, w x ≠ 0 → w x ≤ K ∧ (∀ i, x i ∈ fieldOrCoordBall G hG ρ i.1) ∧
      ∃ b, ∃ hb : b ∈ M, δ ≤ g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ∧
        g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ≤ δ + η) :
    ∫⁻ x, w x ∂(Measure.pi fun i : A ↦ fieldOrCoordMeasure G hG β i.1) ≤
      K * ENNReal.ofReal ((#M : ℝ) * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        ((R / g) ^ finrank ℝ (LieSpace hG) *
          (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) ^ #M) *
        ∏ i ∈ A with ∀ b ∈ M, i ≠ Sum.inr b,
          fieldOrCoordMeasure G hG β i (fieldOrCoordBall G hG ρ i) := by
  have hle : w ≤ Set.indicator {x | (∀ i, x i ∈ fieldOrCoordBall G hG ρ i.1) ∧
      ∃ b, ∃ hb : b ∈ M, δ ≤ g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ∧
        g * ‖val (G := G) (hG := hG) (x ⟨Sum.inr b, hM b hb⟩)‖ ≤ δ + η} fun _ ↦ K := fun x ↦ by
    by_cases h : w x = 0
    · simp [h]
    · rw [Set.indicator_of_mem (hw x h).2]
      exact (hw x h).1
  grw [lintegral_mono hle, lintegral_indicator_const_le, mul_assoc,
    measure_fieldOrCoord_exists_mem_shell_le A M hM ρ δ η R g hδ hη hR hg hρ]

end FieldOrCoord

/-! ### The variables of the stages -/

namespace Label

variable [CompactSpace G.carrier] {C : CubeSystem}

/-- **The volume of the balls of the variables of a level outside a stage**: at the level `s` of the
chain, the product over the stages other than `i` of the volumes of the balls of their coordinates,
the Haar measures of the gauge fields being of mass one. -/
theorem prod_fieldOrCoordMeasure_stageChainIndex_ne {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hG : G.LieInput) (ρ : ℕ → ℝ)
    (s i : ℕ) :
    ∏ k ∈ ℓ.stageChainIndex P X s with
        ∀ b ∈ (ℓ.stageChainStars P X s i).map (C.bondMk i), k ≠ Sum.inr b,
      fieldOrCoordMeasure G hG C.toScales.Bond k
        (fieldOrCoordBall G hG (fun b : C.toScales.Bond ↦ ρ b.1) k) =
    ∏ i' ∈ range n with i' ≠ i,
      volume (opClosedBall hG (ρ i')) ^ #(ℓ.stageChainStars P X s i') := by
  classical
  rw [prod_filter, prod_filter, stageChainIndex, prod_disjSum, prod_sigma, prod_sigma]
  have hfield (b : C.toScales.Bond) : fieldOrCoordMeasure G hG C.toScales.Bond (.inl b)
      (fieldOrCoordBall G hG (fun b : C.toScales.Bond ↦ ρ b.1) (.inl b)) = 1 :=
    measure_univ (μ := haar G)
  simp only [hfield, ite_self, prod_const_one, one_mul]
  refine prod_congr rfl fun i' _ ↦ ?_
  rw [← prod_const]
  split_ifs with hi
  · refine prod_congr rfl fun b _ ↦ ite_eq_left fun b' hb' h ↦ ?_
    obtain rfl := Sum.inr_injective h
    exact Scales.mk_notMem_map_bondMk hi hb'
  · obtain rfl := not_not.1 hi
    exact prod_eq_one fun b hb ↦ ite_eq_right fun h ↦ h _ (Scales.mk_mem_map_bondMk.2 hb) rfl

variable {j : ℕ} {ℓ : Label C (j + 1)}
  {P : ROperationParams} {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- The coordinates of the stage `i` at the last level of the chain are those on `D*_i`. -/
theorem stageChainStars_last {i : ℕ} (hi : i < j + 1) (hio : P.oldOrder (j + 1) ≤ i) :
    ℓ.stageChainStars P.toOperationParams X
        (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i =
      ℓ.stageStarBonds P.toOperationParams X i hi := by
  rw [stageChainStars, dite_eq_left ⟨hio, by omega, hi⟩]

/-- **The coordinates of a stage are variables of the last level other than the field on the
slab**, which are gauge fields. -/
theorem inr_mem_stageChainIndex_sdiff_slabIndex {i : ℕ} (hi : i < j + 1)
    (hio : P.oldOrder (j + 1) ≤ i) {b : C.toScales.Bond}
    (hb : b ∈ (ℓ.stageStarBonds P.toOperationParams X i hi).map (C.bondMk i)) :
    Sum.inr b ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X := by
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hb
  refine mem_sdiff.2 ⟨inr_mk_mem_stageChainIndex.2 (by rwa [stageChainStars_last hi hio]), ?_⟩
  simp [slabIndex]

/-- **The volume of the box of the variables outside a stage**: the product over the other stages
of the volumes of the balls of their coordinates, the Haar measures of the gauge fields being of
mass one (`stageOtherMeasure_stageOtherBox_eq` without the factor of the stage `i`;
`prod_fieldOrCoordMeasure_stageChainIndex_ne` at the last level). -/
theorem prod_fieldOrCoordMeasure_stageOther_ne {i : ℕ} (hi : i < j + 1)
    (hio : P.oldOrder (j + 1) ≤ i) :
    ∏ k ∈ ℓ.stageChainIndex P.toOperationParams X
          (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X with
        ∀ b ∈ (ℓ.stageStarBonds P.toOperationParams X i hi).map (C.bondMk i), k ≠ Sum.inr b,
      fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond k (fieldOrCoordBall G 𝔫.cubeTest.hG
        (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) k) =
    ∏ i' ∈ range (j + 1) with i' ≠ i,
      volume (opClosedBall 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g i'|)) ^
        #(ℓ.stageChainStars P.toOperationParams X
          (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i') := by
  classical
  rw [← prod_fieldOrCoordMeasure_stageChainIndex_ne 𝔫.cubeTest.hG
    fun i ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g i|, stageChainStars_last hi hio]
  refine prod_subset (filter_subset_filter _ sdiff_subset) fun k hk hk' ↦ ?_
  -- the variables on the slab are gauge fields
  have hslab : k ∈ ℓ.slabIndex P X := by_contra fun h ↦
    hk' (mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 hk).1, h⟩, (mem_filter.1 hk).2⟩)
  obtain ⟨b, -, rfl⟩ := mem_map.1 hslab
  exact measure_univ (μ := haar G)

/-- **The integral over a marked shell in the variables of the stages** (Supplement, the proof of
`eq:excess-tests`; the variables are those of Core `lem:stage-coordinates`(iii)): let `w` be a
function of the variables of the last level other than the field on the slab, which is at most `K`
and vanishes unless the coordinates lie in the box `‖B_k(b)‖ ≤ a_8 / |g_k|` and a coordinate of the
stage `i` lies in the shell `δ ≤ g_i ‖B_i(b)‖ ≤ δ + η`. Then its integral is at most `K` times
`#D*_i d (η / δ) ((a_8 / g_i) ^ d ω) ^ #D*_i`, `d = dim 𝔤` and `ω` the volume of the unit ball of
the inner product space `𝔤`, times the volumes of the balls of the coordinates of the other stages.

At the last level the coordinates of all the stages are variables, as in the argument of the source
for the box. For a marked stage the source stops the change of variables at that stage: there use
`lintegral_fieldOrCoord_le_of_exists_mem_shell` at the level `i + 1`.

The user conditions on the fixed bonds, selects the bond which attains the peak, and cancels the
powers of `g_i` by a bound of the density
(`MinimiserConstants.IsStageNumbers.exists_stageStepWeight_mul_box_le`); see the implementation
notes of this file. The number of the coordinates is bounded by
`Label.IsSmallOld.card_stageStarBonds_le`. The function need not be measurable. -/
theorem lintegral_stageOther_le_of_exists_mem_shell (i : ℕ) (hi : i < j + 1)
    (hio : P.oldOrder (j + 1) ≤ i) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ fluctCoordRadius 𝔫.cubeTest.r C.L) (hg : 0 < 𝔫.g i) (K : ℝ≥0∞)
    (w : ℓ.stageOtherSpace P X 𝔫.cubeTest.hG → ℝ≥0∞)
    (hw : ∀ o, w o ≠ 0 → w o ≤ K ∧ o ∈ ℓ.stageOtherBox P X 𝔫 ∧
      ∃ b, ∃ _ : b ∈ ℓ.stageStarBonds P.toOperationParams X i hi, ∃ h,
        δ ≤ 𝔫.g i * ‖val (G := G) (hG := 𝔫.cubeTest.hG) (o ⟨Sum.inr ⟨i, b⟩, h⟩)‖ ∧
        𝔫.g i * ‖val (G := G) (hG := 𝔫.cubeTest.hG) (o ⟨Sum.inr ⟨i, b⟩, h⟩)‖ ≤ δ + η) :
    ∫⁻ o, w o ∂(ℓ.stageOtherMeasure P X 𝔫.cubeTest.hG) ≤
      K * ENNReal.ofReal ((#(ℓ.stageStarBonds P.toOperationParams X i hi) : ℝ) *
        (finrank ℝ (LieSpace 𝔫.cubeTest.hG) : ℝ) * (η / δ) *
        ((fluctCoordRadius 𝔫.cubeTest.r C.L / 𝔫.g i) ^ finrank ℝ (LieSpace 𝔫.cubeTest.hG) *
          (volume (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)).toReal) ^
            #(ℓ.stageStarBonds P.toOperationParams X i hi)) *
      ∏ i' ∈ range (j + 1) with i' ≠ i,
        volume (opClosedBall 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g i'|)) ^
          #(ℓ.stageChainStars P.toOperationParams X
            (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i') := by
  classical
  have h := lintegral_fieldOrCoord_le_of_exists_mem_shell _
    ((ℓ.stageStarBonds P.toOperationParams X i hi).map (C.bondMk i))
    (fun b hb ↦ inr_mem_stageChainIndex_sdiff_slabIndex hi hio hb)
    (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) δ η _ (𝔫.g i) hδ hη hR hg
    (fun b hb ↦ by obtain ⟨b, -, rfl⟩ := mem_map.1 hb; simp [abs_of_pos hg]) K w fun o ho ↦ by
      obtain ⟨hK, hbox, b, hb, _, hshell⟩ := hw o ho
      exact ⟨hK, fun k ↦ hbox k trivial, ⟨i, b⟩, mem_map_of_mem _ hb, hshell⟩
  rwa [prod_fieldOrCoordMeasure_stageOther_ne hi hio, card_map] at h

end Label

end CoreLean.WilsonLoop
