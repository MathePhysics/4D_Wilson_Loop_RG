module

public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.RetainedBasePairSetting

@[expose] public section

/-! The covering-cube bounds in the minimal-orbit theorem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages LatticePaths RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

theorem minimalOrbit_coverProjection_reduce (S : SeqDom) (x : CoverSite) :
    S.ef (reduceCover (SequenceAverages.N0 S) x) =
      minimalOrbitCoverProjection S (fun μ => a0 S * (x μ : ℝ)) := by
  have h := levelPoint_intCast S (j := 0) (Nat.zero_le S.k) x
  have hSp : sp S.L S.k 0 = a0 S := by simp only [sp, a0, pow_zero, one_mul]
  change levelPoint S 0 (fun μ => (x μ : ZMod (SequenceAverages.N0 S))) =
    fun μ => ((a0 S * (x μ : ℝ)) : AddCircle (ellT S.L S.mT))
  rw [h]
  funext μ
  rw [hSp, mul_comm]

theorem minimalOrbit_coverBox_mem_of_fine (S : SeqDom) (B : CoverGridBox)
    {width margin : ℕ} {x : CoverSite} (hx : x ∈ B.fineSites width margin) :
    (fun μ => a0 S * (x μ : ℝ)) ∈ minimalOrbitCoverBox (a0 S) B width margin := by
  have hHalfCast : ((width / 2 : ℕ) : ℝ) * 2 ≤ (width : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self width 2
  have hHalf : ((width / 2 : ℕ) : ℝ) ≤ (width : ℝ) / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hHalfCast
  intro μ
  obtain ⟨hLo, hHi⟩ := hx μ
  have hLoCast := (Int.cast_le (R := ℝ)).mpr hLo
  have hHiCast := (Int.cast_le (R := ℝ)).mpr hHi
  have hLo' : (width : ℝ) * (B.firstCell μ : ℝ) - ((width / 2 : ℕ) : ℝ) - margin ≤
      (x μ : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hLoCast
  have hHi' : (x μ : ℝ) ≤ (width : ℝ) * ((B.firstCell μ : ℝ) + B.cells μ - 1) +
      ((width / 2 : ℕ) : ℝ) + margin := by
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using hHiCast
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hLo', hHalf]) (a0_pos S).le,
    mul_le_mul_of_nonneg_left (by linarith only [hHi', hHalf]) (a0_pos S).le⟩

omit [NeZero N] in
/-- The regular torus field supplies the local base bounds on the whole lattice. -/
theorem retained_base_bounds_of_regular {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (U : Cfg[S]) {α : ℝ} (hα : 0 ≤ α) (hReg : RegularField S hG U α) :
    RetainedBaseFieldBounds (S := S) hG Set.univ U α := by
  intro j hj
  refine ⟨?_, ?_⟩
  · intro μ ν x hP
    by_cases hμν : μ = ν
    · subst ν
      rw [plaq_self (U := U) μ x, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      exact mul_nonneg hα (sq_nonneg _)
    exact (hReg.2 j hj).1 μ ν x hμν
      ⟨S.mem_toDomSeq_Ω.mp hP.1.2, S.mem_toDomSeq_Ω.mp hP.2.1.2,
        S.mem_toDomSeq_Ω.mp hP.2.2.1.2, S.mem_toDomSeq_Ω.mp hP.2.2.2.2⟩
  · intro μ x hx hx' _
    exact (hReg.2 j hj).2 μ x (S.mem_toDomSeq_Ω.mp hx.2) (S.mem_toDomSeq_Ω.mp hx'.2)

/-- The covering-cube conclusion follows from the actual box-gauge
theorem at the rescaled regularity constant. -/
theorem retained_minimal_orbit_cover_gauge_on {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cBox BBox : ℝ, 0 < cBox ∧ 0 ≤ BBox ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ∀ (Z : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (α : ℝ), 0 ≤ α →
    (∀ i x, x ∈ S.ef ⁻¹' Z → x + unit _ i ∈ S.ef ⁻¹' Z → U i x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG (S.ef ⁻¹' Z) U α →
    ∀ (j : ℕ), j ≤ S.k → ∀ (B : CoverGridBox), (∀ i, B.cells i = B.cells 0) →
    ∀ R₂ : ℕ, R₁ ≤ R₂ →
      let width := S.L ^ (S.mM + j)
      let M' := B.cells 0 * S.L ^ S.mM
      let β := (S.L : ℝ)^3 * α
      (M' : ℝ) * β ≤ cBox →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (2 * R₂ * width),
        minimalOrbitCoverProjection S x ∈ (S.Ω (j - 1) \ S.Ω (j + 1)) ∩ Z) →
      ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S U B width j (BBox * M' * β) A u := by
  obtain ⟨cBox, BBox, hcBox, hBBox, hGauge⟩ := hBox hL hOdd hSize
  refine ⟨cBox, BBox, hcBox, hBBox, ?_⟩
  intro S hSL hSm Z U α hα hGroup hReg j hj B hCube R₂ hR width M' β hBudget hRegion
  subst L
  subst m₁
  let P := B.fineSites width 0
  let Pe := B.fineSites width (R₁ * width)
  let W : Fin 4 → CoverSite → GLN := fun i x => U i (reduceCover (SequenceAverages.N0 S) x)
  have hPe : Pe ⊆ B.fineSites width (2 * R₂ * width) :=
    B.fineSites_mono_margin width (Nat.mul_le_mul_right _ (hR.trans (by omega : R₂ ≤ 2 * R₂)))
  have hPhysical (x : CoverSite) (hx : x ∈ Pe) :
      reduceCover (SequenceAverages.N0 S) x ∈ (S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω (j - 1) := by
    have h := hRegion _ (minimalOrbit_coverBox_mem_of_fine S B (hPe hx))
    rw [← minimalOrbit_coverProjection_reduce S x] at h
    exact ⟨h.2, S.mem_toDomSeq_Ω.mpr h.1.1⟩
  have hLocal := retained_base_cover_field_bounds (S := S) hG hα
    hReg hj hPhysical
  have hM (i : Fin 4) : B.cells i * S.L ^ S.mM ≤ M' := by rw [hCube i]
  have hM' : ∃ i, B.cells i * S.L ^ S.mM = M' := ⟨0, rfl⟩
  have hβ : 0 ≤ β := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hα
  obtain ⟨v, A, hv, hA, hEq, hBounds⟩ := hGauge S.k j hj B M' hM hM' W β hβ hBudget
    (fun i x hx hx' => hGroup i _ (hPhysical x hx).1 (by
      rw [← reduceCover_step]; exact (hPhysical _ hx').1))
    hLocal.1 (fun i x hx hx' hSix => hLocal.2 i x hx hx' (fun ν hν =>
      ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
  have hPE : P ⊆ Pe := B.fineSites_mono_margin width (Nat.zero_le _)
  refine ⟨fun x => (v x)⁻¹, A, fun x hx => G.carrier.inv_mem (hv x (hPE hx)), hA, ?_, ?_⟩
  · intro i x hx hx'
    simpa only [_root_.inv_inv, W] using hEq i x (hPE hx) (hPE hx')
  · exact hBounds

/-- The covering-cube conclusion follows from the actual box-gauge
theorem at the rescaled regularity constant. -/
theorem retained_minimal_orbit_cover_gauge {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cBox BBox : ℝ, 0 < cBox ∧ 0 ≤ BBox ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → RegularField S hG U α →
    ∀ (j : ℕ), j ≤ S.k → ∀ (B : CoverGridBox), (∀ i, B.cells i = B.cells 0) →
    ∀ R₂ : ℕ, R₁ ≤ R₂ →
      let width := S.L ^ (S.mM + j)
      let M' := B.cells 0 * S.L ^ S.mM
      let β := (S.L : ℝ)^3 * α
      (M' : ℝ) * β ≤ cBox →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (2 * R₂ * width),
        minimalOrbitCoverProjection S x ∈ S.Ω (j - 1) \ S.Ω (j + 1)) →
      ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S U B width j (BBox * M' * β) A u := by
  obtain ⟨cBox, BBox, hcBox, hBBox, hGauge⟩ := retained_minimal_orbit_cover_gauge_on hG L m₁ R₁ hL hOdd hSize hBox
  refine ⟨cBox, BBox, hcBox, hBBox, ?_⟩
  intro S hSL hSm U α hα hReg j hj B hCube R₂ hR width M' β hBudget hRegion
  exact hGauge S hSL hSm Set.univ U α hα (fun i x _ _ => hReg.1 i x)
    (by simpa only [Set.preimage_univ] using retained_base_bounds_of_regular hG S U hα hReg)
    j hj B hCube R₂ hR hBudget (fun x hx => ⟨hRegion x hx, Set.mem_univ _⟩)


end

end CoreLean.RetainedVariational
