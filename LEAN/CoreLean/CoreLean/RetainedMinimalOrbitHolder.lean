module

public import CoreLean.RetainedMinimalOrbitCover
public import CoreLean.RetainedLandauBoxStencil
public import CoreLean.InteriorSchauder

@[expose] public section

/-! The Hölder estimate on the covering lattice in Theorem `thm:minimiser`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RelativeAverage RetainedGauge LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem cover_flat_forward (a₀ : ℝ) (A : Fin 4 → CoverSite → Mat) (i ν : Fin 4)
    (x : CoverSite) :
    InteriorSchauder.Dfw a₀ 0 ν (A i) x = Dfw (a₀ : ℂ) oneC ν (coverStencil A x i) 0 := by
  simp only [InteriorSchauder.Dfw, InteriorSchauder.Uf, Pi.zero_apply, smul_zero, expU_zero,
    Ad_one, Dfw, RelativeAverage.oneC, zero_add, coverStencil_unit, coverStencil_zero,
    ← Complex.ofReal_inv]
  rfl

private theorem cover_flat_laplacian (a₀ : ℝ) (A : Fin 4 → CoverSite → Mat) (i : Fin 4)
    (x : CoverSite) :
    InteriorSchauder.covLap a₀ 0 (A i) x = Lap (a₀ : ℂ) oneC (coverStencil A x i) 0 := by
  unfold InteriorSchauder.covLap Lap
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [InteriorSchauder.Dbw, InteriorSchauder.Dfw, InteriorSchauder.Ub,
    InteriorSchauder.Uf, Pi.zero_apply, smul_zero, neg_zero, expU_zero, Ad_one,
    sub_add_cancel, Dbw, Config.val, RelativeAverage.oneC, Bool.false_eq_true, ite_false,
    _root_.inv_one, zero_sub, Dfw, neg_add_cancel, zero_add, coverStencil_minus_unit,
    coverStencil_unit, coverStencil_zero, ← Complex.ofReal_inv]
  rfl

private theorem cover_flat_path (a₀ : ℝ) (s : CoverSite) (l : List (Fin 4)) (x : CoverSite) :
    InteriorSchauder.pathT (N := N) a₀ 0 s x l = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons ν l ih =>
    rw [InteriorSchauder.pathT, ih, mul_one]
    simp [InteriorSchauder.bondT, InteriorSchauder.Uf, InteriorSchauder.Ub]

private theorem cover_l1 (x x' : CoverSite) :
    l1 (x' - x) = ∑ μ : Fin 4, (((x μ - x' μ).natAbs : ℕ) : ℝ) := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  change |((x' μ - x μ : ℤ) : ℝ)| = ((x μ - x' μ).natAbs : ℝ)
  rw [← Int.cast_abs, abs_sub_comm, Nat.cast_natAbs]

/-- The four bounds from the box gauge on a neighbourhood of radius
four coarse spacings imply the intrinsic covering-lattice estimate. -/
theorem minimalOrbit_cover_holder_of_bounds (S : SeqDom) (B : CoverGridBox) (width j : ℕ)
    {T : ℝ} (A : Fin 4 → CoverSite → Mat) (P : Set CoverSite)
    (hQ : ∀ x ∈ B.fineSites width 0, ∀ z,
      InteriorSchauder.InQ x (8 * (S.L ^ j : ℕ)) z → z ∈ P)
    (hBounds : CoverGaugeBounds P (a0 S) (sp S.L S.k j) T A) :
    MinimalOrbitCubeHolder S B width j InteriorSchauder.CI T A := by
  intro β hβ hβ₁ i ν x x' hx _ dist₁ a one hd
  let K : ℕ := S.L ^ j
  let η := a0 S
  let V := T / a ^ 2
  let v := A i
  let ρ := InteriorSchauder.covLap η (0 : Fin 4 → CoverSite → Mat) v
  have hη : 0 < η := a0_pos S
  have hK : 1 ≤ K := Nat.one_le_pow _ _ S.Lpos
  have ha : 0 < a := Lattices.sp_pos S.Lpos j
  have haEq : (K : ℝ) * η = a := by
    change ((S.L ^ j : ℕ) : ℝ) * a0 S = sp S.L S.k j
    rw [Nat.cast_pow]
    rfl
  have hPQ (z : CoverSite) (hz : InteriorSchauder.InQ x (8 * (K : ℤ)) z) : z ∈ P := by
    apply hQ x hx z
    exact hz
  have H : InteriorSchauder.Hyp η K x (0 : Fin 4 → CoverSite → Mat) v 0 ρ V 0 β := by
    refine ⟨hη, hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro μ z hz hz'
      simp
    · intro μ κ z hz hz' hz'' hz'''
      simp [dfw]
    · intro z hz
      simp [ρ, InteriorSchauder.Dbw, InteriorSchauder.Ub]
    · intro z hz
      have h := (hBounds i z (hPQ z hz)).1
      change a * ‖v z‖ ≤ T at h
      rw [haEq, show V * a = T / a by dsimp [V]; field_simp]
      exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    · intro κ z hz hz'
      rw [cover_flat_forward η A i κ z]
      exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr
        (by rw [mul_comm]; exact (hBounds i z (hPQ z hz)).2.1 κ)
    · intro z hz
      rw [haEq, show V / a = T / a ^ 3 by dsimp [V]; ring]
      unfold ρ v
      rw [cover_flat_laplacian η A i z]
      exact (le_div_iff₀ (pow_pos ha _)).mpr
        (by rw [mul_comm]; exact (hBounds i z (hPQ z hz)).2.2.2)
    · intro κ z hz
      simp
    · intro κ y y' l hy hy' hyy hl
      simp [cover_flat_path, Ad_one]
  have hdEq : η * l1 (x' - x) = dist₁ := by rw [cover_l1]
  have hLen : l1 (x' - x) ≤ K := by
    apply le_of_mul_le_mul_left ?_ hη
    rwa [hdEq, mul_comm η, haEq]
  have hNear : InteriorSchauder.InQ x (4 * (K : ℤ) - 2) x' := by
    intro μ
    have hCoord : |((x' μ - x μ : ℤ) : ℝ)| ≤ l1 (x' - x) :=
      Finset.single_le_sum (fun κ _ => abs_nonneg (((x' - x) κ : ℤ) : ℝ)) (Finset.mem_univ μ)
    have hInt : |x' μ - x μ| ≤ (K : ℤ) := by
      have h := hCoord.trans hLen
      rw [← Int.cast_abs] at h
      exact_mod_cast h
    omega
  have hCenter : InteriorSchauder.InQ x (4 * (K : ℤ) - 2) x := by
    intro μ
    rw [sub_self, abs_zero, mul_zero]
    omega
  obtain ⟨l, hl⟩ := InteriorSchauder.exists_shortest x x'
  have h := InteriorSchauder.interior_schauder hβ hβ₁ H hCenter hNear hLen hl ν
  rw [cover_flat_path, Ad_one, cover_flat_forward η A i ν x',
    cover_flat_forward η A i ν x, hdEq, haEq] at h
  rw [show InteriorSchauder.CI β * T / a ^ 2 = InteriorSchauder.CI β * V by unfold V; ring]
  simpa only [Pi.zero_apply, Finset.sum_const_zero, add_zero] using h

/-- Add one cell on each face of the covering cube. -/
def minimalOrbitEnlarge (B : CoverGridBox) : CoverGridBox where
  firstCell μ := B.firstCell μ - 1
  cells μ := B.cells μ + 2
  cells_pos _ := Nat.zero_lt_succ _

theorem minimalOrbit_enlarge_coverBox (a₀ : ℝ) (B : CoverGridBox) (width margin : ℕ) :
    minimalOrbitCoverBox a₀ (minimalOrbitEnlarge B) width margin =
      minimalOrbitCoverBox a₀ B width (margin + width) := by
  ext x
  simp only [minimalOrbitCoverBox, minimalOrbitEnlarge, Set.mem_ofPred_eq, Int.cast_sub,
    Int.cast_one, Nat.cast_add, Nat.cast_ofNat]
  apply forall_congr'
  intro μ
  have hLow : (width : ℝ) * ((B.firstCell μ : ℝ) - 1) - (width : ℝ) / 2 - margin =
      (width : ℝ) * (B.firstCell μ : ℝ) - (width : ℝ) / 2 - (margin + width : ℝ) := by ring
  have hHigh : (width : ℝ) * ((B.firstCell μ : ℝ) - 1 + (B.cells μ + 2 : ℝ) - 1) +
        (width : ℝ) / 2 + margin =
      (width : ℝ) * ((B.firstCell μ : ℝ) + B.cells μ - 1) + (width : ℝ) / 2 +
        (margin + width : ℝ) := by ring
  rw [hLow, hHigh]

theorem minimalOrbit_enlarge_fineSites (B : CoverGridBox) (width : ℕ) :
    (minimalOrbitEnlarge B).fineSites width 0 = B.fineSites width width := by
  ext x
  simp only [CoverGridBox.fineSites, minimalOrbitEnlarge, Set.mem_ofPred_eq, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_zero, sub_zero, add_zero]
  apply forall_congr'
  intro μ
  have hLow : (width : ℤ) * (B.firstCell μ - 1) - (width / 2 : ℕ) =
      (width : ℤ) * B.firstCell μ - (width / 2 : ℕ) - width := by ring
  have hHigh : (width : ℤ) * (B.firstCell μ - 1 + (B.cells μ + 2 : ℤ) - 1) + (width / 2 : ℕ) =
      (width : ℤ) * (B.firstCell μ + B.cells μ - 1) + (width / 2 : ℕ) + width := by ring
  rw [hLow, hHigh]

theorem minimalOrbit_enlarge_contains_cube (B : CoverGridBox) {width K : ℕ} (hWidth : 4 * K ≤ width)
    {x : CoverSite} (hx : x ∈ B.fineSites width 0) {z : CoverSite}
    (hz : InteriorSchauder.InQ x (8 * (K : ℤ)) z) :
    z ∈ (minimalOrbitEnlarge B).fineSites width 0 := by
  rw [minimalOrbit_enlarge_fineSites]
  intro μ
  obtain ⟨hLo, hHi⟩ := hx μ
  have hAbs := hz μ
  have hWidth' : 4 * (K : ℤ) ≤ width := by exact_mod_cast hWidth
  have hz' : |z μ - x μ| ≤ (width : ℤ) := by omega
  obtain ⟨hLeft, hRight⟩ := abs_le.mp hz'
  exact ⟨by omega, by omega⟩

/-- A box gauge on the enlarged cube restricts to the original cube.
The Hölder estimate there uses the same form and the rescaled bounds. -/
theorem minimalOrbit_cover_holder_of_enlarged [NeZero N] {G : GaugeGroup N} (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (B : CoverGridBox) (width j : ℕ) {T' T : ℝ}
    (A : Fin 4 → CoverSite → Mat) (u : CoverSite → Matˣ)
    (hWidth : 4 * S.L ^ j ≤ width) (hT : T' ≤ T)
    (hGauge : MinimalOrbitCubeGauge (G := G) S U (minimalOrbitEnlarge B) width j T' A u) :
    MinimalOrbitCubeGauge (G := G) S U B width j T A u ∧
      MinimalOrbitCubeHolder S B width j InteriorSchauder.CI T A := by
  let P := (minimalOrbitEnlarge B).fineSites width 0
  have hQ (x : CoverSite) (hx : x ∈ B.fineSites width 0) (z : CoverSite)
      (hz : InteriorSchauder.InQ x (8 * (S.L ^ j : ℕ)) z) : z ∈ P :=
    minimalOrbit_enlarge_contains_cube B hWidth hx hz
  have hSub : B.fineSites width 0 ⊆ P := by
    change B.fineSites width 0 ⊆ (minimalOrbitEnlarge B).fineSites width 0
    rw [minimalOrbit_enlarge_fineSites]
    exact B.fineSites_mono_margin width (Nat.zero_le _)
  obtain ⟨hu, hA, hEq, hBounds⟩ := hGauge
  have hNew : CoverGaugeBounds P (a0 S) (sp S.L S.k j) T A := by
    intro i x hx
    obtain ⟨hVal, hGrad, hCurl, hLap⟩ := hBounds i x hx
    exact ⟨hVal.trans hT, fun ν => (hGrad ν).trans hT, hCurl.trans hT, hLap.trans hT⟩
  exact ⟨⟨fun x hx => hu x (hSub hx), hA, fun i x hx hx' => hEq i x (hSub hx) (hSub hx'),
    fun i x hx => hNew i x (hSub hx)⟩, minimalOrbit_cover_holder_of_bounds S B width j A P hQ hNew⟩

/-- Clauses (iii) and (iv) of the minimal-orbit theorem at a representative
already satisfying the improved regularity bound. -/
theorem retained_minimal_orbit_cover_clauses_on [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cBox BBox : ℝ, 0 < cBox ∧ 0 ≤ BBox ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ∀ (R₂ : ℕ), R₁ ≤ R₂ →
    ∀ (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (ε b B₃ aV1 : ℝ),
    0 ≤ ε → 0 ≤ b → 2 * BBox * (L : ℝ)^3 * b ≤ B₃ →
    (2 * R₂ * (L ^ m₁ : ℕ) : ℝ) * aV1 * ((L : ℝ)^3 * b) ≤ cBox →
    (∀ i x, x ∈ S.ef ⁻¹' Z → x + unit _ i ∈ S.ef ⁻¹' Z → U i x ∈ G.carrier) →
    WalkLocal.RetainedBaseFieldBounds (S := S) hG (S.ef ⁻¹' Z) U (b * ε) →
    ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
      let M₁ := L ^ m₁
      let width := M₁ * L ^ j
      let a := sp S.L S.k j
      let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
      let margin := 2 * R₂ * width
      let layerRegion := S.Ω (j - 1) \ S.Ω (j + 1)
      2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε ≤ 2 * aV1 * R₂ * M₁ * a →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
        minimalOrbitCoverProjection S x ∈ layerRegion ∩ Z) →
      (∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * (B₃ * ε / 2)) A u) ∧
      (5 ≤ M₁ → (side + 2 * M₁ * a) * ε ≤ 2 * aV1 * R₂ * M₁ * a →
        (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (margin + width),
          minimalOrbitCoverProjection S x ∈ layerRegion ∩ Z) →
        ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
          MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * B₃ * ε) A u ∧
            MinimalOrbitCubeHolder S B width j InteriorSchauder.CI ((side / a) * B₃ * ε) A) := by
  obtain ⟨cBox, BBox, hcBox, hBBox, hCover⟩ :=
    retained_minimal_orbit_cover_gauge_on hG L m₁ R₁ hL hOdd hSize hBox
  refine ⟨cBox, BBox, hcBox, hBBox, ?_⟩
  intro S hSL hSm R₂ hR Z U ε b B₃ aV1 hε hb hB hBudget hGroup hReg j hj B hCube M₁ width a side
    margin layerRegion hSide hSmall hRegion
  have ha : 0 < a := Lattices.sp_pos S.Lpos j
  have hM : 0 < (M₁ : ℝ) := by
    dsimp only [M₁]
    exact_mod_cast (pow_pos (by omega : 0 < L) m₁)
  have hScale : 0 ≤ (L : ℝ)^3 * b := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _) hb
  have hWidthEq : S.L ^ (S.mM + j) = width := by rw [hSL, hSm, pow_add]
  have hMEq : S.L ^ S.mM = M₁ := by rw [hSL, hSm]
  have hR₂ : 1 ≤ R₂ := by
    have hR₁ : R₁ ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hSize
      omega
    omega
  have hSideRatio : side / a = (B.cells 0 : ℝ) * M₁ :=
    (div_eq_iff ha.ne').2 rfl
  have hCells : 2 ≤ (B.cells 0 : ℝ) := by
    have h := le_of_mul_le_mul_right
      (show (2 * (R₂ : ℝ)) * ((M₁ : ℝ) * a) ≤ (B.cells 0 : ℝ) * ((M₁ : ℝ) * a) by
        simpa only [side, mul_assoc] using hSide) (mul_pos hM ha)
    have hRReal : (1 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
    linarith only [h, hRReal]
  have hGauge (D : CoverGridBox) (hDCube : ∀ i, D.cells i = D.cells 0)
      (hDSmall : (D.cells 0 : ℝ) * M₁ * a * ε ≤ 2 * aV1 * R₂ * M₁ * a)
      (hDRegion : ∀ x ∈ minimalOrbitCoverBox (a0 S) D width margin,
        minimalOrbitCoverProjection S x ∈ layerRegion ∩ Z) :
      ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S U D width j (((D.cells 0 : ℝ) * M₁) * (B₃ * ε / 2)) A u := by
    have hCancel : (D.cells 0 : ℝ) * M₁ * ε ≤ 2 * aV1 * R₂ * M₁ := by
      apply le_of_mul_le_mul_right _ ha
      convert hDSmall using 1
      ring
    have hNewBudget :
        ((D.cells 0 * S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ)^3 * (b * ε)) ≤ cBox := by
      have hMul := mul_le_mul_of_nonneg_right hCancel hScale
      rw [Nat.cast_mul, hMEq, hSL]
      have hOld : (2 * aV1 * R₂ * M₁) * ((L : ℝ)^3 * b) ≤ cBox := by
        convert hBudget using 1
        ring
      exact (by convert hMul using 1; ring : _ ≤ _).trans hOld
    have hMarginEq : 2 * R₂ * S.L ^ (S.mM + j) = margin := by rw [hWidthEq]
    have hDRegion' : ∀ x ∈ minimalOrbitCoverBox (a0 S) D (S.L ^ (S.mM + j))
        (2 * R₂ * S.L ^ (S.mM + j)), minimalOrbitCoverProjection S x ∈ layerRegion ∩ Z := by
      simpa only [hMarginEq, hWidthEq] using hDRegion
    obtain ⟨u, A, hGauged⟩ :=
      hCover S hSL hSm Z U (b * ε) (mul_nonneg hb hε) hGroup hReg j hj D hDCube R₂ hR hNewBudget hDRegion'
    rw [hWidthEq, hMEq, hSL] at hGauged
    have hT : BBox * ((D.cells 0 * M₁ : ℕ) : ℝ) * ((L : ℝ)^3 * (b * ε)) ≤
        ((D.cells 0 : ℝ) * M₁) * (B₃ * ε / 2) := by
      have hMul := mul_le_mul_of_nonneg_right hB
        (show 0 ≤ (D.cells 0 : ℝ) * M₁ * (ε / 2) by positivity)
      rw [Nat.cast_mul]
      convert hMul using 1 <;> ring
    obtain ⟨hu, hA, hEq, hBounds⟩ := hGauged
    refine ⟨u, A, hu, hA, hEq, ?_⟩
    intro i x hx
    obtain ⟨hVal, hGrad, hCurl, hLap⟩ := hBounds i x hx
    exact ⟨hVal.trans hT, fun ν => (hGrad ν).trans hT, hCurl.trans hT, hLap.trans hT⟩
  refine ⟨?_, ?_⟩
  · rw [hSideRatio]
    exact hGauge B hCube hSmall hRegion
  · intro hFive hEnlargeSmall hEnlargeRegion
    have hSizeEq : ((minimalOrbitEnlarge B).cells 0 : ℝ) * M₁ * a = side + 2 * M₁ * a := by
      simp only [minimalOrbitEnlarge, Nat.cast_add, Nat.cast_ofNat, side]
      ring
    have hEnlargeSmall' : ((minimalOrbitEnlarge B).cells 0 : ℝ) * M₁ * a * ε ≤
        2 * aV1 * R₂ * M₁ * a := by rwa [hSizeEq]
    have hEnlargeRegion' : ∀ x ∈ minimalOrbitCoverBox (a0 S) (minimalOrbitEnlarge B) width margin,
        minimalOrbitCoverProjection S x ∈ layerRegion ∩ Z := by
      simpa only [minimalOrbit_enlarge_coverBox] using hEnlargeRegion
    obtain ⟨u, A, hGauged⟩ := hGauge (minimalOrbitEnlarge B)
      (fun i => by simp only [minimalOrbitEnlarge, hCube i]) hEnlargeSmall' hEnlargeRegion'
    have hWidth : 4 * S.L ^ j ≤ width := by
      rw [hSL]
      exact Nat.mul_le_mul_right _ (by omega)
    have hB₃ : 0 ≤ B₃ := (by positivity : 0 ≤ 2 * BBox * (L : ℝ)^3 * b).trans hB
    have hT : (((minimalOrbitEnlarge B).cells 0 : ℝ) * M₁) * (B₃ * ε / 2) ≤
        (side / a) * B₃ * ε := by
      rw [hSideRatio]
      simp only [minimalOrbitEnlarge, Nat.cast_add, Nat.cast_ofNat]
      have hMul := mul_le_mul_of_nonneg_right (show (B.cells 0 : ℝ) + 2 ≤ 2 * B.cells 0 by linarith)
        (show 0 ≤ (M₁ : ℝ) * (B₃ * ε / 2) by positivity)
      convert hMul using 1 <;> ring
    exact ⟨u, A, minimalOrbit_cover_holder_of_enlarged S U B width j A u hWidth hT hGauged⟩

/-- Clauses (iii) and (iv) of the minimal-orbit theorem at a representative
already satisfying the improved regularity bound. -/
theorem retained_minimal_orbit_cover_clauses [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cBox BBox : ℝ, 0 < cBox ∧ 0 ≤ BBox ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ∀ (R₂ : ℕ), R₁ ≤ R₂ →
    ∀ (U : Config N (SequenceAverages.N0 S)) (ε b B₃ aV1 : ℝ),
    0 ≤ ε → 0 ≤ b → 2 * BBox * (L : ℝ)^3 * b ≤ B₃ →
    (2 * R₂ * (L ^ m₁ : ℕ) : ℝ) * aV1 * ((L : ℝ)^3 * b) ≤ cBox →
    RegularField S hG U (b * ε) →
    ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
      let M₁ := L ^ m₁
      let width := M₁ * L ^ j
      let a := sp S.L S.k j
      let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
      let margin := 2 * R₂ * width
      let layerRegion := S.Ω (j - 1) \ S.Ω (j + 1)
      2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε ≤ 2 * aV1 * R₂ * M₁ * a →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
        minimalOrbitCoverProjection S x ∈ layerRegion) →
      (∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * (B₃ * ε / 2)) A u) ∧
      (5 ≤ M₁ → (side + 2 * M₁ * a) * ε ≤ 2 * aV1 * R₂ * M₁ * a →
        (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (margin + width),
          minimalOrbitCoverProjection S x ∈ layerRegion) →
        ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
          MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * B₃ * ε) A u ∧
            MinimalOrbitCubeHolder S B width j InteriorSchauder.CI ((side / a) * B₃ * ε) A) := by
  obtain ⟨cBox, BBox, hcBox, hBBox, hCover⟩ := retained_minimal_orbit_cover_clauses_on hG L m₁ R₁ hL hOdd hSize hBox
  refine ⟨cBox, BBox, hcBox, hBBox, ?_⟩
  intro S hSL hSm R₂ hR U ε b B₃ aV1 hε hb hB hBudget hReg j hj B hCube M₁ width a side margin
    layerRegion hSide hSmall hRegion
  obtain ⟨hGauge,hHolder⟩ := hCover S hSL hSm R₂ hR Set.univ U ε b B₃ aV1 hε hb hB hBudget
    (fun i x _ _ => hReg.1 i x)
    (by simpa only [Set.preimage_univ] using retained_base_bounds_of_regular hG S U (mul_nonneg hb hε) hReg)
    j hj B hCube hSide hSmall (fun x hx => ⟨hRegion x hx, Set.mem_univ _⟩)
  exact ⟨hGauge, fun hFive hBig hK => hHolder hFive hBig (fun x hx => ⟨hK x hx, Set.mem_univ _⟩)⟩


end

end CoreLean.RetainedVariational
