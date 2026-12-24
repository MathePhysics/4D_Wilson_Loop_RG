module

public import CoreLean.RetainedBackgroundDirection
public import CoreLean.CubicGradient
public import CoreLean.SFVectorLap
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-! Bounds along the physical background-field segment. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths PairConcrete WalkLocal SFBounds
  SmallFieldBlocks BlockFormDirichlet.LayerBump Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat
local instance comparisonDecEq (T : SeqDom) : DecidableEq (LBond T) := Classical.decEq _
local notation "singleDirection" => Pi.single (M := fun _ : LBond S => Mat)

private def comparisonValueEval (x : Fine) : Forms →ₗ[ℂ] (Fin 4 → Mat) :=
  LinearMap.pi fun i => LinearMap.proj x ∘ₗ LinearMap.proj i

private def comparisonGradientEval (U : Cfg) (x : Fine) : Forms →ₗ[ℂ] (Fin 4 × Fin 4 → Mat) :=
  LinearMap.pi fun i => LinearMap.proj x ∘ₗ ((aC S)⁻¹ • DfwM U i.1) ∘ₗ LinearMap.proj i.2

private theorem comparisonGradientEval_apply (U : Cfg) (x : Fine) (A : Forms) :
    comparisonGradientEval U x A = fun i => retainedBackgroundGradient U A i x := by
  funext i
  change (aC S)⁻¹ • Dfw 1 U i.1 (A i.2) x = Dfw (aC S) U i.1 (A i.2) x
  rw [Dfw_scale (aC S) U i.1 (A i.2)]
  rfl

private def comparisonCurvatureEval (U : Cfg) (x : Fine) : Forms →ₗ[ℂ] (Fin 4 → Mat) where
  toFun A := fun i => Ds2 (aC S) U (D1 (aC S) U A) i x
  map_add' A B := by
    funext i
    have h₁ := D1_add_smul (aC S) U A B (1 : ℂ)
    have h₂ := Ds2_add_smul (aC S) U (D1 (aC S) U A) (D1 (aC S) U B) (1 : ℂ)
    simp only [one_smul] at h₁ h₂
    rw [h₁, h₂]
    rfl
  map_smul' c A := by
    funext i
    rw [D1_smul_form, Ds2_smul]
    rfl

private def comparisonLapEval (U : Cfg) (x : Fine) : Forms →ₗ[ℂ] (Fin 4 → Mat) :=
  LinearMap.pi fun i => LinearMap.proj x ∘ₗ (((aC S)^2)⁻¹ • LapM U) ∘ₗ LinearMap.proj i

private theorem comparisonLapEval_apply (U : Cfg) (x : Fine) (A : Forms) :
    comparisonLapEval U x A = fun i => Lap (aC S) U (A i) x := by
  funext i
  change ((aC S)^2)⁻¹ • Lap 1 U (A i) x = _
  exact (Lap_scale' S _ _ _ _).symm

private def comparisonPairEval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L₁ : Forms →ₗ[ℂ] (ι → Mat)) (L₂ : Forms →ₗ[ℂ] (κ → Mat)) (a b : ℝ) :
    Forms →L[ℂ] WithLp 1 ((ι → Mat) × (κ → Mat)) :=
  (WithLp.prodContinuousLinearEquiv 1 ℂ (ι → Mat) (κ → Mat)).symm.toContinuousLinearMap.comp
    (((a : ℂ) • L₁).toContinuousLinearMap.prod ((b : ℂ) • L₂).toContinuousLinearMap)

private theorem comparisonPairEval_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L₁ : Forms →ₗ[ℂ] (ι → Mat)) (L₂ : Forms →ₗ[ℂ] (κ → Mat)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X : Forms) : ‖comparisonPairEval L₁ L₂ a b X‖ = a * ‖L₁ X‖ + b * ‖L₂ X‖ := by
  rw [WithLp.prod_norm_eq_of_L1]
  change ‖(a : ℂ) • L₁ X‖ + ‖(b : ℂ) • L₂ X‖ = _
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private theorem comparison_segment_of_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : Rows → Forms) (F : Forms →L[ℂ] E) (B₁ B₂ : Rows) (C : ℝ)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ φ (B₁ + t • (B₂ - B₁)))
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F (fderiv ℂ φ (B₁ + t • (B₂ - B₁)) (B₂ - B₁))‖ ≤ C) :
    ‖F (φ B₂ - φ B₁)‖ ≤ C := by
  let line (t : ℝ) := B₁ + t • (B₂ - B₁)
  let g (t : ℝ) := F (φ (line t))
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (F (fderiv ℂ φ (line t) (B₂ - B₁))) t := by
    have hLine : HasDerivAt line (B₂ - B₁) t := by
      simpa only [line, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (B₂ - B₁)).const_add B₁
    have hOuter := F.hasFDerivAt.comp (line t) (hφ t ht).hasFDerivAt
    exact (hOuter.restrictScalars ℝ).comp_hasDerivAt t hLine
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hD t ht).hasDerivWithinAt)
    (fun t ht => hBound t ⟨ht.1, ht.2.le⟩)
  simpa [g, line, map_sub] using h

private theorem comparison_sum_observation_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Rows →L[ℂ] Forms) (F : Forms →L[ℂ] E) (s : Finset (LBond S)) (b : Rows)
    (hs : ∀ c ∉ s, b c = 0) (u : LBond S → ℝ)
    (hOne : ∀ c ∈ s, ‖F (D (singleDirection c (b c)))‖ ≤ u c) :
    ‖F (D b)‖ ≤ ∑ c ∈ s, u c := by
  have hEq := congrArg (fun Z => F (D Z)) (retained_background_direction_single_sum s b hs)
  simp only [map_sum] at hEq
  rw [hEq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hOne)

/-- The sum of the physical single-bond weights with their own
direction amplitudes. -/
def retainedComparisonMoment (S : SeqDom) (δ : ℝ) (s : Finset (LBond S))
    (b : LBond S → Mat) (y : Bp S) : ℝ :=
  ∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖b c‖

/-- The bond moment is controlled by the determining-set sum and the
supremum norm of the physical bond data. -/
theorem retained_comparison_moment_bound (S : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Finset (LBond S)) (b : LBond S → Mat) (y : Bp S) :
    retainedComparisonMoment S δ s b y ≤ 8 * (S.toContSeq).c1 (1 / 2) δ *
      Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖b‖ := by
  calc
    _ ≤ (∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c))) * ‖b‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm b c) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (retained_background_bond_summation S hδ hRM hSum s y) (norm_nonneg b)

/-- The four sampled norms split into two subadditive sums. -/
theorem retained_comparison_sample_add (U : Cfg) (x : Fine) (a : ℝ) (ha : 0 ≤ a) (X Y : Forms) :
    let f (A : Forms) := a * ‖fun i => A i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U A i x‖
    let g (A : Forms) := a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U A) i x‖ +
      a^3 * ‖fun i => Lap (aC S) U (A i) x‖
    f (X + Y) ≤ f X + f Y ∧ g (X + Y) ≤ g X + g Y := by
  intro f g
  let F := comparisonPairEval (comparisonValueEval x) (comparisonGradientEval U x) a (a^2)
  let H := comparisonPairEval (comparisonCurvatureEval U x) (comparisonLapEval U x) (a^3) (a^3)
  have hF (K : Forms) : ‖F K‖ = f K := by
    dsimp only [F]
    rw [comparisonPairEval_norm _ _ _ _ ha (sq_nonneg a), comparisonGradientEval_apply]
    rfl
  have hH (K : Forms) : ‖H K‖ = g K := by
    dsimp only [H]
    rw [comparisonPairEval_norm _ _ _ _ (pow_nonneg ha _) (pow_nonneg ha _), comparisonLapEval_apply]
    rfl
  constructor
  · rw [← hF, ← hF, ← hF, map_add]
    exact norm_add_le _ _
  · rw [← hH, ← hH, ← hH, map_add]
    exact norm_add_le _ _

/-- Along the segment between two moved data sets, the actual field and
its four sampled norms obey the comparison bound. Setting the first
data move to zero gives the quantitative clause for one move. -/
theorem retained_comparison_segment (hG : G.LieInput) (U : Cfg) (φ : Rows → Forms)
    {δ βb B₆ B₆' r : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hφ : ∀ B : Rows, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → AnalyticAt ℂ φ B)
    (hSingle : ∀ B : Rows, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → ∀ c : LBond S, ∀ A ∈ G.lieC,
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c A‖
        (fderiv ℂ φ B (singleDirection c A)))
    (B₁ B₂ : Rows) (hB₁ : ∀ c, B₁ c ∈ G.lieC) (hB₂ : ∀ c, B₂ c ∈ G.lieC)
    (hNorm₁ : ‖B₁‖ ≤ r) (hNorm₂ : ‖B₂‖ ≤ r)
    (s : Finset (LBond S)) (hs : ∀ c ∉ s, (B₂ - B₁) c = 0)
    (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let j := S.toDomSeq.sc y.val
    let a := sp S.L S.k j
    let K := φ B₂ - φ B₁
    let m := retainedComparisonMoment S δ s (B₂ - B₁) y
    (a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤ B₆ * m) ∧
    (a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U K) i x‖ +
      a^3 * ‖fun i => Lap (aC S) U (K i) x‖ ≤ B₆ * m) ∧
    2 * B₆ * m ≤ 16 * B₆ * (S.toContSeq).c1 (1 / 2) δ *
      Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖B₂ - B₁‖ := by
  intro j a K m
  let b := B₂ - B₁
  let line (t : ℝ) := B₁ + t • b
  let w (c : LBond S) := Real.exp (-δ * S.dF y.val (initialFine S c))
  let A₁ := comparisonPairEval (comparisonValueEval x) (comparisonGradientEval U x) a (a^2)
  let A₂ := comparisonPairEval (comparisonCurvatureEval U x) (comparisonLapEval U x) (a^3) (a^3)
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos _).le
  have hNormA₁ (V : Forms) : ‖A₁ V‖ =
      a * ‖fun i => V i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U V i x‖ := by
    simp only [A₁, comparisonPairEval_norm _ _ _ _ ha (sq_nonneg _), comparisonGradientEval_apply]
    rfl
  have hNormA₂ (V : Forms) : ‖A₂ V‖ =
      a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U V) i x‖ +
        a^3 * ‖fun i => Lap (aC S) U (V i) x‖ := by
    simp only [A₂, comparisonPairEval_norm _ _ _ _ (pow_nonneg ha _) (pow_nonneg ha _), comparisonLapEval_apply]
    rfl
  let Lie := G.lieCSubmodule hG
  have hb (c : LBond S) : b c ∈ G.lieC := Lie.sub_mem (hB₂ c) (hB₁ c)
  have hLineLie (t : ℝ) (c : LBond S) : line t c ∈ G.lieC := by
    change B₁ c + (t : ℂ) • b c ∈ G.lieC
    exact Lie.add_mem (hB₁ c) (Lie.smul_mem _ (hb c))
  have hLine (t : ℝ) : line t = (1 - t) • B₁ + t • B₂ := by
    change B₁ + t • (B₂ - B₁) = _
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hNorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖line t‖ ≤ r := by
    rw [hLine t]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hNorm₁ (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hNorm₂ ht.1)).trans_eq (by ring)
  have hSingle' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : LBond S) :=
    ((hSingle (line t) (hLineLie t) (hNorm t ht) c (b c) (hb c)) y).1 x hx
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ φ (line t) :=
    (hφ (line t) (hLineLie t) (hNorm t ht)).differentiableAt
  have hOne₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : LBond S) (_ : c ∈ s) :
      ‖A₁ (fderiv ℂ φ (line t) (singleDirection c (b c)))‖ ≤ B₆ * (w c * ‖b c‖) := by
    rw [hNormA₁]
    have h := (hSingle' t ht c).1
    rw [Pi.norm_single] at h
    exact h.trans_eq (mul_assoc _ _ _)
  have hOne₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : LBond S) (_ : c ∈ s) :
      ‖A₂ (fderiv ℂ φ (line t) (singleDirection c (b c)))‖ ≤ B₆ * (w c * ‖b c‖) := by
    rw [hNormA₂]
    have h := (hSingle' t ht c).2
    rw [Pi.norm_single] at h
    exact h.trans_eq (mul_assoc _ _ _)
  have hEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (F : Forms →L[ℂ] E)
      (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ s,
        ‖F (fderiv ℂ φ (line t) (singleDirection c (b c)))‖ ≤ B₆ * (w c * ‖b c‖)) :
      ‖F K‖ ≤ B₆ * m := by
    refine comparison_segment_of_derivative φ F B₁ B₂ (B₆ * m) hDeriv fun t ht => ?_
    have h := comparison_sum_observation_derivative (fderiv ℂ φ (line t)) F s b hs _ (hF t ht)
    exact h.trans_eq (by unfold m retainedComparisonMoment; rw [Finset.mul_sum])
  have hFirst := hEval A₁ hOne₁
  have hSecond := hEval A₂ hOne₂
  rw [hNormA₁] at hFirst
  rw [hNormA₂] at hSecond
  refine ⟨hFirst, hSecond, ?_⟩
  have hMoment := retained_comparison_moment_bound S hδ hRM hSum s b y
  exact (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ 2 * B₆)).trans_eq (by ring)

end

end CoreLean.RetainedVariational
