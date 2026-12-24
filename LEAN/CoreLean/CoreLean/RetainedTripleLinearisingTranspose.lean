module

public import CoreLean.RetainedTripleLinearisingDerivative
public import CoreLean.RetainedTripleRemainderBounds

@[expose] public section

/-! Solving the transposed linearising equation in the weighted layer norms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "X[" ΩD "," F "]" => retainedConstraintTranspose ΩD F

local notation "XO[" R "," L "]" => retainedConstraintTransposeOn R L

def tripleLayerOrderThreeScaleOn (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) : (R → Mat) →ₗ[ℂ] (R → Mat) :=
  LinearMap.pi fun c => ((w (layerInitialCenter c.val) * c.val.ac^3 : ℝ) : ℂ) • LinearMap.proj c

/-- The weighted physical order-minus-three norm on the retained layer. -/
def retainedTripleLayerOrderThreeNormOn (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) (μ : (R → Mat)) : ℝ :=
  ‖tripleLayerOrderThreeScaleOn R w μ‖

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNormOn_nonneg (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) (μ : (R → Mat)) :
    0 ≤ retainedTripleLayerOrderThreeNormOn R w μ := norm_nonneg _

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNormOn_le (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (μ : (R → Mat)) {C : ℝ} (hC : 0 ≤ C) :
    retainedTripleLayerOrderThreeNormOn R w μ ≤ C ↔ ∀ c : R, retainedAverageLayerWeight S w (-3) c.val * ‖μ c‖ ≤ C := by
  unfold retainedTripleLayerOrderThreeNormOn
  rw [pi_norm_le_iff_of_nonneg hC]
  apply forall_congr' fun c => ?_
  change ‖((w (layerInitialCenter c.val) * c.val.ac^3 : ℝ) : ℂ) • μ c‖ ≤ C ↔
    w (layerInitialCenter c.val) * c.val.ac^(-(-3 : ℝ)) * ‖μ c‖ ≤ C
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hw _) (pow_nonneg c.val.ac_pos.le _)),
    neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNormOn_add_le (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) (μ ν : (R → Mat)) :
    retainedTripleLayerOrderThreeNormOn R w (μ + ν) ≤
      retainedTripleLayerOrderThreeNormOn R w μ + retainedTripleLayerOrderThreeNormOn R w ν := by
  unfold retainedTripleLayerOrderThreeNormOn
  rw [map_add]
  exact norm_add_le _ _

/-- The weighted physical order-minus-three norm on the retained layer. -/
def retainedTripleLayerOrderThreeNorm (ΩD : Set Torus) (w : Bp S → ℝ) (μ : Rows[ΩD]) : ℝ :=
  retainedTripleLayerOrderThreeNormOn (retainedLayerBonds S ΩD) w μ

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNorm_nonneg (ΩD : Set Torus) (w : Bp S → ℝ) (μ : Rows[ΩD]) :
    0 ≤ retainedTripleLayerOrderThreeNorm ΩD w μ :=
  retainedTripleLayerOrderThreeNormOn_nonneg (retainedLayerBonds S ΩD) w μ

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNorm_le (ΩD : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (μ : Rows[ΩD]) {C : ℝ} (hC : 0 ≤ C) :
    retainedTripleLayerOrderThreeNorm ΩD w μ ≤ C ↔ RetainedPairLayerBound ΩD w (-3) μ C :=
  retainedTripleLayerOrderThreeNormOn_le (retainedLayerBonds S ΩD) w hw μ hC

omit [NeZero N] in
theorem retainedTripleLayerOrderThreeNorm_add_le (ΩD : Set Torus) (w : Bp S → ℝ) (μ ν : Rows[ΩD]) :
    retainedTripleLayerOrderThreeNorm ΩD w (μ + ν) ≤
      retainedTripleLayerOrderThreeNorm ΩD w μ + retainedTripleLayerOrderThreeNorm ΩD w ν :=
  retainedTripleLayerOrderThreeNormOn_add_le (retainedLayerBonds S ΩD) w μ ν

theorem retainedTripleLayerOrderThreeNorm_one (ΩD : Set Torus) (μ : Rows[ΩD]) :
    retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ = retainedLayerOrderThreeNorm ΩD μ := by
  have h (C : ℝ) (hC : 0 ≤ C) :
      retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ ≤ C ↔ retainedLayerOrderThreeNorm ΩD μ ≤ C :=
    (retainedTripleLayerOrderThreeNorm_le ΩD _ (fun _ => zero_le_one) μ hC).trans
      (retainedLayerOrderThreeNorm_le ΩD μ hC).symm
  exact le_antisymm ((h _ (norm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

omit [NeZero N] in
private theorem tripleLayerOrderThreeNormOn_eq_zero (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {μ : (R → Mat)} (h : retainedTripleLayerOrderThreeNormOn R w μ = 0) : μ = 0 := by
  have hz : tripleLayerOrderThreeScaleOn R w μ = 0 := norm_eq_zero.1 h
  funext c
  have hc : ((w (layerInitialCenter c.val) * c.val.ac^3 : ℝ) : ℂ) • μ c = 0 := congrFun hz c
  exact (smul_eq_zero.mp hc).resolve_left (Complex.ofReal_ne_zero.mpr (mul_pos (hw _) (pow_pos c.val.ac_pos _)).ne')

omit [NeZero N] in
private theorem tripleLayerOrderThreeNormOn_sub_le (R : Set (LBond S)) [Fintype R] (w : Bp S → ℝ) (μ ν : (R → Mat)) :
    retainedTripleLayerOrderThreeNormOn R w (μ - ν) ≤
      retainedTripleLayerOrderThreeNormOn R w μ + retainedTripleLayerOrderThreeNormOn R w ν := by
  unfold retainedTripleLayerOrderThreeNormOn
  rw [map_sub]
  exact norm_sub_le _ _

/-- The transposed linearising equation has a bounded solution in the
specified order-minus-three layer norm, with the actual fine and layer maps. -/
theorem retained_triple_linearising_transpose_solveOn (R : Set (LBond S)) [Fintype R]
    (Ht : Forms →ₗ[ℂ] (R → Mat)) (c : Forms →ₗ[ℂ] (R → Mat)) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hc : ∀ μ, landauValueNorm w (-3) (XO[R,c] μ) ≤ C * retainedTripleLayerOrderThreeNormOn R w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNormOn R w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (μ : (R → Mat)) :
    ∃ ρ, ρ + Ht (XO[R,c] ρ) = μ ∧
      retainedTripleLayerOrderThreeNormOn R w ρ ≤ 2 * retainedTripleLayerOrderThreeNormOn R w μ := by
  let T := Ht ∘ₗ XO[R,c]
  let n := retainedTripleLayerOrderThreeNormOn (N := N) R w
  have hT (ν : (R → Mat)) : n (T ν) ≤ 1 / 2 * n ν := by
    calc
      _ ≤ BT * landauValueNorm w (-3) (XO[R,c] ν) := hHt _
      _ ≤ BT * (C * n ν) := mul_le_mul_of_nonneg_left (hc ν) hBT
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  have h0 : n 0 = 0 := by simp [n, retainedTripleLayerOrderThreeNormOn]
  exact retainedDivergence_solve_small_add n h0 (retainedTripleLayerOrderThreeNormOn_nonneg R w)
    (fun _ => tripleLayerOrderThreeNormOn_eq_zero R w hw) (tripleLayerOrderThreeNormOn_sub_le R w) T μ hT

/-- The transposed linearising equation has a bounded solution in the
specified order-minus-three layer norm, with the actual fine and layer maps. -/
theorem retained_triple_linearising_transpose_solve (ΩD : Set Torus)
    (Ht : Forms →ₗ[ℂ] Rows[ΩD]) (c : Forms →ₗ[ℂ] Rows[ΩD]) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hc : ∀ μ, landauValueNorm w (-3) (X[ΩD,c] μ) ≤ C * retainedTripleLayerOrderThreeNorm ΩD w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNorm ΩD w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (μ : Rows[ΩD]) :
    ∃ ρ, ρ + Ht (X[ΩD,c] ρ) = μ ∧
      retainedTripleLayerOrderThreeNorm ΩD w ρ ≤ 2 * retainedTripleLayerOrderThreeNorm ΩD w μ :=
  retained_triple_linearising_transpose_solveOn (retainedLayerBonds S ΩD) Ht c w hw hC hBT hSmall hc hHt μ

/-- The weighted bound on the trace transpose of the derivative of the
physical linearising correction. -/
theorem retained_triple_linearising_transpose_leOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hAdj : ∀ W ν, wpair (fun b : R => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c : Forms →ₗ[ℂ] (R → Mat)) (hEq : ∀ W, d W + c (H (d W)) = c W)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hc : ∀ μ, landauValueNorm w (-3) (XO[R,c] μ) ≤ C * retainedTripleLayerOrderThreeNormOn R w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNormOn R w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (μ : (R → Mat)) :
    landauValueNorm w (-3) (XO[R,d] μ) ≤ 2 * C * retainedTripleLayerOrderThreeNormOn R w μ := by
  obtain ⟨ρ, hρ, hNorm⟩ := retained_triple_linearising_transpose_solveOn R Ht c w hw hC hBT hSmall hc hHt μ
  have he := retainedDivergence_transpose_add_equationOn R H Ht hAdj d c c hEq ρ
  rw [hρ] at he
  rw [he]
  exact ((hc ρ).trans (mul_le_mul_of_nonneg_left hNorm hC)).trans_eq (by ring)

/-- The weighted bound on the trace transpose of the derivative of the
physical linearising correction. -/
theorem retained_triple_linearising_transpose_le (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun b : retainedLayerBonds S ΩD => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c : Forms →ₗ[ℂ] Rows[ΩD]) (hEq : ∀ W, d W + c (H (d W)) = c W)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hc : ∀ μ, landauValueNorm w (-3) (X[ΩD,c] μ) ≤ C * retainedTripleLayerOrderThreeNorm ΩD w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNorm ΩD w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (μ : Rows[ΩD]) :
    landauValueNorm w (-3) (X[ΩD,d] μ) ≤ 2 * C * retainedTripleLayerOrderThreeNorm ΩD w μ :=
  retained_triple_linearising_transpose_leOn (retainedLayerBonds S ΩD) H Ht hAdj d c hEq w hw hC hBT hSmall hc hHt μ

/-- The weighted fine supremum controls a difference of physical fields. -/
theorem retainedTripleValueNorm_sub_le (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y)
    (σ : ℝ) (A B : Forms) : landauValueNorm w σ (A - B) ≤ landauValueNorm w σ A + landauValueNorm w σ B := by
  apply landauValueNorm_le
  intro i x
  let k := landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ)
  have hk : 0 ≤ k := mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  change k * ‖A i x - B i x‖ ≤ _
  calc
    _ ≤ k * (‖A i x‖ + ‖B i x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hk
    _ = k * ‖A i x‖ + k * ‖B i x‖ := mul_add _ _ _
    _ ≤ _ := add_le_add (landauValue_sample_le w σ A i x) (landauValue_sample_le w σ B i x)

/-- The twice differentiated layer correction places the decay weight on
its differentiated fine argument, leaving the layer source unweighted. -/
theorem retained_triple_linearising_second_transpose_leOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hAdj : ∀ W ν, wpair (fun b : R => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k : Forms →ₗ[ℂ] (R → Mat))
    (hEq : ∀ W, d W + c (H (d W)) = c W)
    (hEq₂ : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT K : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hK : 0 ≤ K) (hSmall : BT * C ≤ 1 / 2)
    (hc₀ : ∀ μ, landauValueNorm (fun _ => 1) (-3) (XO[R,c] μ) ≤
      C * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (hHt₀ : ∀ W, retainedTripleLayerOrderThreeNormOn R (fun _ => 1) (Ht W) ≤
      BT * landauValueNorm (fun _ => 1) (-3) W)
    (hc : ∀ μ, landauValueNorm w (-3) (XO[R,c] μ) ≤ C * retainedTripleLayerOrderThreeNormOn R w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNormOn R w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (hk : ∀ μ, landauValueNorm w (-3) (XO[R,k] μ) ≤ K * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (μ : (R → Mat)) :
    landauValueNorm w (-3) (XO[R,d₂] μ) ≤ 4 * K * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ := by
  obtain ⟨ρ, hρ, hNorm⟩ := retained_triple_linearising_transpose_solveOn R Ht c (fun _ => 1) (fun _ => zero_lt_one)
    hC hBT hSmall hc₀ hHt₀ μ
  let U := XO[R,k] ρ
  let u := landauValueNorm w (-3) U
  have hu : 0 ≤ u := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)
  have hd := retained_triple_linearising_transpose_leOn R H Ht hAdj d c hEq w hw hC hBT hSmall hc hHt (Ht U)
  have hdu : landauValueNorm w (-3) (XO[R,d] (Ht U)) ≤ u := by
    refine hd.trans ((mul_le_mul_of_nonneg_left (hHt U) (mul_nonneg (by norm_num) hC)).trans ?_)
    calc
      _ = (2 * (BT * C)) * u := by ring
      _ ≤ (2 * (1 / 2)) * u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num)) hu
      _ = u := by ring
  rw [retained_triple_linearising_second_transposeOn R H Ht hAdj d c d₂ k hEq₂ μ ρ hρ]
  calc
    _ ≤ u + landauValueNorm w (-3) (XO[R,d] (Ht U)) :=
      retainedTripleValueNorm_sub_le w (fun y => (hw y).le) (-3) U _
    _ ≤ 2 * u := by linarith only [hdu]
    _ ≤ 2 * (K * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) ρ) :=
      mul_le_mul_of_nonneg_left (hk ρ) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hK) (by norm_num)).trans_eq (by ring)

/-- The twice differentiated layer correction places the decay weight on
its differentiated fine argument, leaving the layer source unweighted. -/
theorem retained_triple_linearising_second_transpose_le (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun b : retainedLayerBonds S ΩD => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (H (d W)) = c W)
    (hEq₂ : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT K : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hK : 0 ≤ K) (hSmall : BT * C ≤ 1 / 2)
    (hc₀ : ∀ μ, landauValueNorm (fun _ => 1) (-3) (X[ΩD,c] μ) ≤
      C * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (hHt₀ : ∀ W, retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) (Ht W) ≤
      BT * landauValueNorm (fun _ => 1) (-3) W)
    (hc : ∀ μ, landauValueNorm w (-3) (X[ΩD,c] μ) ≤ C * retainedTripleLayerOrderThreeNorm ΩD w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNorm ΩD w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (hk : ∀ μ, landauValueNorm w (-3) (X[ΩD,k] μ) ≤ K * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (μ : Rows[ΩD]) :
    landauValueNorm w (-3) (X[ΩD,d₂] μ) ≤ 4 * K * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ :=
  retained_triple_linearising_second_transpose_leOn (retainedLayerBonds S ΩD) H Ht hAdj d c d₂ k hEq hEq₂ w hw hC hBT hK hSmall
    hc₀ hHt₀ hc hHt hk μ

/-- The weighted cubic estimate follows the cancellation before applying
the bounds on the two remainder transposes. -/
theorem retained_triple_linearising_cubic_second_transpose_leOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hAdj : ∀ W ν, wpair (fun b : R => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k q : Forms →ₗ[ℂ] (R → Mat))
    (hEq : ∀ W, d W + c (H (d W)) = c W)
    (hEq₂ : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT K Q K₃ : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hK₃ : 0 ≤ K₃)
    (hSmall : BT * C ≤ 1 / 2)
    (hc₀ : ∀ μ, landauValueNorm (fun _ => 1) (-3) (XO[R,c] μ) ≤
      C * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (hHt₀ : ∀ W, retainedTripleLayerOrderThreeNormOn R (fun _ => 1) (Ht W) ≤
      BT * landauValueNorm (fun _ => 1) (-3) W)
    (hc : ∀ μ, landauValueNorm w (-3) (XO[R,c] μ) ≤ C * retainedTripleLayerOrderThreeNormOn R w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNormOn R w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (hk : ∀ μ, landauValueNorm w (-3) (XO[R,k] μ) ≤ K * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (hq : ∀ μ, landauValueNorm w (-3) (XO[R,q] μ) ≤ Q * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (hkq : ∀ μ, landauValueNorm w (-3) (XO[R,k - q] μ) ≤ K₃ * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ)
    (μ : (R → Mat)) :
    landauValueNorm w (-3) (XO[R,d₂ - q] μ) ≤
      (2 * (K₃ + Q * BT * C + (2 * C) * BT * K)) * retainedTripleLayerOrderThreeNormOn R (fun _ => 1) μ := by
  obtain ⟨ρ, hρ, hNorm⟩ := retained_triple_linearising_transpose_solveOn R Ht c (fun _ => 1) (fun _ => zero_lt_one)
    hC hBT hSmall hc₀ hHt₀ μ
  let n := retainedTripleLayerOrderThreeNormOn (N := N) R (fun _ => 1)
  let p := landauValueNorm (N := N) w (-3) (ι := Fin 4)
  let x := XO[R,k - q] ρ
  let y := XO[R,q] (Ht (XO[R,c] ρ))
  let z := XO[R,d] (Ht (XO[R,k] ρ))
  have hy : p y ≤ (Q * BT * C) * n ρ :=
    ((hq _).trans (mul_le_mul_of_nonneg_left
      ((hHt₀ _).trans (mul_le_mul_of_nonneg_left (hc₀ ρ) hBT)) hQ)).trans_eq (by ring)
  have hz : p z ≤ ((2 * C) * BT * K) * n ρ := by
    have hd := retained_triple_linearising_transpose_leOn R H Ht hAdj d c hEq w hw hC hBT hSmall hc hHt
      (Ht (XO[R,k] ρ))
    exact (hd.trans (mul_le_mul_of_nonneg_left ((hHt _).trans (mul_le_mul_of_nonneg_left (hk ρ) hBT))
      (mul_nonneg (by norm_num) hC))).trans_eq (by ring)
  have h := retained_triple_linearising_cubic_second_transposeOn R H Ht hAdj d c d₂ k q hEq₂ μ ρ hρ
  change XO[R,d₂ - q] μ = x - y - z at h
  rw [h]
  have h₁ : p (x - y) ≤ p x + p y := retainedTripleValueNorm_sub_le w (fun b => (hw b).le) (-3) x y
  have h₂ : p (x - y - z) ≤ p (x - y) + p z := retainedTripleValueNorm_sub_le w (fun b => (hw b).le) (-3) (x - y) z
  change p (x - y - z) ≤ _
  let M := K₃ + Q * BT * C + (2 * C) * BT * K
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  calc
    _ ≤ (K₃ * n ρ + (Q * BT * C) * n ρ) + ((2 * C) * BT * K) * n ρ :=
      h₂.trans (add_le_add (h₁.trans (add_le_add (hkq ρ) hy)) hz)
    _ = M * n ρ := by dsimp only [M]; ring
    _ ≤ M * (2 * n μ) := mul_le_mul_of_nonneg_left hNorm hM
    _ = _ := by rw [← mul_assoc, mul_comm M 2]


/-- The weighted cubic estimate follows the cancellation before applying
the bounds on the two remainder transposes. -/
theorem retained_triple_linearising_cubic_second_transpose_le (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun b : retainedLayerBonds S ΩD => b.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k q : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (H (d W)) = c W)
    (hEq₂ : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {C BT K Q K₃ : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hK₃ : 0 ≤ K₃)
    (hSmall : BT * C ≤ 1 / 2)
    (hc₀ : ∀ μ, landauValueNorm (fun _ => 1) (-3) (X[ΩD,c] μ) ≤
      C * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (hHt₀ : ∀ W, retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) (Ht W) ≤
      BT * landauValueNorm (fun _ => 1) (-3) W)
    (hc : ∀ μ, landauValueNorm w (-3) (X[ΩD,c] μ) ≤ C * retainedTripleLayerOrderThreeNorm ΩD w μ)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNorm ΩD w (Ht W) ≤ BT * landauValueNorm w (-3) W)
    (hk : ∀ μ, landauValueNorm w (-3) (X[ΩD,k] μ) ≤ K * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (hq : ∀ μ, landauValueNorm w (-3) (X[ΩD,q] μ) ≤ Q * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (hkq : ∀ μ, landauValueNorm w (-3) (X[ΩD,k - q] μ) ≤ K₃ * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ)
    (μ : Rows[ΩD]) :
    landauValueNorm w (-3) (X[ΩD,d₂ - q] μ) ≤
      (2 * (K₃ + Q * BT * C + (2 * C) * BT * K)) * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ :=
  retained_triple_linearising_cubic_second_transpose_leOn (retainedLayerBonds S ΩD) H Ht hAdj d c d₂ k q hEq hEq₂ w hw
    hC hBT hK hQ hK₃ hSmall hc₀ hHt₀ hc hHt hk hq hkq μ

end

end CoreLean.WalkLocal
