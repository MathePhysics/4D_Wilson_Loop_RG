module

public import CoreLean.RetainedDivergenceFixedTranspose
public import CoreLean.RetainedConstraintRemainderTranspose

@[expose] public section

/-! Trace transposes of the differentiated retained fixed-point equation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A

def retainedLayerOrderThreeScale (ΩD : Set Torus) : Rows[ΩD] →ₗ[ℂ] Rows[ΩD] :=
  LinearMap.pi fun c => ((c.val.ac : ℂ)^3) • LinearMap.proj c

/-- The order-minus-three layer norm in the physical spacing coordinates. -/
def retainedLayerOrderThreeNorm (ΩD : Set Torus) (μ : Rows[ΩD]) : ℝ :=
  ‖retainedLayerOrderThreeScale ΩD μ‖

theorem retainedLayerOrderThreeNorm_nonneg (ΩD : Set Torus) (μ : Rows[ΩD]) :
    0 ≤ retainedLayerOrderThreeNorm ΩD μ := norm_nonneg _

theorem retainedLayerOrderThreeNorm_le (ΩD : Set Torus) (μ : Rows[ΩD]) {C : ℝ} (hC : 0 ≤ C) :
    retainedLayerOrderThreeNorm ΩD μ ≤ C ↔ RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ C := by
  unfold retainedLayerOrderThreeNorm
  rw [pi_norm_le_iff_of_nonneg hC]
  apply forall_congr' fun c => ?_
  change ‖(c.val.ac : ℂ)^3 • μ c‖ ≤ C ↔ 1 * c.val.ac^(-(-3 : ℝ)) * ‖μ c‖ ≤ C
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg c.val.ac_pos.le,one_mul,neg_neg,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]

private theorem retainedLayerOrderThreeNorm_eq_zero (ΩD : Set Torus) {μ : Rows[ΩD]}
    (h : retainedLayerOrderThreeNorm ΩD μ = 0) : μ = 0 := by
  have hz : retainedLayerOrderThreeScale ΩD μ = 0 := norm_eq_zero.1 h
  funext c
  have hc : (c.val.ac : ℂ)^3 • μ c = 0 := congrFun hz c
  exact (smul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (by exact_mod_cast c.val.ac_pos.ne'))

private theorem retainedLayerOrderThreeNorm_sub_le (ΩD : Set Torus) (μ ν : Rows[ΩD]) :
    retainedLayerOrderThreeNorm ΩD (μ - ν) ≤ retainedLayerOrderThreeNorm ΩD μ + retainedLayerOrderThreeNorm ΩD ν := by
  unfold retainedLayerOrderThreeNorm
  rw [map_sub]
  exact norm_sub_le _ _

/-- Differentiating the actual linearising equation identifies the
derivative before taking its trace transpose. -/
theorem retainedDivergence_linearising_derivative_equation_for {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] (R : Forms → Y)
    (H : Y →ₗ[ℂ] Forms) (D : Forms → Y) (A : Forms)
    (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ R (A - H (D A)))
    (hEq : D =ᶠ[𝓝 A] fun X => R (X - H (D X))) :
    let d := fderiv ℂ D A
    let c := fderiv ℂ R (A - H (D A))
    ∀ W : Forms, d W + c (H (d W)) = c W := by
  intro d c W
  let HL := H.toContinuousLinearMap
  have hT : HasFDerivAt (fun X : Forms => X - H (D X))
      (ContinuousLinearMap.id ℂ Forms - HL.comp d) A :=
    (hasFDerivAt_id A).sub (HL.hasFDerivAt.comp A hD.differentiableAt.hasFDerivAt)
  have hF := (hC.differentiableAt.hasFDerivAt.comp A hT).congr_of_eventuallyEq hEq
  have h := congrArg (fun M : Forms →L[ℂ] Y => M W) hF.fderiv
  change d W = c (W - H (d W)) at h
  rw [map_sub] at h
  exact (eq_add_of_sub_eq h.symm).symm

/-- Differentiating the actual linearising equation identifies the
derivative before taking its trace transpose. -/
theorem retainedDivergence_linearising_derivative_equation (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) (A : Forms)
    (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ (retainedConstraintRemainder ΩD V) (A - H (D A)))
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V (X - H (D X))) :
    let d := fderiv ℂ D A
    let c := fderiv ℂ (retainedConstraintRemainder ΩD V) (A - H (D A))
    ∀ W : Forms, d W + c (H (d W)) = c W :=
  retainedDivergence_linearising_derivative_equation_for (retainedConstraintRemainder ΩD V) H D A hD hC hEq

omit [NeZero N] in
/-- Transpose a linear equation with the layer correction entering through an arbitrary lift. -/
theorem retainedDivergence_transpose_add_equationOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hHt : ∀ W ν, wpair (fun c : R => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c r : Forms →ₗ[ℂ] (R → Mat))
    (hEq : ∀ W, d W + c (H (d W)) = r W) (μ : (R → Mat)) :
    retainedConstraintTransposeOn R d (μ + Ht (retainedConstraintTransposeOn R c μ)) =
      retainedConstraintTransposeOn R r μ := by
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Q := wpair (N := N) (fun c : R => c.val.ac^4)
  let W := retainedConstraintTransposeOn R c μ
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  change B (retainedConstraintTransposeOn R d (μ + Ht W) - retainedConstraintTransposeOn R r μ) A = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = Q (μ + Ht W) (d A) := transpose_spec _ _ _ _ _ _
    _ = Q μ (d A) + Q (Ht W) (d A) := LinearMap.map_add₂ Q _ _ _
    _ = Q μ (d A) + B W (H (d A)) := by
      have hPair : Q (Ht W) (d A) = B W (H (d A)) := by
        calc
          _ = Q (d A) (Ht W) := wpair_symm _ _ _
          _ = pair1 (aC S) (H (d A)) W := hHt W (d A)
          _ = B (H (d A)) W := (pairForm1_apply _ _ _).symm
          _ = _ := pairForm1_symm _ _ _
      rw [hPair]
    _ = Q μ (d A) + Q μ (c (H (d A))) := by
      rw [show B W (H (d A)) = Q μ (c (H (d A))) from transpose_spec _ _ _ _ _ _]
    _ = Q μ (r A) := by rw [← map_add,hEq]
    _ = _ := (transpose_spec _ _ _ _ _ _).symm

omit [NeZero N] in
/-- Transpose a linear equation with the layer correction entering through an arbitrary lift. -/
theorem retainedDivergence_transpose_add_equation (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hHt : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c r : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (H (d W)) = r W) (μ : Rows[ΩD]) :
    retainedConstraintTranspose ΩD d (μ + Ht (retainedConstraintTranspose ΩD c μ)) =
      retainedConstraintTranspose ΩD r μ :=
  retainedDivergence_transpose_add_equationOn (retainedLayerBonds S ΩD) H Ht hHt d c r hEq μ

private theorem retainedDivergence_transpose_equation (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (d c : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (retainedLinearisingHpi hG ΩD V J (d W)) = c W)
    (μ : Rows[ΩD]) :
    retainedConstraintTranspose ΩD d (μ + retainedLinearisingHpiTranspose hG ΩD V J
      (retainedConstraintTranspose ΩD c μ)) = retainedConstraintTranspose ΩD c μ :=
  retainedDivergence_transpose_add_equation ΩD (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedDivergence_Ht_pair hG ΩD V J) d c c hEq μ

/-- Invert the identity plus a strict linear contraction in the supplied physical norm. -/
theorem retainedDivergence_solve_small_add {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (n : E → ℝ)
    (hn₀ : n 0 = 0) (hn : ∀ a, 0 ≤ n a) (hnZ : ∀ a, n a = 0 → a = 0)
    (hSub : ∀ a b, n (a - b) ≤ n a + n b) (T : Module.End ℂ E) (μ : E)
    (hT : ∀ ν, n (T ν) ≤ 1 / 2 * n ν) :
    ∃ ν, ν + T ν = μ ∧ n ν ≤ 2 * n μ := by
  let L : Module.End ℂ E := LinearMap.id + T
  have hInj : Function.Injective L := by
    intro a b hab
    have h := congrArg n (show (0 : E) - T (a - b) = a - b by
      have hZero : L (a - b) = 0 := by rw [map_sub,hab,sub_self]
      change a - b + T (a - b) = 0 at hZero
      rw [← hZero,add_sub_cancel_right])
    have hu : n (a - b) ≤ 1 / 2 * n (a - b) := by
      have hs := hSub 0 (T (a - b))
      rw [hn₀,zero_add] at hs
      exact h.symm.trans_le (hs.trans (hT _))
    exact sub_eq_zero.1 (hnZ _ (le_antisymm (by linarith only [hu]) (hn _)))
  obtain ⟨ν,hν⟩ := LinearMap.surjective_of_injective (f := L) hInj μ
  have hμ : ν = μ - T ν := by
    rw [← hν]
    change ν = ν + T ν - T ν
    exact (add_sub_cancel_right ν (T ν)).symm
  have hνn : n ν ≤ n μ + 1 / 2 * n ν :=
    (congrArg n hμ).trans_le ((hSub μ (T ν)).trans (add_le_add (le_refl (n μ)) (hT ν)))
  exact ⟨ν,hν,by linarith only [hνn]⟩

/-- Solve the transposed differentiated equation in the order-minus-three
layer norm using the physical transpose bounds. -/
theorem retainedDivergence_linearising_transpose_le_of_adjoint (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (d c : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (H (d W)) = c W)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hct : ∀ μ, p[retainedConstraintTranspose ΩD c μ] ≤ C * retainedLayerOrderThreeNorm ΩD μ)
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (Ht W) ≤ BT * p[W])
    (μ : Rows[ΩD]) :
    p[retainedConstraintTranspose ΩD d μ] ≤ 2 * C * retainedLayerOrderThreeNorm ΩD μ := by
  let T : Rows[ΩD] →ₗ[ℂ] Rows[ΩD] := Ht ∘ₗ
    retainedConstraintTranspose ΩD c
  let L : Rows[ΩD] →ₗ[ℂ] Rows[ΩD] := LinearMap.id + T
  let n := retainedLayerOrderThreeNorm (N := N) ΩD
  have hT (ν : Rows[ΩD]) : n (T ν) ≤ 1 / 2 * n ν := by
    calc
      _ ≤ BT * p[retainedConstraintTranspose ΩD c ν] := hHt _
      _ ≤ BT * (C * n ν) := mul_le_mul_of_nonneg_left (hct ν) hBT
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  have hn₀ : n 0 = 0 := by simp [n,retainedLayerOrderThreeNorm]
  obtain ⟨ν,hν,hn⟩ := retainedDivergence_solve_small_add n hn₀ (retainedLayerOrderThreeNorm_nonneg ΩD)
    (fun _ => retainedLayerOrderThreeNorm_eq_zero ΩD) (retainedLayerOrderThreeNorm_sub_le ΩD) T μ hT
  have hL : L ν = μ := hν
  have h := retainedDivergence_transpose_add_equation ΩD H Ht hAdj d c c hEq ν
  change retainedConstraintTranspose ΩD d (L ν) = retainedConstraintTranspose ΩD c ν at h
  rw [hL] at h
  rw [h]
  exact ((hct ν).trans (mul_le_mul_of_nonneg_left hn hC)).trans_eq (by ring)

theorem retainedDivergence_linearising_transpose_le (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (d c : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d W + c (retainedLinearisingHpi hG ΩD V J (d W)) = c W)
    {C BT : ℝ} (hC : 0 ≤ C) (hBT : 0 ≤ BT) (hSmall : BT * C ≤ 1 / 2)
    (hct : ∀ μ, p[retainedConstraintTranspose ΩD c μ] ≤ C * retainedLayerOrderThreeNorm ΩD μ)
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J W) ≤ BT * p[W])
    (μ : Rows[ΩD]) :
    p[retainedConstraintTranspose ΩD d μ] ≤ 2 * C * retainedLayerOrderThreeNorm ΩD μ :=
  retainedDivergence_linearising_transpose_le_of_adjoint ΩD (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedDivergence_Ht_pair hG ΩD V J)
    d c hEq hC hBT hSmall hct hHt μ


end

end CoreLean.WalkLocal
