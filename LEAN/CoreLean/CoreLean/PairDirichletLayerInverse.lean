module

public import CoreLean.PairDirichletLayerGeometry

@[expose] public section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex ConcretePairing BlockFormDirichlet
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

private def layerCenterMetric (S : SeqDom) : PseudoMetricSpace (Bp S) where
  dist := dB S
  dist_self y := S.dF_self y.1
  dist_comm y z := S.dF_comm y.1 z.1
  dist_triangle y z w := S.dF_triangle y.1 z.1 w.1

/-- Exponential row sum at one quarter of the entry decay rate. -/
def layerKernelSummationConstant (S : SeqDom) (δ : ℝ) : ℝ :=
  8 * Real.exp ((δ / 4) * (S.L + 2)) * S.toContSeq.c1 1 (δ / 4)

private theorem layerKernelSummationConstant_pos (S : SeqDom) {δ : ℝ} (hδ : 0 < δ) :
    0 < layerKernelSummationConstant S δ := by
  have hL := S.toContSeq.L_pos
  unfold layerKernelSummationConstant Summation.ContSeq.c1
  positivity

private theorem conjKer_exp_opBound {ι B V : Type*} [Fintype ι]
    [PseudoMetricSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (f : ι → B) (K : ι → ι → (V →L[ℂ] V)) {δ κ C : ℝ} (hκ : 0 ≤ κ)
    (hEntry : ∀ c p, ‖K c p‖ ≤ κ * Real.exp (-δ * dist (f c) (f p)))
    (hSum : ∀ c, ∑ p, Real.exp (-(δ / 2) * dist (f c) (f p)) ≤ C)
    (y : B) {θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 2) :
    OpBound (conjKer θ (fun c => dist (f c) y) K) (κ * C) := by
  classical
  let k (c p : ι) := κ * Real.exp (-(δ / 2) * dist (f c) (f p))
  have he (c p : ι) : ‖conjKer θ (fun c => dist (f c) y) K c p‖ ≤ k c p := by
    rw [conjKer, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hEntry c p) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.exp_le_exp.mpr
    have hd := (le_abs_self (dist (f c) y - dist (f p) y)).trans (abs_dist_sub_le _ _ _)
    have h₁ := mul_le_mul_of_nonneg_left hd hθ
    have h₂ := mul_le_mul_of_nonneg_right hθδ (dist_nonneg (x := f c) (y := f p))
    linarith
  have hRow (c : ι) : (∑ p, k c p) ≤ κ * C := by
    simpa only [k, Finset.mul_sum] using mul_le_mul_of_nonneg_left (hSum c) hκ
  have hCol (p : ι) : (∑ c, k c p) ≤ κ * C := by
    rw [Finset.sum_congr rfl (fun c _ => show k c p = k p c by simp only [k, dist_comm (f c)])]
    exact hRow p
  simpa only [max_self] using opBound_of_entry _ k he hRow hCol

open scoped Classical in
/-- Invert the retained scaled block about a coercive real reference block, with
an exponential bound on each column of the inverse. -/
theorem retainedLayerGreenKernel_inverse {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U V : Config N (SequenceAverages.N0 S))
    (F H : Module.End ℂ Forms) {δ γ B₀ B₁ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hB₀ : 0 < B₀) (hB₁ : 0 ≤ B₁) (hRM : 2 * (S.L : ℝ) ≤ RM)
    (hSum : S.toContSeq.r1 1 (δ / 4) ≤ RM)
    (hReal : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD, Q[U] (F (Qs[U] (extendLayerData S ν))) c.val ∈ G.lie)
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Q[U] (F (Qs[U] (extendLayerData S ν))))).re)
    (hEntry : ∀ (c p : retainedLayerBonds S ΩD) (Z : Mat),
      ‖scaledLayerAverageGreenEntry S U F c.val p.val Z‖ ≤
        B₀ * Real.exp (-δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)) * ‖Z‖)
    (hDiff : ∀ (c p : retainedLayerBonds S ΩD) (Z : Mat),
      ‖scaledLayerAverageGreenEntry S V H c.val p.val Z -
        scaledLayerAverageGreenEntry S U F c.val p.val Z‖ ≤
        B₁ * Real.exp (-δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)) * ‖Z‖)
    (hSmall : Real.sqrt N * B₁ * layerKernelSummationConstant S δ ≤ γ / 4) :
    IsUnit (kerLin (retainedLayerGreenKernel hG V H (ΩD := ΩD))) ∧
    ∀ (c p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse (kerLin (retainedLayerGreenKernel hG V H))
        (single p Z)).ofLp c‖ ≤
        2 / γ * Real.exp (-(min (δ / 2)
          (γ * δ / (6 * (Real.sqrt N * B₀) * layerKernelSummationConstant S δ))) *
          dB S (layerInitialCenter c.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  classical
  let R := retainedLayerBonds S ΩD
  letI : PseudoMetricSpace (Bp S) := layerCenterMetric S
  let f (c : R) := layerInitialCenter c.val
  let K₀ := retainedLayerGreenKernel hG U F (ΩD := ΩD)
  let K := retainedLayerGreenKernel hG V H (ΩD := ΩD)
  let K₁ := K - K₀
  let C := layerKernelSummationConstant S δ
  have hQuarter (c : R) : (∑ p : R, Real.exp (-(δ / 4) * dist (f c) (f p))) ≤ C := by
    simp only [neg_mul]
    exact sum_retained_layer_exp ΩD hRM (show 0 < δ / 4 by positivity) hSum (f c)
  have hHalf (c : R) : (∑ p : R, Real.exp (-(δ / 2) * dist (f c) (f p))) ≤ C :=
    (Finset.sum_le_sum (fun p _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (dist_nonneg (x := f c) (y := f p))))).trans
      (hQuarter c)
  have h₀ (c p : R) : ‖K₀ c p‖ ≤ Real.sqrt N * B₀ * Real.exp (-δ * dist (f c) (f p)) := by
    rw [mul_assoc]
    exact retainedLayerGreenKernel_norm_le hG U F c p (by positivity) (hEntry c p)
  have h₁ (c p : R) : ‖K₁ c p‖ ≤ Real.sqrt N * B₁ * Real.exp (-δ * dist (f c) (f p)) := by
    rw [mul_assoc]
    exact retainedLayerGreenKernel_sub_norm_le hG U V F H c p (by positivity) (hDiff c p)
  have hc (y : Bp S) (θ : ℝ) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 2) :
      OpBound (conjKer θ (fun c => dist (f c) y) K₁) (γ / 4) :=
    fun μ => (conjKer_exp_opBound f K₁ (by positivity) h₁ hHalf y hθ hθδ μ).trans
      (mul_le_mul_of_nonneg_right hSmall (norm_nonneg μ))
  obtain ⟨hBij, hInv⟩ := kernel_inverse f hδ
    (mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))) hB₀) hγ (show 0 < δ / 2 by positivity)
    (layerKernelSummationConstant_pos S hδ) hQuarter K₀ K₁ h₀
    (retainedLayerGreenKernel_coercive hG U F hReal hPos) hc
  have he : K₀ + K₁ = K := by change K₀ + (K - K₀) = K; abel
  rw [he] at hBij hInv
  have hUnit := (Module.End.isUnit_iff _).mpr hBij
  refine ⟨hUnit, fun c p Z => ?_⟩
  let u := Ring.inverse (kerLin K) (single p Z)
  have hu : kerApply K u = single p Z :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel (kerLin K) hUnit) (single p Z)
  have h := hInv c p u Z hu
  rw [← min_assoc, min_self] at h
  exact h

end

end CoreLean.WalkLocal
