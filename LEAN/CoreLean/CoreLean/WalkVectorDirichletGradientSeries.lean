import CoreLean.WalkVectorDirichletGradient

/-! Weighted first derivatives of the retained vector Neumann inverse. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2300000 in
-- Insert the block partition on the input side.
omit [NeZero N] in
/-- An order-zero single-block bound propagates an exponential input
weight at half the block decay rate. -/
theorem vector_operator_weighted_profile (S : SeqDom)
    (R : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    {b τ σ c : ℝ} (hb : 0 ≤ b) (_hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hστ : σ ≤ τ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ c)
    (hR : ∀ (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ),
      (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖R J i x‖ ≤ (b * c) * m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let bl (z : Site (SequenceAverages.N0 S)) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let Jb (z : Bp S) := WalkGSeries.rst bl z J
  have hJb (z : Bp S) (j : Fin 4) (t : Site (SequenceAverages.N0 S)) :
      ‖Jb z j t‖ ≤ m * Real.exp (-(σ * dB S z p)) := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · have ht : bc S.toDomSeq t = z.1 := congrArg Subtype.val h
      have hh := hJ j t
      rwa [ht] at hh
    · rw [norm_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
  have hs (z : Bp S) (j : Fin 4) (t : Site (SequenceAverages.N0 S)) (ht : bc S.toDomSeq t ≠ z.1) :
      Jb z j t = 0 := ite_eq_right fun h => ht (congrArg Subtype.val h)
  have ht (z : Bp S) : ‖R (Jb z) i x‖ ≤
      b * Real.exp (-(τ * dB S y z)) * (m * Real.exp (-(σ * dB S z p))) :=
    hR z (Jb z) _ (hJb z) (hs z) i x
  have hsumJ : ∑ z : Bp S, Jb z = J := WalkGSeries.sum_rst bl J
  rw [← hsumJ, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => ht z).trans ?_)
  have hexp (z : Bp S) : Real.exp (-(τ * dB S y z)) * Real.exp (-(σ * dB S z p)) ≤
      Real.exp (-(τ / 2 * dB S y z)) * Real.exp (-(σ * dB S y p)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
    have h₂ := mul_le_mul_of_nonneg_right hστ (dB_nonneg S y z)
    dsimp only [dB] at h₂ ⊢
    linarith only [h₁, h₂]
  calc
    _ ≤ ∑ z : Bp S, (b * m * Real.exp (-(σ * dB S y p))) * Real.exp (-(τ / 2 * dB S y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hexp z) (mul_nonneg hb hm)
      convert h using 1 <;> ring
    _ ≤ (b * m * Real.exp (-(σ * dB S y p))) * c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)
    _ = _ := by dsimp only [dB, y]; ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms

set_option maxHeartbeats 3400000 in
-- Evaluate the differentiated operator series via a continuous map into one bond component.
/-- The differentiated vector Neumann inverse preserves the source
weight with one power of the output spacing. The differentiated
series is absolutely summable after evaluation on each bond. -/
theorem vector_dirichlet_green_Dfw_weighted (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i κ : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : CLM := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let Dκ := vectorDfw (a : ℂ) U κ
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : CLM) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => ‖Dκ (G₀ ((Rc ^ n) J)) i x‖) ∧
      ‖Dκ (cinv P Δ J) i x‖ ≤
        (96 * vectorCutoffGradientConstant S N Bv Bg ρ C *
          a * (S.L : ℝ) ^ S.toDomSeq.sc x * c *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) := by
  classical
  dsimp only
  intro hRn hInverse hRemainder
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc : CLM := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let Gc := LinearMap.toContinuousLinearMap G₀
  let Dκ := vectorDfw (a : ℂ) U κ
  let Dc := LinearMap.toContinuousLinearMap Dκ
  let r := b * cR
  let w (x : Fine) := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let B := 48 * vectorCutoffGradientConstant S N Bv Bg ρ C *
    a * (S.L : ℝ) ^ S.toDomSeq.sc x * c * w x * m
  have hr₀ : 0 ≤ r := mul_nonneg hb hcR
  have hr₁ : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  have hB : 0 ≤ B := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [B, w, vectorCutoffGradientConstant]
    positivity
  have hpowers (n : ℕ) (j : Fin 4) (z : Fine) : ‖(Rc ^ n) J j z‖ ≤ (r ^ n * m) * w z := by
    induction n generalizing j z with
    | zero => simpa only [pow_zero, one_mul, ContinuousLinearMap.one_apply] using hJ j z
    | succ n ih =>
      have h := vector_operator_weighted_profile S R hb hτ hσ hστ hsumR hRemainder
        p ((Rc ^ n) J) (mul_nonneg (pow_nonneg hr₀ _) hm) ih j z
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact h.trans_eq (by change r * (r ^ n * m) * w z = _; ring)
  let Ev : CLM →L[ℂ] Mat :=
    (ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.proj i).comp
      (Dc.comp (Gc.comp (ContinuousLinearMap.apply ℂ Forms J))))
  have hterms (n : ℕ) : ‖Ev (Rc ^ n)‖ ≤ B * r ^ n := by
    have h := vector_dirichlet_first_approx_Dfw_weighted hG hM hR hme heM hD U hM3
      hBv hBg hρ hC hLip hKernel hσ hσρ hsum p ((Rc ^ n) J)
      (mul_nonneg (pow_nonneg hr₀ _) hm) (hpowers n) i κ x
    change ‖Ev (Rc ^ n)‖ ≤ 48 * vectorCutoffGradientConstant S N Bv Bg ρ C *
      a * (S.L : ℝ) ^ S.toDomSeq.sc x * c * w x * (r ^ n * m) at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  have hbound := hgeom.mul_left B
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterms hbound
  refine ⟨hnorm, ?_⟩
  have hvalue : Dκ (cinv P Δ J) i x = ∑' n, Ev (Rc ^ n) := by
    rw [hInverse]
    change Ev (∑' n, Rc ^ n) = _
    exact (Ev.hasSum (summable_geometric_of_norm_lt_one hRn).hasSum).tsum_eq.symm
  change ‖Dκ (cinv P Δ J) i x‖ ≤ _
  rw [hvalue]
  calc
    _ ≤ ∑' n, ‖Ev (Rc ^ n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, B * r ^ n := Summable.tsum_le_tsum hterms hnorm hbound
    _ = B * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ (by linarith : 0 < 1 - r) (by norm_num : (0 : ℝ) < 2)).2 (by linarith [hsmall])) hB
    _ = _ := by dsimp only [B, a, w]; ring

end WalkLocal
end CoreLean
