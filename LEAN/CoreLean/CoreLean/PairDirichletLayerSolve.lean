module

public import CoreLean.PairDirichletLayerComparison
public import CoreLean.SFProjection

@[expose] public section

/-! The weighted inverse estimate in the physical layer norms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

open scoped Classical in
/-- A decaying inverse on the scaled layer coordinates maps the physical
order-minus-one data to a solution of order minus three. -/
theorem retainedLayerGreenInverse_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {θ C c₁ M : ℝ} (hC : 0 ≤ C)
    (w : retainedLayerBonds S ΩD → ℝ) (hw : ∀ b, 0 < w b)
    (hWeight : ∀ b p, w b ≤
      Real.exp (θ / 2 * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * w p)
    (hSum : ∀ b : retainedLayerBonds S ΩD, (∑ p : retainedLayerBonds S ΩD,
      Real.exp (-(θ / 2) * dB S (layerInitialCenter b.val) (layerInitialCenter p.val))) ≤ c₁)
    (ν : retainedLayerBonds S ΩD → Mat) (hν : ∀ p, w p * p.val.ac * ‖ν p‖ ≤ M) :
    let K := retainedLayerGreenKernel hG V F (ΩD := ΩD)
    let L := Ring.inverse (kerLin K)
    IsUnit (kerLin K) →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(L (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    let μ := retainedLayerScale hG ν
    let u := L μ
    kerApply K u = μ ∧ ∀ b : retainedLayerBonds S ΩD,
      w b * b.val.ac ^ 3 * ‖retainedLayerUnscale hG u b‖ ≤ C * c₁ * (Real.sqrt N * M) := by
  intro K L hUnit hEntry μ u
  let R := retainedLayerBonds S ΩD
  let f (p : R) := layerInitialCenter p.val
  let k (b p : R) := C * Real.exp (-θ * dB S (f b) (f p))
  have hk (b p : R) : 0 ≤ k b p := mul_nonneg hC (Real.exp_pos _).le
  have hEq (v : L2 R (lieCE hG)) : kerApply K (L v) = v :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel (kerLin K) hUnit) v
  have hBij := (Module.End.isUnit_iff _).mp hUnit
  have hSol (b p : R) (v : L2 R (lieCE hG)) (Z : lieCE hG)
      (hv : kerApply K v = single p Z) : ‖v.ofLp b‖ ≤ k b p * ‖Z‖ := by
    have he := hBij.1 (hv.trans (hEq _).symm)
    rw [he]
    exact hEntry b p Z
  refine ⟨hEq μ, fun b => ?_⟩
  have hu := SFBounds.inv_bound K hBij k hSol u b
  change ‖u.ofLp b‖ ≤ ∑ p, k b p * ‖(kerApply K (L μ)).ofLp p‖ at hu
  rw [hEq] at hu
  have hν' (p : R) : w p * 1 * ‖μ.ofLp p‖ ≤ Real.sqrt N * M := by
    rw [mul_one]
    calc
      _ ≤ w p * (Real.sqrt N * (p.val.ac * ‖ν p‖)) :=
        mul_le_mul_of_nonneg_left (retainedLayerScale_norm_le hG ν p) (hw p).le
      _ = Real.sqrt N * (w p * p.val.ac * ‖ν p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hν p) (Real.sqrt_nonneg _)
  have hSumBound := PairOperators.weighted_from_entries f (dB S) (fun _ => 1)
    (fun _ => zero_lt_one) k (fun p => ‖μ.ofLp p‖) (fun _ => norm_nonneg _) hC
    (fun b p => by simp only [abs_of_nonneg (hk b p), inv_one, one_pow, mul_one, k, le_refl])
    w hw hWeight hSum hν' b
  have hNonneg : 0 ≤ ∑ p : R, k b p * ‖μ.ofLp p‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hk b p) (norm_nonneg _)
  simp only [one_pow, mul_one, abs_of_nonneg hNonneg] at hSumBound
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (retainedLayerUnscale_norm_le hG u b) (hw b).le).trans
    ((mul_le_mul_of_nonneg_left hu (hw b).le).trans hSumBound)

end

end CoreLean.WalkLocal
