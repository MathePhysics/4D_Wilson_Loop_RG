module

public import CoreLean.RAF27
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `eq:unit-first-term` at the current: the first term of the unit form is `⟨H₁μ, ΓH₁μ⟩`

`def:unit-form`, after the definition: "`⟨B, ((QG₁Q^*)^{-1} − 𝖺)B⟩ = ⟨H₁B, (Δ(𝐔) − Δ'_π − Δ^{(2)}_π)H₁B⟩ +
⟨RD^*H₁B, RD^*H₁B⟩` … At `𝐉 = J(𝐔)` … the last term vanishes, since `RD^*H₁ = 0` there". Here: `⟨μ, Lμ⟩ =
⟨H₁μ, T₁H₁μ⟩` (`unit_first_term`, `T₁ = Δ_𝖺 − Δ'_π − Δ^{(2)}_π`), `Γ = T₁ − DRD^* − Q^*𝖺Q` (`Gamma_eq`), `RD^*H₁ = 0`
(`RDs_H1_zero`), and `⟨H₁μ, Q^*𝖺QH₁μ⟩ = Σ_c a_c²tr μ(c)² = ⟨μ, 𝖺μ⟩` since `QH₁μ = μ` (`constraintOp_form`).
* `firstForm_eq_gamma`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete CompressedInverse ConcretePairing
  WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **`⟨μ, ((QG₁Q^*)^{-1} − 𝖺)μ⟩ = ⟨H₁μ, ΓH₁μ⟩`** at the pair `(U, J(U))` on a Dirichlet domain, where `G₁` and the inverse of the
layer kernel exist, the Landau gauge identities hold, and `QH₁μ = μ`. -/
theorem firstForm_eq_gamma (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω))
      (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hRD : ∀ ν : LBond S → Mat, SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
      (Ds1L (aC S) U (dirichletH1 hG Ω U (current (aC S) hG U) ν)) = 0)
    (μ : LBond S → Mat)
    (hQH : ∀ c, Qseq S (fun _ => True) logM U (dirichletH1 hG Ω U (current (aC S) hG U) μ) c = μ c) :
    pairLB S N μ (((retainedLayerInverseL hG Ω U (dirichletG1 hG Ω U (current (aC S) hG U)) -
        mulW (fun c : LBond S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)) : Module.End ℂ (LBond S → Mat)) μ) =
      pairForm1 (aC S) (dirichletH1 hG Ω U (current (aC S) hG U) μ)
        (GammaOp hG Ω U (dirichletH1 hG Ω U (current (aC S) hG U) μ)) := by
  set J := current (aC S) hG U
  set H := dirichletH1 hG Ω U J μ
  have h1 := unit_first_term hG S Ω U J hK hL μ
  have hR := hRD μ
  have hΓ := Gamma_eq (Ω := Ω) hG U J H
  -- the constraint term
  have hQ : pairForm1 (aC S) H (constraintOp S (fun _ => True) logM U ((1 : ℝ) : ℂ) H) =
      pairLB S N μ (mulW (fun c : LBond S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ) := by
    rw [pairForm1_symm, constraintOp_form]
    have hQH' : Qseq S (fun _ => True) logM U H = μ := funext hQH
    rw [hQH']
    simp only [pairLB, CriticalConcrete.pairF, wpair, LinearMap.mk₂_apply, mulW, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Complex.ofReal_one, one_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : ((c.ac : ℝ) : ℂ) ≠ 0 := by have := LBond.ac_pos c; exact_mod_cast this.ne'
    rw [mul_smul_comm, ntr_smul]
    field_simp
    push_cast
    ring
  unfold GammaOp
  rw [hΓ, map_sub, map_sub, LinearMap.sub_apply, map_sub, h1, hR, map_zero, map_zero, sub_zero, hQ]

end RetainedUnit
end CoreLean
