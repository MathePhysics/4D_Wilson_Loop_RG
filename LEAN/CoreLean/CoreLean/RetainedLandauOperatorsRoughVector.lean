import CoreLean.PropagatorsCorScalarWeighted
import CoreLean.RetainedLandauDivergenceBounds

/-! The uncorrected vector Green response to a rough divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
-- The scalar block-summation lemma applies to each component of the vector response.
/-- A bounded tensor gives the weighted cutoff Hölder value of its
vector Green divergence response without any input derivative estimate. -/
theorem retained_landau_rough_vector_weighted_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β σ c M Z₀ Zβ : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (J : Tensor) (hM : 0 ≤ M) (hJ : ∀ ν i z, J ν i z ∈ G.lieC)
    (hWeight : ∀ p : Bp S, ∀ ν i z, z ∈ block[p] → wt[ρ,p,base] * ‖J ν i z‖ ≤ spacing[p]^σ * M)
    (b : Bool) (i : Fin 4) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    ScalarCutoffHolderBound U V y β
      (fun x => (ζ x : ℂ) • F (physicalVectorDivergence b (aC S) V J) i x)
      ((S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c * spacing[y] ^ (σ + 1) * M / wt[ρ,y,base]) := by
  intro F
  let R : (Fin 4 × Fin 4 → Form) →ₗ[ℂ] Tensor :=
    LinearMap.pi fun j => LinearMap.pi fun k => LinearMap.proj (j, k)
  let T : (Fin 4 × Fin 4 → Form) →ₗ[ℂ] Form :=
    LinearMap.proj i ∘ₗ F ∘ₗ physicalVectorDivergenceL b (aC S) V ∘ₗ R
  have hEval (f : Fin 4 × Fin 4 → Form) : T f = F (physicalVectorDivergence b (aC S) V (R f)) i := by
    simp only [T, LinearMap.comp_apply, LinearMap.proj_apply, physicalVectorDivergenceL_apply]
  let J₀ : Fin 4 × Fin 4 → Form := fun p => J p.1 p.2
  have hJ₀ : R J₀ = J := rfl
  rw [← hJ₀, ← hEval J₀]
  refine weighted_scalar_cutoff_holder_of_blocks (ι := Fin 4 × Fin 4) hG T y base ζ
    (q := 1) (C := Bβ * (Z₀ + Zβ)) hr hρ hρr hScale hσ hSum
    (mul_nonneg hBβ (add_nonneg hZ₀ hZβ)) hM ?_ (fun p => J p.1 p.2)
    (fun p z => hJ p.1 p.2 z) (fun p q z hz => hWeight p q.1 q.2 z hz)
  intro p f A hA _ hSupp hNorm
  have hs (j k : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : R f j k z = 0 :=
    hSupp (j,k) z hz
  have hn (j k : Fin 4) (z : Fine) : ‖R f j k z‖ ≤ A := hNorm (j,k) z
  have hh := (hP.sourceHolder y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ false b i 0 (R f) A hA hs hn).1
  have he :
      (Bβ * Real.exp (-(r * dB S y p))) * (spacing[y] * ((Z₀ + Zβ) * A)) =
        (Bβ * (Z₀ + Zβ)) * spacing[y] ^ (1 : ℝ) * Real.exp (-(r * dB S y p)) * A := by
    rw [Real.rpow_one]
    ring
  rw [hEval, ← he]
  exact hh

end

end CoreLean.WalkLocal
