module

public import CoreLean.PropagatorsCorScalarWeighted

@[expose] public section

/-! Weighted value and first-derivative estimates for the retained vector inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)
-- Use the same weighted block sum for each output component, with or without a derivative.
/-- The retained physical vector Green operator gains two orders in
its values and one order in either signed first derivative. -/
theorem retained_vector_plain_weighted_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β σ c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hσ : |σ| ≤ 4) (hB₀ : 0 ≤ B₀) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (F : Forms) (hM : 0 ≤ M)
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] →
      weight[ρ,p,base] * ‖F i z‖ ≤ spacing[p] ^ σ * M) (i : Fin 4) :
    weight[ρ,y,base] * ‖Green[hG,V,ΩD] F i x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ + 2) * M ∧
    ∀ b κ, weight[ρ,y,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ (Green[hG,V,ΩD] F) i x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ + 1) * M := by
  constructor
  · let T : Forms →ₗ[ℂ] (Fine → Mat) := LinearMap.proj i ∘ₗ Green[hG,V,ΩD]
    change weight[ρ,y,base] * ‖T F x‖ ≤ _
    refine retained_pointwise_weighted_of_blocks_for (S := S) (ι := Fin 4)
      (q := 2) (C := B₀) (fun _ : Mat => True) trivial T y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ F (fun _ _ => trivial) hWeight
    intro p J A hA _ hSupp hNorm
    have h := (hP.pointwise y p x hx true i 0 J A hA hNorm hSupp).1
    refine h.trans_eq ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  · intro b κ
    let T : Forms →ₗ[ℂ] (Fine → Mat) :=
      LinearMap.proj i ∘ₗ vectorSignedDiff b (a₀ : ℂ) V κ ∘ₗ Green[hG,V,ΩD]
    change weight[ρ,y,base] * ‖T F x‖ ≤ _
    refine retained_pointwise_weighted_of_blocks_for (S := S) (ι := Fin 4)
      (q := 1) (C := B₀) (fun _ : Mat => True) trivial T y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ F (fun _ _ => trivial) hWeight
    intro p J A hA _ hSupp hNorm
    have h := (hP.pointwise y p x hx b i κ J A hA hNorm hSupp).2.1
    refine h.trans_eq ?_
    rw [Real.rpow_one]
    ring

end

end CoreLean.WalkLocal
