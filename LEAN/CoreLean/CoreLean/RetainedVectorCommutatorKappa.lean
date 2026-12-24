module

public import CoreLean.RetainedVectorCommutatorCurvature
public import CoreLean.RetainedDivergenceSourcesLadder
public import CoreLean.WalkVecKSite

@[expose] public section

/-! The plaquette term in the two-difference remainder. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete LatticePaths Transports WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

set_option maxHeartbeats 1000000 in
-- Both products are the paths around the same unit square.
/-- For the forward-backward product the transport difference is the
single move in the checked plaquette ladder. -/
theorem retained_vector_commutator_kappa [NeZero N]
    (U : Config N (SequenceAverages.N0 S)) (R : Set Fine)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hP : PlaqBound U R δ)
    (hT : ∀ γ : List Bnd, (∀ b ∈ γ, b.site ∈ R ∧ b.plus ∈ R) →
      γ.length ≤ 3 → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ 2 * ‖Z‖)
    (μ ν : Fin 4) (x : Fine) (f : Scalars)
    (hx : x ∈ R) (h₁ : x - unit _ ν ∈ R) (h₂ : x + unit _ μ ∈ R)
    (h₃ : x - unit _ ν + unit _ μ ∈ R) :
    ‖kappa (aC S) (sFw U μ) (sBw U ν) f x‖ ≤
      (a0 S)⁻¹ * (16 * δ * ‖f (x + unit _ μ - unit _ ν)‖) := by
  let b : Bnd := ⟨x, ν, false⟩
  let y := x - unit _ ν
  let y' := x + unit _ μ - unit _ ν
  have hy : y + unit _ μ = y' := by
    dsimp only [y, y']
    abel
  have hLad : LadderIn R (unit _ μ) [b] := by
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨hx, h₁, h₂, h₃⟩
  have hPath : IsPath x [b] := ⟨rfl, trivial⟩
  have hL := retained_shift_ladder_bound U hδ₀ hδ hP hT μ [b] x hPath hLad (by norm_num) (f y')
  have hA : ‖Ad (U μ x * (U ν y')⁻¹) (f y') -
      Ad ((U ν y)⁻¹ * U μ y) (f y')‖ ≤ 16 * δ * ‖f y'‖ := by
    simpa only [List.map_cons, List.map_nil, Config.hol, List.prod_cons, List.prod_nil,
      mul_one, b, endpt, Bond.plus, Bond.shift, Config.val, Bool.false_eq_true, ite_false,
      y, y', List.length_singleton, Nat.cast_one] using hL
  change ‖(aC S)⁻¹ •
    (Ad (U μ x) (Ad (U ν y')⁻¹ (f y')) -
     Ad (U ν y)⁻¹ (Ad (U μ y) (f (y + unit _ μ))))‖ ≤ _
  rw [hy, ← Ad_mul, ← Ad_mul, norm_smul, norm_inv, aC, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos S).le]
  exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr (a0_pos S).le)

/-- Interchanging the two signed shifts negates their commutator. -/
theorem retained_vector_kappa_swap (U : Config N (SequenceAverages.N0 S))
    (μ ν : Fin 4) (x : Fine) (f : Scalars) :
    kappa (aC S) (sBw U ν) (sFw U μ) f x = -kappa (aC S) (sFw U μ) (sBw U ν) f x := by
  simp only [kappa, Pi.smul_apply, Pi.sub_apply, ← smul_neg, neg_sub]

end

end CoreLean.WalkLocal
