module

public import CoreLean.RetainedVectorCommutatorKappa
public import CoreLean.WalkVecDiv

@[expose] public section

/-! Quantitative two-difference remainder in the vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete LatticePaths Transports WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

omit [NeZero N] in
private theorem retained_vector_cutoff_dF (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (h : Fine → ℝ) (x : Fine) :
    dF (aC S) (sD b U κ).σ (fun z => (h z : ℂ)) x = walkCubeCutoffDifference b κ h x := by
  cases b <;> rfl

omit [NeZero N] in
private theorem retained_vector_cutoff_dF₂_bound (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (x : Fine) (b₁ b₂ : Bool) (κ₁ κ₂ : Fin 4) {M : ℝ}
    (hM : |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x| ≤
      (a0 S)^2 * M) :
    ‖dF (aC S) (sD b₂ U κ₂).σ (dF (aC S) (sD b₁ U κ₁).σ (fun z => (h z : ℂ))) x‖ ≤ M := by
  have hEq : dF (aC S) (sD b₂ U κ₂).σ (dF (aC S) (sD b₁ U κ₁).σ (fun z => (h z : ℂ))) x =
      ((aC S)^2)⁻¹ *
        ((h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x : ℝ) : ℂ) := by
    simp only [WalkCommutators.dF, sD_σ]
    rw [add_right_comm x (sh b₂ κ₂) (sh b₁ κ₁), ← inv_pow]
    push_cast
    ring
  rw [hEq, norm_mul, norm_inv, norm_pow, aC, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos S).le, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ ((a0 S)^2)⁻¹)).trans_eq (by
    field_simp [(a0_pos S).ne'])

omit [NeZero N] in
private theorem retained_vector_shiftW (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (x : Fine) : (sD b U κ).W x = U.val ⟨x, κ, b⟩ := by
  cases b <;> rfl

set_option maxHeartbeats 1500000 in
-- The lattice ladder gives the curvature term for both orders of the shifts.
/-- Each mixed product remainder costs at most the quantitative scalar
second-difference term plus one local plaquette term. -/
theorem retained_vector_restPart_bound (U : Config N (SequenceAverages.N0 S))
    (R : Set Fine) (h : Fine → ℝ) (f : Scalars) (x : Fine) (μ ν : Fin 4)
    {m a_j a_n s M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hj : a0 S ≤ a_j)
    (hn : 0 < a_n) (hScale : a_n ≤ S.L * a_j) (hSize : a_n ≤ s)
    (hP : PlaqBound U R (1 / 16 * (a0 S / a_j)^2))
    (hT : ∀ γ : List Bnd, γ.length ≤ 3 → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ 2 * ‖Z‖)
    (hx : x ∈ R) (h₁ : x - unit _ ν ∈ R) (h₂ : x + unit _ μ ∈ R)
    (h₃ : x - unit _ ν + unit _ μ ∈ R) (hf : ∀ z, ‖f z‖ ≤ M)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m)
    (hSecond : ∀ (b₁ : Bool) κ₁ (b₂ : Bool) κ₂,
      |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x| ≤
        (a0 S)^2 * (m / s)) :
    let hf := fun z => (h z : ℂ)
    ‖restPart (aC S) (sFw U μ) (sBw U ν) hf f x‖ ≤ (4 + S.L) * m * a_n⁻¹ * M ∧
    ‖restPart (aC S) (sBw U ν) (sFw U μ) hf f x‖ ≤ (4 + S.L) * m * a_n⁻¹ * M := by
  intro hf'
  let δ := 1 / 16 * (a0 S / a_j)^2
  let L : ℝ := S.L
  let m₂ := m / s
  let K := L * a_n⁻¹ * M
  have ha := a0_pos S
  have h_j := ha.trans_le hj
  have hr : a0 S / a_j ≤ 1 := (div_le_one h_j).mpr hj
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 / 2 := by
    have h0 := div_nonneg ha.le h_j.le
    dsimp only [δ]
    nlinarith only [h0, hr, mul_nonneg h0 (show 0 ≤ 1 - a0 S / a_j by linarith)]
  have hK₁ := retained_vector_commutator_kappa U R hδ₀ hδ₁ hP
    (fun γ _ hγ Z => hT γ hγ Z) μ ν x f hx h₁ h₂ h₃
  have hInv : a_j⁻¹ ≤ L * a_n⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ h_j hn, one_mul]
    exact hScale
  have hK : ‖kappa (aC S) (sFw U μ) (sBw U ν) f x‖ ≤ K := by
    refine hK₁.trans ?_
    calc
      _ ≤ (a0 S)⁻¹ * (16 * δ * M) := by
        gcongr
        exact hf _
      _ = (a0 S / a_j) * (a_j⁻¹ * M) := by dsimp only [δ]; field_simp [ha.ne', h_j.ne']
      _ ≤ 1 * (a_j⁻¹ * M) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ K := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hInv hM
  have hK' : ‖kappa (aC S) (sBw U ν) (sFw U μ) f x‖ ≤ K := by
    rwa [retained_vector_kappa_swap, norm_neg]
  have hW (b : Bool) (κ : Fin 4) (z : Fine) (Z : Mat) :
      ‖Ad ((sD b U κ).W z) Z‖ ≤ 2 * ‖Z‖ := by
    have h := hT [⟨z, κ, b⟩] (by norm_num) Z
    simpa [retained_vector_shiftW, Config.hol] using h
  have hRow (b₁ b₂ : Bool) (κ₁ κ₂ : Fin 4)
      (hKRow : ‖kappa (aC S) (sD b₁ U κ₁) (sD b₂ U κ₂) f x‖ ≤ K) :
      ‖restPart (aC S) (sD b₁ U κ₁) (sD b₂ U κ₂) hf' f x‖ ≤ (4 + S.L) * m * a_n⁻¹ * M := by
    have hBound := norm_restPart_le (aC S) (sD b₁ U κ₁) (sD b₂ U κ₂) hf' f x
      (m := m) (m₂ := m₂) (M := M) (Kκ := K)
      (retained_vector_cutoff_dF₂_bound U h x b₁ b₂ κ₁ κ₂ (hSecond b₁ κ₁ b₂ κ₂))
      (by rw [show hf' = _ from rfl, retained_vector_cutoff_dF]; exact hFirst b₁ κ₁ x)
      (hW b₂ κ₂ x) (hW b₁ κ₁ _) (hf _) hKRow
    have hm₂' : m₂ ≤ m * a_n⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hm hn hSize
    refine hBound.trans ?_
    have h := mul_le_mul_of_nonneg_right hm₂' (by positivity : 0 ≤ 4 * M)
    change 4 * m₂ * M + m * K ≤ (4 + L) * m * a_n⁻¹ * M
    dsimp only [K]
    linarith only [h]
  exact ⟨hRow true false μ ν hK, hRow false true ν μ hK'⟩

end

end CoreLean.WalkLocal
