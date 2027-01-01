module

public import CoreLean.MovedPlaquette
public import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.RelativeAverageG

/-!
# The curl of a field from the plaquettes of the moved configuration

Let `W = e^{iηA}U`. Core `cor:moved-plaquette` bounds `W(∂p) - U(∂p)` by the covariant differences
of `A`. This file has the converse for the curl: if `W(∂p) - U(∂p)` is small, `U(∂p)` is close to
`1` and `A` is small on the four bonds, then `D_U A` is small at `p`. All hypotheses are on the four
bonds of one plaquette.

## Main statements

* `CoreLean.sq_mul_norm_D1_le_of_plaq_expMul_sub`: `a²‖(D_U A)(p)‖ ≤ √N δ' + 16ρ² + 4√N δρ` if
  `|W(∂p) - U(∂p)| ≤ δ' (η/a)²` and `|U(∂p) - 1| ≤ δ (η/a)²`.
* `CoreLean.sq_mul_norm_D1_le_of_plaq_expMul`: the case of two plaquettes within `δ (η/a)²` of `1`.

## References

* Core, `cor:moved-plaquette`, `eq:moved-plaquette`, `def:current`, `lem:current-plaquettes`.
* Supplement, `prop:two-run-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa RegularAverages MovedPlaquette

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {U : Config N n} {A : Form1 N n}
  {μ ν : Fin 4} {x : Site n} {η a δ ρ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The product of the four exponentials at a plaquette** (Core, `eq:moved-plaquette`): up to the
square of the size of `A`, its difference from `1` is the curl of `A` and a term with
`1 - Ad_{U(∂p)}`. -/
private theorem exists_plaq_expMul_eq (hη : 0 < η) (h₁ : U μ x ∈ G.carrier) (h₄ : U ν x ∈ G.carrier)
    (hP : plaq U μ ν x ∈ G.carrier) {r : ℝ} (hr : 4 * r ≤ 1) (hA₁ : η * ‖A μ x‖ ≤ r)
    (hA₂ : η * ‖A ν (x + unit n μ)‖ ≤ r) (hA₃ : η * ‖A μ (x + unit n ν)‖ ≤ r)
    (hA₄ : η * ‖A ν x‖ ≤ r) :
    ∃ E Z : Mat, ((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) = E * (plaq U μ ν x : GLN) ∧
      η * ‖Z‖ ≤ 2 * r ∧
      ‖E - 1 - Complex.I • ((η : ℂ) • ((η : ℂ) • D1 (η : ℂ) U A μ ν x +
        (Z - Ad (plaq U μ ν x) Z)))‖ ≤ (4 * r) ^ 2 := by
  set P := plaq U μ ν x with hPd
  have hmove : expMul (η : ℂ) A U = move U A η := by
    funext κ z
    simp only [expMul, move, smul_smul]
  refine ⟨([Complex.I • ((η : ℂ) • A μ x), Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
      -(Complex.I • ((η : ℂ) • Ad (P * U ν x) (A μ (x + unit n ν)))),
      -(Complex.I • ((η : ℂ) • Ad P (A ν x)))].map NormedSpace.exp).prod,
    Ad (U ν x) (A μ (x + unit n ν)) + A ν x, ?_, ?_, ?_⟩
  · rw [hmove, moved_identity]
    simp only [Units.val_mul, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Matrix.mul_assoc]
    rfl
  · have h := norm_add_le (Ad (U ν x) (A μ (x + unit n ν))) (A ν x)
    rw [GaugeGroup.opNorm_Ad h₄] at h
    nlinarith
  · have hsum : (([Complex.I • ((η : ℂ) • A μ x),
        Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
        -(Complex.I • ((η : ℂ) • Ad (P * U ν x) (A μ (x + unit n ν)))),
        -(Complex.I • ((η : ℂ) • Ad P (A ν x)))] : List Mat).map norm).sum ≤ 4 * r := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg,
        norm_I_eta η hη.le, GaugeGroup.opNorm_Ad h₁, GaugeGroup.opNorm_Ad hP,
        GaugeGroup.opNorm_Ad (G.carrier.mul_mem hP h₄)]
      linarith
    have h := sum_identity U A hη.ne' μ ν x
    rw [show Dcov U A η μ ν x - Dcov U A η ν μ x = D1 (η : ℂ) U A μ ν x from rfl] at h
    rw [← h]
    have hE := (prod_exp_small _ hsum hr).1
    simp only [List.sum_cons, List.sum_nil, add_zero] at hE
    convert hE using 3
    simp only [smul_sub, smul_add]
    abel

omit [NeZero N] in
/-- **The curl of a field from the plaquettes** (the converse of Core `cor:moved-plaquette`, for
Supplement `prop:two-run-gradients`): if the plaquettes at `p` of `W = e^{iηA}U` and of `U` differ
by at most `δ' (η/a)²`, the second is within `δ (η/a)²` of `1`, and `a‖A‖ ≤ ρ ≤ 1/4` on the four
bonds of `p`, then `a²‖(D_U A)(p)‖ ≤ √N δ' + 16ρ² + 4√N δρ`. The configuration `U` has values in `G`
on these bonds. -/
theorem sq_mul_norm_D1_le_of_plaq_expMul_sub {δ' : ℝ} (hη : 0 < η) (ha : η ≤ a) (hδ : 0 ≤ δ)
    (hρ : ρ ≤ 1 / 4)
    (h₁ : U μ x ∈ G.carrier) (h₂ : U ν (x + unit n μ) ∈ G.carrier)
    (h₃ : U μ (x + unit n ν) ∈ G.carrier) (h₄ : U ν x ∈ G.carrier)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ δ * (η / a) ^ 2)
    (hW : hs (((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) ≤
      δ' * (η / a) ^ 2)
    (hA₁ : a * ‖A μ x‖ ≤ ρ) (hA₂ : a * ‖A ν (x + unit n μ)‖ ≤ ρ)
    (hA₃ : a * ‖A μ (x + unit n ν)‖ ≤ ρ) (hA₄ : a * ‖A ν x‖ ≤ ρ) :
    a ^ 2 * ‖D1 (η : ℂ) U A μ ν x‖ ≤
      Real.sqrt N * δ' + 16 * ρ ^ 2 + 4 * (Real.sqrt N * δ) * ρ := by
  have ha₀ := hη.trans_le ha
  have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ a * ‖A μ x‖).trans hA₁
  have ht : η / a ≤ 1 := (div_le_one ha₀).2 ha
  have ht₀ : 0 < η / a := div_pos hη ha₀
  have hPG := plaq_mem_carrier_of_bonds h₁ h₂ h₃ h₄
  have hr {Y : Mat} (hY : a * ‖Y‖ ≤ ρ) : η * ‖Y‖ ≤ η / a * ρ :=
    calc η * ‖Y‖ = η / a * (a * ‖Y‖) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨E, Z, hE, hZ, hEZ⟩ := exists_plaq_expMul_eq hη h₁ h₄ hPG (A := A)
    (by nlinarith) (hr hA₁) (hr hA₂) (hr hA₃) (hr hA₄)
  set P := plaq U μ ν x
  set D := D1 (η : ℂ) U A μ ν x
  set t := η / a
  have hN := Real.sqrt_nonneg N
  have hop {Q : Mat} {δ : ℝ} (hQ : hs Q ≤ δ * t ^ 2) : ‖Q‖ ≤ Real.sqrt N * δ * t ^ 2 := by
    rw [mul_assoc]
    exact (opNorm_le_sqrt_mul_hs _).trans (by gcongr)
  have hE₁ : ‖E - 1‖ ≤ Real.sqrt N * δ' * t ^ 2 := by
    rw [← CStarRing.norm_mul_mem_unitary (E - 1) (G.unitary _ hPG), sub_mul, one_mul, ← hE]
    exact hop hW
  have hZP : η * ‖Z - Ad P Z‖ ≤ 2 * (Real.sqrt N * δ * t ^ 2) * (2 * (t * ρ)) :=
    calc η * ‖Z - Ad P Z‖ ≤ η * (2 * ‖(P : Mat) - 1‖ * ‖Z‖) := by
          gcongr
          exact norm_sub_Ad_le G hPG Z
      _ = 2 * ‖(P : Mat) - 1‖ * (η * ‖Z‖) := by ring
      _ ≤ _ := by
        gcongr
        exact hop hP
  have hD : η * (η * ‖D‖) ≤ (4 * (t * ρ)) ^ 2 + Real.sqrt N * δ' * t ^ 2 +
      2 * (Real.sqrt N * δ * t ^ 2) * (2 * (t * ρ)) := by
    have e : Complex.I • ((η : ℂ) • ((η : ℂ) • D)) = -(E - 1 - Complex.I • ((η : ℂ) •
        ((η : ℂ) • D + (Z - Ad P Z)))) + (E - 1) - Complex.I • ((η : ℂ) • (Z - Ad P Z)) := by
      simp only [smul_add]
      abel
    have h := congrArg norm e
    rw [norm_I_eta η hη.le, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le] at h
    rw [h]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hE₁)) ?_)
    · rwa [norm_neg]
    · rwa [norm_I_eta η hη.le]
  have hD' : t ^ 2 * (a ^ 2 * ‖D‖) = η * (η * ‖D‖) := by
    simp only [t]
    field_simp
  refine le_of_mul_le_mul_left (hD'.trans_le (hD.trans ?_)) (pow_pos ht₀ 2)
  have h : t * (Real.sqrt N * δ * ρ) ≤ Real.sqrt N * δ * ρ :=
    mul_le_of_le_one_left (by positivity) ht
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

omit [NeZero N] in
/-- **The curl of a field from two small plaquettes**: `sq_mul_norm_D1_le_of_plaq_expMul_sub` for
plaquettes of `U` and of `e^{iηA}U` which are both within `δ (η/a)²` of `1`. -/
theorem sq_mul_norm_D1_le_of_plaq_expMul (hη : 0 < η) (ha : η ≤ a) (hδ : 0 ≤ δ) (hρ : ρ ≤ 1 / 4)
    (h₁ : U μ x ∈ G.carrier) (h₂ : U ν (x + unit n μ) ∈ G.carrier)
    (h₃ : U μ (x + unit n ν) ∈ G.carrier) (h₄ : U ν x ∈ G.carrier)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ δ * (η / a) ^ 2)
    (hW : hs (((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - 1) ≤ δ * (η / a) ^ 2)
    (hA₁ : a * ‖A μ x‖ ≤ ρ) (hA₂ : a * ‖A ν (x + unit n μ)‖ ≤ ρ)
    (hA₃ : a * ‖A μ (x + unit n ν)‖ ≤ ρ) (hA₄ : a * ‖A ν x‖ ≤ ρ) :
    a ^ 2 * ‖D1 (η : ℂ) U A μ ν x‖ ≤
      2 * Real.sqrt N * δ + 16 * ρ ^ 2 + 4 * (Real.sqrt N * δ) * ρ := by
  refine (sq_mul_norm_D1_le_of_plaq_expMul_sub (δ' := 2 * δ) hη ha hδ hρ h₁ h₂ h₃ h₄ hP ?_ hA₁ hA₂
    hA₃ hA₄).trans_eq (by ring)
  rw [← sub_sub_sub_cancel_right _ _ (1 : Mat), two_mul, add_mul]
  exact (hs_sub_le' _ _).trans (add_le_add hW hP)

end CoreLean
