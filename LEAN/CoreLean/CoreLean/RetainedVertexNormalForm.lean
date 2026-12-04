import CoreLean.RetainedVertexIdentity

/-! Local formulas after expanding the differences of the source factors. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "a" => aC S

private theorem ad_backward_forward (V : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (v : Scalars) (x : Fine) :
    Ad (V μ x) (Dbw a V μ v (x + unit _ μ)) = -Dfw a V μ v x := by
  rw [Dbw_eq_neg_Ad, add_sub_cancel_right, Ad_neg, ← Ad_mul, mul_inv_cancel, Ad_one]

private theorem vertex_aDfw (V : Config N (SequenceAverages.N0 S)) (i : Fin 4) (f : Scalars) (x : Fine) :
    a • Dfw a V i f x = Ad (V i x) (f (x + unit _ i)) - f x := by
  simp only [Dfw, smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]

private theorem vertex_aDbw (V : Config N (SequenceAverages.N0 S)) (i : Fin 4) (f : Scalars) (x : Fine) :
    a • Dbw a V i f x = Ad (V i (x - unit _ i))⁻¹ (f (x - unit _ i)) - f x := by
  simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]

private theorem DfwY (V : Config N (SequenceAverages.N0 S))
    (A : Forms) (lam : Scalars) (i j : Fin 4) (x : Fine) :
    Dfw a V j (Yv a A lam i) x =
      I • (Ad (V j x) (A i (x + unit _ j)) - A i x + Dfw a V j lam x) := by
  change Dfw a V j ((fun y => (I * a) • A i y) + (fun y => I • lam y)) x = _
  rw [show (fun y => (I * a) • A i y) + (fun y => I • lam y) =
    (fun y => (I * a) • A i y + I • lam y) from rfl, Dfw_add'', Dfw_smul', Dfw_smul',
    mul_smul, vertex_aDfw, ← smul_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Recombine the two products of the differentiated scalar coefficient.
/-- The term of the potential in the gradient coefficient. -/
theorem retained_vertex_kpsi (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (lam ψ : Scalars) (i : Fin 4) (x : Fine) :
    kpsi a V A lam ψ i x = I • (brk (ψ x) (A i x) +
      brk (Ad (V i x) (ψ (x + unit _ i))) (A i x)) := by
  let U := V i x
  let y := x + unit _ i
  let X := Xv a V A lam i
  let Y := Yv a A lam i
  have hX : Ad U (a • Dbw a V i X y) = X x - Ad U (X y) := by
    rw [Ad_smul, show Ad U (Dbw a V i X y) = -Dfw a V i X x from ad_backward_forward V i X x,
      smul_neg, vertex_aDfw, neg_sub]
  have hY : Ad U (Dbw a V i Y y) = -Dfw a V i Y x := ad_backward_forward V i Y x
  change -Ad U (brk (X y) (ψ y)) + -Ad U (brk (a • Dbw a V i X y) (ψ y)) +
    (Ad U (brk (I • A i y) (ψ y)) - brk (I • A i x) (ψ x)) +
    brk (Dbw a V i Y x) (ψ x) + (Ad U (brk (Dbw a V i Y y) (ψ y)) -
      brk (Dbw a V i Y x) (ψ x)) = _
  rw [Ad_brk, Ad_brk, Ad_brk, Ad_brk, hX, hY]
  simp only [U, y, X, Y, Xv, DfwY, Ad_smul, brk_sub_left, brk_add_left,
    brk_smul_left, brk_smul_right, brk, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, smul_add, mul_smul]
  module

set_option maxRecDepth 4096 in
/-- The first-index tensor term uses the transported field at the forward endpoint. -/
theorem retained_vertex_kK1 (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (lam : Scalars) (K : TwoForms) (i : Fin 4) (x : Fine) :
    kK1 a V A lam K i x = ∑ j, if i ≠ j then
      brk (Ad (V i x) (Xv a V A lam j (x + unit _ i))) (K i j x) else 0 := by
  unfold kK1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [vertex_aDfw, brk_sub_left]
    abel
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
-- Remove the two copies of the same derivative at the output site.
/-- The second-index tensor term after subtracting its two equal local pieces. -/
theorem retained_vertex_kK2 (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (lam : Scalars) (K : TwoForms) (i : Fin 4) (x : Fine) :
    kK2 a V A lam K i x = ∑ j, if j ≠ i then
      let y := x - unit _ j
      let W := (V j y)⁻¹
      I • (brk (A i x) (Ad W (K j i y)) +
        brk (Ad W (Dfw a V j lam y)) (Ad W (K j i y)) - brk (A i x) (K j i x)) else 0 := by
  unfold kK2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · let y := x - unit _ j
    let U := V j y
    let W := U⁻¹
    have hy : y + unit _ j = x := sub_add_cancel _ _
    have hW : Ad W (Ad U (A i x)) = A i x := by
      rw [← Ad_mul]; simp [W]
    change brk (Dfw a V j (Yv a A lam i) x) (K j i x) +
      (Ad W (brk (I • A i y) (K j i y)) - brk (I • A i x) (K j i x)) +
      (Ad W (brk (Dfw a V j (Yv a A lam i) y) (K j i y)) -
        brk (Dfw a V j (Yv a A lam i) x) (K j i x)) = _
    rw [Ad_brk, Ad_brk, DfwY V A lam i j y, hy]
    change _ = I • (brk (A i x) (Ad W (K j i y)) +
      brk (Ad W (Dfw a V j lam y)) (Ad W (K j i y)) - brk (A i x) (K j i x))
    simp only [Ad_smul, Ad_add, Ad_sub, ← show U = V j y from rfl, hW, brk_smul_left,
      brk_add_left, brk_sub_left, smul_add, smul_sub]
    abel
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4100000 in
-- Expand the two source differences and combine the terms with the same source.
/-- The local vector coefficient as transports of single source values. -/
theorem retained_vertex_mTilde (V : Config N (SequenceAverages.N0 S)) (K : TwoForms)
    (ψ : Scalars) (p : Forms) (lam : Scalars) (i : Fin 4) (x : Fine) :
    mTilde a V K ψ p (landauDivergenceCurrent V K ψ p) lam i x =
      I • (brk (p i x) (lam x) + brk (p i x) (Ad (V i x) (lam (x + unit _ i))) +
        (∑ j, if j ≠ i then
          let y := x - unit _ j
          let W := (V j y)⁻¹
          (2 : ℂ) • brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y)) +
            brk (Ad W (K j i y)) (Dfw a V i lam x) - brk (K j i x) (Dfw a V i lam x)
          else 0) -
        brk (Ad (V i x) (ψ (x + unit _ i))) (Dfw a V i lam x) -
        brk (ψ x) (Dfw a V i lam x)) := by
  let dlam := Dfw a V i lam x
  have hK (j : Fin 4) : brk (K j i x) (Dbw a V j lam x) +
      a • brk (Dbw a V j (K j i) x) (Dbw a V j lam x) =
      -brk (Ad (V j (x - unit _ j))⁻¹ (K j i (x - unit _ j)))
        (Ad (V j (x - unit _ j))⁻¹ (Dfw a V j lam (x - unit _ j))) := by
    rw [← brk_smul_left, vertex_aDbw, Dbw_eq_neg_Ad]
    simp only [brk_sub_left, brk, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hψ : brk (ψ x) dlam + a • brk (Dfw a V i ψ x) dlam =
      brk (Ad (V i x) (ψ (x + unit _ i))) dlam := by
    rw [← brk_smul_left, vertex_aDfw, brk_sub_left]
    abel
  have hJ : a • landauDivergenceCurrent V K ψ p i x =
      (∑ j, if j ≠ i then Ad (V j (x - unit _ j))⁻¹ (K j i (x - unit _ j)) - K j i x else 0) +
        (Ad (V i x) (ψ (x + unit _ i)) - ψ x) + a • p i x := by
    simp only [landauDivergenceCurrent, Ds2, D0, Pi.add_apply, smul_add, vertex_aDfw, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact vertex_aDbw V j (K j i) x
    · exact smul_zero _
  have hShift : brk (p i x) (a • dlam) =
      brk (p i x) (Ad (V i x) (lam (x + unit _ i))) - brk (p i x) (lam x) := by
    rw [show a • dlam = _ from vertex_aDfw V i lam x, brk_sub_right]
  have hAntisymm (A B : Mat) : brk A B = -brk B A := by unfold brk; abel
  have hTerm : -((I * a) • brk dlam (landauDivergenceCurrent V K ψ p i x)) =
      I • brk (a • landauDivergenceCurrent V K ψ p i x) dlam := by
    simp only [hAntisymm dlam, smul_neg, neg_neg, brk_smul_left, smul_smul]
  have hScale : brk (a • p i x) dlam = brk (p i x) (a • dlam) := by
    rw [brk_smul_left, brk_smul_right]
  unfold mTilde
  change (2 * I) • brk (p i x) (lam x) -
    (2 * I) • (∑ j, if j ≠ i then brk (K j i x) (Dbw a V j lam x) +
      a • brk (Dbw a V j (K j i) x) (Dbw a V j lam x) else 0) -
    (2 * I) • (brk (ψ x) dlam + a • brk (Dfw a V i ψ x) dlam) -
      (I * a) • brk dlam (landauDivergenceCurrent V K ψ p i x) = _
  rw [hψ, sub_eq_add_neg, hTerm, hJ, brk_add_left, brk_add_left, brk_sub_left, hScale, hShift]
  have hSum (s : Fin 4 → Mat) (Z : Mat) : brk (∑ j, s j) Z = ∑ j, brk (s j) Z :=
    brk_sum_left' Finset.univ s Z
  rw [hSum]
  simp only [hK]
  let t (j : Fin 4) := Ad (V j (x - unit _ j))⁻¹ (K j i (x - unit _ j))
  let v (j : Fin 4) := Ad (V j (x - unit _ j))⁻¹ (Dfw a V j lam (x - unit _ j))
  let F := ∑ j, if j ≠ i then -brk (t j) (v j) else 0
  let Q := ∑ j, brk (if j ≠ i then t j - K j i x else 0) dlam
  let W := ∑ j, if j ≠ i then (2 : ℂ) • brk (t j) (v j) + brk (t j) dlam - brk (K j i x) dlam else 0
  have hJoin : -((2 * I) • F) + I • Q = I • W := by
    dsimp only [F, Q, W]
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [brk_sub_left]
      module
    · simp [brk]
  change (2 * I) • brk (p i x) (lam x) - (2 * I) • F -
    (2 * I) • brk (Ad (V i x) (ψ (x + unit _ i))) dlam +
    I • ((Q + (brk (Ad (V i x) (ψ (x + unit _ i))) dlam - brk (ψ x) dlam)) +
      (brk (p i x) (Ad (V i x) (lam (x + unit _ i))) - brk (p i x) (lam x))) =
    I • (brk (p i x) (lam x) + brk (p i x) (Ad (V i x) (lam (x + unit _ i))) + W -
      brk (Ad (V i x) (ψ (x + unit _ i))) dlam - brk (ψ x) dlam)
  conv_rhs => rw [smul_sub, smul_sub, smul_add, ← hJoin]
  module

end

end CoreLean.WalkLocal
