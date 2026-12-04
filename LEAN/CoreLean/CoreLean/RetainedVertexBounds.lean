import CoreLean.RetainedVertexGeometry
import CoreLean.RetainedVertexNormalForm
import CoreLean.VertexWeakBound2

/-! Bounds with the physical sharp weights and the constant four hundred. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "a" => aC S

private theorem norm_sum_four (f : Fin 4 → Mat) (B : ℝ) (h : ∀ j, ‖f j‖ ≤ B) :
    ‖∑ j, f j‖ ≤ 4 * B :=
  ((norm_sum_le Finset.univ f).trans (Finset.sum_le_sum fun j _ => h j)).trans_eq (by simp)

private theorem norm_I_smul' (X : Mat) : ‖I • X‖ = ‖X‖ := by rw [norm_smul, norm_I, one_mul]

private theorem norm_two_I_smul (X : Mat) : ‖(2 * I : ℂ) • X‖ = 2 * ‖X‖ := by
  rw [norm_smul, norm_mul, Complex.norm_ofNat, norm_I, mul_one]

private theorem norm_half_smul (X : Mat) : ‖(1 / 2 : ℂ) • X‖ = 1 / 2 * ‖X‖ := by
  rw [norm_smul]; norm_num

private theorem norm_two_smul (X : Mat) : ‖(2 : ℂ) • X‖ = 2 * ‖X‖ := by
  rw [norm_smul, Complex.norm_ofNat]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 10000000 in
-- Use the shortened local vector and gradient coefficients and the exact curvature stencils.
/-- The physical sharp bounds for all three vertex coefficients. -/
theorem retained_vertex_physical_bounds (V : Config N (SequenceAverages.N0 S))
    (hPlaquette : ∀ (i j : Fin 4) (x : Fine), ‖(plaq V i j x : Mat) - 1‖ ≤ 1 / 4)
    (hTr : ∀ (i : Fin 4) (x : Fine) (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam lap : Scalars) (x : Fine) :
    let w := retainedVertexWeights V K ψ p A lam lap x
    (∀ i, ‖mTilde a V K ψ p (landauDivergenceCurrent V K ψ p) lam i x‖ ≤ 400 * w.1 ∧
      ‖kV a V A lam K ψ p i x‖ ≤ 400 * w.1) ∧
      ‖retainedVertexKzero V K ψ p A lam lap x‖ ≤ 400 * w.2 := by
  intro w
  let P := retainedVertexSharp x p
  let Kb := retainedVertexSharp x (fun ij : Fin 4 × Fin 4 => K ij.1 ij.2)
  let Ψ := retainedVertexSharp x (fun _ : Unit => ψ)
  let A₀ := retainedVertexSharp x A
  let Λ₀ := retainedVertexSharp x (fun _ : Unit => lam)
  let Λ₁ := retainedVertexSharp x (fun i => Dfw a V i lam)
  let A₁ := retainedVertexSharp x (fun ij : Fin 4 × Fin 4 => Dfw a V ij.1 (A ij.2))
  let R₀ := retainedVertexSharp x (fun _ : Unit => lap)
  let Φ := retainedVertexSharp x (fun (ij : Fin 4 × Fin 4) z => (plaq V ij.1 ij.2 z : Mat) - 1)
  let E := (a0 S)⁻¹ ^ 2 * Φ
  have hP : 0 ≤ P := retainedVertexSharp_nonneg _ _
  have hKb : 0 ≤ Kb := retainedVertexSharp_nonneg _ _
  have hΨ : 0 ≤ Ψ := retainedVertexSharp_nonneg _ _
  have hA₀ : 0 ≤ A₀ := retainedVertexSharp_nonneg _ _
  have hΛ₀ : 0 ≤ Λ₀ := retainedVertexSharp_nonneg _ _
  have hΛ₁ : 0 ≤ Λ₁ := retainedVertexSharp_nonneg _ _
  have hA₁ : 0 ≤ A₁ := retainedVertexSharp_nonneg _ _
  have hR₀ : 0 ≤ R₀ := retainedVertexSharp_nonneg _ _
  have hΦ : 0 ≤ Φ := retainedVertexSharp_nonneg _ _
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) hΦ
  have η : 0 ≤ a0 S := (a0_pos S).le
  have hp (i : Fin 4) : ‖p i x‖ ≤ P :=
    retainedVertexSharp_le_of_d1 x x i p (retainedVertex_near_self x)
  have hK (i j : Fin 4) (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖K i j y‖ ≤ Kb :=
    retainedVertexSharp_le_of_d1 x y (i, j) (fun q : Fin 4 × Fin 4 => K q.1 q.2) hy
  have hψ (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖ψ y‖ ≤ Ψ :=
    retainedVertexSharp_le_of_d1 x y () (fun _ : Unit => ψ) hy
  have hA (i : Fin 4) (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖A i y‖ ≤ A₀ :=
    retainedVertexSharp_le_of_d1 x y i A hy
  have hLam (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖lam y‖ ≤ Λ₀ :=
    retainedVertexSharp_le_of_d1 x y () (fun _ : Unit => lam) hy
  have hDlam (i : Fin 4) (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖Dfw a V i lam y‖ ≤ Λ₁ :=
    retainedVertexSharp_le_of_d1 x y i (fun j => Dfw a V j lam) hy
  have hDA (i j : Fin 4) (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖Dfw a V i (A j) y‖ ≤ A₁ :=
    retainedVertexSharp_le_of_d1 x y (i, j) (fun q : Fin 4 × Fin 4 => Dfw a V q.1 (A q.2)) hy
  have hLap : ‖lap x‖ ≤ R₀ := retainedVertexSharp_le_of_d1 x x () (fun _ : Unit => lap)
    (retainedVertex_near_self x)
  have hX (i : Fin 4) (y : Fine) (hy : Blocks.d1 x y ≤ 2) : ‖Xv a V A lam i y‖ ≤ 2 * A₀ + Λ₁ := by
    unfold Xv
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_two_I_smul]
      exact mul_le_mul_of_nonneg_left (hA i y hy) (by norm_num)
    · rw [norm_I_smul']
      exact hDlam i y hy
  have hY (i : Fin 4) : ‖Yv a A lam i x‖ ≤ a0 S * A₀ + Λ₀ := by
    unfold Yv
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul, norm_I, one_mul, retainedVertex_aC_norm]
      exact mul_le_mul_of_nonneg_left (hA i x (retainedVertex_near_self x)) η
    · rw [norm_I_smul']
      exact hLam x (retainedVertex_near_self x)
  constructor
  · intro i
    let z := x + unit _ i
    let f := Dfw a V i lam x
    have hsf : ‖f‖ ≤ Λ₁ := hDlam i x (retainedVertex_near_self x)
    have hψfw : ‖Ad (V i x) (ψ z)‖ ≤ 2 * Ψ :=
      (hTr i x _).1.trans (mul_le_mul_of_nonneg_left (hψ z (retainedVertex_near_add x i)) (by norm_num))
    constructor
    · rw [retained_vertex_mTilde, norm_I_smul']
      have hp₀ := brk_le_of (hp i) (hLam x (retainedVertex_near_self x))
      have hp₁ : ‖brk (p i x) (Ad (V i x) (lam z))‖ ≤ 2 * P * (2 * Λ₀) :=
        brk_le_of (hp i) ((hTr i x _).1.trans
          (mul_le_mul_of_nonneg_left (hLam z (retainedVertex_near_add x i)) (by norm_num)))
      have hK' : ‖∑ j, if j ≠ i then
          let y := x - unit _ j
          let W := (V j y)⁻¹
          (2 : ℂ) • brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y)) +
            brk (Ad W (K j i y)) f - brk (K j i x) f else 0‖ ≤ 4 * (22 * Kb * Λ₁) := by
        apply norm_sum_four
        intro j
        split_ifs
        · let y := x - unit _ j
          let W := (V j y)⁻¹
          have hβ : ‖Ad W (K j i y)‖ ≤ 2 * Kb :=
            (hTr j y _).2.trans (mul_le_mul_of_nonneg_left (hK j i y (retainedVertex_near_sub x j)) (by norm_num))
          have hγ : ‖Ad W (Dfw a V j lam y)‖ ≤ 2 * Λ₁ :=
            (hTr j y _).2.trans (mul_le_mul_of_nonneg_left (hDlam j y (retainedVertex_near_sub x j)) (by norm_num))
          change ‖(2 : ℂ) • brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y)) +
            brk (Ad W (K j i y)) f - brk (K j i x) f‖ ≤ _
          have hFirst : ‖(2 : ℂ) • brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y))‖ ≤
              2 * (2 * (2 * Kb) * (2 * Λ₁)) := by
            rw [norm_two_smul]
            exact mul_le_mul_of_nonneg_left (brk_le_of hβ hγ) (by norm_num)
          exact (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add hFirst (brk_le_of hβ hsf)))
            (brk_le_of (hK j i x (retainedVertex_near_self x)) hsf) |>.trans_eq (by ring))
        · rw [norm_zero]; positivity
      have hψ₁ := brk_le_of hψfw hsf
      have hψ₂ := brk_le_of (hψ x (retainedVertex_near_self x)) hsf
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp₀ hp₁)) hK')) hψ₁)) hψ₂).trans ?_)
      change _ ≤ 400 * (P * (a0 S * A₀ + Λ₀) + (Kb + Ψ) * (A₀ + Λ₁))
      nlinarith [mul_nonneg hP (mul_nonneg η hA₀), mul_nonneg hP hΛ₀, mul_nonneg hKb hA₀,
        mul_nonneg hKb hΛ₁, mul_nonneg hΨ hA₀, mul_nonneg hΨ hΛ₁]
    · have hK₁ : ‖kK1 a V A lam K i x‖ ≤ 4 * (4 * (2 * A₀ + Λ₁) * Kb) := by
        rw [retained_vertex_kK1]
        apply norm_sum_four
        intro j
        split_ifs
        · exact (brk_le_of ((hTr i x _).1.trans (mul_le_mul_of_nonneg_left (hX j z
            (retainedVertex_near_add x i)) (by norm_num))) (hK i j x (retainedVertex_near_self x))).trans_eq (by ring)
        · rw [norm_zero]; positivity
      have hK₂ : ‖kK2 a V A lam K i x‖ ≤ 4 * ((6 * A₀ + 8 * Λ₁) * Kb) := by
        rw [retained_vertex_kK2]
        apply norm_sum_four
        intro j
        split_ifs
        · let y := x - unit _ j
          let W := (V j y)⁻¹
          have hβ : ‖Ad W (K j i y)‖ ≤ 2 * Kb :=
            (hTr j y _).2.trans (mul_le_mul_of_nonneg_left (hK j i y (retainedVertex_near_sub x j)) (by norm_num))
          have hγ : ‖Ad W (Dfw a V j lam y)‖ ≤ 2 * Λ₁ :=
            (hTr j y _).2.trans (mul_le_mul_of_nonneg_left (hDlam j y (retainedVertex_near_sub x j)) (by norm_num))
          dsimp only
          rw [norm_I_smul']
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (brk_le_of (hA i x (retainedVertex_near_self x)) hβ) (brk_le_of hγ hβ)))
            (brk_le_of (hA i x (retainedVertex_near_self x)) (hK j i x (retainedVertex_near_self x))) |>.trans_eq ?_)
          ring
        · rw [norm_zero]; positivity
      have hψ' : ‖kpsi a V A lam ψ i x‖ ≤ 6 * Ψ * A₀ := by
        rw [retained_vertex_kpsi, norm_I_smul']
        exact (norm_add_le _ _).trans ((add_le_add (brk_le_of (hψ x (retainedVertex_near_self x))
          (hA i x (retainedVertex_near_self x))) (brk_le_of hψfw
            (hA i x (retainedVertex_near_self x)))).trans_eq (by ring))
      have hpp := brk_le_of (hY i) (hp i)
      unfold kV
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hK₁ hK₂)) hψ')) hpp).trans ?_)
      change _ ≤ 400 * (P * (a0 S * A₀ + Λ₀) + (Kb + Ψ) * (A₀ + Λ₁))
      nlinarith [mul_nonneg hP (mul_nonneg η hA₀), mul_nonneg hP hΛ₀, mul_nonneg hKb hA₀,
        mul_nonneg hKb hΛ₁, mul_nonneg hΨ hA₀, mul_nonneg hΨ hΛ₁]
  · have hK' : ‖k0K a V A lam K x‖ ≤ 12 * ((4 * A₁ + 32 * (E * Λ₀)) * Kb) := by
      unfold k0K
      calc
        _ ≤ 4 * (3 * ((4 * A₁ + 32 * (E * Λ₀)) * Kb)) := by
          apply norm_sum_four
          intro i
          apply norm_sum_ite_le i
          intro j _
          have hKij := hK i j x (retainedVertex_near_self x)
          have hCurv := retainedVertex_curvature_bounds V hPlaquette hTr lam x i j
          have hL : ‖D1 a V (D0 a V lam) i j x‖ ≤ (16 * E) * Λ₀ :=
            hCurv.1.trans (mul_le_mul_of_nonneg_left (hLam _ (retainedVertex_near_add_add x i j)) (by positivity))
          have d₁ : ‖brk ((2 * I) • Dfw a V i (A j) x) (K i j x)‖ ≤ 4 * A₁ * Kb := by
            have hA₂ : ‖(2 * I) • Dfw a V i (A j) x‖ ≤ 2 * A₁ := by
              rw [norm_two_I_smul]
              exact mul_le_mul_of_nonneg_left (hDA i j x (retainedVertex_near_self x)) (by norm_num)
            exact (brk_le_of hA₂ hKij).trans_eq (by ring)
          have d₂ : ‖(1 / 2 : ℂ) • brk (-I • D1 a V (D0 a V lam) i j x) (K i j x)‖ ≤
              16 * E * Λ₀ * Kb := by
            have hL' : ‖-I • D1 a V (D0 a V lam) i j x‖ ≤ (16 * E) * Λ₀ := by
              simpa only [norm_smul, norm_neg, norm_I, one_mul] using hL
            rw [norm_half_smul]
            exact (mul_le_mul_of_nonneg_left (brk_le_of hL' hKij) (by norm_num)).trans_eq (by ring)
          have d₃ : ‖(1 / 2 : ℂ) • kappaT a V i j (fun z => brk (I • lam z) (K i j z)) x‖ ≤
              16 * E * Λ₀ * Kb := by
            let z := x - unit _ i - unit _ j
            have hz := retainedVertex_near_sub_sub x i j
            have hbr : ‖brk (I • lam z) (K i j z)‖ ≤ 2 * Λ₀ * Kb :=
              brk_le_of (by rw [norm_I_smul']; exact hLam z hz) (hK i j z hz)
            have hκ := (retainedVertex_curvature_bounds V hPlaquette hTr
              (fun y => brk (I • lam y) (K i j y)) x i j).2
            rw [norm_half_smul]
            exact (mul_le_mul_of_nonneg_left (hκ.trans (mul_le_mul_of_nonneg_left hbr (by positivity)))
              (by norm_num)).trans_eq (by ring)
          exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add d₁ d₂)) d₃).trans_eq (by ring))
        _ = _ := by ring
    have hdiv : ‖Ds1L a V A x‖ ≤ 4 * (2 * A₁) := by
      change ‖∑ i, Dbw a V i (A i) x‖ ≤ _
      apply norm_sum_four
      intro i
      rw [Dbw_eq_neg_Ad, norm_neg]
      exact (hTr i (x - unit _ i) _).2.trans (mul_le_mul_of_nonneg_left
        (hDA i i _ (retainedVertex_near_sub x i)) (by norm_num))
    have hψ' : ‖brk ((2 * I) • Ds1L a V A x - I • lap x) (ψ x)‖ ≤ 2 * (16 * A₁ + R₀) * Ψ := by
      apply brk_le_of _ (hψ x (retainedVertex_near_self x))
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_two_I_smul]
        exact (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq (by ring)
      · rw [norm_I_smul']
        exact hLap
    have hp' : ‖∑ i, brk (Xv a V A lam i x) (p i x)‖ ≤ 4 * (2 * (2 * A₀ + Λ₁) * P) :=
      norm_sum_four _ _ fun i => brk_le_of (hX i x (retainedVertex_near_self x)) (hp i)
    unfold retainedVertexKzero
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hK' hψ')) hp').trans ?_)
    change _ ≤ 400 * (P * (A₀ + Λ₁) + (Kb + Ψ) * (A₁ + R₀ + E * Λ₀))
    nlinarith [mul_nonneg hP hA₀, mul_nonneg hP hΛ₁, mul_nonneg hKb hA₁, mul_nonneg hKb hR₀,
      mul_nonneg hΨ hA₁, mul_nonneg hΨ hR₀, mul_nonneg hKb (mul_nonneg hE hΛ₀),
      mul_nonneg hΨ (mul_nonneg hE hΛ₀)]

end

end CoreLean.WalkLocal
