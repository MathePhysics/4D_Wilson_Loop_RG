import CoreLean.SequenceSymmetry
import CoreLean.VertexWeakP
import CoreLean.WalkVectorDirichletScaledWeight

/-! The p-current case of the Landau gauge defect on the concrete forms. -/

namespace CoreLean.PairConcrete

open Lattices SeqDom SequenceAverages SequenceOperators SequenceSymmetry ConcretePairing
open Complex

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "OneForm" => Form1 N (SequenceAverages.N0 S)
local notation "ZeroForm" => Form0 N (SequenceAverages.N0 S)

/-- The gauge function formed with a specified scalar remainder projection. -/
def gaugeFunctionFor {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (R : Module.End ℂ ZeroForm) : OneForm →ₗ[ℂ] ZeroForm :=
  Gp S hG d.inN d.log d.U d.aa d.ΩD ∘ₗ R ∘ₗ Ds1L (aC S) d.U

private def gaugeDefectFor (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) :
    OneForm →ₗ[ℂ] OneForm →ₗ[ℂ] OneForm :=
  (defect1 d.U).compl₁₂ Λ LinearMap.id + (defect3 (aC S) d.U).compl₁₂ Λ Λ

private def betaPiFor (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) :
    LinearMap.BilinForm ℂ OneForm :=
  (gaugeDefectFor S d Λ).compr₂ ((pairForm1 (aC S)).flip d.J)

/-- The symmetric first-order correction for a specified gauge function. -/
def deltaPiFor (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) : Module.End ℂ OneForm :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) (betaPiFor S d Λ)

/-- The correction defined from a gauge function is symmetric in the physical pairing. -/
theorem deltaPiFor_symm (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) (A B : OneForm) :
    pairForm1 (aC S) (deltaPiFor S d Λ A) B = pairForm1 (aC S) A (deltaPiFor S d Λ B) :=
  symOp_symm (pairForm1_symm _) A B

/-- At fixed background and gauge function, the value of the
first-order correction on a fixed field is linear in the current. -/
def deltaPiCurrentL (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) (A : OneForm) :
    OneForm →ₗ[ℂ] OneForm :=
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let W := gaugeDefectFor S d Λ A + (gaugeDefectFor S d Λ).flip A
  (B.toDual (pairForm1_nondegenerate (a0_pos S))).symm.toLinearMap ∘ₗ
    ((2 : ℂ)⁻¹ • (W.dualMap ∘ₗ B))

/-- Identify the current-linear map with the concrete symmetric correction. -/
theorem deltaPiCurrentL_apply (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm) (A J : OneForm) :
    deltaPiCurrentL S d Λ A J = deltaPiFor S {d with J := J} Λ A := by
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, deltaPiFor, symOp_spec]
  simp only [deltaPiCurrentL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.dualMap_apply, LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul,
    LinearMap.BilinForm.apply_toDual_symm_apply, betaPiFor, LinearMap.compr₂_apply]
  change (2 : ℂ)⁻¹ * pairForm1 (aC S) J
      (gaugeDefectFor S d Λ A B + gaugeDefectFor S d Λ B A) =
    (2 : ℂ)⁻¹ * (pairForm1 (aC S) (gaugeDefectFor S d Λ A B) J +
      pairForm1 (aC S) (gaugeDefectFor S d Λ B A) J)
  rw [map_add, pairForm1_symm _ J (gaugeDefectFor S d Λ A B),
    pairForm1_symm _ J (gaugeDefectFor S d Λ B A)]

/-- The value part of the first-order gauge source for a p-current. -/
def currentVertexValueSource (d : Data S N) (A : OneForm) (l : ZeroForm) : ZeroForm :=
  fun x => ∑ i, brk (Xv (aC S) d.U A l i x) (d.J i x)

/-- The part of the first-order gauge source paired with the test gradient. -/
def currentVertexGradientSource (d : Data S N) (A : OneForm) (l : ZeroForm) : OneForm :=
  fun i x => brk (Yv (aC S) A l i x) (d.J i x)

/-- The source for the gauge part of the first-order current vertex. -/
def currentVertexSource (d : Data S N) (A : OneForm) (l : ZeroForm) : ZeroForm :=
  currentVertexValueSource S d A l + Ds1L (aC S) d.U (currentVertexGradientSource S d A l)

set_option maxHeartbeats 1200000 in
-- Expand the polarisation once for all test forms.
private theorem deltaPi_polar_current (d : Data S N) (Λ : OneForm →ₗ[ℂ] ZeroForm)
    (A B : OneForm) :
    2 * pairForm1 (aC S) B (deltaPiFor S d Λ A) =
      pairForm1 (aC S) B (mVert (aC S) d.U d.J (Λ A)) +
      pairForm1 (aC S) (XiW (aC S) d.U A (Λ B) (Λ A)) d.J := by
  let a := aC S
  let lA := Λ A
  let lB := Λ B
  let F : OneForm := fun i x =>
    (2 * I) • brk (lA x) (B i x) - (I * a) • brk (B i x) (Dfw a d.U i lA x)
  have hSplit : gaugeDefectFor S d Λ A B + gaugeDefectFor S d Λ B A =
      F + XiW a d.U A lB lA := by
    rw [XiW_eq]
    funext i x
    simp only [gaugeDefectFor, defect1, defect3, LinearMap.add_apply, LinearMap.compl₁₂_apply,
      LinearMap.mk₂_apply, LinearMap.id_apply, Pi.add_apply, D0]
    change
      (I • brk (lA x) (B i x) - I • brk (B i x) (Ad (d.U i x) (lA (x + unit _ i))) +
        -(I • brk (lA x) (Dfw a d.U i lB x))) +
      (I • brk (lB x) (A i x) - I • brk (A i x) (Ad (d.U i x) (lB (x + unit _ i))) +
        -(I • brk (lB x) (Dfw a d.U i lA x))) = _
    rw [Ad_eq_add_Dfw a (aC_ne S), Ad_eq_add_Dfw a (aC_ne S)]
    simp only [brk_add_right, brk_smul_right, smul_add, smul_smul]
    have hbrk (X Y : Matrix (Fin N) (Fin N) ℂ) : brk X Y = -brk Y X := by
      simp only [brk]
      abel
    rw [hbrk (B i x) (lA x), hbrk (A i x) (lB x)]
    dsimp only [F]
    module
  have hDirect : pairForm1 a F d.J = pairForm1 a B (mVert a d.U d.J lA) := by
    rw [pairForm1_apply, pairForm1_apply]
    unfold mVert
    exact pair_Xi_a a d.U d.J B lA
  have hβ (X Y : OneForm) : betaPiFor S d Λ X Y =
      pairForm1 a (gaugeDefectFor S d Λ X Y) d.J := rfl
  calc
    _ = 2 * ((2 : ℂ)⁻¹ * (betaPiFor S d Λ A B + betaPiFor S d Λ B A)) := by
      rw [pairForm1_symm _ B, deltaPiFor, symOp_spec]
    _ = pairForm1 a (gaugeDefectFor S d Λ A B + gaugeDefectFor S d Λ B A) d.J := by
      rw [hβ, hβ, map_add, LinearMap.add_apply]
      ring
    _ = _ := by
      rw [hSplit, map_add, LinearMap.add_apply, hDirect]

set_option maxHeartbeats 1200000 in
-- Integrate the derivative of the test gauge function by parts, then transpose its solution.
/-- With the current itself as p, the first-order gauge defect is a
covariant gradient plus the local matrix commutator term. -/
theorem deltaPi_current_vertex_for {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (R : Module.End ℂ ZeroForm)
    (hR : ∀ u v, pairForm0 (aC S) (R u) v = pairForm0 (aC S) u (R v)) (A : OneForm) :
    (2 : ℂ) • deltaPiFor S d (gaugeFunctionFor S hG d R) A =
      mVert (aC S) d.U d.J (gaugeFunctionFor S hG d R A) +
      D0L (aC S) d.U (R (Gp S hG d.inN d.log d.U d.aa d.ΩD
        (currentVertexSource S d A (gaugeFunctionFor S hG d R A)))) := by
  let a := aC S
  let Λ := gaugeFunctionFor S hG d R
  let k := currentVertexSource S d A (Λ A)
  let G' := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let lA := Λ A
  let k₀ : ZeroForm := fun x => ∑ i, brk (Xv a d.U A lA i x) (d.J i x)
  let k₁ : OneForm := fun i x => brk (Yv a A lA i x) (d.J i x)
  have hXi (B : OneForm) :
      pairForm1 a (XiW a d.U A (Λ B) lA) d.J =
        pairForm0 a (Λ B) k := by
    have hDeriv : (∑ i, pair0 a (Dfw a d.U i (Λ B)) (k₁ i)) =
        pairForm0 a (Λ B) (Ds1L a d.U k₁) := by
      rw [← D0L_transpose, pairForm1_apply']
      rfl
    rw [pairForm1_apply, pair_XiW]
    change pair0 a (Λ B) k₀ + (∑ i, pair0 a (Dfw a d.U i (Λ B)) (k₁ i)) = _
    rw [hDeriv, ← wpair_form0, ← map_add]
    rfl
  have hMove (B : OneForm) : pairForm0 a (Λ B) k =
      pairForm1 a B (D0L a d.U (R (G' k))) := by
    change pairForm0 a (G' (R (Ds1L a d.U B))) k = _
    rw [Gp_symm S hG d hK0, hR, pairForm0_symm,
      ← D0L_transpose, pairForm1_symm]
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).2
  intro B
  rw [map_sub, sub_eq_zero, map_add, map_smul, smul_eq_mul]
  have h := deltaPi_polar_current S d Λ A B
  rw [hXi B, hMove B] at h
  exact h

/-- The first-order current formula for the original all-sites pair operators. -/
theorem deltaPi_current_vertex {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKM' : UnitM' S hG d) (A : OneForm) :
    (2 : ℂ) • DeltaPi S hG d A =
      mVert (aC S) d.U d.J (lamL S hG d A) +
      D0L (aC S) d.U (Rs S hG d.inN d.log d.U d.aa d.ΩD
        (Gp S hG d.inN d.log d.U d.aa d.ΩD (currentVertexSource S d A (lamL S hG d A)))) :=
  deltaPi_current_vertex_for S hG d hK0 _ (Rs_symm S hG d hK0 hKM') A

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000 in
-- Each term uses the source spacing to the third power and the order of its field factor.
/-- The three weighted vertex sizes when the divergence and gradient parts
of the input current vanish. The weights on the gauge function and its
first derivative are the orders zero and minus one, respectively. -/
theorem currentVertex_weighted_sizes_for (d : Data S N)
    (A : OneForm) (l : ZeroForm) (w : Site (SequenceAverages.N0 S) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hA : ∀ i x, w x * WalkLocal.vectorBlockSpacing S x * ‖A i x‖ ≤ M)
    (hL : ∀ x, w x * ‖l x‖ ≤ M)
    (hDL : ∀ i x, w x * WalkLocal.vectorBlockSpacing S x *
      ‖Dfw (aC S) d.U i (l) x‖ ≤ M)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing S x ^ 3 * ‖d.J i x‖ ≤ γ)
    (x : Site (SequenceAverages.N0 S)) :
    (∀ i, w x * WalkLocal.vectorBlockSpacing S x ^ 3 *
        ‖mVert (aC S) d.U d.J (l) i x‖ ≤ 6 * γ * M) ∧
    w x * WalkLocal.vectorBlockSpacing S x ^ 4 *
      ‖currentVertexValueSource S d A (l) x‖ ≤ 24 * γ * M ∧
    ∀ i, w x * WalkLocal.vectorBlockSpacing S x ^ 3 *
      ‖currentVertexGradientSource S d A (l) i x‖ ≤ 4 * γ * M := by
  let a := WalkLocal.vectorBlockSpacing S x
  have ha : 0 ≤ a := (WalkLocal.vectorBlockSpacing_pos S x).le
  have hFine : ‖aC S‖ ≤ a := by
    rw [show ‖aC S‖ = a0 S from Complex.norm_of_nonneg (a0_pos S).le]
    change a0 S ≤ a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)
  have hwx : 0 ≤ w x := hw x
  have hI : ‖(2 * I : ℂ)‖ = 2 := by simp
  have hIa : ‖I * aC S‖ = ‖aC S‖ := by simp
  have hDiff (i : Fin 4) : w x * ‖aC S‖ * ‖Dfw (aC S) d.U i l x‖ ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFine hwx) (norm_nonneg _)).trans (hDL i x)
  have hField (i : Fin 4) : w x * ‖aC S‖ * ‖A i x‖ ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFine hwx) (norm_nonneg _)).trans (hA i x)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hNorm : ‖mVert (aC S) d.U d.J l i x‖ ≤
        2 * (2 * ‖d.J i x‖ * ‖l x‖) +
          ‖aC S‖ * (2 * ‖Dfw (aC S) d.U i l x‖ * ‖d.J i x‖) := by
      unfold mVert
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, hI]
        gcongr
        exact norm_brk_le' _ _
      · rw [norm_smul, hIa]
        gcongr
        exact norm_brk_le' _ _
    calc
      _ ≤ w x * a ^ 3 * _ := mul_le_mul_of_nonneg_left hNorm (mul_nonneg hwx (pow_nonneg ha _))
      _ = 4 * ((a ^ 3 * ‖d.J i x‖) * (w x * ‖l x‖)) +
          2 * ((a ^ 3 * ‖d.J i x‖) * (w x * ‖aC S‖ * ‖Dfw (aC S) d.U i l x‖)) := by ring
      _ ≤ 4 * (γ * M) + 2 * (γ * M) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul (hJ i x) (hL x)
            (mul_nonneg hwx (norm_nonneg _)) hγ) (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul (hJ i x) (hDiff i)
            (mul_nonneg (mul_nonneg hwx (norm_nonneg _)) (norm_nonneg _)) hγ) (by norm_num))
      _ = _ := by ring
  · have hX (i : Fin 4) : w x * a * ‖Xv (aC S) d.U A l i x‖ ≤ 3 * M := by
      have h : ‖Xv (aC S) d.U A l i x‖ ≤ 2 * ‖A i x‖ + ‖Dfw (aC S) d.U i l x‖ := by
        unfold Xv
        simpa only [norm_smul, hI, norm_I, one_mul] using
          norm_sub_le ((2 * I : ℂ) • A i x) (I • Dfw (aC S) d.U i l x)
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      linarith only [hA i x, hDL i x, show w x * a * (2 * ‖A i x‖ + ‖Dfw (aC S) d.U i l x‖) =
        2 * (w x * a * ‖A i x‖) + w x * a * ‖Dfw (aC S) d.U i l x‖ by ring]
    change w x * a ^ 4 * ‖∑ i : Fin 4, brk (Xv (aC S) d.U A l i x) (d.J i x)‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin 4, 2 * (3 * M) * γ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          _ ≤ w x * a ^ 4 * (2 * ‖Xv (aC S) d.U A l i x‖ * ‖d.J i x‖) := by
            exact mul_le_mul_of_nonneg_left (norm_brk_le' _ _) (mul_nonneg hwx (pow_nonneg ha _))
          _ = 2 * (w x * a * ‖Xv (aC S) d.U A l i x‖) * (a ^ 3 * ‖d.J i x‖) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hX i) (by norm_num)) (hJ i x)
            (mul_nonneg (pow_nonneg ha _) (norm_nonneg _)) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · intro i
    have hY : w x * ‖Yv (aC S) A l i x‖ ≤ 2 * M := by
      have h : ‖Yv (aC S) A l i x‖ ≤ ‖aC S‖ * ‖A i x‖ + ‖l x‖ := by
        unfold Yv
        simpa only [norm_smul, hIa, norm_I, one_mul] using
          norm_add_le ((I * aC S) • A i x) (I • l x)
      refine (mul_le_mul_of_nonneg_left h (hw x)).trans ?_
      linarith only [hField i, hL x, show w x * (‖aC S‖ * ‖A i x‖ + ‖l x‖) =
        w x * ‖aC S‖ * ‖A i x‖ + w x * ‖l x‖ by ring]
    change w x * a ^ 3 * ‖brk (Yv (aC S) A l i x) (d.J i x)‖ ≤ _
    calc
      _ ≤ w x * a ^ 3 * (2 * ‖Yv (aC S) A l i x‖ * ‖d.J i x‖) := by
        exact mul_le_mul_of_nonneg_left (norm_brk_le' _ _) (mul_nonneg hwx (pow_nonneg ha _))
      _ = 2 * (w x * ‖Yv (aC S) A l i x‖) * (a ^ 3 * ‖d.J i x‖) := by ring
      _ ≤ 2 * (2 * M) * γ := mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) (hJ i x)
        (mul_nonneg (pow_nonneg ha _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring

/-- The weighted vertex sizes for the original all-sites pair. -/
theorem currentVertex_weighted_sizes {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (A : OneForm) (w : Site (SequenceAverages.N0 S) → ℝ) (hw : ∀ x, 0 ≤ w x)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hA : ∀ i x, w x * WalkLocal.vectorBlockSpacing S x * ‖A i x‖ ≤ M)
    (hL : ∀ x, w x * ‖lamL S hG d A x‖ ≤ M)
    (hDL : ∀ i x, w x * WalkLocal.vectorBlockSpacing S x *
      ‖Dfw (aC S) d.U i (lamL S hG d A) x‖ ≤ M)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing S x ^ 3 * ‖d.J i x‖ ≤ γ)
    (x : Site (SequenceAverages.N0 S)) :
    (∀ i, w x * WalkLocal.vectorBlockSpacing S x ^ 3 *
        ‖mVert (aC S) d.U d.J (lamL S hG d A) i x‖ ≤ 6 * γ * M) ∧
    w x * WalkLocal.vectorBlockSpacing S x ^ 4 *
      ‖currentVertexValueSource S d A (lamL S hG d A) x‖ ≤ 24 * γ * M ∧
    ∀ i, w x * WalkLocal.vectorBlockSpacing S x ^ 3 *
      ‖currentVertexGradientSource S d A (lamL S hG d A) i x‖ ≤ 4 * γ * M :=
  currentVertex_weighted_sizes_for S d A (lamL S hG d A) w hw hM hγ hA hL hDL hJ x

end

end CoreLean.PairConcrete
