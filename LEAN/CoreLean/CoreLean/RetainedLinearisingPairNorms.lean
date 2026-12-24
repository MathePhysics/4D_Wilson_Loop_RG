module

public import CoreLean.RetainedLinearisingPairStatement
public import CoreLean.RetainedLandauDivergenceInverse
public import CoreLean.Linearising

@[expose] public section

/-! Convert the physical norm to the finite-product norm used by the contraction theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet SequenceOperators
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)

def positiveScale (q : ℝ) (hq : 0 < q) : Mat ≃ₗ[ℂ] Mat :=
  LinearEquiv.smulOfUnit (Units.mk0 (q : ℂ) (by exact_mod_cast hq.ne'))

private theorem positiveScale_apply (q : ℝ) (hq : 0 < q) (A : Mat) :
    positiveScale q hq A = (q : ℂ) • A := rfl

/-- The fine field in coordinates scaled by the local lattice spacing. -/
def retainedLinearisingFineScale (S : SeqDom) :
    Form1 N (SequenceAverages.N0 S) ≃L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  (LinearEquiv.piCongrRight fun _ : Fin 4 => LinearEquiv.piCongrRight
    fun x : Site (SequenceAverages.N0 S) =>
    positiveScale (N := N) (vectorBlockSpacing S x) (vectorBlockSpacing_pos S x)).toContinuousLinearEquiv

/-- The layer field in coordinates scaled by its layer spacings. -/
def retainedLinearisingLayerScale (ΩD : Set Torus) : Rows[ΩD] ≃L[ℂ] Rows[ΩD] :=
  (LinearEquiv.piCongrRight fun c : Layer[ΩD] =>
    positiveScale (N := N) c.val.ac c.val.ac_pos).toContinuousLinearEquiv

theorem retainedLinearisingLayerNorm_nonneg (ΩD : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) (ν : Rows[ΩD]) : 0 ≤ retainedLinearisingLayerNorm ΩD w ν := by
  apply Real.sSup_nonneg
  rintro z ⟨c, rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)

theorem retainedLinearisingLayerNorm_le (ΩD : Set Torus) (w : Bp S → ℝ) (ν : Rows[ΩD])
    {M : ℝ} (hM : 0 ≤ M) :
    retainedLinearisingLayerNorm ΩD w ν ≤ M ↔ RetainedPairLayerBound ΩD w (-1) ν M := by
  constructor
  · intro h c
    exact (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c)).trans h
  · intro h
    exact Real.sSup_le (fun _ ⟨c, hc⟩ => hc ▸ h c) hM

theorem retainedLinearisingFineScale_norm (A : Forms) :
    ‖retainedLinearisingFineScale S A‖ = landauValueNorm (fun _ => 1) (-1) A := by
  have h i x : ‖retainedLinearisingFineScale S A i x‖ = vectorBlockSpacing S x * ‖A i x‖ := by
    change ‖positiveScale _ (vectorBlockSpacing_pos S x) (A i x)‖ = _
    rw [positiveScale_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (vectorBlockSpacing_pos S x).le]
  have hp : 0 ≤ landauValueNorm (fun _ => 1) (-1) A :=
    (mul_nonneg (vectorBlockSpacing_pos S 0).le (norm_nonneg (A 0 0))).trans
      (by simpa [landauSiteWeight] using landauValue_sample_le (fun _ => 1) (-1) A 0 0)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hp).2 fun i => (pi_norm_le_iff_of_nonneg hp).2 fun x => ?_) ?_
  · rw [h]
    simpa [landauSiteWeight] using landauValue_sample_le (fun _ => 1) (-1) A i x
  · apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul, ← h]
    exact (norm_le_pi_norm (retainedLinearisingFineScale S A i) x).trans
      (norm_le_pi_norm (retainedLinearisingFineScale S A) i)

theorem retainedLinearisingLayerScale_norm (ΩD : Set Torus) (ν : Rows[ΩD]) :
    ‖retainedLinearisingLayerScale ΩD ν‖ = retainedLinearisingLayerNorm ΩD (fun _ => 1) ν := by
  have h (c : Layer[ΩD]) : ‖retainedLinearisingLayerScale ΩD ν c‖ =
      retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖ν c‖ := by
    change ‖positiveScale _ c.val.ac_pos (ν c)‖ = _
    rw [positiveScale_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le]
    simp [retainedAverageLayerWeight]
  have hp := retainedLinearisingLayerNorm_nonneg ΩD (fun _ => 1) (fun _ => zero_le_one) ν
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hp).2 fun c => ?_) ?_
  · rw [h]
    exact (retainedLinearisingLayerNorm_le ΩD _ ν hp).1 le_rfl c
  · apply (retainedLinearisingLayerNorm_le ΩD _ ν (norm_nonneg _)).2
    intro c
    rw [← h]
    exact norm_le_pi_norm _ c

theorem retainedLinearisingWeight_one (r : ℝ) (hr : 0 ≤ r) :
    landauWeightOfRate (S := S) r (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
  rw [mul_one, ← Real.exp_zero]
  exact Real.exp_le_exp.2 (mul_nonneg hr (S.dF_nonneg _ _))

theorem landauFieldNorm_neg (U : Cfg) (w : Bp S → ℝ) (A : Forms) :
    landauFieldNorm U w (-A) = landauFieldNorm U w A := by
  have hgrad : (fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 ((-A) i.2)) =
      -(fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 (A i.2)) := by
    funext i x
    exact congrFun (congrFun ((D0L (aC S) U).map_neg (A i.2)) i.1) x
  unfold landauFieldNorm
  rw [hgrad]
  simp only [landauValueNorm, Pi.neg_apply, norm_neg]

theorem landauFieldNorm_sub_le (U : Cfg) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (A B : Forms) :
    landauFieldNorm U w (A - B) ≤ landauFieldNorm U w A + landauFieldNorm U w B := by
  rw [sub_eq_add_neg, ← landauFieldNorm_neg U w B]
  exact landauFieldNorm_add_le U w hw A (-B)

theorem retainedLinearisingValue_nonneg (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (A : Forms) :
    0 ≤ landauValueNorm w (-1) A := by
  apply Real.sSup_nonneg
  rintro z ⟨i, x, rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)

theorem retainedLinearisingValue_sub (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (A B : Forms) :
    landauValueNorm w (-1) (A - B) ≤ landauValueNorm w (-1) A + landauValueNorm w (-1) B := by
  apply landauValueNorm_le
  intro i x
  let p := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-1 : ℝ))
  have hp : 0 ≤ p := mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  change p * ‖A i x - B i x‖ ≤ _
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp).trans (by
    rw [mul_add]; exact add_le_add (landauValue_sample_le w (-1) A i x) (landauValue_sample_le w (-1) B i x))

theorem retainedLinearisingLayerNorm_add (ΩD : Set Torus) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (v z : Rows[ΩD]) : retainedLinearisingLayerNorm ΩD w (v + z) ≤
      retainedLinearisingLayerNorm ΩD w v + retainedLinearisingLayerNorm ΩD w z := by
  have hv := retainedLinearisingLayerNorm_nonneg ΩD w hw v
  have hz := retainedLinearisingLayerNorm_nonneg ΩD w hw z
  apply (retainedLinearisingLayerNorm_le ΩD w _ (add_nonneg hv hz)).2
  intro c
  let p := retainedAverageLayerWeight S w (-1) c.val
  have hp : 0 ≤ p := mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)
  change p * ‖v c + z c‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans ?_
  rw [mul_add]
  exact add_le_add ((retainedLinearisingLayerNorm_le ΩD w v hv).1 le_rfl c)
    ((retainedLinearisingLayerNorm_le ΩD w z hz).1 le_rfl c)

theorem retainedLinearisingLayerNorm_neg (ΩD : Set Torus) (w : Bp S → ℝ) (v : Rows[ΩD]) :
    retainedLinearisingLayerNorm ΩD w (-v) = retainedLinearisingLayerNorm ΩD w v := by
  simp only [retainedLinearisingLayerNorm, Pi.neg_apply, norm_neg]

theorem retainedLinearisingLocalWeight (θ : ℝ) (hθ : 0 ≤ θ) (y : Bp S) :
    landauWeightOfRate θ (fun z => Real.exp (θ * dB S z y)) := by
  refine ⟨fun _ => Real.exp_pos _, fun p q => ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (S.dF_triangle p.val q.val y.val) hθ

theorem retainedLinearisingLocalWeight_input (θ : ℝ) (y : Bp S) (A : Forms)
    (hA : RetainedLinearisingCellSupport y A) :
    landauValueNorm (fun z => Real.exp (θ * dB S z y)) (-1) A ≤ vectorBlockSpacing S y.val * ‖A‖ := by
  apply landauValueNorm_le
  intro i x
  by_cases hx : bc S.toDomSeq x = y.val
  · have hSc : S.toDomSeq.sc x = S.toDomSeq.sc y.val := by rw [← hx, sc_bc]
    have hSp : vectorBlockSpacing S x = vectorBlockSpacing S y.val := by
      simp only [vectorBlockSpacing, hSc]
    have he : landauSiteWeight (fun z => Real.exp (θ * dB S z y)) x = 1 := by
      change Real.exp (θ * S.dF (bc S.toDomSeq x) y.val) = 1
      rw [hx, S.dF_self, mul_zero, Real.exp_zero]
    rw [he, neg_neg, Real.rpow_one, one_mul, hSp]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A i) x).trans (norm_le_pi_norm A i))
      (vectorBlockSpacing_pos S y.val).le
  · rw [hA i x hx, norm_zero, mul_zero]
    positivity [vectorBlockSpacing_pos S y.val]

end

end CoreLean.WalkLocal
