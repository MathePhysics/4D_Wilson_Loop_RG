module

public import CoreLean.RetainedKernelInverseLayer
public import CoreLean.RetainedLandauOperatorsStatement
public import CoreLean.WilsonLoop.Core.SummationNumbers
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.SchurTest

/-!
# The layer inverse in the free Hessian

## Main statements

* `sum_exp_layerInitialCenter_le` gives the factor eight in the summation of a
  row of the inverse.
* `norm_pairLB_retainedLayerInverseL_le_mul` bounds the bilinear form of the inverse of a layer by
  `8 √N B₁ c₁(1/2, δ₁)` times the Hilbert–Schmidt norms of the two data, one of them on one layer.
* `norm_pairLB_retainedLayerInverseL_le` bounds the quadratic form on data of
  one layer by `8 √N B₁ c₁(1/2, δ₁)` times the squared Hilbert–Schmidt norm.

## Implementation notes

Use the first endpoints themselves in the summation. Counting their multiplicity
avoids moving the center in the exponential. The input of the kernel estimate
is measured in operator norm, so only the conversion on input costs `√N`.

## References

Core, `lem:free-hessian` (the comparison), `eq:block-form-inverse`,
`eq:summation`, `lem:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex WalkLocal BlockFormDirichlet BlockFormDirichlet.LayerBump
  SmallFieldBlocks

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {δ B : ℝ}

/-- **Sum over the first ends of layer bonds** (Core `eq:summation`,
`lem:free-hessian`). At most eight positive bonds use a given determining point. -/
theorem sum_exp_layerInitialCenter_le (ΩD : Set (Tor (ellT S.L S.mT)))
    (hL : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    (∑ c : retainedLayerBonds S ΩD, Real.exp (-(δ * dB S y (layerInitialCenter c.val)))) ≤
      8 * summationC1 S.L (1 / 2) δ := by
  have hs := S.summation_fine (α := 1 / 2) (by norm_num) hδ hRM y.2
  rw [← Finset.sum_coe_sort (detB S.toDomSeq)] at hs
  refine (retainedKernel_sum_layer_first_end hL (fun z ↦ Real.exp (-(δ * dB S y z)))
    (fun _ ↦ (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_left
      (le_trans (Finset.sum_le_sum fun z _ ↦ ?_) hs) (by norm_num))
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y z))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {V : Config N (SequenceAverages.N0 S)}
  {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
open Classical in
/-- One column in `eq:block-form-inverse`, applied to the unweighted input.
The fourth power of the source spacing cancels the kernel's volume factor. -/
private theorem greenSolve_single_le (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B)
    (c p : retainedLayerBonds S ΩD) {Y : Mat} (hY : Y ∈ G.lieC) :
    ‖retainedLayerGreenSolve hG V F (Pi.single p Y) c‖ ≤
      B * c.val.ac⁻¹ ^ 2 *
        Real.exp (-(δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) * ‖Y‖ := by
  have hp := p.val.ac_pos
  have h := hK c p _ ((G.lieCSubmodule hG).smul_mem ((p.val.ac ^ 4 : ℝ) : ℂ) hY)
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 hp.ne')),
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  exact h.trans_eq (by field_simp)

open Classical in
/-- The two factors `a⁻¹` from the data and the target spacing in the inverse
cancel the remaining volume in the pairing (Core `lem:free-hessian`). -/
private theorem norm_layer_inverse_term_le
    (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B) (hB : 0 ≤ B)
    (c p : retainedLayerBonds S ΩD) {X Y : Mat} (hY : Y ∈ G.lieC)
    {a : ℝ} (ha : 0 < a) (hc : X ≠ 0 → c.val.ac = a) :
    ‖((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (retainedLayerGreenSolve hG V F
      (Pi.single p (a⁻¹ • Y)) c * (a⁻¹ • X))‖ ≤
      Real.sqrt N * B *
        Real.exp (-(δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) *
          hs X * hs Y := by
  by_cases hx : X = 0
  · simp [hx, ntr, CoreLean.SupportCont.hs_zero]
  have hac := hc hx
  have hy : a⁻¹ • Y ∈ G.lieC := by
    rw [← Complex.coe_smul]
    exact (G.lieCSubmodule hG).smul_mem _ hY
  have h := greenSolve_single_le hK c p hy
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hac] at h
  rw [norm_mul, Complex.norm_real, hac, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_ntr_mul_le _ _) (by positivity)).trans ?_
  have he : hs (a⁻¹ • X) = a⁻¹ * hs X := by
    rw [← Complex.coe_smul, RegularAverages.hs_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [he]
  have hY' := opNorm_le_sqrt_mul_hs Y
  have hu := (hs_le_opNorm (NeZero.pos N) _).trans
    (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY'
      (by positivity)) (by positivity)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (by positivity) (hs_nonneg X))) (by positivity)).trans_eq (by field_simp)

/-- **The kernel bound of Core `lem:free-hessian`, for the bilinear form**: for two data `b'`, `b`
with values in `𝔤^c`, `b'` on the bonds of one spacing `a`, the pairing of `a⁻¹ b'` with the inverse
of the layer at `a⁻¹ b` is at most `8 √N B c₁ ‖b'‖₂ ‖b‖₂` (the test of Schur,
`Matrix.norm_sum_sum_le_of_sum_le`).  Only retained rows are sampled.  The Green operator may in
particular be `G₁` or `G_π` at a complex pair, where the form of the inverse need not be
symmetric. -/
theorem norm_pairLB_retainedLayerInverseL_le_mul
    (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B) (hB : 0 ≤ B)
    (hL : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {a : ℝ} (ha : 0 < a) (b' b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC)
    (hscale : ∀ c, b' c ≠ 0 → c.ac = a) :
    ‖pairLB S N (a⁻¹ • b') (retainedLayerInverseL hG ΩD V F (a⁻¹ • b))‖ ≤
      8 * Real.sqrt N * B * summationC1 S.L (1 / 2) δ *
        (√(∑ c, hs (b' c) ^ 2) * √(∑ c, hs (b c) ^ 2)) := by
  classical
  let I := retainedLayerBonds S ΩD
  let y (c : I) := layerInitialCenter c.val
  let K : Matrix I I ℝ := fun c p ↦ Real.sqrt N * B * Real.exp (-(δ * dB S (y c) (y p)))
  let L := retainedLayerGreenSolve hG (ΩD := ΩD) V F
  let v (p : I) := a⁻¹ • b p.val
  let t (c p : I) := ((c.val.ac ^ 4 : ℝ) : ℂ) *
    ntr (L (Pi.single p (v p)) c * (a⁻¹ • b' c.val))
  have hC : 0 ≤ 8 * Real.sqrt N * B * summationC1 S.L (1 / 2) δ := by
    have := summationC1_nonneg S.L (1 / 2) δ
    positivity
  have hr (c : I) : ∑ p, K c p ≤ 8 * Real.sqrt N * B * summationC1 S.L (1 / 2) δ := by
    unfold K
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_exp_layerInitialCenter_le ΩD hL hδ hRM (y c))
      (by positivity : 0 ≤ Real.sqrt N * B)).trans_eq (by ring)
  have hcol (p : I) : ∑ c, K c p ≤ 8 * Real.sqrt N * B * summationC1 S.L (1 / 2) δ := by
    refine le_trans (Finset.sum_le_sum fun c _ ↦ le_of_eq ?_) (hr p)
    unfold K dB
    rw [S.dF_comm]
  have hpair : pairLB S N (a⁻¹ • b') (retainedLayerInverseL hG ΩD V F (a⁻¹ • b)) =
      ∑ c, ∑ p, t c p := by
    have he : retainedLayerInverseL hG ΩD V F (a⁻¹ • b) = extendLayerData S (L v) :=
      funext (retainedLayerInverseL_apply hG ΩD V F (a⁻¹ • b))
    rw [pairLB_symm, he, extendLayerData_pair]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show L v = ∑ p, L (Pi.single p (v p)) by rw [← map_sum, Finset.univ_sum_single]]
    rw [Finset.sum_apply, Finset.sum_mul, ntr_sum, Finset.mul_sum]
    rfl
  -- the sums over the retained bonds are at most the sums over all bonds
  have hsub (z : LBond S → Mat) : √(∑ c : I, hs (z c.val) ^ 2) ≤ √(∑ c, hs (z c) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _))
  rw [hpair]
  exact (Matrix.norm_sum_sum_le_of_sum_le t K (fun c ↦ hs (b' c.val)) (fun p ↦ hs (b p.val)) hC
    (by intros; unfold K; positivity)
    (fun c p ↦ norm_layer_inverse_term_le hK hB c p (hb _) ha (hscale _)) hr hcol).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hsub b') (hsub b) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) hC)

/-- **The quadratic kernel bound of Core `lem:free-hessian`**. The datum `b` has
one spacing `a` and the constraint is `a⁻¹ • b`. Only retained rows are sampled.
The Green operator may in particular be `G₁` at a complex pair.  It is the case `b' = b` of
`norm_pairLB_retainedLayerInverseL_le_mul`. -/
theorem norm_pairLB_retainedLayerInverseL_le
    (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B) (hB : 0 ≤ B)
    (hL : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {a : ℝ} (ha : 0 < a) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC)
    (hscale : ∀ c, b c ≠ 0 → c.ac = a) :
    ‖pairLB S N (a⁻¹ • b) (retainedLayerInverseL hG ΩD V F (a⁻¹ • b))‖ ≤
      8 * Real.sqrt N * B * summationC1 S.L (1 / 2) δ * ∑ c, hs (b c) ^ 2 := by
  have h := norm_pairLB_retainedLayerInverseL_le_mul hK hB hL hδ hRM ha b b hb hscale
  rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h

end CoreLean.WilsonLoop
