module

public import CoreLean.ComponentWeight
public import CoreLean.PropagatorsCorKernelProduct
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The quadratic form of the inverse of the block operator

Core `thm:propagators`(vii) bounds the kernel of the inverse `(Q'G'²Q'^*)⁻¹` of `def:operators`(iii)
by `B₀ a(y)⁻⁴ a(y')⁻⁴ e^{-δ₀ d(y,y')}`. The test of Schur (upstream's
`ComponentWeight.schur_quadratic`) and `lem:summation` turn this into a bound of its quadratic form
for the pairing `Σ_y a(y)⁴ tr`: it is at most `√N B₀ c₁(1/2, δ₀)` times the squared
Hilbert–Schmidt norm `Σ_y ‖μ(y)‖²`, in which no spacing is left. This is the counterpart for the
`0`-forms of `WilsonLoop.norm_pairLB_retainedLayerInverseL_le` (`Core/FreeHessianKernel.lean`), the
bound of the form of `(QG_1Q^*)⁻¹`. Read for the inverse, it is the lower bound of `Q'G'²Q'^*`.

## Main definitions

* `SFBounds.bpEquivBPt`: the determining points as points of the fine lattice (`WalkLocal.Bp`) and
  as pairs of a layer and a point (`SequenceIndex.BPt`), the two encodings of upstream.

## Main statements

* `sum_exp_dB_le`: the row sums of the kernel `e^{-δ d(y,y')}` are at most `c₁(1/2, δ)`.
* `norm_pairB_blockInvD_le`: the bound of the form of `(Q'G'²Q'^*)⁻¹`.

## References

* Core `def:operators`(iii), `thm:propagators`(vii), `lem:summation` (`eq:summation`),
  `lem:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SmallFieldBlocks SFBounds WalkLocal

/-- **The two encodings of the determining points** (Core `def:determining-set`): a point `y` of the
fine lattice in the determining set, and the pair of its layer and its position. -/
def SFBounds.bpEquivBPt (S : SeqDom) : Bp S ≃ BPt S where
  toFun y := toBP S y.1 y.2
  invFun b := ⟨ptOfBP S b, (ptOfBP_spec S b).choose⟩
  left_inv y := Subtype.ext (ptOfBP_toBP S y.1 y.2)
  right_inv b := (ptOfBP_spec S b).choose_spec

namespace WilsonLoop

variable {S : SeqDom} {δ B : ℝ}

/-- **The row sums of the exponential kernel** (Core `lem:summation`, `eq:summation` at `α = 1/2`):
`Σ_{y'} e^{-δ d(y, y')} ≤ c₁(1/2, δ)` over the determining points. -/
theorem sum_exp_dB_le (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ z : Bp S, Real.exp (-(δ * dB S y z)) ≤ summationC1 S.L (1 / 2) δ := by
  have hs := S.summation_fine (α := 1 / 2) (by norm_num) hδ hRM y.2
  rw [← Finset.sum_coe_sort (detB S.toDomSeq)] at hs
  refine le_trans (Finset.sum_le_sum fun z _ ↦ Real.exp_le_exp.2 ?_) hs
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y z))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {V : Config N (SequenceAverages.N0 S)} {D : Set (Site (SequenceAverages.N0 S))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-- **The bound of the kernel of `(Q'G'²Q'^*)⁻¹`** in Core `thm:propagators`(vii): the first clause
of upstream's `RetainedProjectionKernelClaims`, with the domain given on the fine lattice. -/
def HasBlockInverseKernelBound (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S))) (δ B : ℝ) : Prop :=
  ∀ (y y' : Bp S) (Z : Mat), ‖projectionMiddleKernel hG V D y y' Z‖ ≤
    B * (a0 S * aB S y) ^ (-4 : ℤ) * (a0 S * aB S y') ^ (-4 : ℤ) *
      Real.exp (-(δ * dB S y y')) * ‖Z‖

omit [NeZero N] in
open Classical in
/-- The entries of a data operator carried to the sites are its entries. -/
theorem blockOnSites_single_apply (M : Module.End ℂ (BPt S → Mat)) (y y' : Bp S) (Z : Mat) :
    blockOnSites S M (Pi.single y'.1 Z) y.1 =
      M (Pi.single (bpEquivBPt S y') Z) (bpEquivBPt S y) := by
  have hR : RpL S (Pi.single y'.1 Z) = Pi.single (bpEquivBPt S y') Z := by
    funext b
    obtain ⟨z, rfl⟩ := (bpEquivBPt S).surjective b
    change (Pi.single y'.1 Z : Site _ → Mat) (ptOfBP S (toBP S z.1 z.2)) = _
    rw [ptOfBP_toBP]
    by_cases hz : z = y'
    · rw [hz, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ((bpEquivBPt S).injective.ne hz),
        Pi.single_eq_of_ne fun h' ↦ hz (Subtype.ext h')]
  rw [blockOnSites, LinearMap.comp_apply, LinearMap.comp_apply, hR]
  generalize M (Pi.single (bpEquivBPt S y') Z) = ν
  exact dite_eq_left y.2

open Classical in
/-- One column of `(Q'G'²Q'^*)⁻¹`: the kernel bound with the volume of the source block put back. -/
private theorem norm_blockInvD_single_le (hK : HasBlockInverseKernelBound hG V D δ B)
    (y y' : Bp S) (Z : Mat) :
    ‖blockInvD S hG (fun _ ↦ True) logM V 1 D (Pi.single (bpEquivBPt S y') Z) (bpEquivBPt S y)‖ ≤
      B * (a0 S * aB S y) ^ (-4 : ℤ) * Real.exp (-(δ * dB S y y')) * ‖Z‖ := by
  have ha : 0 < a0 S * aB S y' := mul_pos (a0_pos S) (aB_pos S y')
  have h := hK y y' Z
  rw [projectionMiddleKernel_apply, blockSiteInverse, blockOnSites_single_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg ha.le _)] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (zpow_pos ha (-4))
  ring

/-- **The bound of the form of `(Q'G'²Q'^*)⁻¹`** (Core `def:operators`(iii),
`thm:propagators`(vii)): where the kernel is bounded by `B a(y)⁻⁴ a(y')⁻⁴ e^{-δ d(y,y')}` and the
product `R M` is at least `r₁(1/2, δ)` (`lem:summation`),
`|⟨(Q'G'²Q'^*)⁻¹ μ, μ⟩| ≤ √N B c₁(1/2, δ) Σ_y ‖μ(y)‖²` for the pairing `Σ_y a(y)⁴ tr` of the data
on the determining points and the Hilbert–Schmidt norm. The weight of the pairing cancels the
spacing of the kernel, so the constant is the same in all units and at all layers. -/
theorem norm_pairB_blockInvD_le (hK : HasBlockInverseKernelBound hG V D δ B) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (μ : BPt S → Mat) :
    ‖pairB S N (blockInvD S hG (fun _ ↦ True) logM V 1 D μ) μ‖ ≤
      √N * B * summationC1 S.L (1 / 2) δ * ∑ y, hs (μ y) ^ 2 := by
  classical
  let e := bpEquivBPt S
  let M := blockInvD S hG (fun _ ↦ True) logM V 1 D
  let t (y y' : Bp S) : ℂ := (((e y).ay ^ 4 : ℝ) : ℂ) *
    ntr (M (Pi.single (e y') (μ (e y'))) (e y) * μ (e y))
  let K (y y' : Bp S) : ℝ := √N * B * Real.exp (-(δ * dB S y y'))
  have hr (y : Bp S) : ∑ y', K y y' ≤ √N * B * summationC1 S.L (1 / 2) δ := by
    unfold K
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_dB_le hδ hRM y) (by positivity)
  have hc (y' : Bp S) : ∑ y, K y y' ≤ √N * B * summationC1 S.L (1 / 2) δ := by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ le_of_eq ?_) (hr y')
    unfold K dB
    rw [S.dF_comm]
  have ht (y y' : Bp S) : ‖t y y'‖ ≤ K y y' * hs (μ (e y)) * hs (μ (e y')) := by
    have ha : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
    have hay : (e y).ay = a0 S * aB S y := by
      change ((S.L : ℝ) ^ _ * a0 S : ℝ) = _
      rw [mul_comm]
      rfl
    unfold t K
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hay]; positivity), hay]
    have h := norm_blockInvD_single_le hK y y' (μ (e y'))
    have h' := (hs_le_opNorm (NeZero.pos N) _).trans (h.trans (mul_le_mul_of_nonneg_left
      (opNorm_le_sqrt_mul_hs (μ (e y'))) (by positivity)))
    refine (mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h' (hs_nonneg _))) (by positivity)).trans_eq ?_
    rw [zpow_neg, zpow_ofNat]
    linear_combination (B * Real.exp (-(δ * dB S y y')) * √N * hs (μ (e y')) * hs (μ (e y))) *
      mul_inv_cancel₀ (pow_ne_zero 4 ha.ne')
  have hpair : pairB S N (M μ) μ = ∑ y, ∑ y', t y y' := by
    have hμ : M μ = ∑ y', M (Pi.single (e y') (μ (e y'))) := by
      rw [← map_sum, e.sum_comp fun b ↦ Pi.single b (μ b), Finset.univ_sum_single]
    rw [pairB, CriticalConcrete.pairF, ConcretePairing.wpair_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hμ, Finset.sum_apply, Finset.sum_mul, ntr_sum, Finset.mul_sum]
  rw [hpair, ← e.sum_comp fun b ↦ hs (μ b) ^ 2]
  exact ComponentWeight.schur_quadratic t K _ (fun _ _ ↦ by unfold K; positivity) ht hr hc

end WilsonLoop

end CoreLean
