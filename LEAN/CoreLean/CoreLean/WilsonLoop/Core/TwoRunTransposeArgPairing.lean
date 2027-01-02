module

public import CoreLean.WilsonLoop.Core.ParameterGradientValue
public import CoreLean.WilsonLoop.Core.TwoRunCurrentPairing
public import CoreLean.WilsonLoop.Core.TwoRunCurvatureDefect
public import CoreLean.WilsonLoop.Core.TwoRunProductDefect
import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.GradientValueProducts
import CoreLean.WilsonLoop.Core.TrivialCoordinates
import CoreLean.WilsonLoop.Core.TwoRunCurlEstimate
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunLiftPairing
import CoreLean.WilsonLoop.Core.TwoRunMovedField
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.WalkReadable

/-!
# The first transpose in the gradients of two runs

## Main definitions

* `ParameterFamilies.firstTransposeArg` is the argument of the transposed lift in `μ₁`.

## Main statements

* `ParameterFamilies.gradientValue_eq_firstTransposeArg` identifies the argument of the
  first transpose in the value entry of the gradient.
* `ParameterFamilies.firstTransposeArg_eq_divergence` writes this argument as the sum of
  a divergence and a bond product.
* `TwoRunStep.IsTensorFormNear.mono` restricts the tensor form to a smaller ball and
  enlarges the bounds in the estimate of the bond product.
* `TwoRunStep.exists_pair_transposeArg_sub_le` compares the pairings for `μ₁` at one row.
* `TwoRunStep.exists_pair_transposeArgs_sub_le` gives the estimates for `μ₁` and `μ₂` together.

## Implementation notes

Write the argument as a divergence and a bond product. Test these terms against the fine
lift and its average, then pair the difference of the lifts against the coarse argument.
Only the plaquettes and moved fields enter the size estimates, so the bound for `μ₁`
is independent of the size of the second entry.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:gradient-products`,
  `eq:tensor-form`, `eq:two-run-gradient-triple`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  WalkFamilies PairConcrete ConcretePairing SequenceOperators LatticePaths RetainedSmallField
  BlockHolonomies MovedCurvature

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- `𝖭₀(A) + Δ(𝐔)A` at `A = T(A')`, the argument of `Hᵀ` in `μ₁`
(Supplement `eq:gradient-representation`). -/
def firstTransposeArg (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) : Form1 N (SequenceAverages.N0 T) :=
  CoreLean.N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') + hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A')

/-- The value entry with the argument of the first transpose displayed
(Supplement `eq:gradient-representation`). -/
theorem gradientValue_eq_firstTransposeArg (E : ParameterFamilies T hG m n κ)
    (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT)))
    (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) :
    E.gradientValue Yc σ s Φ A' =
      gradAction (aC T) hG Φ.U (E.unshift Yc σ s Φ A') -
        Ds2 (aC T) Φ.U (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) - hessOp' (aC T) hG Φ.U A' -
        E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) A')
          (E.firstTransposeArg Yc σ s Φ A') -
        E.liftTranspose Yc σ s Φ (fderiv ℂ (E.lineariseCubic Yc σ s Φ) A') Φ.J := rfl

/-- The two terms paired with the lift in `μ₁` (Supplement `prop:two-run-gradients`,
`eq:gradient-products`). -/
theorem firstTransposeArg_eq_divergence (E : ParameterFamilies T hG m n κ)
    (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT)))
    (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) (A' : Form1 N (SequenceAverages.N0 T)) :
    E.firstTransposeArg Yc σ s Φ A' =
      Ds2 (aC T) Φ.U (curv (aC T) hG (E.movedConfig Yc σ s Φ A') - curv (aC T) hG Φ.U) +
        bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
          (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) := by
  have hψ : D0 (aC T) Φ.U (0 : Form0 N (SequenceAverages.N0 T)) = 0 :=
    map_zero (D0L (aC T) Φ.U)
  rw [firstTransposeArg, E.N0_add_hessOp_eq, landauDivergenceCurrent, hψ, add_zero]

end ParameterFamilies

namespace TwoRunStep

/-- Bounds for the curvature increment and the product in Supplement `eq:gradient-products`
at an interior bond, given the plaquettes and the size of the field in units of `t`. -/
private theorem norm_curv_sub_and_bondProduct_le {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {X : Form1 N (SequenceAverages.N0 S)} {Y : Set (Site (SequenceAverages.N0 S))} {t e : ℝ}
    (ht : 0 < t) (he : 0 ≤ e)
    (hU : ∀ i, ∀ y ∈ bondsOf Y i, U i y ∈ G.carrier)
    (hX : ∀ i, ∀ y ∈ bondsOf Y i, X i y ∈ G.lie)
    (hsize : ∀ i, ∀ y ∈ bondsOf Y i, t * ‖X i y‖ ≤ 1)
    (hP : PlaqBoundHS U Y (e * (a0 S / t) ^ 2))
    (hW : PlaqBoundHS (expMul (aC S) X U) Y (e * (a0 S / t) ^ 2))
    (μ ν' : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : IsInteriorBond S Y μ x) :
    t ^ 2 * ‖(curv (aC S) hG (expMul (aC S) X U) - curv (aC S) hG U) μ ν' x‖ ≤
        36 * √N * e ∧
      t ^ 3 * ‖bondProduct (gradientCoeff (aC S) U X)
        (curv (aC S) hG (expMul (aC S) X U)) μ x‖ ≤ 36 * √N * e := by
  have ha := a0_pos S
  have hw {i j z} (hz : PlaqIn Y i j z) :=
    sq_mul_norm_curv_le_of_plaqBoundHS hG ha ht (fun i y hy ↦
      expMul_apply_mem_carrier (a0 S) (hX i y hy) (hU i y hy)) hW hz
  constructor
  · simp only [Pi.sub_apply]
    rcases eq_or_ne ν' μ with rfl | hne
    · rw [curv_self, curv_self, sub_zero, norm_zero, mul_zero]
      positivity
    have hp := (hx.2 ν' hne).1
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg t)).trans ?_
    rw [mul_add]
    exact (add_le_add (hw hp) (sq_mul_norm_curv_le_of_plaqBoundHS hG ha ht hU hP hp)).trans
      (by linarith [mul_nonneg (Real.sqrt_nonneg N) he])
  · have hA {i y} (hy : y ∈ bondsOf Y i) : ‖X i y‖ ≤ 1 / t :=
      (le_div_iff₀' ht).2 (hsize i y hy)
    have hF {i y} (hy : PlaqIn Y μ i y) :
        ‖curv (aC S) hG (expMul (aC S) X U) i μ y‖ ≤ √N * e / t ^ 2 :=
      (le_div_iff₀' (pow_pos ht 2)).2 (hw (plaqIn_swap hy))
    have hq : ‖bondProduct (gradientCoeff (aC S) U X)
        (curv (aC S) hG (expMul (aC S) X U)) μ x‖ ≤ 6 * (6 * (1 / t)) * (√N * e / t ^ 2) := by
      refine norm_bondProduct_apply_le μ x (fun i b hi ↦ ?_)
        (fun i hi ↦ ⟨hF (hx.2 i hi).1, hF (hx.2 i hi).2⟩) (by positivity)
      have hp := (hx.2 i hi).2
      have hy : x - unit _ i ∈ bondsOf Y i := ⟨hp.1, hp.2.2.1⟩
      exact norm_gradientCoeff_le ha μ i x b (G.unitary _ (hU _ _ hy)) (hX _ _ hx.1).1
        (hX _ _ hy).1 (hA hx.1) (hA hy)
    refine (mul_le_mul_of_nonneg_left hq (pow_pos ht 3).le).trans_eq ?_
    field_simp
    ring

variable (hG) in
/-- Sizes of the two terms in `μ₁` near the fine support (Supplement `prop:two-run-gradients`).
Linearising numbers are assumed here (expected from `def:two-run-step`). -/
private theorem exists_firstTransposeArg_bounds (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      (∀ μ ν' z, (∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) →
        T.spacing ^ 2 * ‖(curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
          curv (aC T.shift.fine) hG T.quadB.U) μ ν' z‖ ≤ C * (T.α + T.normB A') ∧
        T.spacing ^ 3 * ‖bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U
          (T.famB.unshift Yc σ s T.quadB A'))
          (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A')) μ z‖ ≤
          C * (T.α + T.normB A')) ∧
      ∀ μ ν' x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * a0 T.A) →
        T.spacing ^ 2 * ‖(curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA
          (T.shiftedArgument Yc σ s A')) - curv (aC T.A) hG T.quadA.U) μ ν' x‖ ≤
          C * (T.α + T.normB A') ∧
        T.spacing ^ 3 * ‖bondProduct (gradientCoeff (aC T.A) T.quadA.U
          (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA
            (T.shiftedArgument Yc σ s A'))) μ x‖ ≤ C * (T.α + T.normB A') := by
  obtain ⟨b, hb, hB⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨d, hd, hshift⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  obtain ⟨a, ha, C, hC, hA⟩ := exists_isSmallMovedField hG ν hGc
  have hθ := averageThreshold_pos G hGc ν.L
  have hI := incrementConstant_pos N
  let L := C + incrementConstant N + 1
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨min (min b d) (min (averageThreshold G hGc ν.L)
    (min (a / 3) (1 / (4 * L)))), by unfold L; positivity, 36 * √N * (2 * L),
    by positivity, ?_⟩
  intro T hα Yc σ s hs him A' hA' hr
  simp only [le_min_iff] at hα hr
  let X := T.famB.unshift Yc σ s T.quadB A'
  obtain ⟨hX, hx⟩ := hB T hα.1.1 Yc σ s hs him A' hA' hr.1.1
  have hmove := (hshift T (T.hasSmallPlaquettes_of_α_le hα.2.1) Yc σ s hs A'
    (fun μ z ↦ G.lie_subset_lieC (hA' μ z)) ((T.landauValueNorm_le_normB A').trans hr.1.2)).2
  have ha₀ := T.α_nonneg
  have hx₀ := T.normB_nonneg X
  have hr₀ := T.normB_nonneg A'
  have hY := hA T Yc σ s hs X hX (by linarith only [hx, hα.2.2.1, hr.2.2.1])
  let e := 2 * L * (T.α + T.normB A')
  have he : 0 ≤ e := by unfold e; positivity
  have hsmall : e ≤ 1 := by
    have hL' : 0 < 4 * L := by unfold L; positivity
    have h₁ := (le_div_iff₀' hL').mp hα.2.2.2
    have h₂ := (le_div_iff₀' hL').mp hr.2.2.2
    unfold e
    linarith only [h₁, h₂]
  have hle {K : ℝ} (hkl : K ≤ L) : K * (T.α + T.normB X) ≤ e := by
    rw [show e = L * (2 * (T.α + T.normB A')) by unfold e; ring]
    exact mul_le_mul hkl (by linarith only [hx, ha₀]) (by positivity) hL
  have h₁ := hle (K := C) (by unfold L; linarith)
  have h₂ := hle (K := incrementConstant N) (by unfold L; linarith)
  have h₃ : T.α + T.normB X ≤ e := by
    simpa using hle (K := 1) (by unfold L; linarith)
  -- An eight-step margin in the coarse spacing lies in the fine enlargement.
  have hmargin : 8 * a0 T.A ≤ 4 * sp T.shift.fine.L T.shift.fine.k (T.n + 1 + 1) := by
    have ht := (T.A.sp_shift T.n).ge.trans (T.shift.fine.sp_mono (Nat.le_succ (T.n + 1)))
    change T.spacing ≤ _ at ht
    linarith only [ht, T.thirteen_mul_a0_le_spacing, T.spacing_pos]
  have hnear {z : Site (SequenceAverages.N0 T.shift.fine)}
      {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
      (hz : dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) :=
    mem_sitesB_of_mem_enlargement (T := T) (T.isFullB.mem_enlargement_of_dist hp (hz.trans hmargin))
  rw [mul_assoc (36 * √N)]
  constructor
  · rintro μ ν' z ⟨p, hp, hz⟩
    have hx₁ : T.normB X ≤ 1 := by linarith only [h₃, ha₀, hsmall]
    exact norm_curv_sub_and_bondProduct_le (S := T.shift.fine) T.spacing_pos he
      (fun i y _ ↦ T.gauge i y) (fun i y _ ↦ hX i y)
      (fun i y _ ↦ (T.spacing_mul_norm_le_normB X i y).trans hx₁)
      (T.curvature.mono (fun _ hy ↦ hs.region_subset hy)
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hx₀).trans h₃) (sq_nonneg _)))
      ((hs.plaqBoundHS_expMul hX hx₁).mono subset_rfl (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
      μ ν' z ((hnear hp hz).2 μ)
  · rintro μ ν' x ⟨p, hp, hx⟩
    have hi : IsInteriorBond T.A (T.sitesA Yc σ) μ x := by
      refine isInteriorBond_of_near_two (fun y hy ↦ ?_) μ
      have hd : dist (T.shift.fine.ef (T.fineBase y)) p ≤ 8 * a0 T.A := by
        rw [T.ef_fineBase]
        refine (dist_triangle _ (T.A.ef x) _).trans ?_
        rw [dist_ef_eq]
        have h : (Blocks.dinf y x : ℝ) ≤ 2 := by exact_mod_cast hy
        linarith only [hx, mul_le_mul_of_nonneg_right h (a0_pos T.A).le, a0_pos T.A]
      have hy' := ((hnear hp hd).1 μ ν').1
      change T.shift.fine.ef (T.fineBase y) ∈ ParameterFamilies.region T.A T.m T.n Yc σ at hy'
      rwa [T.ef_fineBase] at hy'
    rw [ParameterFamilies.movedConfig, hmove]
    have hscale := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (a0 T.A / T.spacing))
    exact norm_curv_sub_and_bondProduct_le (S := T.A) T.spacing_pos he hY.config_mem hY.field_mem
      (fun i y hy ↦ (hY.field_le i y hy).trans (h₁.trans hsmall))
      (hY.plaq_le.mono subset_rfl hscale) (hY.plaq_moved_le.mono subset_rfl hscale) μ ν' x hi

open scoped Classical in
variable (hG) in
/-- The difference of the pairings for `μ₁` at one row in Supplement `prop:two-run-gradients`,
with the datum read via `rowsA` in run A. For real parameters, small `α` and small Lie-valued
`A'`, the bound is proportional to `ε_n (α + ‖A'‖^B)`. Linearising numbers and closeness of the
operators are assumed here (expected from `def:two-run-step` and
`lem:two-run-parameter-operators`). -/
theorem exists_pair_transposeArg_sub_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat),
        ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ)
              (T.opsB Yc σ s) (Pi.single row Z)) (T.famB.firstTransposeArg Yc σ s T.quadB A') -
          pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
              (T.opsA Yc σ s) (T.rowsA Yc σ (Pi.single row Z)))
            (T.famA.firstTransposeArg Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))‖ ≤
          C * T.ε * (T.α + T.normB A') * (T.spacing * ‖Z‖) := by
  classical
  obtain ⟨b, hb, B, hB, bounds⟩ := exists_firstTransposeArg_bounds hG hGc hν
  obtain ⟨d, hd, K, hK, defect⟩ := exists_curvDefect_le hG hGc hν
  obtain ⟨p, hp, P, hP, prod⟩ := exists_isTensorFormNear_productDefect hG hGc hν hD
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_pair_curl_sub_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_pair_value_sub_le hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_pair_lift_sub_le hG ν hGc
  obtain ⟨W, hW, hw₀⟩ := exists_weightedNormB_lift_single_le hG ν
  let L := B + K + P
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨min (min b (min d p)) (min (min c₁ c₂) (min c₃ 1)), by positivity,
    (C₁ + C₂) * L * W + C₃ * B, by positivity, ?_⟩
  intro T hT Yc σ s hs him hcl A' hA' hr row Z
  obtain ⟨hα, hpair⟩ := le_min_iff.mp hT
  obtain ⟨hbα, hdefα⟩ := le_min_iff.mp hα
  obtain ⟨hdα, hpα⟩ := le_min_iff.mp hdefα
  obtain ⟨hcurlValue, hliftOne⟩ := le_min_iff.mp hpair
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hcurlValue
  obtain ⟨h₃, -⟩ := le_min_iff.mp hliftOne
  obtain ⟨hrsmall, hrpair⟩ := le_min_iff.mp hr
  obtain ⟨hbr, hdefr⟩ := le_min_iff.mp hrsmall
  obtain ⟨hdr, hpr⟩ := le_min_iff.mp hdefr
  obtain ⟨-, hrLiftOne⟩ := le_min_iff.mp hrpair
  obtain ⟨-, hr₁⟩ := le_min_iff.mp hrLiftOne
  obtain ⟨fine, coarse⟩ := bounds T hbα Yc σ s hs him A' hA' hbr
  let ρ := T.α + T.normB A'
  let M := L * ρ
  have hr₀ := T.normB_nonneg A'
  have hr' : 0 ≤ ρ := add_nonneg T.α_nonneg hr₀
  have hM : 0 ≤ M := mul_nonneg hL hr'
  have hBM : B * ρ ≤ M := mul_le_mul_of_nonneg_right (by unfold L; linarith) hr'
  let w := retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
    (Pi.single row Z)
  let y₀ := layerInitialCenter row.val
  have hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ) :=
    ((T.opsB Yc σ s).H (piFun hG _ (Pi.single row Z))).property
  let A'' := T.shiftedArgument Yc σ s A'
  let WB := T.famB.movedConfig Yc σ s T.quadB A'
  let WA := T.famA.movedConfig Yc σ s T.quadA A''
  let kB := curv (aC T.shift.fine) hG WB - curv (aC T.shift.fine) hG T.quadB.U
  let kA := curv (aC T.A) hG WA - curv (aC T.A) hG T.quadA.U
  let qB := bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U
    (T.famB.unshift Yc σ s T.quadB A')) (curv (aC T.shift.fine) hG WB)
  let qA := bondProduct (gradientCoeff (aC T.A) T.quadA.U
    (T.famA.unshift Yc σ s T.quadA A'')) (curv (aC T.A) hG WA)
  -- The curvature increments and the defect of their average.
  have skew {S : SeqDom} (V U : Config N (SequenceAverages.N0 S)) (i j x) :
      (curv (aC S) hG V - curv (aC S) hG U) j i x =
        -(curv (aC S) hG V - curv (aC S) hG U) i j x := by
    simp only [Pi.sub_apply, curv_antisymm _ hG V i j, curv_antisymm _ hG U i j,
      neg_sub_neg, neg_sub]
  have hcurl := H₁ T h₁ Yc σ s hs y₀ w hw kB kA hM
    (skew (S := T.shift.fine) _ _) (skew (S := T.A) _ _)
    (fun i j z hz ↦ (fine i j z hz).1.trans hBM) (by
      rintro i j x ⟨z, hz, hx⟩
      refine (defect T hdα Yc σ s hs him A' hA' hdr x
        ⟨z, hz, by linarith only [hx, T.thirteen_mul_a0_le_spacing, T.spacing_pos]⟩ i j).trans ?_
      rw [mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by unfold L; linarith) hr') T.ε_pos.le)
  -- The first product alone has tensor remainder of size M a₀/a_n.
  have hvalue := H₂ T h₂ Yc σ s hs y₀ w hw qB (T.firstProductDefect Yc σ s A') hM
    (fun i z hz ↦ (fine i i z hz).2.trans hBM) (by
      intro x₀ hx₀
      obtain ⟨v, ⟨Υ, q, hq⟩, -⟩ := prod T hpα Yc σ s hs him hcl A' hA' hpr x₀ hx₀
      have hPr := mul_le_of_le_one_right hP hr₁
      exact ⟨v, Υ, q, hq.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
        (by unfold L; linarith only [hPr, hB, hK]) hr') le_rfl (mul_nonneg (mul_nonneg hP hr₀) hr')
        (div_nonneg (a0_pos _).le T.spacing_pos.le)⟩)
  have hprod : T.firstProductDefect Yc σ s A' =
      firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U qB - qA := by
    rw [firstProductDefect_eq_localProductDefect, localProductDefect_eq, T.shift.firstFormLiftT_eq]
    rfl
  rw [hprod, sub_sub_cancel] at hvalue
  have hε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left T.a0_div_spacing_le_ε hC₂) hM) (T.weightedNormB_nonneg y₀ w)
  have hpair := (norm_add_le _ _).trans (add_le_add hcurl (hvalue.trans hε))
  rw [← add_mul, ← add_mul, ← add_mul] at hpair
  have htest := hpair.trans (mul_le_mul_of_nonneg_left (hw₀ T Yc σ s hs row Z)
    (mul_nonneg (mul_nonneg (add_nonneg hC₁ hC₂) T.ε_pos.le) hM))
  -- The remaining term pairs the difference of the lifts with the coarse argument.
  have hlift := H₃ T h₃ Yc σ s hs kA 0 qA (M := B * ρ) (by
    intro i j x hx
    obtain ⟨hk, hq⟩ := coarse i j x hx
    exact ⟨hk, by simpa using mul_nonneg hB hr', hq⟩) row Z
  have hψ : D0 (aC T.A) T.quadA.U (0 : Form0 N (SequenceAverages.N0 T.A)) = 0 :=
    map_zero (D0L (aC T.A) T.quadA.U)
  rw [hψ, add_zero, map_sub, LinearMap.sub_apply] at hlift
  rw [ParameterFamilies.firstTransposeArg_eq_divergence,
    ParameterFamilies.firstTransposeArg_eq_divergence,
    ← sub_add_sub_cancel _ (pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w)
      (Ds2 (aC T.A) T.quadA.U kA + qA))]
  refine (norm_add_le _ _).trans (le_trans ?_ ((add_le_add htest hlift).trans_eq ?_))
  · rw [map_add, map_add, add_sub_add_comm]
  · unfold M ρ
    ring

open scoped Classical in
variable (hG) in
/-- The one-row estimates for both transposes in Supplement `eq:gradient-representation`
at real parameters, with a common threshold and constant. Linearising numbers and closeness
of the operators are assumed here (expected from `def:two-run-step` and
`lem:two-run-parameter-operators`). -/
theorem exists_pair_transposeArgs_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat),
      (∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
        ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ)
              (T.opsB Yc σ s) (Pi.single row Z)) (T.famB.firstTransposeArg Yc σ s T.quadB A') -
          pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
              (T.opsA Yc σ s) (T.rowsA Yc σ (Pi.single row Z)))
            (T.famA.firstTransposeArg Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))‖ ≤
          C * T.ε * (T.α + T.normB A') * (T.spacing * ‖Z‖)) ∧
      ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ)
              (T.opsB Yc σ s) (Pi.single row Z)) T.quadB.J -
          pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
              (T.opsA Yc σ s) (T.rowsA Yc σ (Pi.single row Z))) T.quadA.J‖ ≤
          C * T.ε * T.γ * (T.spacing * ‖Z‖) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_pair_transposeArg_sub_le hG hGc hν hD
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_pair_current_sub_le hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, by positivity, fun T hT Yc σ s hs him hcl row Z ↦
    ⟨fun A' hA' hr ↦ ?_, ?_⟩⟩
  · have := T.ε_pos.le
    have := T.α_nonneg
    have := T.normB_nonneg A'
    have := T.spacing_pos.le
    refine (H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs him hcl A' hA'
      (hr.trans (min_le_left _ _)) row Z).trans ?_
    gcongr
    linarith
  · have := T.ε_pos.le
    have := T.γ_nonneg
    have := T.spacing_pos.le
    refine (H₂ T (hT.trans (min_le_right _ _)) Yc σ s hs row Z).trans ?_
    gcongr
    linarith

end TwoRunStep
end CoreLean.WilsonLoop
