module

public import CoreLean.WilsonLoop.Core.FormMass
public import CoreLean.WilsonLoop.Core.StraightLiftComplement
public import CoreLean.WilsonLoop.Core.TwoRunQuadraticRows
import CoreLean.CubeRepCharts
import CoreLean.PairQuadraticProbe
import CoreLean.WilsonLoop.Core.TwoRunConstraintTranspose
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields

/-!
# One column of the quadratic error of two runs, in the sum of the norms of the rows

For a form `δ` of run A which is carried by one bond, Supplement `eq:parameter-residual` compares
`𝖢^{(2)B}(X, 𝓛δ)` with `𝖢^{(2)A}(Q₁X, δ)`.  The sum of the norms of the difference over the rows of
run A in `Z(σ)` is bounded here, with the factor `ε_n` and the factor `(a₀/a_n)⁴` of the kernel of
the average.

## Main statements

* `WalkLocal.retainedTripleSetQuadratic_apply_eq_zero`: a row of `𝖢^{(2)}` vanishes if the second
  form vanishes on the support of its average.
* `TwoRunStep.fderiv_nearRemainder_apply`: the differential of the cut-off remainder.
* `TwoRunStep.exists_mass_fderiv_fderiv_nearRemainder_le`: the second differential at `0` of the
  cut-off remainder `r₁`, in the sums of the norms, with the factor `a₀/a_n`.
* `TwoRunStep.exists_tsum_norm_rowsA_quadratic_sub_le`: the bound of the column.

## Implementation notes

The second differential of `r₁` is the limit of the difference quotients of its differential, so its
bound follows from the one of the differential at small forms.  The values of `δ` are arbitrary
matrices, and not in `𝔤ᶜ`, since the transposes are tested on them.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:moved-average`(ii),
  (iii), `lem:form-lift`.
* Core `eq:remainder-transposes`, `lem:constraint-remainder`.
-/

public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages WalkLocal WalkFamilies
  ConcretePairing PairConcrete SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **A row of `𝖢^{(2)}` reads the second form on the support of its average** (Core
`lem:constraint-remainder`): it vanishes if that form vanishes there. -/
theorem WalkLocal.retainedTripleSetQuadratic_apply_eq_zero {S : SeqDom}
    {Z : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : retainedTripleSetRows (S := S) Z)
    (h : ContDiffAt ℂ 2 (remMap S (fun _ ↦ True) lg U c.val) 0)
    (A : Form1 N (SequenceAverages.N0 S)) {B : Form1 N (SequenceAverages.N0 S)}
    (hB : ∀ e ∈ layerAverageSupport S c.val, B e.2 e.1 = 0) :
    retainedTripleSetQuadratic Z U A B c = 0 := by
  refine (C2_congr_support S U c.val hn h A B A 0 (fun _ _ ↦ rfl) hB).trans ?_
  rw [map_zero, Pi.zero_apply]

namespace WilsonLoop.TwoRunStep

variable {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The differential of the cut-off remainder is the cut-off of the one of `r₁`, where `r₁` is
differentiable at the bonds near `Z(σ)`. -/
theorem fderiv_nearRemainder_apply {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (h : ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing) →
      DifferentiableAt ℂ (fun W ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k)
        T.quadB.U (a0 T.shift.fine) W μ x) X)
    (W : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    fderiv ℂ (T.nearRemainder Yc σ) X W =
      Form1.cutOff (fun _ x ↦ ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing) fun μ x ↦
        fderiv ℂ (fun V ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (a0 T.shift.fine) V μ x) X W := by
  classical
  have key (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
      HasFDerivAt (fun V ↦ T.nearRemainder Yc σ V μ x)
        (if ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing then
          fderiv ℂ (fun V ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) V μ x) X else 0) X := by
    split_ifs with hx
    · exact (h μ x hx).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun V ↦ nearRemainder_apply_of_dist_le hx V μ)
    · exact (hasFDerivAt_const 0 X).congr_of_eventuallyEq
        (.of_forall fun V ↦ nearRemainder_apply_eq_zero hx V μ)
  rw [(hasFDerivAt_pi.2 fun μ ↦ hasFDerivAt_pi.2 (key μ)).fderiv]
  funext μ x
  by_cases hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing
  · refine Eq.trans ?_ (Form1.cutOff_apply_of_mem hx).symm
    simp only [ContinuousLinearMap.coe_pi', ite_eq_left hx]
    rfl
  · refine Eq.trans ?_ (Form1.cutOff_apply_of_notMem hx).symm
    simp only [ContinuousLinearMap.coe_pi', ite_eq_right hx, zero_apply]

variable (hG ν) in
/-- **The second differential at `0` of the remainder `r₁`**, cut off to the bonds near `Z(σ)`, in
the sums of the norms (Supplement `lem:moved-average`(iii), as used for `eq:parameter-residual`):
for `α ≤ c` the sum of the norms of `D²r₁(0)(X, W)` is at most `C (a₀/a_n) ‖X‖_{∞,(-1)}` times that
of `W`.  The forms `X` and `W` are arbitrary. -/
theorem exists_mass_fderiv_fderiv_nearRemainder_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X W : Form1 N (SequenceAverages.N0 T.shift.fine),
        Form1.mass (fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 X W) ≤
          C * (a0 T.A / T.spacing) *
            landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X * Form1.mass W := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_contDiffAt_nearRemainder hG ν hGc
  obtain ⟨r, hr, C, hC, H₂⟩ := exists_mass_cutOff_fderiv_firstRemainder_le hG ν hGc
  refine ⟨min c₁ (averageThreshold G hGc ν.L), lt_min hc₁ (averageThreshold_pos G hGc ν.L), C, hC,
    fun T hT Yc σ s hs X W ↦ ?_⟩
  obtain ⟨hd, hd₀⟩ := H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs
  have ha := a0_pos T.A
  have haB := a0_pos T.shift.fine
  have ht := T.spacing_pos
  set K := C * (a0 T.A / T.spacing)
  have hK : 0 ≤ K := by positivity
  have hsmul (c : ℂ) : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) (c • X) =
      ‖c‖ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
    rw [← retainedLinearisingFineScale_norm, ← retainedLinearisingFineScale_norm, map_smul,
      norm_smul]
  -- The differential at a small form.
  have hsmall (Y : Form1 N (SequenceAverages.N0 T.shift.fine))
      (hY : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) Y ≤ r) :
      Form1.mass (fderiv ℂ (T.nearRemainder Yc σ) Y W) ≤
        K * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) Y * Form1.mass W := by
    obtain ⟨hm, hdiff⟩ := H₂ T (T.hasSmallPlaquettes_of_α_le (hT.trans (min_le_right _ _))) Y hY
      (fun _ x ↦ ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing) fun μ y ⟨p, hp, hpy⟩ ↦
        hs.boxR_subset_of_dist_zB (zA_subset_zB hs hp) (hpy.trans (by linarith)) μ
    rw [fderiv_nearRemainder_apply hdiff]
    have hY₀ := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) Y
    refine le_of_mul_le_mul_left ((hm W).trans ?_) (pow_pos ha 4)
    rw [mul_left_comm (a0 T.A ^ 4)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Form1.mass_nonneg W))
      (mul_nonneg hK hY₀)
    exact pow_le_pow_left₀ haB.le T.a0_fine_le_a0 4
  -- The difference quotients of the differential.
  have hd' := (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hlim := hd'.hasFDerivAt.lim X (c := fun n : ℕ ↦ (n : ℂ)) (l := atTop)
    (by simpa using tendsto_natCast_atTop_atTop)
  have hlim' := (Form1.continuous_mass.tendsto _).comp
    (((ContinuousLinearMap.apply ℂ _ W).continuous.tendsto _).comp hlim)
  have hnorm : Tendsto (fun n : ℕ ↦ ‖((n : ℂ))⁻¹‖ *
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X)
  refine le_of_tendsto hlim' ?_
  filter_upwards [hnorm.eventually_le_const hr, eventually_ne_atTop 0] with n hn hn₀
  have hn₁ : ‖(n : ℂ)‖ ≠ 0 := by simpa using hn₀
  have h := hsmall ((n : ℂ)⁻¹ • X) ((hsmul _).trans_le hn)
  simp only [Function.comp_apply, zero_add, hd₀, sub_zero, ContinuousLinearMap.apply_apply,
    smul_apply, Form1.mass_smul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  rw [hsmul, norm_inv]
  field_simp

variable (hG) in
/-- **One column of the quadratic error** (Supplement `prop:two-run-parameter-fields`,
`eq:parameter-residual`; Core `eq:remainder-transposes`): for `α ≤ c`, a form `X` of run B and the
form `δ` of run A with the value `Z` at one bond, the sum of the norms of
`𝖢^{(2)B}(X, 𝓛δ) - 𝖢^{(2)A}(Q₁X, δ)` over the rows of run A in `Z(σ)` is at most
`C ε_n (a₀/a_n)⁴ ‖Z‖ ‖X‖_{∞,(-1)}`.  The matrix `Z` and the form `X` are arbitrary: no values in
`𝔤ᶜ` are needed.  The bounds of the rows of the two constraint remainders are assumed here through
`ν.IsLinearising hG` (expected from Core `lem:constraint-remainder`). -/
theorem exists_tsum_norm_rowsA_quadratic_sub_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      ∀ (i : Fin 4) (x : Site (SequenceAverages.N0 T.A)) (Z : Matrix (Fin N) (Fin N) ℂ),
        (∑' r : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          ‖T.rowsA Yc σ (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ)
            T.quadB.U X (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k)
              T.quadB.U (single1 i x Z))) r -
            retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
              (T.shift.fieldMap T.quadB.U X) (single1 i x Z) r‖) ≤
        C * T.ε * (a0 T.A / T.spacing) ^ 4 * ‖Z‖ *
          landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_rowsA_quadratic_eq hG hGc hν
  obtain ⟨c₂, hc₂, C, hC, H₂⟩ := exists_mass_fderiv_fderiv_nearRemainder_le hG ν hGc
  obtain ⟨c₃, hc₃, H₃⟩ := exists_sum_norm_Qseq_quadA_le hG ν hGc
  obtain ⟨c₄, hc₄, C', hC', H₄⟩ := exists_firstFormLift_single1_near hG ν
  refine ⟨min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),
    24 * (C * C'), by positivity, fun T hT Yc σ s hs X i x Z ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, hT₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  have hε := T.ε_pos
  have hX := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) X
  rw [tsum_fintype]
  by_cases hx : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * T.spacing
  · -- Near `Z(σ)` the lift is a right inverse of `Q₁`, and the average of the remainder is left.
    obtain ⟨hmass, hQ, -⟩ := H₄ T hT₄ Yc σ s hs i x hx Z
    set W := firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (single1 i x Z)
    set R := fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 X W
    have hR : Form1.mass ((2 : ℂ)⁻¹ • R) ≤ 2⁻¹ * (C * T.ε *
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X * (C' * ‖Z‖)) := by
      rw [Form1.mass_smul, norm_inv, RCLike.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((H₂ T hT₂ Yc σ s hs X W).trans ?_) (by norm_num)
      have := T.a0_div_spacing_le_ε
      have := Form1.mass_nonneg W
      gcongr
      exact hmass
    have hsum := (H₃ T hT₃ Yc σ s hs ((2 : ℂ)⁻¹ • R)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) (by norm_num))
    rw [H₁ T hT₁ Yc σ s hs X W, hQ]
    simp only [Pi.add_apply, add_sub_cancel_left]
    refine le_of_mul_le_mul_left (hsum.trans_eq ?_) (pow_pos ht 4)
    field_simp
    ring
  · -- Far from `Z(σ)` the rows of the two runs do not read the forms.
    push Not at hx
    obtain ⟨B⟩ := hν.exists_rowBounds
    have hA := (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).1
    have hB := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
    have hnA := RetainedSmallField.level_size_all T.A (by
      have := T.A.mM_le; have := T.termsA.three_le; omega)
    have hnB := RetainedSmallField.level_size_all T.shift.fine (by
      have := T.shift.fine.mM_le; have := T.termsB.three_le; omega)
    refine (Finset.sum_eq_zero fun c _ ↦ ?_).trans_le (by positivity)
    rw [T.rowsA_apply Yc σ s hs, retainedTripleSetQuadratic_apply_eq_zero hnB _
        (hB _).analytic_zero.contDiffAt _ fun e he ↦
          firstFormLift_single1_eq_zero_of_far hx Z (averageBonds_of_mem _ he),
      retainedTripleSetQuadratic_apply_eq_zero hnA c (hA c).analytic_zero.contDiffAt _ fun e he ↦
        single1_eq_zero_of_far hs hx Z (averageBonds_of_mem c he), sub_zero, norm_zero]

end WilsonLoop.TwoRunStep

end CoreLean
