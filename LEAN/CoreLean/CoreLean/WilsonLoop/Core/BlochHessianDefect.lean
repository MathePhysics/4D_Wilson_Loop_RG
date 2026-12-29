module

public import CoreLean.ConcretePairing
public import CoreLean.OpNorm
public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.Core.CellNorms

/-!
# The Hessian defect on a Bloch cell

## Main definitions

* `cellHessianDefect` is the complex pairing of Supplement `S-eq:hessian-defect` on a cell.
* `cellDefectBound` is the minimum of the two bounds in `S-eq:defect-bloch`.

## Main statements

* `PairConcrete.hs_defect1_le` and `PairConcrete.norm_ntr_defect1_mul_le` are the estimates on one
  bond.
* `sum_expect_hs_mul_le_cellDefectBound` adds these estimates up over a cell.
* `norm_cellHessianDefect_le` proves both estimates for arbitrary Bloch momenta.
* `half_pairForm1_defect1_eq_card_mul_cellHessianDefect` relates the torus form, at any
  spacing, to the cell sum when the three momenta add to zero.
* `norm_inv_card_mul_half_pairForm1_defect1_le` bounds the torus form per cell.
* `norm_half_ntr_brk_single_mul_single` computes the commutator pairing on matrix units, where
  the constant `√N` is attained up to a factor two.

## Implementation notes

The pairing is complex bilinear in the two fields, as in `PairConcrete.Data.hessianDefectForm`.
The character of a conjugated test field already includes the minus sign. The weight
`η⁴` is the reciprocal of the number of sites in the cell. We average over sites and
sum over the four directions. The bounds need the periodicity of the norms only
(`IsHsPeriodic`), on a cell even that of the site field alone, since it is evaluated also
at the far endpoint of each bond.

## References

Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-eq:defect-bloch`,
`S-prop:top-level` (b)–(c) and Core `eq:gauge-defect`, `lem:norms`.
-/

@[expose] public section

open Finset AddAction
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open PairConcrete RegularAverages

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The commutator estimate in the normalised Hilbert–Schmidt norm (Core `lem:norms`).
Compare `norm_brk_le` in the operator norm. The factor two cancels the half in
Supplement `S-eq:hessian-defect`, giving the choice `c_𝒩 = √N` throughout. -/
theorem hs_brk_le (X Y : Mat) :
    hs (brk X Y) ≤ 2 * Real.sqrt N * hs X * hs Y := by
  calc
    _ ≤ hs (X * Y) + hs (Y * X) := hs_sub_le' _ _
    _ ≤ ‖X‖ * hs Y + hs Y * ‖X‖ :=
      add_le_add (hs_mul_le_opNorm_mul_hs _ _) (hs_mul_le_hs_mul_opNorm _ _)
    _ = 2 * ‖X‖ * hs Y := by ring
    _ ≤ 2 * (Real.sqrt N * hs X) * hs Y :=
      mul_le_mul_of_nonneg_right (by gcongr; exact opNorm_le_sqrt_mul_hs X) (hs_nonneg _)
    _ = _ := by ring

/-- The normalised Hilbert–Schmidt norm of a matrix unit is `1 / √N`. -/
theorem hs_single_one (i j : Fin N) : hs (Matrix.single i j (1 : ℂ)) = (Real.sqrt N)⁻¹ := by
  rw [hs, hs2, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one, ntr,
    Matrix.trace_single_eq_same, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.ofReal_re, Real.sqrt_inv]

/-- **The commutator pairing on matrix units**, which are values of `𝔤^c` for `U(N)`: the pairing
`½ ntr ([X, A] J)` is `√N / 2` times the product of the normalised norms. So in the estimate of this
pairing which `hs_brk_le` gives, with the constant `c_𝒩 = √N`, the constant is sharp up to a factor
two and cannot be independent of `N`. This concerns the values at one bond, not the bound on a cell
in `S-eq:defect-bloch`. -/
theorem norm_half_ntr_brk_single_mul_single {i j : Fin N} (h : i ≠ j) :
    ‖(2 : ℂ)⁻¹ * ntr (brk (Matrix.single i j 1) (Matrix.single j i 1) * Matrix.single i i 1)‖ =
      Real.sqrt N / 2 * (hs (Matrix.single i j (1 : ℂ)) * hs (Matrix.single j i (1 : ℂ)) *
        hs (Matrix.single i i (1 : ℂ))) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
  have hb : brk (Matrix.single i j (1 : ℂ)) (Matrix.single j i 1) * Matrix.single i i 1 =
      Matrix.single i i 1 := by
    simp [brk, sub_mul, h.symm]
  rw [hb, ntr, Matrix.trace_single_eq_same, mul_one, norm_mul, norm_inv, norm_inv,
    Complex.norm_ofNat, Complex.norm_natCast, hs_single_one, hs_single_one, hs_single_one]
  field_simp
  rw [Real.sq_sqrt hN'.le]

/-- The pointwise bound of the gauge defect `X_λ(A)` of `S-eq:hessian-defect` by the values at the
bond and its two ends. Transport by a group element preserves `hs`. -/
theorem PairConcrete.hs_defect1_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (l : Form0 N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    hs (defect1 U l A μ x) ≤
      2 * Real.sqrt N * hs (A μ x) * (hs (l x) + hs (l (x + unit n μ))) := by
  simp only [defect1, LinearMap.mk₂_apply]
  refine (hs_sub_le' _ _).trans ?_
  rw [hs_smul, hs_smul, Complex.norm_I, one_mul, one_mul]
  refine (add_le_add (hs_brk_le _ _) (hs_brk_le _ _)).trans_eq ?_
  rw [GaugeGroup.hs_Ad (hU μ x)]
  ring

/-- The contribution of a single positive bond to `S-eq:hessian-defect`, including
the half and both endpoints. -/
theorem PairConcrete.norm_ntr_defect1_mul_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    ‖(2 : ℂ)⁻¹ * ntr (defect1 U l A μ x * j μ x)‖ ≤
      Real.sqrt N * hs (j μ x) * (hs (A μ x) * (hs (l x) + hs (l (x + unit n μ)))) := by
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hs_defect1_le hU l A μ x) (hs_nonneg _)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
  ring

namespace WilsonLoop

variable {D : Type*} [Fintype D] (s : D → Site n)

/-- The normalised cell sum of `S-eq:hessian-defect` with an independent complex current.
Compare `half_pairForm1_defect1_valForm1L2` for the real form. -/
def cellHessianDefect (U : Config N n) (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) : ℂ :=
  ∑ μ, 𝔼 t, (2 : ℂ)⁻¹ * ntr (defect1 U l A μ (s t) * j μ (s t))

/-- The right hand side of `S-eq:defect-bloch` with `d = 4` and the very same
`c_𝒩 = √N` as in the pointwise estimate `PairConcrete.norm_ntr_defect1_mul_le`. -/
def cellDefectBound (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) : ℝ :=
  2 * 4 * Real.sqrt N * cellBondSup s j *
    min (cellSiteSup s l * cellBondL2 s A) (cellBondSup s A * cellSiteL2 s l)

theorem cellDefectBound_nonneg (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) :
    0 ≤ cellDefectBound s j l A :=
  mul_nonneg (mul_nonneg (by positivity) (cellBondSup_nonneg s j)) <|
    le_min (mul_nonneg (cellSiteSup_nonneg s l) (cellBondL2_nonneg s A))
      (mul_nonneg (cellBondSup_nonneg s A) (cellSiteL2_nonneg s l))

section Bloch

variable [NeZero n] {H : Type*} [AddCommGroup H] {ρ : H →+ Site n}
  (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ))
  {U : Config N n} (j : Form1 N n) {l : Form0 N n} (A : Form1 N n)

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

/-- Either endpoint of a positive bond gives the same estimate in `S-eq:defect-bloch`, the mean
of the norms being unchanged by the shift `v`. -/
private theorem expect_hs_mul_le [Finite H] (hl : IsHsPeriodic ρ l) (μ : Fin 4) (v : Site n) :
    (𝔼 t, hs (A μ (ι t)) * hs (l (ι t + v))) ≤
      min (cellSiteSup ι l * cellBondL2 ι A) (cellBondSup ι A * cellSiteL2 ι l) := by
  apply le_min
  · calc
      _ ≤ 𝔼 t, hs (A μ (ι t)) * cellSiteSup ι l :=
        expect_le_expect fun _ _ ↦
          mul_le_mul_of_nonneg_left (hl.hs_le_cellSiteSup c _) (hs_nonneg _)
      _ ≤ _ := by
        rw [← expect_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((expect_hs_le_cellSiteL2 ι (A μ)).trans
          (cellSiteL2_le_cellBondL2 ι A μ)) (cellSiteSup_nonneg _ _)
  · calc
      _ ≤ 𝔼 t, cellBondSup ι A * hs (l (ι t + v)) :=
        expect_le_expect fun t _ ↦ mul_le_mul_of_nonneg_right
          (hs_le_cellBondSup ι A μ t) (hs_nonneg _)
      _ ≤ _ := by
        rw [← mul_expect, hl.expect_hs_add c]
        exact mul_le_mul_of_nonneg_left (expect_hs_le_cellSiteL2 ι l) (cellBondSup_nonneg _ _)

/-- **The majorant of the pairing on one cell** (Supplement `S-eq:defect-bloch`): the bounds of
`PairConcrete.norm_ntr_defect1_mul_le` on the bonds of a cell add up to the two bounds of the
source. Only the norms of the site field have to be periodic, since this field alone is evaluated
outside the cell. -/
theorem sum_expect_hs_mul_le_cellDefectBound [Finite H] (hl : IsHsPeriodic ρ l) :
    (∑ μ, 𝔼 t, Real.sqrt N * hs (j μ (ι t)) *
        (hs (A μ (ι t)) * (hs (l (ι t)) + hs (l (ι t + unit n μ))))) ≤
      cellDefectBound ι j l A := by
  let B := min (cellSiteSup ι l * cellBondL2 ι A) (cellBondSup ι A * cellSiteL2 ι l)
  let C := Real.sqrt N * cellBondSup ι j
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (cellBondSup_nonneg _ _)
  calc
    _ ≤ ∑ _μ : Fin 4, C * (B + B) := by
      refine sum_le_sum fun μ _ ↦ ?_
      calc
        _ ≤ 𝔼 t, C * (hs (A μ (ι t)) * (hs (l (ι t)) + hs (l (ι t + unit n μ)))) :=
          expect_le_expect fun t _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hs_le_cellBondSup ι j μ t) (Real.sqrt_nonneg _))
            (mul_nonneg (hs_nonneg _) (add_nonneg (hs_nonneg _) (hs_nonneg _)))
        _ ≤ _ := by
          rw [← mul_expect]
          refine mul_le_mul_of_nonneg_left ?_ hC
          simp only [mul_add, expect_add_distrib]
          exact add_le_add (by simpa only [add_zero] using expect_hs_mul_le c A hl μ 0)
            (expect_hs_mul_le c A hl μ (unit n μ))
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold C B cellDefectBound
      push_cast
      ring

/-- **The two bounds for the Bloch pairing** (Supplement `S-eq:defect-bloch`).
The same pointwise constant works at every level and on every torus. The current
and bond field may even be arbitrary on the cell. -/
theorem norm_cellHessianDefect_le [Finite H] (hU : LatticeKappa.IsGField G U)
    (hl : IsHsPeriodic ρ l) : ‖cellHessianDefect ι U j l A‖ ≤ cellDefectBound ι j l A :=
  ((norm_sum_le _ _).trans <| sum_le_sum fun μ _ ↦ (RCLike.norm_expect_le (K := ℂ)).trans <|
    expect_le_expect fun t _ ↦ norm_ntr_defect1_mul_le hU j l A μ (ι t)).trans
    (sum_expect_hs_mul_le_cellDefectBound c j A hl)

/-- **The torus pairing is the number of cells times the cell pairing**
(Supplement `S-eq:hessian-defect`, `S-eq:defect-bloch`), at any spacing `a`: the integrand is
periodic on a periodic background when the three Bloch characters sum to zero, and the cell has the
volume `a⁴ |D|`. This is the trilinear counterpart of
`Representation.piSum_blochWave_blochWave`. -/
theorem half_pairForm1_defect1_eq_card_mul_cellHessianDefect [Fintype H]
    (hU : ∀ g μ x, U μ (ρ g + x) = U μ x) {j A : Form1 N n}
    {χ ψ ξ : AddChar H ℂ} (hl : ∀ g x, l (ρ g + x) = χ g • l x)
    (hA : ∀ g μ x, A μ (ρ g + x) = ψ g • A μ x)
    (hj : ∀ g μ x, j μ (ρ g + x) = ξ g • j μ x) (hχ : χ + ψ + ξ = 0) (a : ℂ) :
    2⁻¹ * ConcretePairing.pairForm1 a (defect1 U l A) j =
      Fintype.card H * (a ^ 4 * Fintype.card D * cellHessianDefect ι U j l A) := by
  let := AddAction.compHom (Site n) ρ
  rw [ConcretePairing.pairForm1_apply, pair1, cellHessianDefect, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  let f (x : Site n) := (2 : ℂ)⁻¹ * ntr (defect1 U l A μ x * j μ x)
  have hi (g : H) (x : Site n) : f (ρ g + x) = f x := by
    have hd : defect1 U l A μ (ρ g + x) = defect1 U (χ g • l) (ψ g • A) μ x := by
      simp only [defect1, LinearMap.mk₂_apply, add_assoc, hl, hA, hU, Pi.smul_apply]
    have he : χ g * ψ g * ξ g = 1 := by
      rw [← AddChar.add_apply, ← AddChar.add_apply, hχ, AddChar.zero_apply]
    simp only [f, hd, hj, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_mul_assoc,
      mul_smul_comm, ntr_smul, ← mul_assoc]
    linear_combination 2⁻¹ * ntr (defect1 U l A μ x * j μ x) * he
  calc
    _ = a ^ 4 * ∑ x, f x := by
      simp only [pair0, f, ← mul_sum]
      ring
    _ = _ := by
      rw [c.sum_eq_card_smul_sum_of_invariant f hi, ← Fintype.card_mul_expect, nsmul_eq_mul]
      ring

/-- **The pairing of `S-eq:defect-bloch` on the torus, per cell**, at any spacing `a`. The factor
`|a|⁴ |D|` is the volume of the cell, which is one at the fine spacing of the source. The norms of
the three fields have to be periodic; the background need not be, and the characters of Bloch fields
need not add up to zero. -/
theorem norm_inv_card_mul_half_pairForm1_defect1_le [Fintype H] (hU : LatticeKappa.IsGField G U)
    (hj : ∀ μ, IsHsPeriodic ρ (j μ)) (hl : IsHsPeriodic ρ l) (hA : ∀ μ, IsHsPeriodic ρ (A μ))
    (a : ℂ) :
    ‖(Fintype.card H : ℂ)⁻¹ * (2⁻¹ * ConcretePairing.pairForm1 a (defect1 U l A) j)‖ ≤
      ‖a‖ ^ 4 * Fintype.card D * cellDefectBound ι j l A := by
  let := AddAction.compHom (Site n) ρ
  let f (μ : Fin 4) (x : Site n) : ℝ :=
    Real.sqrt N * hs (j μ x) * (hs (A μ x) * (hs (l x) + hs (l (x + unit n μ))))
  have hf (μ : Fin 4) (g : H) (x : Site n) : f μ (ρ g + x) = f μ x := by
    simp only [f, add_assoc, hj μ g, hA μ g, hl g]
  have hsum : ‖2⁻¹ * ConcretePairing.pairForm1 a (defect1 U l A) j‖ ≤
      ‖a‖ ^ 4 * ∑ μ, ∑ x, f μ x := by
    rw [ConcretePairing.pairForm1_apply, pair1, mul_sum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)
    rw [pair0, mul_sum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [mul_left_comm, norm_mul, norm_pow]
    gcongr
    exact norm_ntr_defect1_mul_le hU j l A μ x
  have hc : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  calc
    _ ≤ _ := hsum
    _ = Fintype.card H * (‖a‖ ^ 4 * Fintype.card D * ∑ μ, 𝔼 t, f μ (ι t)) := by
      simp only [fun μ ↦ c.sum_eq_card_smul_sum_of_invariant (f μ) (hf μ), nsmul_eq_mul, ← mul_sum,
        ← Fintype.card_mul_expect]
      ring
    _ ≤ _ := by
      gcongr
      exact sum_expect_hs_mul_le_cellDefectBound c j A hl

end Bloch

end WilsonLoop

end CoreLean
