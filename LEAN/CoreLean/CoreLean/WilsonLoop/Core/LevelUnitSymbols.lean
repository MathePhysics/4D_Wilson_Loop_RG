module

public import CoreLean.WilsonLoop.Core.LandauOperatorCLM
public import CoreLean.WilsonLoop.Core.LevelLandauSymbols
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Bound

/-!
# The data of the Landau operators of a level on the periodic parts, in the units of the level

The symbols of the curvature, of the gradient and of the averages of the level `j` at `U = 1`, on
the Hilbert spaces of the cells, on the periodic parts of the fields (`phaseTwist` at the positions
of the points in the cell) and in the units in which the spacing `L^j` of the level is `1`: the
curvature and the gradient are multiplied by `L^j`, and the average of the gauge parameters by
`√𝖺_j`. In these units the coefficients of `Δ'_𝖺` and of `Δ_𝖺` are `1`, and the operators are
`L^{2j}` times those in the units of the fine lattice.

The derivatives of the four families in the momentum are at most `16 L^{-(n+1-j)}`, the ratio of the
spacing of the level and of the top lattice, whose dual is the torus of the momenta. The norms of
the averages are at most `1`; those of the curvature and of the gradient are not bounded uniformly
in the level, and nothing here needs them.

## Main definitions

* `ZeroCouplingSetting.unitCurvature`, `.unitGradient`, `.unitAverage`, `.unitGaugeAverage`.

## Main statements

* `ZeroCouplingSetting.hasFDerivBound_unitCurvature` and its companions: the derivatives.
* `ZeroCouplingSetting.constraintLaplacianL_unit`, `ZeroCouplingSetting.landauOperatorL_unit`,
  `ZeroCouplingSetting.averageInverseSqL_unit`, `ZeroCouplingSetting.averageCovarianceL_unit`: the
  operators formed from the four families are those of the symbols `levelDeltaPSymbol`,
  `levelDeltaASymbol`.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:current-terms` (d); Core `def:operators`(ii)–(iv).
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

section Box

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V) {s : ℕ} [NeZero s]

/-- The symbol of the curvature is a differentiable function of the momentum. -/
theorem differentiable_phaseTwist_boxCurvatureSymbol
    {x' : (Fin 4 × Fin 4) × (Fin 4 → Fin s) → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {x : Fin 4 × (Fin 4 → Fin s) → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} :
    Differentiable ℝ (phaseTwist x' x fun p ↦ e.cellL e (boxCurvatureSymbol (V := V) s 1 p)) := by
  simp only [boxCurvatureSymbol_eq_boxStencilSymbol]
  exact differentiable_phaseTwist_cellL_boxStencilSymbol e e x

/-- The symbol of the gradient is a differentiable function of the momentum. -/
theorem differentiable_phaseTwist_boxGradientSymbol (a : ℝ)
    {x' : Fin 4 × (Fin 4 → Fin s) → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} :
    Differentiable ℝ (phaseTwist x' (boxPosition s) fun p ↦
      e.cellL e (boxGradientSymbol (V := V) s (a : ℂ) p)) := fun p ↦ by
  simp only [cellL_boxGradientSymbol]
  rw [phaseTwist_comp (φ' := fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2),
    phaseTwist_cellL_funLeft_snd]
  exact (differentiable_phaseTwist_cellL_boxStencilSymbol e e _ p).clm_comp_restrictScalars
    (differentiableAt_const _)

end Box

/-! ### The units -/

section Units

open SequenceOperators

variable {L : ℕ}

/-- The coefficients `𝖺_j` of Core `def:operators` at `𝖺 = 1` are at least `1/2`. -/
theorem half_le_aseq (hL : 3 ≤ L) (j : ℕ) : 1 / 2 ≤ aseq 1 L j := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast (Nat.le_succ 2).trans hL
  refine le_trans ?_ (SmallFieldCoercivity.aseq_mem L (Nat.one_le_of_lt hL) j).1
  have h : ((L : ℝ) ^ 2)⁻¹ ≤ (2 ^ 2)⁻¹ := by gcongr
  linarith

/-- The unit `√𝖺_j` of the average of the gauge parameters is at most `1`. -/
theorem sqrt_aseq_le_one (hL : 0 < L) (j : ℕ) : √(aseq 1 L j) ≤ 1 :=
  Real.sqrt_le_one.2 (SmallFieldCoercivity.aseq_mem L hL j).2

/-- `a^m (a^n)⁻¹ = (a^(n - m))⁻¹` for `m ≤ n`: the spacing of a level over that of the top
lattice. -/
private theorem pow_mul_inv_pow_of_le {a : ℝ} (ha : a ≠ 0) {m n : ℕ} (h : m ≤ n) :
    a ^ m * (a ^ n)⁻¹ = (a ^ (n - m))⁻¹ := by
  rw [← inv_pow a (n - m), inv_pow_sub₀ ha h, mul_comm]

end Units

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4))

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

local notation "e₀" => LieSpace.realForm G.lieInput_of_compactSpace

/-- **The curvature on the periodic parts in the units of the level `j`**, times `1/√2`, so that its
square is the Hessian. -/
def unitCurvature : PiLp 2 (fun _ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ (e₀).WithInner) →L[ℂ]
    PiLp 2 fun _ : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) ↦ (e₀).WithInner :=
  ((L ^ j * (√2)⁻¹ : ℝ) : ℂ) • phaseTwist (fun b ↦ boxPosition _ b.2) (fun a ↦ boxPosition _ a.2)
    (fun p ↦ (e₀).cellL e₀ (P.curvatureSymbol n p)) p

/-- **The gradient on the periodic parts in the units of the level `j`.** -/
def unitGradient : PiLp 2 (fun _ : Fin 4 → Fin (L ^ (n + 1)) ↦ (e₀).WithInner) →L[ℂ]
    PiLp 2 fun _ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ (e₀).WithInner :=
  ((L ^ j : ℝ) : ℂ) • phaseTwist (fun a ↦ boxPosition _ a.2) (boxPosition _)
    (fun p ↦ (e₀).cellL e₀ (P.levelGaugeSymbol n 0 p)) p

/-- **The average `Q_j(1)` on the periodic parts.** -/
def unitAverage : PiLp 2 (fun _ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ (e₀).WithInner) →L[ℂ]
    PiLp 2 fun _ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ (e₀).WithInner :=
  phaseTwist (fun b ↦ boxPosition _ b.2) (fun a ↦ boxPosition _ a.2)
    (fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)) p

/-- **The average `P_j(1)` on the periodic parts**, times `√𝖺_j`. -/
def unitGaugeAverage : PiLp 2 (fun _ : Fin 4 → Fin (L ^ (n + 1)) ↦ (e₀).WithInner) →L[ℂ]
    PiLp 2 fun _ : Fin 4 → Fin (L ^ (n + 1 - j)) ↦ (e₀).WithInner :=
  ((√(aseq 1 L j) : ℝ) : ℂ) • phaseTwist (boxPosition _) (boxPosition _)
    (fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) p

variable {n j}

/-! ### The derivatives -/

theorem hasFDerivBound_unitCurvature (hj : j ≤ n + 1) :
    HasFDerivBound (P.unitCurvature n j) (16 * ((L : ℝ) ^ (n + 1 - j))⁻¹) p := by
  have := P.neZero_pow (n + 1)
  have h : HasFDerivBound (phaseTwist
      (fun b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ b.2)
      (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
      fun p ↦ (e₀).cellL e₀ (P.curvatureSymbol n p)) (16 / ((L ^ (n + 1) : ℕ) : ℝ)) p :=
    .of_forall_norm_le (by positivity) (differentiable_phaseTwist_boxCurvatureSymbol e₀ p)
      fun u ↦ P.norm_fderiv_phaseTwist_curvatureSymbol_le p u n
  refine (h.const_smul ((L ^ j * (√2)⁻¹ : ℝ) : ℂ)).mono ?_
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast P.odd_L.pos.ne'
  have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul_inv_pow_of_le hL hj,
    Nat.cast_pow, div_eq_mul_inv]
  have h3 : (0 : ℝ) ≤ (L : ℝ) ^ j * (16 * ((L : ℝ) ^ (n + 1))⁻¹) := by positivity
  nlinarith

/-- **The derivative of the symbol of the gradient of a level** on the periodic parts. -/
theorem hasFDerivBound_levelGaugeSymbol (hj : j ≤ n + 1) :
    HasFDerivBound (phaseTwist
      (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ a.2) (boxPosition _)
      fun p ↦ (e₀).cellL e₀ (P.levelGaugeSymbol n j p)) (8 * ((L : ℝ) ^ (n + 1))⁻¹) p :=
  haveI := P.neZero_pow (n + 1 - j)
  .of_forall_norm_le (by positivity)
    (differentiable_phaseTwist_boxGradientSymbol e₀ ((L : ℝ) ^ j) p)
    fun u ↦ P.norm_fderiv_phaseTwist_levelGaugeSymbol_le p u hj

theorem hasFDerivBound_unitGradient (hj : j ≤ n + 1) :
    HasFDerivBound (P.unitGradient n j) (16 * ((L : ℝ) ^ (n + 1 - j))⁻¹) p := by
  have h := (P.hasFDerivBound_levelGaugeSymbol (n := n) p (Nat.zero_le _)).const_smul
    ((L ^ j : ℝ) : ℂ)
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast P.odd_L.pos.ne'
  refine HasFDerivBound.mono h ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul_inv_pow_of_le hL hj]
  have h3 : (0 : ℝ) ≤ (L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹ := by positivity
  linarith

theorem hasFDerivBound_unitAverage (hj : j ≤ n + 1) :
    HasFDerivBound (P.unitAverage n j) (16 * ((L : ℝ) ^ (n + 1 - j))⁻¹) p := by
  refine .of_forall_norm_le (by positivity)
    (P.differentiableAt_phaseTwist_levelAverageSymbol p hj) fun u ↦
      (P.norm_fderiv_phaseTwist_levelAverageSymbol_le p u hj).trans ?_
  rw [Nat.cast_pow, div_eq_mul_inv]
  gcongr
  norm_num

theorem hasFDerivBound_unitGaugeAverage (hj : j ≤ n + 1) :
    HasFDerivBound (P.unitGaugeAverage n j) (16 * ((L : ℝ) ^ (n + 1 - j))⁻¹) p := by
  have h : HasFDerivBound (phaseTwist (boxPosition (L ^ (n + 1 - j))) (boxPosition (L ^ (n + 1)))
      fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p))
      (6 / ((L ^ (n + 1 - j) : ℕ) : ℝ)) p :=
    .of_forall_norm_le (by positivity)
      (P.differentiableAt_phaseTwist_levelGaugeAverageSymbol p hj) fun u ↦
        P.norm_fderiv_phaseTwist_levelGaugeAverageSymbol_le p u hj
  refine (h.const_smul ((√(aseq 1 L j) : ℝ) : ℂ)).mono ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.cast_pow, div_eq_mul_inv]
  have h3 : (0 : ℝ) ≤ ((L : ℝ) ^ (n + 1 - j))⁻¹ := by positivity
  nlinarith [sqrt_aseq_le_one P.odd_L.pos j, Real.sqrt_nonneg (aseq 1 L j)]

/-! ### The norms of the averages -/

theorem norm_unitAverage_le (hj : j ≤ n + 1) : ‖P.unitAverage n j p‖ ≤ 1 :=
  norm_phaseTwist.trans_le (P.norm_cellL_levelAverageSymbol_le p hj)

theorem norm_unitGaugeAverage_le (hj : j ≤ n + 1) : ‖P.unitGaugeAverage n j p‖ ≤ 1 := by
  rw [unitGaugeAverage, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_phaseTwist]
  exact (mul_le_mul (sqrt_aseq_le_one P.odd_L.pos j) (P.norm_cellL_levelGaugeAverageSymbol_le p hj)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-! ### The operators -/

/-- **`Δ'_𝖺` in the units of the level.** -/
theorem constraintLaplacianL_unit :
    constraintLaplacianL (P.unitGradient n j p) (P.unitGaugeAverage n j p) 1 =
      ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) • phaseTwist (boxPosition _) (boxPosition _)
        (fun p ↦ (e₀).cellL e₀ (P.levelDeltaPSymbol n j p)) p := by
  have hL : (L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne')
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  rw [unitGradient, unitGaugeAverage]
  refine (constraintLaplacianL_smul_smul (𝕜 := ℂ) (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) _ _
    (r := (L : ℝ) ^ j) ?_).trans ?_
  · rw [Real.sq_sqrt ha.le, pow_mul', mul_div_cancel₀ _ (pow_ne_zero 2 hL)]
  · simp only [levelDeltaPSymbol, RealForm.cellL_constraintLaplacian]
    rw [phaseTwist_constraintLaplacianL (φ₂ := fun a ↦ boxPosition _ a.2) (φ₃ := boxPosition _)]
    rfl

/-- The square of the curvature is the Hessian. -/
theorem adjoint_unitCurvature_comp_self :
    adjoint (P.unitCurvature n j p) ∘L P.unitCurvature n j p =
      ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) • phaseTwist (fun a ↦ boxPosition _ a.2)
        (fun a ↦ boxPosition _ a.2) (fun p ↦ (e₀).cellL e₀ (P.hessianSymbol n p)) p := by
  rw [unitCurvature]
  refine (adjoint_ofReal_smul_comp_ofReal_smul (𝕜 := ℂ) _ _).trans ?_
  simp only [hessianSymbol, map_smul, RealForm.cellL_comp e₀ e₀, ← RealForm.adjoint_cellL]
  rw [phaseTwist_const_smul, phaseTwist_comp (φ' := fun b ↦ boxPosition _ b.2), phaseTwist_adjoint,
    smul_smul]
  have h : ((L : ℝ) ^ j * (√2)⁻¹) ^ 2 = ((L : ℝ) ^ j) ^ 2 * (1 / 2) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  congr 1
  refine (congrArg Complex.ofReal h).trans ?_
  push_cast
  rfl

/-- **`Δ_𝖺` in the units of the level.** -/
theorem landauOperatorL_unit :
    landauOperatorL (adjoint (P.unitCurvature n j p) ∘L P.unitCurvature n j p)
        (P.unitGradient n j p) (P.unitAverage n j p) (P.unitGaugeAverage n j p) 1 1 =
      ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) • phaseTwist (fun a ↦ boxPosition _ a.2)
        (fun a ↦ boxPosition _ a.2) (fun p ↦ (e₀).cellL e₀ (P.levelDeltaASymbol n j p)) p := by
  have hL : (L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne')
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  rw [adjoint_unitCurvature_comp_self, unitGradient, unitGaugeAverage, unitAverage]
  refine (landauOperatorL_smul_smul (𝕜 := ℂ) (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) _ _ _ _
    (r := (L : ℝ) ^ j) hL (Real.sqrt_pos.2 ha).ne' ?_).trans ?_
  · rw [Real.sq_sqrt ha.le, pow_mul', mul_div_cancel₀ _ (pow_ne_zero 2 hL)]
  · have h := phaseTwist_landauOperatorL (h := fun p ↦ (e₀).cellL e₀ (P.hessianSymbol n p))
      (D := fun p ↦ (e₀).cellL e₀ (P.levelGaugeSymbol n 0 p))
      (Q := fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p))
      (B := fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p))
      (φ₁ := boxPosition _) (φ₂ := fun a ↦ boxPosition _ a.2) (φ₃ := boxPosition _)
      (φ₄ := fun b ↦ boxPosition _ b.2) (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹
    simp only [levelDeltaASymbol, RealForm.cellL_landauOperator, ← pow_mul']
    exact congrArg _ (congrFun h p).symm

/-- **`P G'² P^*` in the units of the level.** -/
theorem averageInverseSqL_unit :
    averageInverseSqL (constraintLaplacianL (P.unitGradient n j p) (P.unitGaugeAverage n j p) 1)
        (P.unitGaugeAverage n j p) =
      ((√(aseq 1 L j) ^ 2 * ((((L : ℝ) ^ j) ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) •
        phaseTwist (boxPosition _) (boxPosition _) (fun p ↦ (e₀).cellL e₀
          ((cellForm (Fin 4 → Fin (L ^ (n + 1)))).averageInverseSq
            (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))) (P.levelDeltaPSymbol n j p)
              (P.levelGaugeAverageSymbol n j p))) p := by
  have hL : ((L : ℝ) ^ j) ^ 2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne'))
  have h := phaseTwist_averageInverseSqL (φ₁ := boxPosition _) (φ₃ := boxPosition _)
    (B := fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p))
    fun p ↦ (e₀).cellL e₀ (P.levelDeltaPSymbol n j p)
  rw [constraintLaplacianL_unit, unitGaugeAverage]
  refine (averageInverseSqL_smul_smul (𝕜 := ℂ) _ _ hL _).trans ?_
  simp only [RealForm.cellL_averageInverseSq]
  exact congrArg _ (congrFun h p).symm

/-- **`Q Δ_𝖺⁻¹ Q^*` in the units of the level.** -/
theorem averageCovarianceL_unit :
    averageCovarianceL (landauOperatorL (adjoint (P.unitCurvature n j p) ∘L P.unitCurvature n j p)
        (P.unitGradient n j p) (P.unitAverage n j p) (P.unitGaugeAverage n j p) 1 1)
        (P.unitAverage n j p) =
      (((((L : ℝ) ^ j) ^ 2)⁻¹ : ℝ) : ℂ) • phaseTwist (fun b ↦ boxPosition _ b.2)
        (fun b ↦ boxPosition _ b.2) (fun p ↦ (e₀).cellL e₀
          ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).averageCovariance
            (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelDeltaASymbol n j p)
              (P.levelAverageSymbol n j p))) p := by
  have hL : ((L : ℝ) ^ j) ^ 2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast P.odd_L.pos.ne'))
  have h := phaseTwist_averageCovarianceL (φ₂ := fun a ↦ boxPosition _ a.2)
    (φ₄ := fun b ↦ boxPosition _ b.2) (h := fun p ↦ (e₀).cellL e₀ (P.levelDeltaASymbol n j p))
    (Q := fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p))
  rw [landauOperatorL_unit, unitAverage]
  refine (averageCovarianceL_smul (𝕜 := ℂ) _ _ hL).trans ?_
  simp only [RealForm.cellL_averageCovariance]
  exact congrArg _ (congrFun h p).symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop
