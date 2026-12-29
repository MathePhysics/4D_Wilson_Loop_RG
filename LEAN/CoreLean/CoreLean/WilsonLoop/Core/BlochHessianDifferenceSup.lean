module

public import CoreLean.WilsonLoop.Core.HessianDifferenceOn
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationConj
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexificationConj

/-!
# The Hessian difference on Bloch fields, from the suprema of the gauge parameters

The bound of `S-eq:hessian-difference` per cell in the form in which Supplement `S-prop:top-level`
(c) uses it: the current enters through its supremum, a field `A` through its norm over one cell,
and its gauge parameter `φ_A` through the suprema of `φ_A` and `Dφ_A`.

## Main statements

* `sqrt_card_mul_cellBondL2_extendHom_le`: the norm over one cell of a Bloch field in the range of
  an operator bounded in `ℓ²`.
* `norm_inv_card_mul_symm_hessianDifferenceForm_le_of_le`: if `√|D|` times the norm per cell of
  `A`, `‖φ_A‖_∞` and `‖Dφ_A‖_∞` are at most `κ`, and those of `A'` at most `κ'`, then the symmetric
  part of `β(A', A)` per cell is at most `32 √N ‖j‖_∞ κ κ'`.
* `norm_inv_card_mul_sesqExtend_hessianDifferenceOn_le`: the same for the operator `Tᵀ K(U, j) T`
  (`hessianDifferenceOn`) at vectors with Bloch values.

## References

* Supplement `S-eq:hessian-difference`, `S-eq:defect-bloch`, `S-prop:top-level` (c).
-/

@[expose] public section

open AddAction Finset LinearMap Representation
open _root_.CoreLean.GaugeGroup
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The conjugation of `𝔤^c` is an isometry**: it is the adjoint of the matrices. -/
theorem norm_realForm_conjₛₗ (Z : G.lieCSubmodule hG) : ‖(realForm hG).conjₛₗ Z‖ = ‖Z‖ := by
  change ‖((realForm hG).conjₛₗ Z : Matrix (Fin N) (Fin N) ℂ)‖ = ‖(Z : Matrix (Fin N) (Fin N) ℂ)‖
  rw [coe_realForm_conjₛₗ_apply, Matrix.l2_opNorm_conjTranspose]

theorem norm_piLp_realForm_conjₛₗ {ι : Type*} [Fintype ι] (f : ι → G.lieCSubmodule hG) :
    ‖(RealForm.piLp (fun _ : ι ↦ realForm hG) 2).conjₛₗ f‖ = ‖f‖ :=
  congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ ↦ NNReal.eq (norm_realForm_conjₛₗ (f i)))

end CoreLean.GaugeGroup.LieSpace

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

local notation "𝔤ᶜ" => G.lieCSubmodule hG

section Cell

variable {D : Type*} [Fintype D] (s : D → Site n)

private theorem hs_coe_le (v : 𝔤ᶜ) : hs (v : Matrix (Fin N) (Fin N) ℂ) ≤ ‖v‖ :=
  hs_le_opNorm (NeZero.pos N) _

theorem cellSiteSup_valLieC_le (l : Site n → 𝔤ᶜ) :
    cellSiteSup s (LieSpace.valLieC hG _ l) ≤ ‖l‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun t ↦ by
    rw [Real.norm_of_nonneg (hs_nonneg _)]
    exact (hs_coe_le hG (l (s t))).trans (norm_le_pi_norm l _)

theorem cellBondSup_valForm1LieC_le (f : Fin 4 × Site n → 𝔤ᶜ) :
    cellBondSup s (valForm1LieC hG n f) ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦ by
    rw [Real.norm_of_nonneg (cellSiteSup_nonneg _ _)]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun t ↦ ?_
    rw [Real.norm_of_nonneg (hs_nonneg _)]
    exact (hs_coe_le hG (f (μ, s t))).trans (norm_le_pi_norm f _)

/-- The norm over one cell is at most twice the supremum, for the four directions. -/
theorem cellBondL2_valForm1LieC_le (f : Fin 4 × Site n → 𝔤ᶜ) :
    cellBondL2 s (valForm1LieC hG n f) ≤ 2 * ‖f‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h (μ : Fin 4) : 𝔼 t, hs (valForm1LieC hG n f μ (s t)) ^ 2 ≤ ‖f‖ ^ 2 := by
    rcases isEmpty_or_nonempty D with hD | hD
    · simp
    · exact expect_le univ_nonempty fun t _ ↦ pow_le_pow_left₀ (hs_nonneg _)
        ((hs_coe_le hG (f (μ, s t))).trans (norm_le_pi_norm f _)) 2
  exact (sum_le_sum fun μ _ ↦ h μ).trans_eq (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring)

/-- `S-eq:defect-bloch` with the supremum of the gauge parameter and the norm of the field. -/
theorem lieCCellDefectBound_le (j : Fin 4 × Site n → 𝔤ᶜ) (l : Site n → 𝔤ᶜ)
    (A : Fin 4 × Site n → 𝔤ᶜ) : lieCCellDefectBound hG s j l A ≤
      8 * √N * ‖j‖ * (√(Fintype.card D) * ‖l‖) *
        (√(Fintype.card D) * cellBondL2 s (valForm1LieC hG n A)) := by
  have h : cellBondSup s (valForm1LieC hG n j) *
      min (cellSiteSup s (LieSpace.valLieC hG _ l) * cellBondL2 s (valForm1LieC hG n A))
        (cellBondSup s (valForm1LieC hG n A) * cellSiteL2 s (LieSpace.valLieC hG _ l)) ≤
      ‖j‖ * (‖l‖ * cellBondL2 s (valForm1LieC hG n A)) := by
    refine mul_le_mul (cellBondSup_valForm1LieC_le hG s j) ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (cellSiteSup_valLieC_le hG s l) (cellBondL2_nonneg s _)))
      (le_min ?_ ?_) (norm_nonneg j)
    · exact mul_nonneg (cellSiteSup_nonneg _ _) (cellBondL2_nonneg _ _)
    · exact mul_nonneg (cellBondSup_nonneg _ _) (cellSiteL2_nonneg _ _)
  calc _ = Fintype.card D * (8 * √N) * (cellBondSup s (valForm1LieC hG n j) *
        min (cellSiteSup s (LieSpace.valLieC hG _ l) * cellBondL2 s (valForm1LieC hG n A))
          (cellBondSup s (valForm1LieC hG n A) * cellSiteL2 s (LieSpace.valLieC hG _ l))) := by
        rw [lieCCellDefectBound, cellDefectBound]
        ring
    _ ≤ Fintype.card D * (8 * √N) *
        (‖j‖ * (‖l‖ * cellBondL2 s (valForm1LieC hG n A))) := by gcongr
    _ = √(Fintype.card D) * √(Fintype.card D) * (8 * √N) *
        (‖j‖ * (‖l‖ * cellBondL2 s (valForm1LieC hG n A))) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = _ := by ring

end Cell

section Bloch

variable {D : Type*} [Fintype D] {H : Type*} [AddCommGroup H] [Fintype H] {ρ : H →+ Site n}
  (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ))

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

omit [NeZero N] [NeZero n] [Fintype H] in
/-- A Bloch `1`-form has periodic norms. -/
theorem isHsPeriodic_valForm1LieC [Finite H] {χ : AddChar H ℂ} {f : Fin 4 × Site n → 𝔤ᶜ}
    (hf : ∀ g b, f (b.1, ρ g + b.2) = χ g • f b) (μ : Fin 4) :
    IsHsPeriodic ρ (valForm1LieC hG n f μ) :=
  .of_smul (χ := χ) fun g x ↦ congrArg Subtype.val (hf g (μ, x))

omit [NeZero N] [NeZero n] [Fintype H] in
/-- A Bloch `0`-form has periodic norms. -/
theorem isHsPeriodic_valLieC [Finite H] {χ : AddChar H ℂ} {l : Site n → 𝔤ᶜ}
    (hl : ∀ g x, l (ρ g + x) = χ g • l x) : IsHsPeriodic ρ (LieSpace.valLieC hG _ l) :=
  .of_smul (χ := χ) fun g x ↦ congrArg Subtype.val (hl g x)

/-- **The norm per cell of a Bloch field** (`cellBondL2`, Supplement `S-eq:defect-bloch`) from its
energy on the torus. -/
theorem card_mul_sq_cellBondL2_le {b : ℝ} (hb : ∀ v : 𝔤ᶜ,
      ‖v‖ ≤ b * ‖(LieSpace.realForm hG).toWithInner v‖) {χ : AddChar H ℂ}
    {f : Fin 4 × Site n → 𝔤ᶜ} (hf : ∀ g b, f (b.1, ρ g + b.2) = χ g • f b) :
    Fintype.card H * (√(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n f)) ^ 2 ≤
      b ^ 2 * ‖(LieSpace.realForm hG).cellEquiv _ f‖ ^ 2 := by
  let := AddAction.compHom (Site n) ρ
  let := AddAction.prodSnd H (Fin 4) (Site n)
  have hf' : f ∈ (translation ℂ 𝔤ᶜ H (Fin 4 × Site n)).isotypic χ := fun g ↦ funext (hf g)
  rcases isEmpty_or_nonempty D with hD | hD
  · rw [Fintype.card_eq_zero (α := D)]
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hD' : 0 < √(Fintype.card D) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have h₁ := cellBondL2_eq_norm_toLp ι (A := valForm1LieC hG n f)
    (f := fun p : Fin 4 × D ↦ hs (valForm1LieC hG n f p.1 (c.equiv (0, p.2))))
    fun μ t ↦ Real.norm_of_nonneg (hs_nonneg _)
  have h₂ := (LieSpace.realForm hG).card_mul_sum_sq_norm_of_mem_isotypic (c.prodSnd (Fin 4)) hf'
  rw [h₁, mul_inv_cancel_left₀ hD'.ne', PiLp.norm_sq_eq_of_L2, ← h₂, mul_left_comm,
    mul_sum _ _ (b ^ 2)]
  gcongr with p
  rw [Real.norm_of_nonneg (hs_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (hs_nonneg _) ((hs_coe_le hG _).trans (hb _)) 2

omit [Fintype H] in
/-- **The norm per cell of a Bloch field in the range of a bounded operator**: a bound `C` in `ℓ²`
bounds the norm over one cell by the supremum of the argument, with the number of the points of a
cell of the argument. -/
theorem sqrt_card_mul_cellBondL2_extendHom_le [Finite H] {X D' : Type*} [Fintype X] [Fintype D']
    [AddAction H X] (c' : FundamentalChart H D' X) {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hC : 0 ≤ C) (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm hG).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm hG).toWithInner v‖)
    {T : LieSpace.L2 hG X →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)} (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    {χ : AddChar H ℂ} {x : X → 𝔤ᶜ}
    (hx : ∀ g b, (RealForm.piLp (fun _ : X ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2) T x (b.1, ρ g + b.2) =
      χ g • (RealForm.piLp (fun _ : X ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2) T x b) :
    √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n
        ((RealForm.piLp (fun _ : X ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2) T x)) ≤
      b * C * √(Fintype.card D') * a * ‖x‖ := by
  cases nonempty_fintype H
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := card_mul_sq_cellBondL2_le hG c hb hx
  have h₂ := RealForm.norm_toWithInner_extendHom_le
    (RealForm.piLp (fun _ : X ↦ LieSpace.realForm hG) 2)
    (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2) hC hT x
  rw [RealForm.norm_toWithInner_piLp, RealForm.norm_toWithInner_piLp] at h₂
  have h₃ := (LieSpace.realForm hG).sq_norm_cellEquiv_le c' ha₀ ha x
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (cellBondL2_nonneg _ _))
    (by positivity)).1 (le_of_mul_le_mul_left ?_ hH)
  calc _ ≤ b ^ 2 * (C * ‖(LieSpace.realForm hG).cellEquiv X x‖) ^ 2 := h₁.trans (by gcongr)
    _ = b ^ 2 * C ^ 2 * ‖(LieSpace.realForm hG).cellEquiv X x‖ ^ 2 := by ring
    _ ≤ b ^ 2 * C ^ 2 * (Fintype.card H * (Fintype.card D' * (a * ‖x‖) ^ 2)) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

variable {U : Config N n} (hU : LatticeKappa.IsGField G U)
  {j A' A : Fin 4 × Site n → G.lieCSubmodule hG}
  {Dd : (Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Site n → G.lieCSubmodule hG)}
  {φ : (Fin 4 × Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Site n → G.lieCSubmodule hG)}
  (hj : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n j μ))
  (hA' : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n A' μ))
  (hφ' : IsHsPeriodic ρ (LieSpace.valLieC hG _ (φ A')))
  (hDφ' : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n (Dd (φ A')) μ))
  (hA : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n A μ))
  (hφ : IsHsPeriodic ρ (LieSpace.valLieC hG _ (φ A)))
  (hDφ : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n (Dd (φ A)) μ))

include hU hj hA' hφ' hDφ' hA hφ hDφ in
/-- **The symmetric part of the Hessian difference per cell, from the suprema of the gauge
parameters** (Supplement `S-prop:top-level` (c)): if `√|D|` times the norm of `A` over one cell,
`‖φ_A‖_∞` and `‖Dφ_A‖_∞` are at most `κ`, and those of `A'` at most `κ'`, it is at most
`32 √N ‖j‖_∞ κ κ'`. -/
theorem norm_inv_card_mul_symm_hessianDifferenceForm_le_of_le {κ κ' : ℝ}
    (h₁' : √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n A') ≤ κ')
    (h₂' : √(Fintype.card D) * ‖φ A'‖ ≤ κ') (h₃' : √(Fintype.card D) * ‖Dd (φ A')‖ ≤ κ')
    (h₁ : √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n A) ≤ κ)
    (h₂ : √(Fintype.card D) * ‖φ A‖ ≤ κ) (h₃ : √(Fintype.card D) * ‖Dd (φ A)‖ ≤ κ) :
    ‖(Fintype.card H : ℂ)⁻¹ *
        (2⁻¹ * (hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A' A +
          hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A A'))‖ ≤
      32 * √N * ‖j‖ * κ * κ' := by
  have hκ : 0 ≤ κ := le_trans (by positivity) h₂
  have hκ' : 0 ≤ κ' := le_trans (by positivity) h₂'
  have hc : 0 ≤ 8 * √N * ‖j‖ := by positivity
  have hr := Real.sqrt_nonneg (Fintype.card D : ℝ)
  have key {l : Site n → 𝔤ᶜ} {F : Fin 4 × Site n → 𝔤ᶜ} {x y : ℝ} (hx : 0 ≤ x)
      (hl : √(Fintype.card D) * ‖l‖ ≤ x)
      (hF : √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n F) ≤ y) :
      lieCCellDefectBound hG ι j l F ≤ 8 * √N * ‖j‖ * x * y :=
    (lieCCellDefectBound_le hG ι j l F).trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hc) hF
      (mul_nonneg hr (cellBondL2_nonneg _ _)) (mul_nonneg hc hx))
  have h2 {F : Fin 4 × Site n → 𝔤ᶜ} {y : ℝ} (hF : √(Fintype.card D) * ‖F‖ ≤ y) :
      √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n F) ≤ 2 * y := by
    linarith [mul_le_mul_of_nonneg_left (cellBondL2_valForm1LieC_le hG ι F) hr]
  refine (norm_inv_card_mul_symm_hessianDifferenceForm_le hG c hU hj hA' hφ' hA hφ hDφ'
    hDφ).trans ?_
  linarith [key hκ' h₂' h₁, key hκ h₂ h₁', key hκ h₂ (h2 h₃'), key hκ' h₂' (h2 h₃)]

end Bloch

section Values

local notation "e₀" => RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2
local notation "e₁" => RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2

omit [NeZero N] [NeZero n] in
/-- The conjugation keeps the norm over one cell. -/
theorem cellBondL2_valForm1LieC_conjₛₗ {D : Type*} [Fintype D] (s : D → Site n)
    (f : Fin 4 × Site n → 𝔤ᶜ) : cellBondL2 s (valForm1LieC hG n ((e₁).conjₛₗ f)) =
      cellBondL2 s (valForm1LieC hG n f) := by
  have h (μ : Fin 4) (x : Site n) : hs (valForm1LieC hG n ((e₁).conjₛₗ f) μ x) =
      hs (valForm1LieC hG n f μ x) := by
    rw [valForm1LieC_apply, valForm1LieC_apply, RealForm.piLp_conjₛₗ_apply,
      LieSpace.coe_realForm_conjₛₗ_apply, hs_conjTranspose]
  simp only [cellBondL2, h]

variable {D : Type*} [Fintype D] {H : Type*} [AddCommGroup H] [Fintype H] {ρ : H →+ Site n}
  (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ)) {V V₁ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₁] [Module ℂ V₁] (e : RealForm V V₁)

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

/-- **The Hessian difference on the values of a map, per cell** (Supplement `S-prop:top-level` (c),
`S-eq:defect-bloch`): for a complex current `j` and vectors `x`, `y` with Bloch values `T̃x`, `T̃y`,
if `√|D|` times the norm of `T̃x` over one cell and the suprema of its gauge parameter and of the
gradient of that are at most `κ`, and those of `T̃y` at most `κ'`, then the form of
`Tᵀ K(U, j) T` per cell is at most `32 √N ‖j‖_∞ κ' κ`. -/
theorem norm_inv_card_mul_sesqExtend_hessianDifferenceOn_le {U : Config N n}
    (hU : LatticeKappa.IsGField G U)
    {Dd : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)}
    {φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n)}
    {T : V →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)}
    (hD : (siteTranslationRep ρ hG).IsIntertwiningMap (bondTranslationRep ρ hG) Dd)
    (hφ : (bondTranslationRep ρ hG).IsIntertwiningMap (siteTranslationRep ρ hG) φ)
    {χ χ₁ χ₂ : AddChar H ℂ} {j : Fin 4 × Site n → G.lieCSubmodule hG}
    (hj : ∀ g b, j (b.1, ρ g + b.2) = χ g • j b) {x y : V₁}
    (hx : ∀ g b, e.extendHom (e₁) T x (b.1, ρ g + b.2) = χ₁ g • e.extendHom (e₁) T x b)
    (hy : ∀ g b, e.extendHom (e₁) T y (b.1, ρ g + b.2) = χ₂ g • e.extendHom (e₁) T y b) {κ κ' : ℝ}
    (h₁ : √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n (e.extendHom (e₁) T x)) ≤ κ)
    (h₂ : √(Fintype.card D) * ‖(e₁).extendHom (e₀) φ (e.extendHom (e₁) T x)‖ ≤ κ)
    (h₃ : √(Fintype.card D) *
      ‖(e₀).extendHom (e₁) Dd ((e₁).extendHom (e₀) φ (e.extendHom (e₁) T x))‖ ≤ κ)
    (h₁' : √(Fintype.card D) * cellBondL2 ι (valForm1LieC hG n (e.extendHom (e₁) T y)) ≤ κ')
    (h₂' : √(Fintype.card D) * ‖(e₁).extendHom (e₀) φ (e.extendHom (e₁) T y)‖ ≤ κ')
    (h₃' : √(Fintype.card D) *
      ‖(e₀).extendHom (e₁) Dd ((e₁).extendHom (e₀) φ (e.extendHom (e₁) T y))‖ ≤ κ') :
    ‖(Fintype.card H : ℂ)⁻¹ * e.sesqExtend (innerₗ V)
      ((e₁).extendLinear (e.extendHom e ∘ₗ hessianDifferenceOn hG U Dd φ T) j x) y‖ ≤
      32 * √N * ‖j‖ * κ' * κ := by
  let := AddAction.compHom (Site n) ρ
  let := AddAction.prodSnd H (Fin 4) (Site n)
  have hb := isComplexification_bondTranslationRep ρ hG
  have hs := isComplexification_siteTranslationRep ρ hG
  have hy' : (e₁).conjₛₗ (e.extendHom (e₁) T y) ∈
      (translation ℂ 𝔤ᶜ H (Fin 4 × Site n)).isotypic (-χ₂) :=
    hb.conjₛₗ_mem_isotypic fun g ↦ funext (hy g)
  have hφ₁ {ψ : AddChar H ℂ} {f : Fin 4 × Site n → 𝔤ᶜ}
      (hf : f ∈ (translation ℂ 𝔤ᶜ H (Fin 4 × Site n)).isotypic ψ) :
      (e₁).extendHom (e₀) φ f ∈ (translation ℂ 𝔤ᶜ H (Site n)).isotypic ψ :=
    mapsTo_isotypic (hb.isIntertwiningMap_extendHom hs hφ) ψ hf
  have hD₁ {ψ : AddChar H ℂ} {f : Site n → 𝔤ᶜ}
      (hf : f ∈ (translation ℂ 𝔤ᶜ H (Site n)).isotypic ψ) :
      (e₀).extendHom (e₁) Dd f ∈ (translation ℂ 𝔤ᶜ H (Fin 4 × Site n)).isotypic ψ :=
    mapsTo_isotypic (hs.isIntertwiningMap_extendHom hb hD) ψ hf
  have hx' : e.extendHom (e₁) T x ∈ (translation ℂ 𝔤ᶜ H (Fin 4 × Site n)).isotypic χ₁ :=
    fun g ↦ funext (hx g)
  rw [sesqExtend_inner_extendLinear_hessianDifferenceOn hG e hU Dd φ T]
  refine norm_inv_card_mul_symm_hessianDifferenceForm_le_of_le hG c hU
    (isHsPeriodic_valForm1LieC hG hj) (isHsPeriodic_valForm1LieC hG hx)
    (isHsPeriodic_valLieC hG fun g ↦ congrFun (hφ₁ hx' g))
    (isHsPeriodic_valForm1LieC hG fun g ↦ congrFun (hD₁ (hφ₁ hx') g))
    (isHsPeriodic_valForm1LieC hG fun g ↦ congrFun (hy' g))
    (isHsPeriodic_valLieC hG fun g ↦ congrFun (hφ₁ hy' g))
    (isHsPeriodic_valForm1LieC hG fun g ↦ congrFun (hD₁ (hφ₁ hy') g)) h₁ h₂ h₃ ?_ ?_ ?_
  · rwa [cellBondL2_valForm1LieC_conjₛₗ]
  · rwa [RealForm.extendHom_conjₛₗ, LieSpace.norm_piLp_realForm_conjₛₗ]
  · rwa [RealForm.extendHom_conjₛₗ, RealForm.extendHom_conjₛₗ, LieSpace.norm_piLp_realForm_conjₛₗ]

end Values

end CoreLean.WilsonLoop
