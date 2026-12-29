module

public import CoreLean.WilsonLoop.Core.ChainGaugeParameter
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm

/-!
# The multiplier bounds of the gauge parameter

For a `1`-form `Y` on a torus let `φ_Y` be the solution of the normal equation `∂*∂φ = ∂*Y`.  Its
gradient is the orthogonal projection of `Y` onto the gradients, so `‖∂φ_Y‖₂ ≤ ‖Y‖₂`.  If `Y` is a
Bloch field, which is multiplied by the characters `c_μ` under the translations by `r` sites, so
is `φ_Y`, and the function `φ_Y` is bounded by its gradient: `(∑_μ |c_μ - 1|²) ‖φ‖₂² ≤ r² ‖∂φ‖₂²`.
At the coarse momentum `p'` the sum is the symbol `s(p') ≥ (4/π²) d(p')²` of the Laplacian.

## Main statements

* `sum_norm_sq_bondGradient_le_of_bondDivergence_eq`: the bound of `∂φ_Y`.
* `sum_norm_sub_one_sq_mul_sum_norm_sq_le`: the Poincaré inequality of the Bloch fields.
* `ZeroCouplingSetting.sum_norm_sq_extendHom_bondGradient_gaugeParameter_le`,
  `ZeroCouplingSetting.sqrt_sum_norm_sq_extendHom_gaugeParameter_le`: the two bounds in the
  operators of the chain at `U = 1`;
  `ZeroCouplingSetting.norm_toWithInner_levelUnitGaugeAction_gaugeParameter_le`,
  `ZeroCouplingSetting.norm_toWithInner_gaugeParameter_le`: the same in the norms of the
  complexifications of the `ℓ²` fields.

## Implementation notes

The `ℓ²` norms are sums over the torus.  The square norms of Bloch fields are periodic under the
top lattice, so the sums are the same multiple of the sums over one cell on both sides of the
inequalities, and the bounds are those in the normalised `L²` norm of a cell.

The values in `𝔤^c` are read through a complex linear map `f` into a Hilbert space, since the bound
of the gradient by an orthogonal projection needs a scalar product of the values.

## References

* Supplement, proof of `S-prop:top-level` (the term `H^*K'C_GK'H` at `U = 1`).
-/

@[expose] public section

open Finset LinearMap Representation CoreLean.MomentumMinimal CoreLean.MomentumSymbols
open scoped ComplexConjugate RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

section Torus

variable {d n : ℕ} [NeZero n]

/-- **The gradient of the solution of the normal equation is bounded by the data** (proof of
Supplement `S-prop:top-level`, `‖Dφ_Y‖₂ ≤ ‖Y‖₂`): if `∂*∂φ = ∂*Y` then `∂φ` is the
orthogonal projection of `Y` onto the gradients. -/
theorem sum_norm_sq_bondGradient_le_of_bondDivergence_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : (Fin d → ZMod n) → E} {Y : Fin d × (Fin d → ZMod n) → E}
    (h : bondDivergence E (bondGradient E φ) = bondDivergence E Y) :
    ∑ b, ‖bondGradient E φ b‖ ^ 2 ≤ ∑ b, ‖Y b‖ ^ 2 := by
  have h1 : ∑ b, ‖bondGradient E φ b‖ ^ 2 = ∑ b, ⟪bondGradient E φ b, Y b⟫ := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [sum_inner_bondGradient, sum_inner_bondGradient, h]
  have h2 : ∑ b, ⟪bondGradient E φ b, Y b⟫ ≤
      ∑ b, (‖bondGradient E φ b‖ ^ 2 + ‖Y b‖ ^ 2) / 2 := by
    refine sum_le_sum fun b _ ↦ (real_inner_le_norm _ _).trans ?_
    linarith [two_mul_le_add_sq ‖bondGradient E φ b‖ ‖Y b‖]
  rw [← sum_div, sum_add_distrib] at h2
  linarith

/-- **The Poincaré inequality of the Bloch fields**: a function on the torus which is multiplied by
`c_μ` under the translation by `r` sites in the direction `μ` satisfies
`(∑_μ |c_μ - 1|²) ‖f‖₂² ≤ r² ‖∂f‖₂²`. -/
theorem sum_norm_sub_one_sq_mul_sum_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {r : ℕ} {c : Fin d → ℂ} {f : (Fin d → ZMod n) → E}
    (hf : ∀ μ x, f (x + r • Pi.single μ 1) = c μ • f x) :
    (∑ μ, ‖c μ - 1‖ ^ 2) * ∑ x, ‖f x‖ ^ 2 ≤ (r : ℝ) ^ 2 * ∑ b, ‖bondGradient E f b‖ ^ 2 := by
  rw [Fintype.sum_prod_type, sum_mul, mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  -- the translates of `f` in `ℓ²`: consecutive ones differ by a translate of the derivative
  let u (i : ℕ) : PiLp 2 fun _ : Fin d → ZMod n ↦ E :=
    WithLp.toLp 2 fun x ↦ f (x + i • Pi.single μ 1)
  have hstep (i : ℕ) : dist (u i) (u (i + 1)) = √(∑ x, ‖bondGradient E f (μ, x)‖ ^ 2) := by
    rw [dist_comm, dist_eq_norm, PiLp.norm_eq_of_L2]
    refine congrArg _ ((sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp
      (Equiv.addRight (i • Pi.single μ 1 : Fin d → ZMod n))
      fun x ↦ ‖bondGradient E f (μ, x)‖ ^ 2))
    simp only [u, PiLp.sub_apply, Equiv.coe_addRight, bondGradient_apply, succ_nsmul, add_assoc]
  have h := dist_le_range_sum_dist u r
  simp only [hstep, sum_const, card_range, nsmul_eq_mul] at h
  have h0 : dist (u 0) (u r) = ‖c μ - 1‖ * √(∑ x, ‖f x‖ ^ 2) := by
    rw [show u r = c μ • u 0 from PiLp.ext fun x ↦ by
        change f (x + r • Pi.single μ 1) = c μ • f (x + 0 • Pi.single μ 1)
        rw [hf, zero_smul, add_zero], dist_comm, dist_eq_norm,
      show c μ • u 0 - u 0 = (c μ - 1) • u 0 by rw [sub_smul, one_smul], norm_smul,
      PiLp.norm_eq_of_L2]
    simp [u]
  rw [h0] at h
  have := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this

end Torus

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

variable {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **`‖Dφ_Y‖₂ ≤ ‖Y‖₂`** (proof of Supplement `S-prop:top-level`) for the gauge parameter
`φ_Y = (DᵀD + P₀)⁻¹ Dᵀ Y` at `U = 1` (`cosetLevelGaugeParameter`) and a Bloch field `Y` at a
momentum off the coset `ℤp`, in the units of any level `j`. -/
theorem sum_norm_sq_extendHom_bondGradient_gaugeParameter_le
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    (j : ℕ) (f : 𝔤ᶜ →ₗ[ℂ] E) {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ∑ b, ‖f ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (P.levelUnitGaugeAction n m 1 j ∘ₗ
          P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 j) Y b)‖ ^ 2 ≤
      ∑ b, ‖f (Y b)‖ ^ 2 := by
  rw [P.extendHom_levelUnitGaugeAction_comp_cosetLevelGaugeParameter_one_apply]
  simp only [← bondGradient_comp f]
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  refine sum_norm_sq_bondGradient_le_of_bondDivergence_eq (funext fun x ↦ ?_)
  rw [show bondGradient E (fun x ↦ f (_ : 𝔤ᶜ)) = fun b ↦ f (bondGradient 𝔤ᶜ _ b) from
    funext fun b ↦ bondGradient_comp f _ b, bondDivergence_comp, bondDivergence_comp,
    P.bondDivergence_bondGradient_extend_ringInverse_chainCosetGhostOperator_one hq
      (P.extend_ringInverse_bondDivergence_mem_isotypic _ hY)]

/-- **`‖φ_Y‖₂ ≤ (π/2) d(p')⁻¹ ‖Y‖₂`** (proof of Supplement `S-prop:top-level`, the term
`H^*K'C_GK'H`) for the gauge parameter `φ_Y = (DᵀD + P₀)⁻¹ Dᵀ Y` at `U = 1`
(`cosetLevelGaugeParameter`), in the units of the top lattice, and a Bloch field `Y` at a momentum
`p'` off the coset `ℤp`. -/
theorem sqrt_sum_norm_sq_extendHom_gaugeParameter_le
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    (f : 𝔤ᶜ →ₗ[ℂ] E) {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    √(∑ x, ‖f ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) Y x)‖ ^ 2) ≤
      Real.pi / 2 * (momentumDist (torusMomentum q))⁻¹ * √(∑ b, ‖f (Y b)‖ ^ 2) := by
  have hD := P.sum_norm_sq_extendHom_bondGradient_gaugeParameter_le hq (n + 1) f hY
  rw [P.extendHom_levelUnitGaugeAction_comp_cosetLevelGaugeParameter_one_apply] at hD
  rw [P.extendHom_cosetLevelGaugeParameter_one_apply]
  have hmem := P.extend_ringInverse_bondDivergence_mem_isotypic (planeWave q₀) hY
  set φ := (cellForm (Site (P.levelSize n m 0))).extend
    (P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1)⁻¹ʳ (bondDivergence 𝔤ᶜ Y)
  simp only [← bondGradient_comp f] at hD
  have hB := sum_norm_sub_one_sq_mul_sum_norm_sq_le (r := L ^ (n + 1))
    (c := fun μ ↦ planeWave q (Pi.single μ 1)) (f := fun x ↦ f (φ x)) (fun μ x ↦ by
      have h : φ (Pi.single μ 1 +ᵥ x) = planeWave q (Pi.single μ 1) • φ x :=
        congrFun (hmem (Pi.single μ 1)) x
      have he : (Pi.single μ 1 : Site ((P.chainScales n m).cellNum (n + 1))) =
          fun ν ↦ ((Pi.single μ 1 : Fin 4 → ℤ) ν : ZMod ((P.chainScales n m).cellNum (n + 1))) :=
        funext fun ν ↦ by rcases eq_or_ne ν μ with rfl | hν <;> simp [*]
      rw [← map_smul, ← h]
      refine congrArg (fun y ↦ f (φ y)) ?_
      change x + _ = P.towerTranslationHom n m 0 (Pi.single μ 1) + x
      rw [he, P.towerTranslationHom_intCast (Nat.zero_le _), add_comm]
      refine congrArg (· + x) (funext fun ν ↦ ?_)
      rcases eq_or_ne ν μ with rfl | hν <;> simp [*])
  have hs : ∑ μ, ‖planeWave q (Pi.single μ 1) - 1‖ ^ 2 = Del0 (torusMomentum q).ofLp := by
    change nsq (gradientSymbol (planeWave q)) = Del0 (momentum q)
    rw [gradientSymbol_planeWave_eq_d1sym, nsq_d1sym]
  have hd : 0 < momentumDist (torusMomentum q) :=
    momentumDist_torusMomentum_pos_iff.2 fun h0 ↦ hq (h0 ▸ zero_mem _)
  have hc : 0 < 4 / Real.pi ^ 2 * momentumDist (torusMomentum q) ^ 2 := by positivity
  rw [hs] at hB
  have hL : 0 < (L : ℝ) ^ (n + 1) := P.L_pow_pos _
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_mul_le_mul_left ?_ (mul_pos (pow_pos hL 2) hc)⟩
  have hs' : ∑ x, ‖f ((((L : ℝ) ^ (n + 1))⁻¹ • φ) x)‖ ^ 2 =
      (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ * ∑ x, ‖f (φ x)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Pi.smul_apply, LinearMap.map_smul_of_tower, norm_smul, mul_pow, Real.norm_of_nonneg
      (inv_nonneg.2 hL.le), inv_pow]
  calc _ = 4 / Real.pi ^ 2 * momentumDist (torusMomentum q) ^ 2 * ∑ x, ‖f (φ x)‖ ^ 2 := by
        rw [hs']
        field_simp
    _ ≤ Del0 (torusMomentum q).ofLp * ∑ x, ‖f (φ x)‖ ^ 2 := by
        gcongr
        exact four_div_pi_sq_mul_momentumDist_sq_le_Del0_ofLp _
    _ ≤ ((L ^ (n + 1) : ℕ) : ℝ) ^ 2 * ∑ b, ‖f (Y b)‖ ^ 2 := hB.trans (by gcongr)
    _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        field_simp
        ring

open scoped Matrix.Norms.L2Operator in
/-- `sum_norm_sq_extendHom_bondGradient_gaugeParameter_le` in the norm of the complexification of
the `ℓ²` fields: `‖Dφ_Y‖ ≤ ‖Y‖`, in the units of the top lattice. -/
theorem norm_toWithInner_levelUnitGaugeAction_gaugeParameter_le
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Site (P.levelSize n m 0))).extendHom (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (P.levelUnitGaugeAction n m 1 (n + 1))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m 0)))
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) Y))‖ ≤
        ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y‖ := by
  have h := P.sum_norm_sq_extendHom_bondGradient_gaugeParameter_le hq (n + 1)
    (LieSpace.realForm lie).toWithInner.toLinearMap hY
  rw [RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))),
    LinearMap.comp_apply] at h
  rw [RealForm.norm_toWithInner_piLp, RealForm.norm_toWithInner_piLp, PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt h

open scoped Matrix.Norms.L2Operator in
/-- `sqrt_sum_norm_sq_extendHom_gaugeParameter_le` in the norm of the complexification of the `ℓ²`
fields: `‖φ_Y‖ ≤ (π/2) d(p')⁻¹ ‖Y‖`, in the units of the top lattice. -/
theorem norm_toWithInner_gaugeParameter_le
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) Y)‖ ≤
      Real.pi / 2 * (momentumDist (torusMomentum q))⁻¹ *
        ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y‖ := by
  rw [RealForm.norm_toWithInner_piLp, RealForm.norm_toWithInner_piLp, PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2]
  exact P.sqrt_sum_norm_sq_extendHom_gaugeParameter_le hq
    (LieSpace.realForm lie).toWithInner.toLinearMap hY

end ZeroCouplingSetting

end CoreLean.WilsonLoop
