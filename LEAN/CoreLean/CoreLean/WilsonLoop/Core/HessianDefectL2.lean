module

public import CoreLean.WilsonLoop.Core.BlochHessianDifferenceSup
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormEnergy

/-!
# The Hessian difference in the norms of `ℓ²`

The form `T(j, λ, A)` of `S-eq:hessian-defect` is a sum over the bonds, each term with the values of
the three fields at the bond and at its two ends.  By the Cauchy–Schwarz inequality it is bounded by
the supremum of the current `j` and the `ℓ²` norms of `λ` and `A` over the torus.  Unlike
`S-eq:defect-bloch` this needs no fundamental domain and no periodicity, and it is the form in which
the bound is applied to a field on an internal line, of which only the energy is known.

The norms are those of the extended inner products (`RealForm.WithInner`) of the `𝔤^c`-valued
fields, without weights.

## Main statements

* `LieSpace.hs_coe_eq_norm_toWithInner`: the Hilbert–Schmidt norm of `𝔤^c` is that of the extended
  inner product of `𝔤`.
* `norm_complexHessianDefectForm_le`: `|T(j, λ, A)| ≤ 4 √N ‖j‖_∞ ‖λ‖₂ ‖A‖₂`.
* `norm_sesqExtend_hessianDifferenceOn_id_le`: the form of `K(U, j)` at two complex fields.
* `norm_sesqExtend_sub_hessianDifferenceOn_id_le`: that of the difference of the operators of two
  gauge parameters; `isIntertwiningMap_sub_hessianDifferenceOn_id_one`: it commutes with the
  translations at `U = 1`.

## References

* Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-eq:defect-bloch`,
  `S-prop:top-level` (c).
-/

@[expose] public section

open Finset LinearMap
open _root_.CoreLean.GaugeGroup
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The Hilbert–Schmidt norm of `𝔤^c` is the norm of the extended inner product of `𝔤`**:
`|A + iB|² = |A|² + |B|²` for `A, B ∈ 𝔤`, which are Hermitian. -/
theorem hs_coe_eq_norm_toWithInner (Z : G.lieCSubmodule hG) :
    hs (Z : Matrix (Fin N) (Fin N) ℂ) = ‖(realForm hG).toWithInner Z‖ := by
  refine (sq_eq_sq₀ (hs_nonneg _) (norm_nonneg _)).1 ?_
  obtain ⟨⟨A, B⟩, rfl⟩ := (realForm hG).equiv.surjective Z
  rw [RealForm.norm_toWithInner_sq, RealForm.reHom_equiv, RealForm.imHom_equiv, norm_eq_hs,
    norm_eq_hs, hs_sq, hs_sq, hs_sq]
  change hs2 (prodEquivLieC hG (A, B) : Matrix (Fin N) (Fin N) ℂ) = _
  have h : ntr (val A * val B) = ntr (val B * val A) := ntr_mul_comm _ _
  rw [coe_prodEquivLieC_apply, hs2, hs2, hs2, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (isHermitian_val A).eq, (isHermitian_val B).eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ntr_add', ntr_smul, h]
  simp

end CoreLean.GaugeGroup.LieSpace

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

local notation "𝔤ᶜ" => G.lieCSubmodule hG
local notation "e₀" => RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2
local notation "e₁" => RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2

/-- **The form `T(j, λ, A)` in the norms of `ℓ²`** (Supplement `S-eq:hessian-defect`): at a
configuration with values in `G` it is at most `4 √N ‖j‖_∞ ‖λ‖₂ ‖A‖₂`. -/
theorem norm_complexHessianDefectForm_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (j : Fin 4 × Site n → 𝔤ᶜ) (l : Site n → 𝔤ᶜ) (A : Fin 4 × Site n → 𝔤ᶜ) :
    ‖complexHessianDefectForm hG U j l A‖ ≤
      4 * √N * ‖j‖ * ‖(e₀).toWithInner l‖ * ‖(e₁).toWithInner A‖ := by
  let a (μ : Fin 4) (x : Site n) : ℝ := ‖(LieSpace.realForm hG).toWithInner (A (μ, x))‖
  let r (x : Site n) : ℝ := ‖(LieSpace.realForm hG).toWithInner (l x)‖
  have hl : ‖(e₀).toWithInner l‖ = √(∑ x, r x ^ 2) := by
    rw [RealForm.norm_toWithInner_piLp, PiLp.norm_eq_of_L2]
    rfl
  have hA : ‖(e₁).toWithInner A‖ = √(∑ μ, ∑ x, a μ x ^ 2) := by
    rw [RealForm.norm_toWithInner_piLp, PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
    rfl
  have key (v : Fin 4 → Site n) :
      ∑ μ, ∑ x, a μ x * r (x + v μ) ≤ 2 * (√(∑ x, r x ^ 2) * √(∑ μ, ∑ x, a μ x ^ 2)) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun b : Fin 4 × Site n ↦ a b.1 b.2)
      fun b ↦ r (b.2 + v b.1)
    simp only [Fintype.sum_prod_type] at h
    have hr : ∑ μ, ∑ x, r (x + v μ) ^ 2 = 2 ^ 2 * ∑ x, r x ^ 2 := by
      have hv (μ : Fin 4) : ∑ x, r (x + v μ) ^ 2 = ∑ x, r x ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (v μ)) fun x ↦ r x ^ 2
      simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at h
    linarith
  have hb (μ : Fin 4) (x : Site n) :
      ‖(2 : ℂ)⁻¹ * ntr (PairConcrete.defect1 U (LieSpace.valLieC hG _ l) (valForm1LieC hG n A) μ x *
        valForm1LieC hG n j μ x)‖ ≤ √N * ‖j‖ * (a μ x * r (x + 0) + a μ x * r (x + unit n μ)) := by
    refine (PairConcrete.norm_ntr_defect1_mul_le hU _ _ _ μ x).trans ?_
    have hj : hs (valForm1LieC hG n j μ x) ≤ ‖j‖ :=
      (hs_le_opNorm (NeZero.pos N) _).trans (norm_le_pi_norm j (μ, x))
    have hA' : hs (valForm1LieC hG n A μ x) = a μ x := LieSpace.hs_coe_eq_norm_toWithInner _
    have hl' (y : Site n) : hs (LieSpace.valLieC hG _ l y) = r y :=
      LieSpace.hs_coe_eq_norm_toWithInner _
    rw [hA', hl', hl', add_zero, ← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [complexHessianDefectForm_apply, ConcretePairing.pairForm1_apply, pair1, mul_sum, hl, hA]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun μ _ ↦ ?_).trans
    (b := ∑ μ, ∑ x, √N * ‖j‖ * (a μ x * r (x + 0) + a μ x * r (x + unit n μ))) ?_)
  · rw [pair0, mul_sum]
    simp only [one_pow, one_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hb μ x)
  · simp only [← mul_sum, sum_add_distrib]
    calc _ ≤ √N * ‖j‖ * (2 * (√(∑ x, r x ^ 2) * √(∑ μ, ∑ x, a μ x ^ 2)) +
          2 * (√(∑ x, r x ^ 2) * √(∑ μ, ∑ x, a μ x ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (key fun _ ↦ 0) (key fun μ ↦ unit n μ))
          (by positivity)
      _ = _ := by ring

/-- **The form of the Hessian difference at two complex fields, in the norms of `ℓ²`** (Supplement
`S-eq:hessian-difference`): `|⟨K(U, j) u, v⟩|` is bounded by the supremum of the current and the
norms of the fields, of their gauge parameters `φ` and of the gradients `D φ` of these. -/
theorem norm_sesqExtend_hessianDifferenceOn_id_le {U : Config N n}
    (hU : LatticeKappa.IsGField G U)
    (D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    (φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (j u v : Fin 4 × Site n → 𝔤ᶜ) :
    ‖(e₁).sesqExtend (innerₗ _) ((e₁).extendLinear ((e₁).extendHom (e₁) ∘ₗ
        hessianDifferenceOn hG U D φ LinearMap.id) j u) v‖ ≤
      4 * √N * ‖j‖ * (‖(e₀).toWithInner ((e₁).extendHom (e₀) φ u)‖ * ‖(e₁).toWithInner v‖ +
        ‖(e₀).toWithInner ((e₁).extendHom (e₀) φ v)‖ * ‖(e₁).toWithInner u‖ +
        2⁻¹ * (‖(e₀).toWithInner ((e₁).extendHom (e₀) φ u)‖ *
            ‖(e₁).toWithInner ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ v))‖ +
          ‖(e₀).toWithInner ((e₁).extendHom (e₀) φ v)‖ *
            ‖(e₁).toWithInner ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ u))‖)) := by
  have h (l : Site n → 𝔤ᶜ) (A : Fin 4 × Site n → 𝔤ᶜ) :=
    norm_complexHessianDefectForm_le hG hU j l A
  set c := 4 * √N * ‖j‖
  rw [sesqExtend_inner_extendLinear_hessianDifferenceOn hG (e₁) hU D φ LinearMap.id,
    RealForm.extendHom_id]
  simp only [LinearMap.id_apply, hessianDifferenceForm_apply, RealForm.extendHom_conjₛₗ]
  set T := complexHessianDefectForm hG U j
  have h₁ := h ((e₁).extendHom (e₀) φ u) ((e₁).conjₛₗ v)
  have h₂ := h ((e₀).conjₛₗ ((e₁).extendHom (e₀) φ v)) u
  have h₃ := h ((e₁).extendHom (e₀) φ u)
    ((e₁).conjₛₗ ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ v)))
  have h₄ := h ((e₀).conjₛₗ ((e₁).extendHom (e₀) φ v))
    ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ u))
  rw [RealForm.norm_toWithInner_conjₛₗ] at h₁ h₂ h₃ h₄
  set t₁ := T ((e₁).extendHom (e₀) φ u) ((e₁).conjₛₗ v)
  set t₂ := T ((e₀).conjₛₗ ((e₁).extendHom (e₀) φ v)) u
  set t₃ := T ((e₁).extendHom (e₀) φ u)
    ((e₁).conjₛₗ ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ v)))
  set t₄ := T ((e₀).conjₛₗ ((e₁).extendHom (e₀) φ v))
    ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ u))
  have ht : 2⁻¹ * (t₁ + t₂ - t₄ + (t₂ + t₁ - t₃)) = t₁ + t₂ - 2⁻¹ * (t₃ + t₄) := by ring
  rw [ht]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)))).trans ?_)
  rw [norm_inv, Complex.norm_ofNat]
  linarith

/-- The form of the extension of a linear family of operators is additive in the family. -/
private theorem sesqExtend_extendLinear_sub {Z Vz E V : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] (ez : RealForm Z Vz) (e : RealForm E V)
    (F F' : Z →ₗ[ℝ] Module.End ℝ E) (z : Vz) (x y : V) :
    e.sesqExtend (innerₗ E) (ez.extendLinear (e.extendHom e ∘ₗ (F - F')) z x) y =
      e.sesqExtend (innerₗ E) (ez.extendLinear (e.extendHom e ∘ₗ F) z x) y -
        e.sesqExtend (innerₗ E) (ez.extendLinear (e.extendHom e ∘ₗ F') z x) y := by
  rw [LinearMap.comp_sub, ← RealForm.extendLinearEquiv_apply, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, map_sub, LinearMap.sub_apply, RealForm.extendLinearEquiv_apply,
    RealForm.extendLinearEquiv_apply]

/-- **The difference of two Hessian differences**, with the gauge parameters `φ` and `λ` (Supplement
`S-eq:top-expansion`, `K' = K - Δ'_π`), at a field `u` with `λ_u = 0`: only one term of `λ` is
left, with the parameter `λ_v` of the other field. -/
theorem norm_sesqExtend_sub_hessianDifferenceOn_id_le {U : Config N n}
    (hU : LatticeKappa.IsGField G U)
    (D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    (φ l : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (j : Fin 4 × Site n → 𝔤ᶜ) {u : Fin 4 × Site n → 𝔤ᶜ} (hl : (e₁).extendHom (e₀) l u = 0)
    (v : Fin 4 × Site n → 𝔤ᶜ) :
    ‖(e₁).sesqExtend (innerₗ _) ((e₁).extendLinear ((e₁).extendHom (e₁) ∘ₗ
        (hessianDifferenceOn hG U D φ LinearMap.id -
          hessianDifferenceOn hG U D l LinearMap.id)) j u) v‖ ≤
      4 * √N * ‖j‖ * (‖(e₀).toWithInner ((e₁).extendHom (e₀) φ u)‖ * ‖(e₁).toWithInner v‖ +
        ‖(e₀).toWithInner ((e₁).extendHom (e₀) φ v)‖ * ‖(e₁).toWithInner u‖ +
        2⁻¹ * (‖(e₀).toWithInner ((e₁).extendHom (e₀) φ u)‖ *
            ‖(e₁).toWithInner ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ v))‖ +
          ‖(e₀).toWithInner ((e₁).extendHom (e₀) φ v)‖ *
            ‖(e₁).toWithInner ((e₀).extendHom (e₁) D ((e₁).extendHom (e₀) φ u))‖) +
        ‖(e₀).toWithInner ((e₁).extendHom (e₀) l v)‖ * ‖(e₁).toWithInner u‖) := by
  have h₁ := norm_sesqExtend_hessianDifferenceOn_id_le hG hU D φ j u v
  have h₂ := norm_sesqExtend_hessianDifferenceOn_id_le hG hU D l j u v
  rw [hl, map_zero, map_zero, map_zero, norm_zero, norm_zero] at h₂
  rw [sesqExtend_extendLinear_sub]
  have key {a b : ℂ} {c r s s' t t' : ℝ} (ha : ‖a‖ ≤ c * r)
      (hb : ‖b‖ ≤ c * (0 * s + t + 2⁻¹ * (0 * s' + t' * 0))) : ‖a - b‖ ≤ c * (r + t) :=
    (norm_sub_le a b).trans ((add_le_add ha hb).trans_eq (by ring))
  with_reducible exact key h₁ h₂

omit [NeZero N] in
/-- **The difference of two Hessian differences at `U = 1` commutes with the translations.** -/
theorem isIntertwiningMap_sub_hessianDifferenceOn_id_one {H : Type*} [AddCommGroup H]
    {ψ : H →+ Site n} {D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)}
    {φ l : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n)}
    (hD : (siteTranslationRep ψ hG).IsIntertwiningMap (bondTranslationRep ψ hG) D)
    (hφ : (bondTranslationRep ψ hG).IsIntertwiningMap (siteTranslationRep ψ hG) φ)
    (hl : (bondTranslationRep ψ hG).IsIntertwiningMap (siteTranslationRep ψ hG) l) :
    (bondTranslationRep ψ hG).IsIntertwiningMap
      ((bondTranslationRep ψ hG).linHom (bondTranslationRep ψ hG))
      (hessianDifferenceOn hG (1 : Config N n) D φ LinearMap.id -
        hessianDifferenceOn hG (1 : Config N n) D l LinearMap.id) :=
  (isIntertwiningMap_hessianDifferenceOn_one hG isUnitary_bondTranslationRep hD hφ
    (Representation.isIntertwiningMap_id _)).sub
  (isIntertwiningMap_hessianDifferenceOn_one hG isUnitary_bondTranslationRep hD hl
    (Representation.isIntertwiningMap_id _))

end CoreLean.WilsonLoop
