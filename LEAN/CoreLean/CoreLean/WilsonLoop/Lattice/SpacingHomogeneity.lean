module

public import CoreLean.CubicBound
public import CoreLean.PairConcrete

@[expose] public section

/-!
# Homogeneity of the lattice operators in the spacing — dilation, physical dimension

The operators of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:configurations`,
`def:differences`, `def:current`, `def:hessian`, `def:landau-operators`) depend on the spacing `a`
of the lattice through explicit powers only.  When the spacing is multiplied by a factor `c`, each
of them is multiplied by `c ^ d`, with `d` its physical dimension:

| operator | upstream | degree |
|---|---|---|
| differences `D_U`, `D^*_U` | `Dfw`, `Dbw`, `D0`, `Ds1`, `D1`, `Ds2`, `D0L`, `Ds1L` | `-1` |
| `(λ, λ') ↦ -i[λ(b₋), (D_Uλ')(b)]` of `eq:gauge-defect` | `PairConcrete.defect3` | `-1` |
| covariant Laplacian `Δ_U` | `Lap` | `-2` |
| curvature `F(U)` | `curv` | `-2` |
| current `J(U) = D^*_U F(U)` | `current` | `-3` |
| pairings `⟨·,·⟩` | `pair0`, `pair1`, `pair2`, `pairForm0`, `pairForm1` | `4` |
| `β(A, B)` of `eq:hessian-form` | `hessTermBil`, `hessBil`, `hessForm`, `hessBilL` | `2` |
| `Δ'(U)`, `Δ(U)` | `hessOp'`, `hessOp`, `hessLin` | `-2` |

and the field variable of `e^{iaA}U` scales with the spacing (`expMul_mul_spacing`).  The operators
defined from a pairing by duality, the transpose of `def:operators`(iii) and the symmetric operator
of a bilinear form, are homogeneous in the forms that define them (`transpose_smul_forms`,
`symOp_smul_forms`); with `cinv_smul` (`CoreLean/SFOpBridge.lean`) for the compressed inverses
these are the inputs from which the degree of every operator of `def:landau-operators` built from
them will follow (the covariance of the pair operators).

This is the first half of the dilation covariance of the construction: a dilation `x ↦ λ x` of the
torus multiplies every spacing by `λ`, and these lemmas say how the operators on a fixed lattice
change.  The transport of the index sets along the dilation is a separate step.

## Main statements

* `Dfw_mul_spacing`, …, `Ds2_mul_spacing`, `Lap_mul_spacing`, `PairConcrete.defect3_mul_spacing`:
  `X (c * a) = c⁻¹ • X a` (`(c ^ 2)⁻¹` for the Laplacian).
* `curv_mul_spacing`, `current_mul_spacing`: the degrees `-2` and `-3`.
* `pair0_mul_spacing`, `pair1_mul_spacing`, `pair2_mul_spacing`, `pairForm0_mul_spacing`,
  `pairForm1_mul_spacing`: the degree `4`; `wpair_smul`: the weighted pairing is linear in the
  weights.
* `hessBil_mul_spacing`, `hessOp'_mul_spacing`, `hessOp_mul_spacing`, `hessLin_mul_spacing`: the
  degrees `2` and `-2`.
* `transpose_smul_forms`, `symOp_smul_forms`: `T^T` with respect to `(c B_E, d B_F)` is
  `c⁻¹ d T^T`, and the symmetric operator of `d β` with respect to `c B_E` is `c⁻¹ d S`.

## Implementation notes

* The spacing of upstream's operators is a complex number `a` (the Core has `a > 0`); the factor
  `c` is complex as well, and the statements are written for the product `c * a`.  A real dilation
  `λ` enters through `Complex.ofReal_mul`.
* No statement assumes `c ≠ 0`: upstream's `x⁻¹` is `0` at `0`, and both sides then vanish (for
  the transpose and the symmetric operator, `c = 0` with a nondegenerate form `c • B_E` forces
  `E = 0`).  `hessLin` takes `a ≠ 0` as an argument; its lemma asks for both proofs.

## References

* Core `def:configurations`(iii)–(iv) (`eq:pairing`), `def:differences`, `def:current`,
  `def:hessian` (`eq:hessian-form`), `def:operators`(iii), `def:landau-operators`.
* [WL] proof of `lem:infinite-volume` (the change of units).
-/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

variable {N n : ℕ} (c a : ℂ)

/-! ### The differences -/

/-- The forward difference `D_{U,μ}` (`eq:forward-difference`) is of degree `-1` in the
spacing. -/
theorem Dfw_mul_spacing (U : Config N n) (μ : Fin 4) (l : Form0 N n) :
    Dfw (c * a) U μ l = c⁻¹ • Dfw a U μ l := by
  funext x
  simp only [Dfw, Pi.smul_apply, mul_inv, mul_smul]

/-- The backward difference `D^*_{U,μ}` (`eq:backward-difference`) is of degree `-1` in the
spacing. -/
theorem Dbw_mul_spacing (U : Config N n) (μ : Fin 4) (l : Form0 N n) :
    Dbw (c * a) U μ l = c⁻¹ • Dbw a U μ l := by
  funext x
  simp only [Dbw, Pi.smul_apply, mul_inv, mul_smul]

/-- `D_U` on `0`-forms (`def:differences`(i)) is of degree `-1` in the spacing. -/
theorem D0_mul_spacing (U : Config N n) (l : Form0 N n) :
    D0 (c * a) U l = c⁻¹ • D0 a U l := by
  funext μ
  simp only [D0, Dfw_mul_spacing, Pi.smul_apply]

/-- `D^*_U` on `1`-forms (`def:differences`(i)) is of degree `-1` in the spacing. -/
theorem Ds1_mul_spacing (U : Config N n) (A : Form1 N n) :
    Ds1 (c * a) U A = c⁻¹ • Ds1 a U A := by
  funext x
  simp only [Ds1, Dbw_mul_spacing, Pi.smul_apply, Finset.smul_sum]

/-- `D_U` on `1`-forms (`def:differences`(ii)) is of degree `-1` in the spacing. -/
theorem D1_mul_spacing (U : Config N n) (A : Form1 N n) :
    D1 (c * a) U A = c⁻¹ • D1 a U A := by
  funext μ ν x
  simp only [D1, Dfw_mul_spacing, Pi.smul_apply, smul_sub]

/-- `D^*_U` on `2`-forms (`def:differences`(ii)) is of degree `-1` in the spacing. -/
theorem Ds2_mul_spacing (U : Config N n) (F : Form2 N n) :
    Ds2 (c * a) U F = c⁻¹ • Ds2 a U F := by
  funext μ x
  simp only [Ds2, Dbw_mul_spacing, Pi.smul_apply, Finset.smul_sum, smul_ite, smul_zero]

/-- `D_U` from `0`-forms to `1`-forms, as a linear map, is of degree `-1` in the spacing. -/
theorem SequenceOperators.D0L_mul_spacing (U : Config N n) :
    SequenceOperators.D0L (c * a) U = c⁻¹ • SequenceOperators.D0L a U :=
  LinearMap.ext <| D0_mul_spacing c a U

/-- `D^*_U` from `1`-forms to `0`-forms, as a linear map, is of degree `-1` in the spacing. -/
theorem SequenceOperators.Ds1L_mul_spacing (U : Config N n) :
    SequenceOperators.Ds1L (c * a) U = c⁻¹ • SequenceOperators.Ds1L a U :=
  LinearMap.ext <| Ds1_mul_spacing c a U

/-- The covariant Laplacian `Δ_U = D^*_U D_U` (`def:differences`(iv)) is of degree `-2` in the
spacing. -/
theorem Lap_mul_spacing [NeZero n] (U : Config N n) (l : Form0 N n) :
    Lap (c * a) U l = (c ^ 2)⁻¹ • Lap a U l := by
  rw [SequenceOperators.Lap_eq, SequenceOperators.Lap_eq, SequenceOperators.D0L_mul_spacing,
    SequenceOperators.Ds1L_mul_spacing, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, ← mul_inv, sq]

/-- The bilinear map `(λ, λ') ↦ -i[λ(b₋), (D_Uλ')(b)]` of the gauge defect is of degree `-1` in
the spacing. -/
theorem PairConcrete.defect3_mul_spacing (U : Config N n) :
    PairConcrete.defect3 (c * a) U = c⁻¹ • PairConcrete.defect3 a U := by
  refine LinearMap.ext fun l ↦ LinearMap.ext fun l' ↦ funext fun μ ↦ funext fun x ↦ ?_
  simp [PairConcrete.defect3, D0_mul_spacing, brk_smul_right, smul_comm Complex.I c⁻¹]

/-! ### The field variable -/

/-- `e^{i(ca)A}U = e^{ia(cA)}U`: the field variable of `expMul` scales with the spacing. -/
theorem expMul_mul_spacing (A : Form1 N n) (U : Config N n) :
    expMul (c * a) A U = expMul a (c • A) U := by
  funext μ x
  simp only [expMul, Pi.smul_apply, smul_smul]
  ring_nf

/-! ### The curvature and the current -/

variable [NeZero n] {G : GaugeGroup N}

omit [NeZero n] in
/-- The curvature `F(U) = a⁻² π Im U(∂p)` (`def:current`(i)) is of degree `-2` in the spacing. -/
theorem curv_mul_spacing (hG : G.LieInput) (U : Config N n) :
    curv (c * a) hG U = (c ^ 2)⁻¹ • curv a hG U := by
  funext μ ν x
  simp only [curv, Pi.smul_apply, mul_pow, mul_inv, mul_smul]

/-- The current `J(U) = D^*_U F(U)` (`eq:current`) is of degree `-3` in the spacing. -/
theorem current_mul_spacing (hG : G.LieInput) (U : Config N n) :
    current (c * a) hG U = (c ^ 3)⁻¹ • current a hG U := by
  rw [current, current, Ds2_mul_spacing, curv_mul_spacing, Ds2_smul, smul_smul, ← mul_inv,
    ← pow_succ']

/-! ### The pairings -/

/-- The pairing of `0`-forms `⟨λ, λ'⟩ = Σ_x a⁴ tr λ(x)λ'(x)` (`eq:pairing`) is of degree `4` in
the spacing. -/
theorem pair0_mul_spacing (l l' : Form0 N n) : pair0 (c * a) l l' = c ^ 4 * pair0 a l l' := by
  simp only [pair0, mul_pow, Finset.mul_sum, mul_assoc]

/-- The pairing of `1`-forms (`eq:pairing`) is of degree `4` in the spacing. -/
theorem pair1_mul_spacing (A A' : Form1 N n) : pair1 (c * a) A A' = c ^ 4 * pair1 a A A' := by
  simp only [pair1, pair0_mul_spacing, Finset.mul_sum]

/-- The pairing of `2`-forms (`eq:pairing`) is of degree `4` in the spacing. -/
theorem pair2_mul_spacing (F F' : Form2 N n) : pair2 (c * a) F F' = c ^ 4 * pair2 a F F' := by
  simp only [pair2, pair0_mul_spacing, Finset.mul_sum, mul_ite, mul_zero]

/-- The weighted pairing `Σ_i w_i tr f(i)g(i)` is linear in the weights. -/
theorem ConcretePairing.wpair_smul {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    ConcretePairing.wpair (N := N) (c • w) = c • ConcretePairing.wpair w := by
  refine LinearMap.ext₂ fun f g ↦ ?_
  simp only [ConcretePairing.wpair_apply, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    Finset.mul_sum, mul_assoc]

/-- The multiplication by weights `μ ↦ (i ↦ v_i μ(i))` is linear in the weights. -/
theorem ConcretePairing.mulW_smul {ι : Type*} (v : ι → ℂ) :
    ConcretePairing.mulW (N := N) (c • v) = c • ConcretePairing.mulW v :=
  LinearMap.ext fun μ ↦ funext fun i ↦ by
    simp [ConcretePairing.mulW, smul_smul]

/-- The pairing of `0`-forms as a bilinear form is of degree `4` in the spacing. -/
theorem SequenceOperators.pairForm0_mul_spacing :
    SequenceOperators.pairForm0 (N := N) (n := n) (c * a) =
      c ^ 4 • SequenceOperators.pairForm0 a := by
  rw [SequenceOperators.pairForm0, SequenceOperators.pairForm0, ← ConcretePairing.wpair_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- The pairing of `1`-forms as a bilinear form is of degree `4` in the spacing. -/
theorem ConcretePairing.pairForm1_mul_spacing :
    ConcretePairing.pairForm1 (N := N) (n := n) (c * a) =
      c ^ 4 • ConcretePairing.pairForm1 a := by
  refine LinearMap.ext₂ fun A A' ↦ ?_
  simp only [ConcretePairing.pairForm1_apply, pair1_mul_spacing, LinearMap.smul_apply,
    smul_eq_mul]

/-! ### The Hessian -/

omit [NeZero n] in
/-- The summand of `β(A, B)` (`eq:hessian-form`) is of degree `2` in the spacing. -/
theorem hessTermBil_mul_spacing (A B : Form1 N n) (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    hessTermBil (c * a) A B U μ ν x = c ^ 2 * hessTermBil a A B U μ ν x := by
  have hD (X : Form1 N n) : D1 (c * a) U X μ ν x = c⁻¹ • D1 a U X μ ν x := by
    rw [D1_mul_spacing]; rfl
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hessTermBil]
  simp only [hessTermBil, hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, ntr_smul,
    mul_pow]
  field_simp

/-- `β(A, B)` of `eq:hessian-form` is of degree `2` in the spacing. -/
theorem hessBil_mul_spacing (A B : Form1 N n) (U : Config N n) :
    hessBil (c * a) A B U = c ^ 2 * hessBil a A B U := by
  simp only [hessBil, hessTermBil_mul_spacing, Finset.mul_sum, mul_ite, mul_zero]

/-- The quadratic form `β(A, A)` of `eq:hessian-form` is of degree `2` in the spacing. -/
theorem hessForm_mul_spacing (A : Form1 N n) (U : Config N n) :
    hessForm (c * a) A U = c ^ 2 * hessForm a A U := by
  rw [← hessBil_self, ← hessBil_self, hessBil_mul_spacing]

/-- `β(A, ·)` as a linear functional is of degree `2` in the spacing. -/
theorem hessBilL_mul_spacing (A : Form1 N n) (U : Config N n) :
    hessBilL (c * a) A U = c ^ 2 • hessBilL a A U :=
  LinearMap.ext fun B ↦ hessBil_mul_spacing c a A B U

variable [NeZero N]

/-- `Δ'(U)` of `def:hessian` is of degree `-2` in the spacing: `a⁴ tr(Z(Δ'A)(b)) = β(A, δ_b Z)`
with `β` of degree `2`. -/
theorem hessOp'_mul_spacing (hG : G.LieInput) (U : Config N n) (A : Form1 N n) :
    hessOp' (c * a) hG U A = (c ^ 2)⁻¹ • hessOp' a hG U A := by
  have hc : ((c * a) ^ 4)⁻¹ * c ^ 2 = (c ^ 2)⁻¹ * (a ^ 4)⁻¹ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [mul_pow, mul_inv]
    field_simp
  funext μ x
  simp only [hessOp', hessBilL_mul_spacing, LinearMap.smul_comp, smul_smul, Pi.smul_apply]
  rw [hc, ← smul_smul, map_smul]
  rfl

/-- `Δ(U) = D^*_U D_U + Δ'(U)` of `def:hessian` is of degree `-2` in the spacing. -/
theorem hessOp_mul_spacing (hG : G.LieInput) (U : Config N n) (A : Form1 N n) :
    hessOp (c * a) hG U A = (c ^ 2)⁻¹ • hessOp a hG U A := by
  rw [hessOp, hessOp, D1_mul_spacing, Ds2_mul_spacing, Ds2_smul, hessOp'_mul_spacing, smul_smul,
    ← mul_inv, ← sq, smul_add]

/-- `Δ(U)` as a linear map is of degree `-2` in the spacing. -/
theorem hessLin_mul_spacing (hG : G.LieInput) (U : Config N n) (hca : c * a ≠ 0) (ha : a ≠ 0) :
    hessLin (c * a) hG hca U = (c ^ 2)⁻¹ • hessLin a hG ha U :=
  LinearMap.ext fun A ↦ hessOp_mul_spacing c a hG U A

/-! ### Operators defined by duality -/

section Duality

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [NeZero n] [NeZero N] [FiniteDimensional ℂ E] in
/-- A space which carries a nondegenerate form `0 • B` is trivial. -/
private lemma eq_zero_of_nondegenerate_zero_smul {B : BilinForm ℂ E}
    (h : ((0 : ℂ) • B).Nondegenerate) (x : E) : x = 0 :=
  h.1 x fun y ↦ by simp

omit [NeZero n] [NeZero N] in
/-- **The transpose under scaled forms**: the transpose `T^T` (`def:operators`(iii)) with respect
to `(c B_E, d B_F)` is `c⁻¹ d` times the transpose with respect to `(B_E, B_F)`. -/
theorem ConcretePairing.transpose_smul_forms (d : ℂ) {BE : BilinForm ℂ E} (BF : BilinForm ℂ F)
    (hE : BE.Nondegenerate) (hE' : (c • BE).Nondegenerate) (T : E →ₗ[ℂ] F) :
    ConcretePairing.transpose (c • BE) (d • BF) hE' T =
      (c⁻¹ * d) • ConcretePairing.transpose BE BF hE T := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact LinearMap.ext fun μ ↦ (eq_zero_of_nondegenerate_zero_smul hE' _).trans
      (eq_zero_of_nondegenerate_zero_smul hE' _).symm
  refine (ConcretePairing.transpose_unique _ _ hE' T _ fun μ A ↦ ?_).symm
  simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, ConcretePairing.transpose_spec,
    smul_eq_mul]
  field_simp

omit [NeZero n] [NeZero N] in
/-- **The symmetric operator under scaled forms**: the operator `S` with
`c B_E(SA, B) = ½(d β(A, B) + d β(B, A))` is `c⁻¹ d` times the one of `β` with respect to
`B_E`. -/
theorem PairConcrete.symOp_smul_forms (d : ℂ) {BE : BilinForm ℂ E} (hE : BE.Nondegenerate)
    (hE' : (c • BE).Nondegenerate) (β : BilinForm ℂ E) :
    PairConcrete.symOp (c • BE) hE' (d • β) = (c⁻¹ * d) • PairConcrete.symOp BE hE β := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact LinearMap.ext fun μ ↦ (eq_zero_of_nondegenerate_zero_smul hE' _).trans
      (eq_zero_of_nondegenerate_zero_smul hE' _).symm
  refine LinearMap.ext fun A ↦ sub_eq_zero.1 <| hE'.1 _ fun B ↦ ?_
  have h := PairConcrete.symOp_spec (hE := hE') (β := d • β) A B
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  simp only [map_sub, LinearMap.sub_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, h,
    PairConcrete.symOp_spec]
  field_simp
  ring

end Duality

end CoreLean
