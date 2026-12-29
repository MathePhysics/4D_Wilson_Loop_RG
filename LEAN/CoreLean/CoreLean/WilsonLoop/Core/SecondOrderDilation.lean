module

public import CoreLean.WilsonLoop.Core.PairOperatorsDilation
public import CoreLean.WilsonLoop.Core.PairConcreteBridge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The operators of the second order under a dilation — covariance of `𝖢^{(2)}`, `Δ^{(2)}`, `G_1`

The operators at a pair `(U, J)` of `def:landau-operators`(iii)–(iv) and
`eq:fluctuation-propagator` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`; upstream's
`CoreLean.PairConcrete`) on a sequence `S'` which is a sequence `S` in other units
(`CoreLean.Lattices.SeqDom.IsDilation`, every length multiplied by `λ`), at the dilated pair
(`IsDilation.data`), are the conjugates of those on `S` by the transports of the forms and of the
functions on the bonds of the layers, times `λ^δ` with `δ` the physical dimension of the operator:

| operator | upstream | degree |
|---|---|---|
| `A ↦ B^{(j)}(c)`, `B^{(0)} = a₀A` | `remMap` | argument scaled by `λ` |
| `𝖢^{(2)}(A₁, A₂)(c) = (2a_j)⁻¹D²B^{(j)}(c)(0)(A₁, A₂)` | `C2` | `1` |
| `2⟨H𝖢^{(2)}(A₁, A₂), J⟩` | `beta2` | `2` |
| `Δ^{(2)}`, `Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫`, `DRD^*` | `Delta2`, `Delta2pi`, `DRD` | `-2` |
| `G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹`, `𝔊` | `G1`, `Gfrak` | `2` |
| `H_1 = G_1Q^*(QG_1Q^*)⁻¹`, `𝔓` | `H1`, `Pfrak` | `0` |
| `(QG_1Q^*)⁻¹` | `blockFormInverse` | `-2` |
| the constant `𝖺` (multiplication by `𝖺 a_c⁻²`) | `constraintMul` | `-2` |
| `(QG_1Q^*)⁻¹ - 𝖺` | `blockOperator` | `-2` |

The last row is the operator of the first term of `eq:unit-form`, and the pairing of the functions
on the bonds is of degree `4` (`IsDilation.pairLB_eq`), so that the form
`⟨μ, ((QG_1Q^*)⁻¹ - 𝖺)μ⟩` is of degree `2` while `μ = Q(A)` is of degree `0` in `A`.

## Main statements

* `IsDilation.remMap_cast_apply`: `B^{(j)}` of the dilated configuration at the transported form
  and bond is `B^{(j)}` at the form multiplied by `λ` (`B^{(0)} = a₀A` and `a₀' = λa₀`).
* `IsDilation.formEquiv`: the transport `A ↦ λ⁻¹A` of the `1`-forms, of degree `-1`.
* `IsDilation.C2_eq`, `beta2_eq`, `Delta2_eq`, `Delta2pi_eq`, `G1_eq`, `H1_eq`,
  `blockFormInverse_eq`, `constraintMul_eq`, `blockOperator_eq`: the degrees of the table; the
  operator `Δ^{(j)}` of `eq:unit-form` reads the pair through `(QG_1Q^*)⁻¹ - 𝖺` and `H_1`.
* `IsDilation.DRD_eq`, `Pfrak_eq`, `Gfrak_eq`: the propagators of `eq:fluctuation-propagator`
  (API, not used on the main-theorem path yet).

## Implementation notes

The statements follow those of `Core/PairOperatorsDilation.lean`: the operators on `1`-forms are
compared with `LinearEquiv.conj (Form1.castₗ h.N0_eq)`, the operators on the functions on the
bonds with `LinearEquiv.conj (h.lbondFunEquiv _)`, the maps between the two with
`LinearEquiv.arrowCongr`.  `𝖢^{(2)}` is a second derivative at `0` of `remMap`, which is the map of
`S` read through the inverse of the continuous linear equivalence `A ↦ e(λ⁻¹A)`
(`ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply`; no differentiability is needed).

## References

* Core `def:landau-operators`(iii)–(iv), `def:relative-average-order`, `eq:fluctuation-propagator`,
  `eq:constraint-forms`, `eq:unit-form`.
* [WL] proof of `lem:infinite-volume` (the change of units); survey
  `dilation-covariance-2026-12-12`, plan item 3.
-/

@[expose] public section

open LinearMap (BilinForm)

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse
  PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Lattices.SeqDom.IsDilation

variable {S S' : SeqDom} (h : S.IsDilation S')

include h

/-- **The dimensionless form `B^{(j)}(c)` of `def:relative-average-order` under a dilation**: at the
dilated configuration, the transported form and the transported bond it is `B^{(j)}(c)` at the
form multiplied by `λ`, since `B^{(0)} = a₀A` and `a₀' = λa₀` (`Bseq_cast`). -/
theorem remMap_cast_apply (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) (A : Form1 N (SequenceAverages.N0 S)) :
    remMap S' inN log (U.cast h.N0_eq) (h.lbondEquiv c) (Form1.cast h.N0_eq A) =
      remMap S inN log U c ((S.dilationFactor S' : ℂ) • A) := by
  have hc := h.crd_lbondEquiv c
  simp only [LBond.scale] at hc
  have hA : aC S' • Form1.cast h.N0_eq A =
      Form1.cast h.N0_eq (aC S • (S.dilationFactor S' : ℂ) • A) := by
    rw [h.aC_eq, smul_smul, mul_comm, ← Form1.castₗ_apply, ← Form1.castₗ_apply, map_smul]
  simp only [remMap, hc, hA]
  change Bseq (hS S') S'.mT S'.k inN log (U.cast h.N0_eq)
    (Form1.cast h.N0_eq (aC S • (S.dilationFactor S' : ℂ) • A)) c.1.1 c.1.2.2 _ = _
  rw [Bseq_cast h.hS_eq.symm h.mT_add_k.symm inN log U _ c.2.1 (h.lbondEquiv c).2.1]
  exact Form1.cast_apply_cast _ _ _ _

/-- **The transport of a `1`-form along a dilation, of degree `-1`**: `A ↦ λ⁻¹A`, transported to
`S'`, as a continuous linear equivalence.  A form has the degree `-1` of a connection (Core
`def:relative-average-order`, `B^{(0)} = a₀A` with `a₀' = λa₀`; [WL], the proof of
`lem:infinite-volume`, the change of units). -/
def formEquiv : Form1 N (SequenceAverages.N0 S) ≃L[ℂ] Form1 N (SequenceAverages.N0 S') :=
  ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero (S.ofReal_dilationFactor_ne_zero S'))).trans
    (Form1.castₗ h.N0_eq)).toContinuousLinearEquiv

theorem formEquiv_apply (A : Form1 N (SequenceAverages.N0 S)) :
    h.formEquiv A = (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq A := by
  change Form1.castₗ h.N0_eq ((S.dilationFactor S' : ℂ)⁻¹ • A) = _
  rw [map_smul, Form1.castₗ_apply]

theorem formEquiv_symm_apply (A : Form1 N (SequenceAverages.N0 S')) :
    h.formEquiv.symm A = (S.dilationFactor S' : ℂ) • Form1.cast h.N0_eq.symm A := by
  simp only [formEquiv, LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_symm_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, Form1.castₗ_symm, Form1.castₗ_apply]

/-- **`𝖢^{(2)}` of `def:landau-operators`(iii) is of degree `1` under a dilation**: the second
derivative of `B^{(j)}(c)` contributes `λ²` (`remMap_cast_apply`) and the factor `(2a_j)⁻¹` the
factor `λ⁻¹`. -/
theorem C2_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    C2 S' inN log (U.cast h.N0_eq) =
      (S.dilationFactor S' : ℂ) • (Form1.castₗ h.N0_eq).arrowCongr
        ((Form1.castₗ h.N0_eq).arrowCongr (h.lbondFunEquiv Mat)) (C2 S inN log U) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  let L := h.formEquiv (N := N)
  have hL : ∀ A, L.symm A = (S.dilationFactor S' : ℂ) • Form1.castₗ h.N0_eq.symm A := fun A ↦ by
    rw [Form1.castₗ_apply]
    exact h.formEquiv_symm_apply A
  refine LinearMap.ext fun A₁ ↦ LinearMap.ext fun A₂ ↦ funext fun c' ↦ ?_
  obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c'
  have hfun : remMap S' inN log (U.cast h.N0_eq) (h.lbondEquiv c) =
      ContinuousLinearEquiv.refl ℂ Mat ∘ remMap S inN log U c ∘ L.symm := by
    funext A
    rw [Function.comp_apply, Function.comp_apply, hL, ContinuousLinearEquiv.coe_refl', id,
      ← h.remMap_cast_apply, Form1.castₗ_apply, Form1.cast_cast, Form1.cast_rfl]
  simp only [C2, LinearMap.mk₂_apply, hfun]
  have key := ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply L
    (ContinuousLinearEquiv.refl ℂ Mat) (remMap S inN log U c) 0 A₁ A₂
  rw [key]
  simp only [LinearMap.smul_apply, LinearEquiv.arrowCongr_apply, LinearMap.mk₂_apply,
    Form1.castₗ_symm, Pi.smul_apply, lbondFunEquiv_apply, ContinuousLinearEquiv.coe_refl', id,
    map_zero, h.ac_lbondEquiv, hL, Equiv.symm_apply_apply, map_smul, smul_apply, smul_zero,
    smul_smul]
  congr 1
  push_cast
  field_simp

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

/-- **The bilinear form `2⟨H𝖢^{(2)}(A₁, A₂), J⟩` is of degree `2` under a dilation** (`λ⁴` from
the pairing, `λ` from `𝖢^{(2)}`, `0` from `H`, `λ⁻³` from `J`). -/
theorem beta2_eq :
    beta2 S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) ^ 2 • BilinForm.congr (Form1.castₗ h.N0_eq) (beta2 S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  refine LinearMap.ext₂ fun A B ↦ ?_
  simp only [beta2, LinearMap.compr₂_apply, data_inN, data_log, data_U, h.C2_eq, h.Hpi_eq, data_J,
    h.pairForm1_eq, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.arrowCongr_apply,
    map_smul, smul_eq_mul, Form1.castₗ_symm, BilinForm.flip_apply, BilinForm.congr_apply,
    Form1.castₗ_apply, Form1.cast_cast, Form1.cast_rfl, LinearEquiv.symm_apply_apply]
  field_simp

/-- **`Δ^{(2)}`, the symmetric operator of `2⟨H𝖢^{(2)}(A), J⟩`, is of degree `-2` under a
dilation.** -/
theorem Delta2_eq :
    Delta2 S' hG (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj (Delta2 S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  rw [Delta2, Delta2, symOp_eq_smul_conj _ _ _ (pairForm1_nondegenerate (a0_pos S)) _
    h.pairForm1_eq (h.beta2_eq hG d)]
  congr 1
  field_simp

/-- **`Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` is of degree `-2` under a dilation.** -/
theorem Delta2pi_eq :
    Delta2pi S' hG (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj (Delta2pi S hG d) := by
  rw [Delta2pi, Delta2pi, h.PcalT_eq, h.Delta2_eq, h.Pcal_eq]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearEquiv.conj_comp]

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` is of degree `2` under a dilation.** -/
theorem G1_eq :
    G1 S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj (G1 S hG d) := by
  rw [G1, G1]
  exact h.cinv_piF1_eq_of_eq hG d.ΩD
    (by rw [h.DA_eq, h.DeltaPi_eq, h.Delta2pi_eq, ← smul_sub, ← smul_sub, ← map_sub, ← map_sub])

/-- **`H_1 = G_1Q^*(QG_1Q^*)⁻¹` is of degree `0` under a dilation.** -/
theorem H1_eq :
    H1 S' hG (h.data d) = (h.lbondFunEquiv _).arrowCongr (Form1.castₗ h.N0_eq) (H1 S hG d) :=
  h.Hop_eq_of_eq hG d.inN d.log d.U (h.G1_eq hG d)

/-- **`(QG_1Q^*)⁻¹` is of degree `-2` under a dilation.** -/
theorem blockFormInverse_eq :
    blockFormInverse hG S' (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (h.lbondFunEquiv _).conj (blockFormInverse hG S d) := by
  rw [blockFormInverse, blockFormInverse, h.G1_eq, data_inN, data_log, data_U, h.Qseq_eq,
    h.QseqStar_eq, ← h.piFun_lbond hG]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearEquiv.conj,
    ← LinearEquiv.arrowCongr_comp]
  exact cinv_conj_smul _ (piFun_idem hG _) _ (S.ofReal_dilationFactor_sq_ne_zero S')

omit [NeZero N] in
/-- **The constant `𝖺` of the constraint forms, as the multiplication by `𝖺 a_c⁻²`, is of degree
`-2` under a dilation.** -/
theorem constraintMul_eq :
    constraintMul S' (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (h.lbondFunEquiv _).conj (constraintMul S d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  have hw : (fun c : LBond S' ↦ ((h.data d).aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ •
        ((fun c : LBond S ↦ (d.aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ∘ h.lbondEquiv.symm) := by
    funext c
    obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c
    simp only [data_aa, Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply,
      h.ac_lbondEquiv, Complex.ofReal_mul, smul_eq_mul]
    field_simp
  rw [constraintMul, constraintMul, hw, mulW_smul, mulW_comp, lbondFunEquiv]

/-- **The operator `(QG_1Q^*)⁻¹ - 𝖺` of the first term of `eq:unit-form` is of degree `-2` under a
dilation.** -/
theorem blockOperator_eq :
    blockOperator hG S' (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (h.lbondFunEquiv _).conj (blockOperator hG S d) := by
  rw [blockOperator, blockOperator, h.blockFormInverse_eq, h.constraintMul_eq, map_sub, smul_sub]

/-- **`DRD^*` is of degree `-2` under a dilation.**  (API for `eq:fluctuation-propagator`, not used
on the main-theorem path yet.) -/
theorem DRD_eq :
    DRD S' hG (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj (DRD S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  simp only [DRD, data_inN, data_log, data_U, data_aa, data_ΩD]
  rw [h.Rs_eq, h.aC_eq, D0L_mul_spacing, D0L_cast, Ds1L_mul_spacing, Ds1L_cast]
  simp only [LinearEquiv.conj, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← LinearEquiv.arrowCongr_comp]
  congr 1
  field_simp

/-- **`𝔓 = I - G_1Q^*(QG_1Q^*)⁻¹Q - G_1DRD^*` of `eq:fluctuation-propagator` is of degree `0`
under a dilation.**  (API, not used on the main-theorem path yet.) -/
theorem Pfrak_eq :
    Pfrak S' hG (h.data d) = (Form1.castₗ h.N0_eq).conj (Pfrak S hG d) := by
  rw [Pfrak, Pfrak, h.H1_eq, h.G1_eq, h.DRD_eq, data_inN, data_log, data_U, h.Qseq_eq, map_sub,
    map_sub]
  simp only [Module.End.one_eq_id, LinearEquiv.conj_id]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, LinearEquiv.conj,
    ← LinearEquiv.arrowCongr_comp, inv_mul_cancel₀ (S.ofReal_dilationFactor_sq_ne_zero S'),
    one_smul]

/-- **`𝔊 = G_1 - G_1DRD^*G_1 - G_1Q^*(QG_1Q^*)⁻¹QG_1` of `eq:fluctuation-propagator` is of degree
`2` under a dilation.**  (API, not used on the main-theorem path yet.) -/
theorem Gfrak_eq :
    Gfrak S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj (Gfrak S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  rw [Gfrak, Gfrak, h.H1_eq, h.G1_eq, h.DRD_eq, data_inN, data_log, data_U, h.Qseq_eq, map_sub,
    map_sub, smul_sub, smul_sub]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, LinearEquiv.conj,
    ← LinearEquiv.arrowCongr_comp]
  congr 2
  refine congrArg (· • _) ?_
  field_simp

end Lattices.SeqDom.IsDilation

end CoreLean
