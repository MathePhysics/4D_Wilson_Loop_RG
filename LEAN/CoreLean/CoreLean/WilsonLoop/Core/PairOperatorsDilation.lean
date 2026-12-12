import CoreLean.WilsonLoop.Core.SequenceOperatorsDilation
import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

/-!
# The operators at a pair under a dilation — covariance of `λ_A`, `X`, `Δ'_π`, `G_π`, `H`, `𝒫`

The operators at a pair `(U, J)` of `def:landau-operators` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`; upstream's `CoreLean.PairConcrete`) on a sequence `S'`
which is a sequence `S` in other units (`CoreLean.Lattices.SeqDom.IsDilation`, every length
multiplied by `λ`), at the dilated pair, are the conjugates of those on `S` by the transports of the
forms, times `λ^δ` with `δ` the physical dimension of the operator:

| operator | upstream | degree |
|---|---|---|
| `λ_A = G'RD^*A` | `lamL` | `1` |
| the gauge defect `X(A, B)` (`eq:gauge-defect`) | `gaugeDefect` | `1` |
| `⟨X(A, B), J⟩` | `betaPi` | `2` |
| `Δ'_π`, `Δ_𝖺` at the pair | `DeltaPi`, `DA` | `-2` |
| `G_π = (Δ_𝖺 - Δ'_π)⁻¹` | `Gpi` | `2` |
| `H = G_πQ^*(QG_πQ^*)⁻¹`, `𝒫 = I - DG'RD^*`, `𝒫^T = I - DRG'D^*` | `Hpi`, `Pcal`, `PcalT` | `0` |

The dilation of a pair keeps the parameters, transports the configuration and the domain, and
multiplies the current by `λ⁻³` (`IsDilation.data`); this is the dilation of the current
`J(U) = D^*_U F(U)` of the configuration (`IsDilation.data_J_current`).

## Main definitions

* `IsDilation.data`: the dilation of a pair `(U, J)` with its parameters.

## Main statements

* `IsDilation.data_J_current`: the dilation of the pair `(U, J(U))` is the pair of the transported
  configuration and its current.
* `IsDilation.lamL_eq`, `gaugeDefect_eq`, `betaPi_eq`, `DeltaPi_eq`, `DA_eq`, `Gpi_eq`, `Hpi_eq`,
  `Pcal_eq`, `PcalT_eq`: the degrees of the table.

## Implementation notes

The statements follow those of `Core/SequenceOperatorsDilation.lean`: the transports of the forms
of `T^{(0)}` are `Form0.castₗ`, `Form1.castₗ` along `IsDilation.N0_eq`, the operators are compared
with `LinearEquiv.conj` and `LinearEquiv.arrowCongr`, and the bilinear maps with
`LinearEquiv.arrowCongr` twice (`gaugeDefect`) or `LinearMap.BilinForm.congr` (`betaPi`).

## References

* Core `def:landau-operators`(i)–(ii) (`eq:gauge-defect`), `def:current`.
* [WL] proof of `lem:infinite-volume` (the change of units); ledger rows 430, 1020, 1260.
-/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse
  PairConcrete

variable {N : ℕ}

namespace Lattices.SeqDom.IsDilation

variable {S S' : SeqDom} (h : S.IsDilation S')

/-- **The dilation of a pair**: the same group mean, logarithm and constant `𝖺`, the transported
configuration and Dirichlet domain, and the current multiplied by `λ⁻³`.  The second entry of a
pair has the dimension of the third power of an inverse length ([WL], the space of the step,
l. 1298: the bound `|J(b)| < 𝖺_n L^{-3n}`; Core `def:current`, `J(U) = D^*_U F(U)`, and
`def:regular-pairs`(iv), `‖J(b)‖ ≤ γ a_j⁻³`); for `J = J(U)` this is the current of the transported
configuration (`data_J_current`). -/
@[simps -fullyApplied]
def data (d : Data S N) : Data S' N where
  inN := d.inN
  log := d.log
  U := d.U.cast h.N0_eq
  J := ((S.dilationFactor S' : ℂ) ^ 3)⁻¹ • Form1.cast h.N0_eq d.J
  aa := d.aa
  ΩD := Site.cast h.N0_eq '' d.ΩD

include h

/-- The spacing `a₀`, as upstream's complex `aC`, is multiplied by the factor. -/
theorem aC_eq : aC S' = (S.dilationFactor S' : ℂ) * aC S :=
  h.a0C_eq

/-- **The dilation of the pair `(U, J(U))` is the pair of the transported configuration and its
current**: `J(U)` of `def:current` is of degree `-3`. -/
theorem data_J_current {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}
    (hJ : d.J = current (aC S) hG d.U) : (h.data d).J = current (aC S') hG (h.data d).U := by
  rw [data_J, data_U, hJ, h.aC_eq, current_mul_spacing, Form1.cast_current]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

/-- **`λ_A = G'RD^*A` is of degree `1` under a dilation.** -/
theorem lamL_eq :
    lamL S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) • (Form1.castₗ h.N0_eq).arrowCongr (Form0.castₗ h.N0_eq)
        (lamL S hG d) := by
  simp only [lamL, data_inN, data_log, data_U, data_aa, data_ΩD]
  rw [h.Gp_eq, h.Rs_eq, h.aC_eq, Ds1L_mul_spacing, Ds1L_cast]
  simp only [LinearEquiv.conj, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← LinearEquiv.arrowCongr_comp]
  congr 1
  have := S.ofReal_dilationFactor_ne_zero S'
  field_simp

/-- **The gauge defect `X(A, B)` of `eq:gauge-defect` is of degree `1` under a dilation.** -/
theorem gaugeDefect_eq :
    gaugeDefect S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) • (Form1.castₗ h.N0_eq).arrowCongr
        ((Form1.castₗ h.N0_eq).arrowCongr (Form1.castₗ h.N0_eq)) (gaugeDefect S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  refine LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ ?_
  simp only [gaugeDefect, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    h.lamL_eq, data_U, defect1_cast, h.aC_eq, defect3_mul_spacing, defect3_cast,
    LinearMap.smul_apply, LinearEquiv.arrowCongr_apply, map_smul, LinearEquiv.symm_apply_apply,
    map_add, smul_add, smul_smul]
  congr 2; field_simp

/-- **The bilinear form `⟨X(A, B), J⟩` is of degree `2` under a dilation** (`λ⁴` from the pairing,
`λ` from `X`, `λ⁻³` from `J`). -/
theorem betaPi_eq :
    betaPi S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) ^ 2 • BilinForm.congr (Form1.castₗ h.N0_eq) (betaPi S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  refine LinearMap.ext₂ fun A B ↦ ?_
  simp only [betaPi, LinearMap.compr₂_apply, h.gaugeDefect_eq, data_J, h.pairForm1_eq,
    LinearMap.smul_apply, LinearEquiv.arrowCongr_apply, map_smul, smul_eq_mul, Form1.castₗ_symm,
    BilinForm.flip_apply, BilinForm.congr_apply, Form1.castₗ_apply,
    Form1.cast_cast, Form1.cast_rfl]
  field_simp

/-- **`Δ'_π`, the symmetric operator of `⟨X(A, B), J⟩`, is of degree `-2` under a dilation.** -/
theorem DeltaPi_eq :
    DeltaPi S' hG (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj (DeltaPi S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  rw [DeltaPi, DeltaPi, symOp_eq_smul_conj _ _ _ (pairForm1_nondegenerate (a0_pos S)) _
    h.pairForm1_eq (h.betaPi_eq hG d)]
  congr 1
  field_simp

/-- **`Δ_𝖺` at the pair is of degree `-2` under a dilation.** -/
theorem DA_eq :
    DA S' hG (h.data d) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj (DA S hG d) :=
  h.DeltaA_eq hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) (aC_ne S')

/-- **`G_π = (Δ_𝖺 - Δ'_π)⁻¹` is of degree `2` under a dilation.** -/
theorem Gpi_eq :
    Gpi S' hG (h.data d) =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj (Gpi S hG d) := by
  rw [Gpi, Gpi, h.DA_eq, h.DeltaPi_eq, ← smul_sub, ← map_sub, data_ΩD, piF1_cast,
    cinv_conj_smul _ (piF1_idem hG d.ΩD) _
      (inv_ne_zero (pow_ne_zero 2 (S.ofReal_dilationFactor_ne_zero S'))), inv_inv]

/-- **`H = G_πQ^*(QG_πQ^*)⁻¹` is of degree `0` under a dilation.** -/
theorem Hpi_eq :
    Hpi S' hG (h.data d) =
      (h.lbondFunEquiv _).arrowCongr (Form1.castₗ h.N0_eq) (Hpi S hG d) := by
  rw [Hpi, Hpi, h.Gpi_eq, data_inN, data_log, data_U, h.Qseq_eq, h.QseqStar_eq,
    ← h.piFun_lbond hG,
    Hop_smul_G (conj_idem _ (piFun_idem hG _)) (pow_ne_zero 2 (S.ofReal_dilationFactor_ne_zero S')),
    Hop_conj]

/-- **`𝒫 = I - DG'RD^*` is of degree `0` under a dilation.** -/
theorem Pcal_eq :
    Pcal S' hG (h.data d) = (Form1.castₗ h.N0_eq).conj (Pcal S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  rw [Pcal, Pcal, h.lamL_eq, data_U, h.aC_eq, D0L_mul_spacing, D0L_cast, map_sub]
  simp only [Module.End.one_eq_id, LinearEquiv.conj_id]
  simp only [LinearEquiv.conj, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← LinearEquiv.arrowCongr_comp, mul_inv_cancel₀ hf, one_smul]

/-- **`𝒫^T = I - DRG'D^*` is of degree `0` under a dilation.** -/
theorem PcalT_eq :
    PcalT S' hG (h.data d) = (Form1.castₗ h.N0_eq).conj (PcalT S hG d) := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  simp only [PcalT, data_inN, data_log, data_U, data_aa, data_ΩD]
  rw [h.Gp_eq, h.Rs_eq, h.aC_eq, D0L_mul_spacing, D0L_cast, Ds1L_mul_spacing, Ds1L_cast, map_sub]
  simp only [Module.End.one_eq_id, LinearEquiv.conj_id]
  simp only [LinearEquiv.conj, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← LinearEquiv.arrowCongr_comp]
  congr 2
  refine (congrArg (· • _) ?_).trans (one_smul ℂ _)
  field_simp

end Lattices.SeqDom.IsDilation

end CoreLean
