module

public import CoreLean.WilsonLoop.Core.LandauFamilyMap
public import CoreLean.WilsonLoop.Core.LandauGaugeComponents
public import CoreLean.WilsonLoop.Core.PrincipalConstraintDilation
public import CoreLean.WilsonLoop.Core.SecondOrderDilation
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The Landau critical fields under a dilation — `𝓗` is of degree `-1`

A Landau critical field `A` of the moved data `e^{iB}V₀` at the base `U₀` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(ii) with `thm:critical`(i);
`RetainedVariational.LandauCriticalField`) is a form in the Landau gauge `R D^* A = 0`, with
`e^{ia₀A}U₀` critical and the relative average `X(A) = QA + 𝖢(A)` equal to the constraint `𝔟_B`.
If `S'` is the sequence `S` in other units (`CoreLean.Lattices.SeqDom.IsDilation`, every length
multiplied by `λ`), these conditions are homogeneous when `A` is given the degree `-1` of a
connection:

* the Landau gauge is linear in `A`, and covariant (`Rs_eq`, `Ds1_mul_spacing`);
* the configuration `e^{ia₀'λ⁻¹A}` is the transported `e^{ia₀A}` (`a₀' = λa₀`), and the
  criticality of a configuration does not depend on the units (`criticalField_cast_iff`);
* the relative average is of degree `-1`: `QA` is of degree `0`, and `𝖢(A)(c) = a_c⁻¹C(a_cA)`
  reads `A` through `a₀A` (`remMap_cast_apply`);
* the constraint is of degree `-1` (`retainedBackgroundConstraint_comp_symm`), while the rows `B`
  are not rescaled.

So `λ⁻¹` times the transport of a Landau critical field is a Landau critical field of the
transported data (`LandauCriticalField.dilate`), the family `Y ↦ λ⁻¹ φ(Y ∘ λ)` of a Landau family
is a Landau family (`IsLandauFamily.dilate`), and the chosen family at the trivial base agrees with
the dilated one near `0`: `𝓗'(𝔟_{Y ∘ λ⁻¹}) = λ⁻¹ 𝓗(𝔟_Y)` and `e^{ia₀'𝓗'} = e^{ia₀𝓗}`
(`exists_trivialLandauField_dilation`); the last two are instances of `IsLandauFamily.map` and
`exists_trivialLandauField_map`, with the transports `IsDilation.rowsEquiv` of the rows and
`IsDilation.formEquiv` of the forms.  This is the change of units of [WL] (the proof of
`lem:infinite-volume`) for the configuration in the Landau gauge, the dilation counterpart of
`Core/LandauTrivialFieldTranslation.lean`.

## Main statements

* `IsDilation.Cseq_cast_apply`, `IsDilation.relativeAverage_cast_smul_apply`: the remainder of the
  relative average reads `A` through `λA`, and `X'(λ⁻¹A)(λc) = λ⁻¹X(A)(c)`.
* `IsDilation.moveC_cast_smul`: `e^{ia₀'λ⁻¹A}` at the transported base is the transported
  `e^{ia₀A}U₀`; `IsDilation.rowsEquiv`: the transport of the rows, as a continuous linear
  equivalence, which preserves the rows with values in `𝔤`.
* `IsDilation.inLandauGauge_univ_cast_iff`: the Landau gauge is invariant (it is homogeneous,
  `RetainedGauge.InLandauGauge.smul_iff`).
* `IsDilation.criticalField_cast_iff`: the criticality is invariant.
* `RetainedVariational.LandauCriticalField.dilate`, `RetainedVariational.IsLandauFamily.dilate`,
  `RetainedVariational.IsTrivialLandauFamily.dilate`: the covariance of the Landau critical fields
  and of the Landau families.
* `RetainedVariational.exists_trivialLandauField_dilation`: **the chosen family is covariant**
  near `0` on the real rows, and its configuration is the same field in the two readings.

## References

* Core, `thm:background-field`(ii), `thm:critical`(i), `def:constraint-field`,
  `def:relative-average-order`, `def:operators`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators PairConcrete RemainderLink
  ConcretePairing RetainedGauge RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Lattices.SeqDom.IsDilation

variable {S S' : SeqDom} (h : S.IsDilation S')
include h

/-! ### The relative average -/

/-- **The remainder `𝖢` of the relative average under a dilation** (Core
`def:relative-average-order`, `𝖢(A)(c) = a_c⁻¹C(a_cA)`): at the dilated configuration, the
transported form and the transported bond it is the remainder at the form multiplied by `λ`
(`remMap_cast_apply`; the linear part `a_c(QA)(c)` scales in the same way). -/
theorem Cseq_cast_apply (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) (A : Form1 N (SequenceAverages.N0 S)) :
    Cseq S' inN log (U.cast h.N0_eq) (h.lbondEquiv c) (Form1.cast h.N0_eq A) =
      Cseq S inN log U c ((S.dilationFactor S' : ℂ) • A) := by
  rw [Cseq, Cseq, h.remMap_cast_apply, Lseq_apply, Lseq_apply, h.Qseq_cast_apply, map_smul,
    ac_lbondEquiv, Complex.ofReal_mul, Pi.smul_apply, smul_smul, mul_comm]

/-- **The relative average `X(A) = QA + 𝖢(A)` is of degree `-1` under a dilation** (Core
`def:relative-average-order`): `X'(λ⁻¹A)(λc) = λ⁻¹X(A)(c)` at the dilated base, for the
transported form `λ⁻¹A`. -/
theorem relativeAverage_cast_smul_apply (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    relativeAverage S' (U₀.cast h.N0_eq) ((S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq A)
        (h.lbondEquiv c) =
      (S.dilationFactor S' : ℂ)⁻¹ • relativeAverage S U₀ A c := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  have hA : (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq A =
      Form1.cast h.N0_eq ((S.dilationFactor S' : ℂ)⁻¹ • A) := by
    rw [← Form1.castₗ_apply, ← Form1.castₗ_apply, map_smul]
  rw [relativeAverage, relativeAverage, hA, h.Qseq_cast_apply, h.Cseq_cast_apply, smul_smul,
    mul_inv_cancel₀ hf, one_smul, map_smul, ac_lbondEquiv, Complex.ofReal_mul, mul_inv,
    smul_add, smul_smul]
  rfl

/-! ### The moved configuration and the rows -/

/-- The moved configuration `e^{ia₀'λ⁻¹A}U₀` of the dilated base and the transported form `λ⁻¹A`
is the transported `e^{ia₀A}U₀` (`a₀' = λa₀`): the configuration of Core `thm:background-field`(ii)
does not depend on the units ([WL], the proof of `lem:infinite-volume`). -/
theorem moveC_cast_smul (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    AverageHolo.moveC (U₀.cast h.N0_eq)
        (aC S' • (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq A) =
      (AverageHolo.moveC U₀ (aC S • A)).cast h.N0_eq := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  rw [AverageHolo.moveC_cast, h.aC_eq, smul_smul,
    show (S.dilationFactor S' : ℂ) * aC S * (S.dilationFactor S' : ℂ)⁻¹ = aC S by field_simp,
    ← Form1.castₗ_apply, ← Form1.castₗ_apply, map_smul]

/-- The transport `Y ↦ Y ∘ λ⁻¹` of the rows `B` of the constraint `𝔟_B` (Core
`def:constraint-field`) along a dilation: the rows are not rescaled.  This is the continuous form of
`IsDilation.lbondFunEquiv`. -/
def rowsEquiv : (LBond S → Mat) ≃L[ℂ] (LBond S' → Mat) :=
  (h.lbondFunEquiv Mat).toContinuousLinearEquiv

@[simp]
theorem rowsEquiv_apply (Y : LBond S → Mat) : h.rowsEquiv Y = Y ∘ h.lbondEquiv.symm :=
  rfl

@[simp]
theorem rowsEquiv_symm_apply (Y : LBond S' → Mat) : h.rowsEquiv.symm Y = Y ∘ h.lbondEquiv :=
  rfl

/-- The transport of the rows preserves the rows with values in `𝔤`. -/
theorem forall_rowsEquiv_mem_lie_iff {G : GaugeGroup N} (Y : LBond S → Mat) :
    (∀ c, h.rowsEquiv Y c ∈ G.lie) ↔ ∀ c, Y c ∈ G.lie :=
  (h.lbondEquiv.forall_congr_left (p := fun c ↦ Y c ∈ G.lie)).symm

/-! ### The Landau gauge and the criticality -/

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Landau gauge on the whole torus does not depend on the units**: `A` is in the Landau
gauge of `U₀` if and only if its transport is in that of the transported base (`Rs_eq`; `D^*` is
of degree `-1` in the spacing, which the equation `R D^* A = 0` does not see). -/
theorem inLandauGauge_univ_cast_iff (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    InLandauGauge S' hG Set.univ (U₀.cast h.N0_eq) (Form1.cast h.N0_eq A) ↔
      InLandauGauge S hG Set.univ U₀ A := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  have hR := h.Rs_eq hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U₀ 1 Set.univ
  rw [Site.image_cast_univ] at hR
  unfold InLandauGauge
  rw [Set.preimage_univ, Set.preimage_univ, SFBounds.RsD_univ, SFBounds.RsD_univ]
  change Rs S' hG _ _ _ 1 Set.univ (Ds1L (aC S') (U₀.cast h.N0_eq) (Form1.cast h.N0_eq A)) = 0 ↔
    Rs S hG _ _ _ 1 Set.univ (Ds1L (aC S) U₀ A) = 0
  rw [hR, h.aC_eq, Ds1L_mul_spacing, Ds1L_cast]
  simp only [LinearMap.smul_apply, LinearEquiv.arrowCongr_apply, Form1.castₗ_symm,
    Form1.castₗ_apply, Form1.cast_cast, Form1.cast_rfl, map_smul, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, smul_eq_zero, inv_eq_zero, hf, false_or,
    LinearEquiv.map_eq_zero_iff]

omit [NeZero N] in
/-- **The criticality of a configuration does not depend on the units** (Core `thm:critical`):
`U` is critical on `S` if and only if its transport is critical on `S'`; the averages are of
degree `0` (`Qseq_eq`), the pairing of degree `4` (`pairForm1_eq`) and the current of degree `-3`
(`current_mul_spacing`). -/
theorem criticalField_cast_iff (U : Config N (SequenceAverages.N0 S)) :
    CriticalField S' hG (U.cast h.N0_eq) ↔ CriticalField S hG U := by
  have hf := S.ofReal_dilationFactor_ne_zero S'
  unfold CriticalField
  rw [(Form1.castₗ (N := N) h.N0_eq).surjective.forall]
  refine forall_congr' fun A ↦ ?_
  have hlie : (∀ μ x, Form1.castₗ h.N0_eq A μ x ∈ G.lie) ↔ ∀ μ x, A μ x ∈ G.lie := by
    refine forall_congr' fun μ ↦ ?_
    rw [Site.forall_cast h.N0_eq]
    simp only [Form1.castₗ_apply, Form1.cast_apply_cast]
  have hQ : Qseq S' (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) (U.cast h.N0_eq)
      (Form1.castₗ h.N0_eq A) = 0 ↔
        Qseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U A = 0 := by
    rw [h.Qseq_eq, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.map_eq_zero_iff]
  have hp : pairForm1 (aC S') = (S.dilationFactor S' : ℂ) ^ 4 •
      LinearMap.BilinForm.congr (Form1.castₗ h.N0_eq) (pairForm1 (N := N) (aC S)) :=
    h.pairForm1_eq
  have hP : pairForm1 (aC S') (Form1.castₗ h.N0_eq A) (current (aC S') hG (U.cast h.N0_eq)) =
      (S.dilationFactor S' : ℂ) ^ 4 * ((S.dilationFactor S' : ℂ) ^ 3)⁻¹ *
        pairForm1 (aC S) A (current (aC S) hG U) := by
    rw [hp, h.aC_eq, current_mul_spacing, ← Form1.cast_current, ← Form1.castₗ_apply, map_smul]
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.congr_apply,
      LinearEquiv.symm_apply_apply, smul_eq_mul]
    ring
  rw [hlie, hQ, hP, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num), inv_eq_zero,
    pow_eq_zero_iff (by norm_num)]
  simp only [hf, false_or]

end Lattices.SeqDom.IsDilation

/-! ### The Landau critical fields and the Landau families -/

namespace RetainedVariational

variable [NeZero N] {G : GaugeGroup N} {S S' : SeqDom} (h : S.IsDilation S')

/-- **`λ⁻¹` times the transport of a Landau critical field is a Landau critical field of the
transported data** (Core `thm:background-field`(ii); [WL], the proof of `lem:infinite-volume`, the
change of units): if `A` is a Landau critical field of the data `e^{iB}V₀` at the base `U₀` on
`S`, then `λ⁻¹A`, transported, is one of the data `e^{iB ∘ λ⁻¹}(V₀ ∘ λ⁻¹)` at the transported
base on the dilation `S'` of `S`.  The rows `B` are not rescaled; `A` has the degree `-1` of a
connection. -/
theorem LandauCriticalField.dilate {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} (hA : LandauCriticalField S hG V₀ U₀ B A) :
    LandauCriticalField S' hG (V₀ ∘ h.lbondEquiv.symm) (U₀.cast h.N0_eq) (B ∘ h.lbondEquiv.symm)
      ((S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq A) where
  mem_lie μ x := by
    rw [Pi.smul_apply, Pi.smul_apply, Form1.cast_apply_eq, ← Complex.ofReal_inv]
    exact G.smul_mem_lie (hA.mem_lie μ _) _
  inLandauGauge := by
    rw [InLandauGauge.smul_iff (inv_ne_zero (S.ofReal_dilationFactor_ne_zero S')),
      h.inLandauGauge_univ_cast_iff]
    exact hA.inLandauGauge
  criticalField := by
    rw [h.moveC_cast_smul, h.criticalField_cast_iff]
    exact hA.criticalField
  relativeAverage_eq := by
    funext c'
    obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c'
    rw [h.relativeAverage_cast_smul_apply, h.retainedBackgroundConstraint_comp_symm,
      hA.relativeAverage_eq]

/-- **The dilation of a Landau family is a Landau family** (Core `thm:background-field`(ii)): for a
Landau family `φ` at the base `(V₀, U₀)` of `S`, the family `Y ↦ λ⁻¹ φ(Y ∘ λ)`, transported, is
holomorphic at `0`, vanishes there, and is a Landau critical field of the data `e^{iY}(V₀ ∘ λ⁻¹)`
at the transported base for the real rows near `0` (`LandauCriticalField.dilate`,
`IsLandauFamily.map`). -/
theorem IsLandauFamily.dilate {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsLandauFamily S hG V₀ U₀ φ) :
    IsLandauFamily S' hG (V₀ ∘ h.lbondEquiv.symm) (U₀.cast h.N0_eq)
      (fun Y ↦ (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq (φ (Y ∘ h.lbondEquiv))) := by
  simpa only [ContinuousLinearEquiv.coe_coe, h.formEquiv_apply, h.rowsEquiv_symm_apply] using
    hφ.map (V₀' := V₀ ∘ h.lbondEquiv.symm) (U₀' := U₀.cast h.N0_eq) h.rowsEquiv
      h.forall_rowsEquiv_mem_lie_iff h.formEquiv.toContinuousLinearMap fun _ _ hA ↦ by
        simpa only [ContinuousLinearEquiv.coe_coe, h.formEquiv_apply, h.rowsEquiv_apply] using
          hA.dilate h

/-- **The dilation of a trivial Landau family is a trivial Landau family**
(`IsLandauFamily.dilate` at the trivial base `V₀ = 1`, `U₀ = 1`, which is transported to the
trivial base). -/
theorem IsTrivialLandauFamily.dilate {hG : G.LieInput}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsTrivialLandauFamily S hG φ) :
    IsTrivialLandauFamily S' hG
      (fun Y ↦ (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq (φ (Y ∘ h.lbondEquiv))) := by
  have := IsLandauFamily.dilate h hφ
  rwa [show RelativeAverage.oneC.cast h.N0_eq = (RelativeAverage.oneC : Config N _) from
    Config.cast_one _] at this

/-- **The Landau-gauge background field at the trivial base is covariant under the dilations**
(Core `thm:background-field`(ii); [WL], the proof of `lem:infinite-volume`, the change of units):
for a closed connected group and every `L` there is a block size `M_c` such that on every sequence
`S` with `L`, block size `M ≥ M_c` and `R ≥ 27`, and on every dilation `S'` of `S` (every length
multiplied by `λ`), the chosen families satisfy `𝓗'(𝔟_{Y ∘ λ⁻¹}) = λ⁻¹ 𝓗(𝔟_Y)`, transported, and
`U'(Y ∘ λ⁻¹) = U(Y)`, transported, for the real rows `Y` near `0`.  The dilation of the chosen
family of `S` is a trivial Landau family of `S'` (`IsTrivialLandauFamily.dilate`), so it agrees
with the chosen family of `S'` near `0` (`exists_trivialLandauField_map`); the configuration
`e^{ia₀𝓗}` is the same field, `a₀' = λa₀`. -/
theorem exists_trivialLandauField_dilation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ Mc : ℕ, ∀ S S' : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R → ∀ h : S.IsDilation S',
      ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
        trivialLandauField S' hG (Y ∘ h.lbondEquiv.symm) =
            (S.dilationFactor S' : ℂ)⁻¹ • Form1.cast h.N0_eq (trivialLandauField S hG Y) ∧
          trivialLandauConfig S' hG (Y ∘ h.lbondEquiv.symm) =
            (trivialLandauConfig S hG Y).cast h.N0_eq := by
  obtain ⟨Mc, hmap⟩ := exists_trivialLandauField_map hG hGc hconn L
  refine ⟨Mc, fun S S' hL hMc hR h ↦ ?_⟩
  filter_upwards [hmap S S' hL hMc hR (h.L_eq.trans hL) (by rwa [h.L_eq, h.mM_eq]) (h.R_eq ▸ hR)
    h.rowsEquiv h.forall_rowsEquiv_mem_lie_iff h.formEquiv.toContinuousLinearMap
    fun _ hφ ↦ by
      simpa only [ContinuousLinearEquiv.coe_coe, h.formEquiv_apply, h.rowsEquiv_symm_apply] using
        hφ.dilate h]
    with Y hY hYl
  have hφ := hY hYl
  rw [ContinuousLinearEquiv.coe_coe, h.formEquiv_apply, h.rowsEquiv_apply] at hφ
  refine ⟨hφ, ?_⟩
  have hone : (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)).cast h.N0_eq =
      RelativeAverage.oneC :=
    Config.cast_one _
  rw [trivialLandauConfig, trivialLandauConfig, hφ, ← hone, h.moveC_cast_smul]

end RetainedVariational

end CoreLean
