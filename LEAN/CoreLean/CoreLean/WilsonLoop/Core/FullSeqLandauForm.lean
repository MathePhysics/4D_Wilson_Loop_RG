module

public import CoreLean.WilsonLoop.Core.DeltaPiCurrent
public import CoreLean.WilsonLoop.Core.HessianDifferenceOperator
public import CoreLean.WilsonLoop.Core.LandauMinimiserReal
public import CoreLean.WilsonLoop.Core.LandauOperatorFamilies
public import CoreLean.WilsonLoop.Core.RealLandauPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The form of `(Q G_π Q^*)⁻¹` on a full sequence, at the current of the configuration

Core `def:landau-operators`(iii) inverts `Q G_π Q^*`, `G_π = (Δ_𝖺 - Δ'_π)⁻¹`, on the functions on
the bonds of the layers.  Supplement `S-prop:top-level` uses this inverse for the sequence with the
single layer `T^{(p)}`, at a configuration `U` with values in `G` and its current `J(U)`, as the
form `(Q G Qᵀ)⁻¹` of inner product spaces.  This file identifies the two.  With `D`, `𝐇` at the
spacing `1`, and the averages `Q̃`, `P̃` of the sequence in the units of the levels
(`Lattices.SeqDom.IsFull.bondAverageL2`, `Lattices.SeqDom.IsFull.siteAverageL2`), the real
compression of `Δ_𝖺 - Δ'_π` is `a₀⁻²` times

`K = 𝐇 - Δ'_π + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃`,

where `Δ'_π` is the Hessian difference `hessianDifferenceOperator` at the gauge parameter
`λ = G'RDᵀ` of the Landau gauge, and that of `(Q G_π Q^*)⁻¹` is `a₀⁻² (Q̃ K⁻¹ Q̃ᵀ)⁻¹`.

## Main definitions

* `WilsonLoop.landauPrecision`: the operator `𝐇 - Δ'_π + D R Dᵀ + b QᵀQ` at a configuration, its
  current and any averages.
* `Lattices.SeqDom.IsFull.landauPrecision`: the operator `K` of a pair on a full sequence.

## Main statements

* `WilsonLoop.landauOperator_sub_hessianDifferenceOperator_smul`: the change of units.
* `Lattices.SeqDom.IsFull.compressForm1L2_deltaPi`: the real compression of `Δ'_π` is `a₀⁻²` times
  the Hessian difference at the gauge parameter of the Landau gauge.
* `Lattices.SeqDom.IsFull.compressForm1L2_dA_sub_deltaPi`: that of `Δ_𝖺 - Δ'_π` is `a₀⁻² K`.
* `Lattices.SeqDom.IsFull.compressL2_retainedLayerInverseL_gpi`: **that of `(Q G_π Q^*)⁻¹`**.

## References

* Core `def:operators`, `def:landau-operators`(i)–(iii), `thm:landau-operators`(iv).
* Supplement `S-eq:pbg-propagators`, `S-prop:top-level`(b), `S-eq:hessian-difference`.
-/

@[expose] public section

open LinearMap
open scoped Ring

noncomputable section

namespace CoreLean

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceIndex
  SequenceAverages SequenceOperators WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **The inverse of the covariance of an average followed by an isometry and multiplied by `c`** is
the conjugate of the inverse by the isometry, divided by `c²`. -/
theorem _root_.LinearMap.blockFormInverse_smul_isometry_comp {E F F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F)
    (e : F ≃ₗᵢ[ℝ] F') {c : ℝ} (hc : c ≠ 0) :
    T.blockFormInverse (c • (e.toLinearEquiv.toLinearMap ∘ₗ Q)) =
      (c ^ 2)⁻¹ • e.toLinearEquiv.conj (T.blockFormInverse Q) := by
  rw [LinearMap.blockFormInverse, LinearMap.blockFormInverse, ← LinearEquiv.ringInverse_conj,
    averageCovariance, LinearIsometryEquiv.adjoint_smul_comp, comp_smul, comp_smul, smul_comp,
    smul_smul, ← sq, Ring.inverse_smul (pow_ne_zero 2 hc)]
  rfl

/-- **The constrained minimiser under a change of units of the constraint**: for the constraint
followed by an isometry `e` and multiplied by `c` it is `c⁻¹` times the minimiser composed with
`e⁻¹`. -/
theorem _root_.LinearMap.constrainedMinimiser_smul_isometry_comp {E F F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F)
    (e : F ≃ₗᵢ[ℝ] F') {c : ℝ} (hc : c ≠ 0) :
    T.constrainedMinimiser (c • (e.toLinearEquiv.toLinearMap ∘ₗ Q)) =
      c⁻¹ • (T.constrainedMinimiser Q ∘ₗ e.symm.toLinearEquiv.toLinearMap) := by
  rw [constrainedMinimiser, blockFormInverse_smul_isometry_comp T Q e hc,
    LinearIsometryEquiv.adjoint_smul_comp]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearEquiv.conj_apply,
    smul_smul, constrainedMinimiser]
  rw [show (c ^ 2)⁻¹ * c = c⁻¹ by field_simp]
  congr 3
  exact e.symm_apply_apply _

/-- **`𝐇 - Δ'_π + D R Dᵀ + b QᵀQ` under the change of units** `D ↦ c D`, `𝐇 ↦ c² 𝐇`, with the
coefficients `c² a`, `c² b` and the gauge parameter of the Landau gauge. -/
theorem WilsonLoop.landauOperator_sub_hessianDifferenceOperator_smul {X Y Yb Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Yb] [InnerProductSpace ℝ Yb] [FiniteDimensional ℝ Yb]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] {c : ℝ} (hc : c ≠ 0)
    {H : Module.End ℝ X} (hH : H.IsSymmetric) (D : Y →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Yb)
    (a b : ℝ) :
    landauOperator (c ^ 2 • H - hessianDifferenceOperator (c • D)
        (landauGaugeParameter (c • D) P (c ^ 2 * a)) ((c ^ 2 • H) ∘ₗ (c • D)))
        (c • D) Q P (c ^ 2 * a) (c ^ 2 * b) =
      c ^ 2 • landauOperator (H - hessianDifferenceOperator D (landauGaugeParameter D P a) (H ∘ₗ D))
        D Q P a b := by
  rw [← landauOperator_smul hc, landauGaugeParameter_smul hc,
    hessianDifferenceOperator_comp_eq_sub (hH.smul (conj_trivial _)),
    hessianDifferenceOperator_comp_eq_sub hH, smul_comp, comp_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, smul_comp, comp_smul, ← smul_sub, ← smul_sub]

/-- **The operator `𝐇 - Δ'_π + D R Dᵀ + b QᵀQ`** (Core `def:landau-operators`(ii); Supplement
`S-eq:pbg-propagators`, the operator `G⁻¹`) of a configuration `V` of a torus and averages `Q`, `P`
of the `1`- and of the `0`-forms, at the spacing `1` and at the current of `V`, where the defect of
the Hessian is `𝐇 D`: `landauOperator` for the form `𝐇 - Δ'_π`, `Δ'_π` the Hessian difference at the
gauge parameter of the Landau gauge (`landauGaugeParameter`). -/
def WilsonLoop.landauPrecision (hG : G.LieInput) {n : ℕ} [NeZero n] {Y Z : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] (V : Config N n)
    (Q : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] Z) (P : LieSpace.L2 hG (Site n) →ₗ[ℝ] Y)
    (a b : ℝ) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  landauOperator (levelHessian hG V - hessianDifferenceOperator (covariantDerivative hG 1 V)
      (landauGaugeParameter (covariantDerivative hG 1 V) P a)
      (levelHessian hG V ∘ₗ covariantDerivative hG 1 V))
    (covariantDerivative hG 1 V) Q P a b

namespace Lattices.SeqDom.IsFull

variable (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)

/-- **The operator `K = 𝐇 - Δ'_π + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃`** of a pair on a full sequence of the
order `p` (Core `def:landau-operators`(ii)), at the current of its configuration
(`WilsonLoop.landauPrecision`). -/
def landauPrecision (d : PairConcrete.Data S N) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :=
  WilsonLoop.landauPrecision hG d.U (h.bondAverageL2 hG d.inN d.log d.U)
    (h.siteAverageL2 hG d.inN d.log d.U) (aseq d.aa S.L p / (S.L : ℝ) ^ (2 * p))
    (d.aa / (S.L : ℝ) ^ (2 * p))

variable {hG} {d : PairConcrete.Data S N} (hd : d.IsRealLandauPair hG)

include hd

/-- **`𝒫 = 1 - Dλ`** of the real compressions on a full sequence (Core `def:landau-operators`(i)),
with the gauge parameter `λ = G'RDᵀ` of the Landau gauge: the spacings of `D` and `G'` cancel. -/
theorem compressForm1L2_Pcal_eq :
    compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ) =
      1 - covariantDerivative hG 1 d.U ∘ₗ landauGaugeParameter (covariantDerivative hG 1 d.U)
        (h.siteAverageL2 hG d.inN d.log d.U) (aseq d.aa S.L p / (S.L : ℝ) ^ (2 * p)) := by
  rw [PairConcrete.compressForm1L2_Pcal hG hd.ΩD_eq hd.isGField hd.hasTransportsIn,
    h.compressL2_Gp_eq hG hd.isGField hd.hasTransportsIn,
    h.compressL2_Rs_eq hG hd.isGField hd.hasTransportsIn, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (a0_pos S).ne'), one_smul]
  rfl

/-- **The real compression of `Δ'_π` is `a₀⁻²` times the Hessian difference at the gauge parameter
of the Landau gauge** (Core `def:landau-operators`(i), `thm:landau-operators`(iv); Supplement
`S-eq:hessian-difference`), at the current of the configuration. -/
theorem compressForm1L2_deltaPi [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] :
    compressForm1L2 hG ((DeltaPi S hG d).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • hessianDifferenceOperator (covariantDerivative hG 1 d.U)
        (landauGaugeParameter (covariantDerivative hG 1 d.U) (h.siteAverageL2 hG d.inN d.log d.U)
          (aseq d.aa S.L p / (S.L : ℝ) ^ (2 * p)))
        (levelHessian hG d.U ∘ₗ covariantDerivative hG 1 d.U) := by
  rw [hd.agreesWithHolomorphic.compressForm1L2_deltaPi hG hd.ΩD_eq hd.isGField hd.hasTransportsIn
      hd.aa_eq hd.J_eq fun μ x ↦ G.carrier_le_complexified (hd.isGField μ x),
    hessianDifferenceOperator_comp_eq_sub (isSymmetric_levelHessian hG _),
    h.compressForm1L2_Pcal_eq hd]

/-- **The real compression of `Δ_𝖺 - Δ'_π` is `a₀⁻² K`** (Core `def:operators`(iv),
`def:landau-operators`(ii)), at the current of the configuration, with `K` of `landauPrecision`. -/
theorem compressForm1L2_dA_sub_deltaPi [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] :
    compressForm1L2 hG ((DA S hG d - DeltaPi S hG d).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • h.landauPrecision hG d := by
  have hQ : PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ
      (curryF (SequenceAverages.N0 S)).toLinearMap) := by
    rw [hd.agreesWithHolomorphic.Qseq_eq]
    exact preservesLie_iff.2 fun A hA ↦ hd.retainedLandauRealAt.Qseq_mem_lie _ fun i x ↦ hA (i, x)
  have hA := h.compressL2_DeltaA_eq hG hd.isGField hd.hasTransportsIn hQ d.aa (aC_ne S)
  rw [← hd.ΩD_eq] at hA
  change compressForm1L2 hG ((DA S hG d).restrictScalars ℝ) = _ at hA
  rw [LinearMap.restrictScalars_sub, compressForm1L2_sub, h.compressForm1L2_deltaPi hd, hA,
    ← smul_sub, landauPrecision, WilsonLoop.landauPrecision, landauOperator, landauOperator]
  congr 1
  abel

/-- **The real compression of `(Q G_π Q^*)⁻¹` is `a₀⁻² (Q̃ K⁻¹ Q̃ᵀ)⁻¹`** on a full sequence of the
order `p`, read on the bonds of `T^{(p)}` (Core `def:landau-operators`(iii),
`thm:landau-operators`(iv); Supplement `S-prop:top-level`(b), the form `(Q G Qᵀ)⁻¹`), at a real
pair.  The left side is upstream's retained layer inverse of its `G_π`. -/
theorem compressL2_retainedLayerInverseL_gpi [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] :
    compressL2 hG ((retainedLayerInverseL hG Set.univ d.U
        (dirichletGpi S hG (retainedFunctionalData Set.univ d.U d.J))).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj ((a0 S ^ 2)⁻¹ •
        (h.landauPrecision hG d).blockFormInverse (h.bondAverageL2 hG d.inN d.log d.U)) := by
  have ha := hd.agreesWithHolomorphic
  have hr := hd.retainedLandauRealAt
  have hL := L_pow_ne_zero S (2 * p)
  have hu := hd.innerLandauInvertible.isUnit_dA_sub_deltaPi
  have hF := hr.dirichletGpi_mem
  rw [hd.ΩD_eq] at hu
  rw [ha.dirichletGpi_univ hG hd.aa_eq hd.ΩD_eq, Gpi, hd.ΩD_eq] at hF
  have hc : compressForm1L2 hG ((cinv (piF1 hG Set.univ)
      (DA S hG d - DeltaPi S hG d)).restrictScalars ℝ) =
        ((a0 S ^ 2)⁻¹ • h.landauPrecision hG d)⁻¹ʳ := by
    rw [compressForm1L2_cinv_piF1_univ hu hF, h.compressForm1L2_dA_sub_deltaPi hd]
  rw [ha.dirichletGpi_univ hG hd.aa_eq hd.ΩD_eq, retainedLayerInverseL_univ, ← ha.Qseq_eq,
    ← ha.QseqStar_eq, Gpi, hd.ΩD_eq,
    compressL2_cinv_piFun hG (Data.preservesLie_Qseq_cinv_QseqStar ha hr hF),
    h.compressL2_Qseq_cinv_QseqStar ha hr hF, hc, h.layerAverageL2_eq hG,
    ← LinearMap.blockFormInverse_smul (inv_ne_zero (pow_ne_zero 2 (a0_pos S).ne')),
    show ((S.L : ℝ) ^ p) ^ 4 = ((S.L : ℝ) ^ (2 * p)) ^ 2 by ring,
    Ring.inverse_smul (pow_ne_zero 2 hL)]
  have e := LinearMap.blockFormInverse_smul_isometry_comp ((a0 S ^ 2)⁻¹ • h.landauPrecision hG d)
    (h.bondAverageL2 hG d.inN d.log d.U) (h.lbondL2 hG).symm (inv_ne_zero hL)
  refine (congrArg _ e).trans ?_
  rw [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hL), one_smul]

end Lattices.SeqDom.IsFull

end CoreLean
