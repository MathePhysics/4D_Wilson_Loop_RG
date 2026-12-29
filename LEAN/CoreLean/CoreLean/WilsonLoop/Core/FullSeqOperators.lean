module

public import CoreLean.WilsonLoop.Core.FullSeqAverageOne
public import CoreLean.WilsonLoop.Core.FullSeqTranspose
public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LevelOperatorsSpacing
public import CoreLean.WilsonLoop.Core.SequenceOperatorsLie
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The operators of a full sequence are the abstract Landau operators

The operators `Δ'_𝖺`, `R` and `Δ_𝖺` of a sequence (Core `def:operators`(ii)–(iv)) act on
matrix-valued forms.  On the torus, at a configuration `U` with values in `G` whose averages have
transports in `G` (`SequenceOperators.HasTransportsIn`), they preserve the `𝔤`-valued forms, so
their real compressions are composed of those of the differences, of the averages and of their
transposes.

On a full sequence of the order `p` all points of the layers have the scale `p`.  The weights of the
constraints are constant, and the transposes `Q'^*`, `Q^*` for the weighted pairings are
`(a_p / a_0)⁴ = L^{4p}` times the real transposes.  With the averages `L^{2p} Q'` and `L^{2p} Q`,
read on `T^{(p)}` and in the units of the levels, `Δ'_𝖺` and `Δ_𝖺` are `a₀⁻²` times the abstract
operators `constraintLaplacian` and `landauOperator`, and `R` is `landauProjection`.  At `U = 1`
these averages are the composites of the steps of the levels.

## Main definitions

* `Lattices.SeqDom.IsFull.siteAverageL2`, `Lattices.SeqDom.IsFull.bondAverageL2`: the averages
  `L^{2p} Q'(U)` and `L^{2p} Q(U)` on `T^{(p)}`.

## Main statements

* `SequenceOperators.compressL2_DeltaP`, `SequenceOperators.compressL2_Gp`,
  `SequenceOperators.compressL2_Rs`, `SequenceOperators.compressL2_DeltaA`: the real compressions
  on the torus, for every sequence.
* `SequenceOperators.preservesLie_D0L_comp_Rs_comp_Ds1L`,
  `SequenceOperators.compressL2_D0L_comp_Rs_comp_Ds1L`: `D R D^*` preserves `𝔤`, and its real
  compression is `a₀⁻² D_U R_ℝ D_Uᵀ`.
* `Lattices.SeqDom.IsFull.inv_a0_sq_smul_landauOperator`: **`a₀⁻² landauOperator` with any
  Hessian `H` is `a₀⁻² H + (D R D^*)_ℝ + (𝖺 Q^*Q)_ℝ`**, the decomposition shared by `Δ_𝖺` and
  `G₁(U, 0)⁻¹`.
* `Lattices.SeqDom.IsFull.siteAverageL2_eq_seqComp`,
  `Lattices.SeqDom.IsFull.bondAverageL2_eq_seqComp`: the averages are the composites of the steps of
  the levels, where these preserve `𝔤`.
* `Lattices.SeqDom.IsFull.siteAverageL2_one`, `Lattices.SeqDom.IsFull.bondAverageL2_one`: at
  `U = 1` the averages are the composites of the steps.
* `Lattices.SeqDom.IsFull.compressL2_DeltaP_eq`, `Lattices.SeqDom.IsFull.compressL2_Gp_eq`,
  `Lattices.SeqDom.IsFull.compressL2_Rs_eq`, `Lattices.SeqDom.IsFull.compressL2_DeltaA_eq`:
  **`Δ'_𝖺`, `G'`, `R` and `Δ_𝖺` are the abstract operators**.

## References

* Core `def:operators`(i)–(iv), `def:differences`, `def:hessian`, `def:landau-operators`(ii);
  Supplement `S-sec:symbols` ("The operators", "Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace WilsonLoop MultiscaleAverages

variable {N : ℕ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

namespace SequenceOperators

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {U : Config N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- **`Δ'_𝖺(U) = a₀⁻² DᵀD + (Q'^*𝖺Q')_ℝ`** on the `𝔤`-valued `0`-forms (Core `def:operators`(ii)),
with `D = D_U` at the spacing `1` (`compressL2_Ds1L_comp_D0L`). -/
theorem compressL2_DeltaP (hV : LatticeKappa.IsGField G U) (aa : ℝ) :
    compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • ((covariantDerivative hG 1 U).adjoint ∘ₗ covariantDerivative hG 1 U) +
        compressL2 hG ((constraintOp0 S inN log U aa).restrictScalars ℝ) := by
  rw [DeltaP, LinearMap.restrictScalars_add, compressL2_add, compressL2_Ds1L_comp_D0L hG hV]

/-- **`G'(U) = Δ'_𝖺(U)⁻¹`** of the real compressions on the `𝔤`-valued `0`-forms (Core
`def:operators`(ii)), on the torus (`compressL2_cinv_piFun`). -/
theorem compressL2_Gp (hV : LatticeKappa.IsGField G U) (hU : HasTransportsIn G S inN log U)
    (aa : ℝ) :
    compressL2 hG ((Gp S hG inN log U aa Set.univ).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ)) := by
  rw [Gp, piF0_univ_eq_piFun, compressL2_cinv_piFun hG (preservesLie_DeltaP hG hV hU aa)]

/-- **`R(U) = 1 - G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`** of the real compressions on the `𝔤`-valued
`0`-forms (Core `def:operators`(iii)), on the torus, with `G' = Δ'_𝖺(U)⁻¹`
(`compressL2_Rop_piFun`). -/
theorem compressL2_Rs (hV : LatticeKappa.IsGField G U) (hU : HasTransportsIn G S inN log U)
    (aa : ℝ) :
    compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) =
      LinearMap.id - Ring.inverse (compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ)) ∘ₗ
        compressL2 hG ((QpseqStar S inN log U).restrictScalars ℝ) ∘ₗ
        Ring.inverse (compressL2 hG ((Qpseq S inN log U).restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ)) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ)) ∘ₗ
          compressL2 hG ((QpseqStar S inN log U).restrictScalars ℝ)) ∘ₗ
        compressL2 hG ((Qpseq S inN log U).restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ)) := by
  rw [Rs, Gp, piF0_univ_eq_piFun, compressL2_Rop_piFun hG (preservesLie_DeltaP hG hV hU aa)
    (preservesLie_Qpseq hG hU) (preservesLie_QpseqStar hG hU)]

/-- **`D R(U) D^*` preserves the `𝔤`-valued `1`-forms** (Core `def:operators`(iv)), on the
torus, read through the currying: `D_U`, `R(U)` and `D^*_U` do (`preservesLie_D0L`,
`preservesLie_Rs`, `preservesLie_Ds1L`). -/
theorem preservesLie_D0L_comp_Rs_comp_Ds1L (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    PreservesLie G ((curryF (SequenceAverages.N0 S)).symm.conj (D0L ((a0 S : ℝ) : ℂ) U ∘ₗ
      Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U)) :=
  (preservesLie_D0L hG hV _).comp ((preservesLie_Rs hG hV hU aa).comp (preservesLie_Ds1L hG hV _))

/-- **`D R(U) D^* = a₀⁻² D R(U) Dᵀ`** on the `𝔤`-valued `1`-forms (Core `def:operators`(iv)), on
the torus, the `1`-forms read through the currying: `D_U`, `D^*_U` at the spacing `a₀` are
`a₀⁻¹ D`, `a₀⁻¹ Dᵀ` (`covariantDerivative_ofReal_eq_inv_smul`,
`covariantDivergence_ofReal_eq_inv_smul`), and `R(U)` and `D^*_U` preserve `𝔤` (`preservesLie_Rs`,
`preservesLie_Ds1L`). -/
theorem compressL2_D0L_comp_Rs_comp_Ds1L (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj (D0L ((a0 S : ℝ) : ℂ) U ∘ₗ
      Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U)).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • (covariantDerivative hG 1 U ∘ₗ
        compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) ∘ₗ
        (covariantDerivative hG 1 U).adjoint) := by
  have hDs := preservesLie_Ds1L hG hV (a0 S)
  have hRDs : PreservesLie G (Rs S hG inN log U aa Set.univ ∘ₗ
      Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap) :=
    (preservesLie_Rs hG hV hU aa).comp hDs
  have hD : compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
      D0L ((a0 S : ℝ) : ℂ) U).restrictScalars ℝ) =
      covariantDerivative hG ((a0 S : ℝ) : ℂ) U := rfl
  have hDs' : compressL2 hG ((Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ
      (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) =
      covariantDivergence hG U ((a0 S : ℝ) : ℂ) := rfl
  have hDRD : (curryF (SequenceAverages.N0 S)).symm.conj (D0L ((a0 S : ℝ) : ℂ) U ∘ₗ
      Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U) =
      ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ D0L ((a0 S : ℝ) : ℂ) U) ∘ₗ
        Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap := by
    rw [LinearEquiv.conj_apply]
    rfl
  rw [hDRD, compressL2_restrictScalars_comp hG _ hRDs, compressL2_restrictScalars_comp hG _ hDs,
    hD, hDs', covariantDerivative_ofReal_eq_inv_smul, covariantDivergence_ofReal_eq_inv_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul, ← mul_inv, ← sq]

/-- **`Δ_𝖺(U) = a₀⁻² 𝐇(U) + a₀⁻² D R(U) Dᵀ + (Q^*𝖺Q)_ℝ`** on the `𝔤`-valued `1`-forms (Core
`def:operators`(iv)), on the torus, the `1`-forms read through the currying: the Hessian at the
spacing `a₀` is `a₀⁻²` times `𝐇` at the spacing `1` (`compressForm1L2_hessLin_ofReal`), and
`D R(U) D^*` is `a₀⁻² D R(U) Dᵀ` (`compressL2_D0L_comp_Rs_comp_Ds1L`). -/
theorem compressL2_DeltaA (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (DeltaA S hG inN log U aa Set.univ ha)).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • levelHessian hG U +
        (a0 S ^ 2)⁻¹ • (covariantDerivative hG 1 U ∘ₗ
          compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) ∘ₗ
          (covariantDerivative hG 1 U).adjoint) +
        compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
          (constraintOp S inN log U (aa : ℂ))).restrictScalars ℝ) := by
  have hH : compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
      (hessLin ((a0 S : ℝ) : ℂ) hG ha U)).restrictScalars ℝ) =
      compressForm1L2 hG ((hessLin ((a0 S : ℝ) : ℂ) hG ha U).restrictScalars ℝ) := rfl
  rw [DeltaA, map_add, map_add, LinearMap.restrictScalars_add, LinearMap.restrictScalars_add,
    compressL2_add, compressL2_add, hH, compressForm1L2_hessLin_ofReal,
    compressL2_D0L_comp_Rs_comp_Ds1L hG hV hU]

end SequenceOperators

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The real compression of `T' ∘ c ∘ T` for a constant real weight `c`** (the constraint
operators of Core `def:operators`(i) on a sequence whose layers have one scale): `c` times the
composite of the real compressions, if `T` preserves `𝔤`. -/
theorem compressL2_comp_mulW_const_comp {ι κ : Type*}
    {T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    (T' : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ))
    (hT : PreservesLie G T) (c : ℝ) :
    compressL2 hG ((T' ∘ₗ ConcretePairing.mulW (fun _ : κ ↦ (c : ℂ)) ∘ₗ T).restrictScalars ℝ) =
      c • (compressL2 hG (T'.restrictScalars ℝ) ∘ₗ compressL2 hG (T.restrictScalars ℝ)) := by
  have e : T' ∘ₗ ConcretePairing.mulW (fun _ : κ ↦ (c : ℂ)) ∘ₗ T = (c : ℂ) • (T' ∘ₗ T) :=
    LinearMap.ext fun A ↦ by
      change T' ((c : ℂ) • T A) = _
      rw [map_smul]
      rfl
  rw [e, compressL2_restrictScalars_ofReal_smul, compressL2_restrictScalars_comp hG _ hT]

end GaugeGroup.LieSpace

namespace SequenceAverages

/-- **The powers of the side `L` of the blocks do not vanish.** -/
theorem L_pow_ne_zero (S : SeqDom) (n : ℕ) : (S.L : ℝ) ^ n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 S.Lpos.ne')

end SequenceAverages

namespace Lattices.SeqDom.IsFull

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

include h

omit h in
/-- The scalar of the transposes of the averages: `(a_p / a_0)⁴ L^{-2p} = L^{2p}`. -/
private theorem sp_div_a0_pow_mul : (sp S.L S.k p / a0 S) ^ 4 * ((S.L : ℝ) ^ (2 * p))⁻¹ =
    (S.L : ℝ) ^ (2 * p) := by
  have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
  rw [sp_div_a0 S p]
  field_simp
  ring

omit h in
/-- The constants of the constraints in the units of the levels: `a_p⁻² = a₀⁻² L^{-2p}`. -/
private theorem div_sp_sq (r : ℝ) :
    r / sp S.L S.k p ^ 2 = (a0 S ^ 2)⁻¹ * (r / (S.L : ℝ) ^ (2 * p)) := by
  have ha := (a0_pos S).ne'
  rw [(div_eq_iff ha).1 (sp_div_a0 S p), mul_pow, ← pow_mul, mul_comm p 2]
  field_simp

/-! ### The averages in the units of the levels -/

variable (inN log) in
/-- **The average `L^{2p} Q'(U)` of the `0`-forms on `T^{(p)}`** (Core `def:operators`(i)), the real
compression in the units of the levels: the composite of the coarse gauge averages
(`siteAverageL2_eq_seqComp`). -/
def siteAverageL2 (U : Config N (SequenceAverages.N0 S)) :
    LieSpace.L2 hG (Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Site (nn (hS S) S.mT S.k p)) :=
  (S.L : ℝ) ^ (2 * p) • ((h.bptL2 hG).toLinearEquiv.toLinearMap ∘ₗ
    compressL2 hG ((Qpseq S inN log U).restrictScalars ℝ))

variable (inN log) in
/-- **The average `L^{2p} Q(U)` of the `1`-forms on the bonds of `T^{(p)}`** (Core
`def:operators`(i)), the real compression in the units of the levels: the composite of the steps
(`bondAverageL2_eq_seqComp`). -/
def bondAverageL2 (U : Config N (SequenceAverages.N0 S)) :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (nn (hS S) S.mT S.k p)) :=
  (S.L : ℝ) ^ (2 * p) • ((h.lbondL2 hG).toLinearEquiv.toLinearMap ∘ₗ layerAverageL2 S hG inN log U)

/-- `Q'(U)` in terms of the average in the units of the levels. -/
theorem compressL2_Qpseq (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG ((Qpseq S inN log U).restrictScalars ℝ) = ((S.L : ℝ) ^ (2 * p))⁻¹ •
      ((h.bptL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ h.siteAverageL2 hG inN log U) := by
  rw [siteAverageL2, LinearMap.comp_smul, smul_smul, inv_mul_cancel₀ (L_pow_ne_zero S _), one_smul]
  exact LinearMap.ext fun f ↦ ((h.bptL2 hG).symm_apply_apply _).symm

/-- `Q(U)` in terms of the average in the units of the levels. -/
theorem layerAverageL2_eq (U : Config N (SequenceAverages.N0 S)) :
    layerAverageL2 S hG inN log U = ((S.L : ℝ) ^ (2 * p))⁻¹ •
      ((h.lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ h.bondAverageL2 hG inN log U) := by
  rw [bondAverageL2, LinearMap.comp_smul, smul_smul, inv_mul_cancel₀ (L_pow_ne_zero S _), one_smul]
  exact LinearMap.ext fun f ↦ ((h.lbondL2 hG).symm_apply_apply _).symm

/-- **The average of the `0`-forms is the composite `P̃_{p-1}(U) ⋯ P̃_0(U)`** of the coarse gauge
averages of the levels, where these preserve `𝔤` (`compressL2_Qpseq_eq_seqComp`). -/
theorem siteAverageL2_eq_seqComp {U : Config N (SequenceAverages.N0 S)}
    (hQ : WilsonLoop.BlockAveragesPreserveLie G (hS S) S.mT S.k inN log U p) :
    h.siteAverageL2 hG inN log U =
      seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log U) p := by
  rw [siteAverageL2, h.compressL2_Qpseq_eq_seqComp hG hQ, LinearMap.comp_smul, smul_smul,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]
  exact LinearMap.ext fun f ↦ (h.bptL2 hG).apply_symm_apply _

/-- **The average of the `1`-forms is the composite `Q̃_{p-1}(U) ⋯ Q̃_0(U)`** of the steps of the
levels, where these preserve `𝔤` (`compressL2_Qseq_eq_seqComp`). -/
theorem bondAverageL2_eq_seqComp {U : Config N (SequenceAverages.N0 S)}
    (hQ : WilsonLoop.StepsPreserveLie G (hS S) S.mT S.k inN log U p) :
    h.bondAverageL2 hG inN log U = seqComp (levelStep hG (hS S) S.mT S.k inN log U) p := by
  rw [bondAverageL2, layerAverageL2, h.compressL2_Qseq_eq_seqComp hG hQ, LinearMap.comp_smul,
    smul_smul, mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]
  exact LinearMap.ext fun f ↦ (h.lbondL2 hG).apply_symm_apply _

/-- **At `U = 1` the average of the `0`-forms is the composite `P̃_{p-1}(1) ⋯ P̃_0(1)`** of the
coarse gauge averages of the levels (`siteAverageL2_eq_seqComp`). -/
theorem siteAverageL2_one (hlog : log 1 = 0) :
    h.siteAverageL2 hG inN log 1 =
      seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p :=
  h.siteAverageL2_eq_seqComp hG (blockAveragesPreserveLie_one hG hlog p)

/-- **At `U = 1` the average of the `1`-forms is the composite `Q̃_{p-1}(1) ⋯ Q̃_0(1)`** of the
steps of the levels (`bondAverageL2_eq_seqComp`). -/
theorem bondAverageL2_one (hlog : log 1 = 0) :
    h.bondAverageL2 hG inN log 1 = seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p :=
  h.bondAverageL2_eq_seqComp hG (stepsPreserveLie_one hG hlog p)

/-- **`Q(U)^* = L^{2p} Q̃ᵀ`** on a full sequence of the order `p` (Core `def:landau-operators`(ii)),
read on the bonds of the layers, with `Q̃` the average in the units of the levels:
`Q^* = (a_p / a_0)⁴ Qᵀ` (`compressL2_QseqStar`), with `a_p / a_0 = L^p`. -/
theorem compressL2_QseqStar_eq (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
        QseqStar S inN log U).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p)) • ((h.bondAverageL2 hG inN log U).adjoint ∘ₗ
        (h.lbondL2 hG).toLinearEquiv.toLinearMap) := by
  rw [h.compressL2_QseqStar hG, h.layerAverageL2_eq hG, LinearIsometryEquiv.adjoint_smul_comp,
    smul_smul, sp_div_a0_pow_mul]
  rfl

/-- **`Q'(U)^* = L^{2p} P̃ᵀ`** on a full sequence of the order `p` (Core `def:operators`(iii)), read
on the points of the layers, with `P̃` the average in the units of the levels
(`compressL2_QpseqStar`). -/
theorem compressL2_QpseqStar_eq (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG ((QpseqStar S inN log U).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p)) • ((h.siteAverageL2 hG inN log U).adjoint ∘ₗ
        (h.bptL2 hG).toLinearEquiv.toLinearMap) := by
  rw [h.compressL2_QpseqStar hG, h.compressL2_Qpseq hG, LinearIsometryEquiv.adjoint_smul_comp,
    smul_smul, sp_div_a0_pow_mul]
  rfl

/-! ### The constraints -/

/-- The weights of `Q'^*𝖺Q'` on a full sequence are the constant `𝖺_p a_p⁻²`. -/
private theorem constraintOp0_weight_eq (aa : ℝ) :
    (fun y : BPt S ↦ ((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) =
      fun _ ↦ ((aseq aa S.L p / sp S.L S.k p ^ 2 : ℝ) : ℂ) := by
  funext y
  rw [h.bpt_scale y, h.ay_eq y]
  push_cast
  rfl

/-- The weights of `Q^*𝖺Q` on a full sequence are the constant `𝖺 a_p⁻²`. -/
private theorem constraintOp_weight_eq (aa : ℝ) :
    (fun c : LBond S ↦ (aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      fun _ ↦ ((aa / sp S.L S.k p ^ 2 : ℝ) : ℂ) := by
  funext c
  rw [h.ac_eq c]
  push_cast
  rfl

variable [NeZero N] {U : Config N (SequenceAverages.N0 S)}

/-- **`Q'^*𝖺Q' = 𝖺_p a_p⁻² P̃ᵀP̃`** on a full sequence of the order `p` (Core `def:operators`(i),
the second constraint form), with `P̃` the average in the units of the levels. -/
theorem compressL2_constraintOp0 (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG ((constraintOp0 S inN log U aa).restrictScalars ℝ) =
      (aseq aa S.L p / sp S.L S.k p ^ 2) •
        ((h.siteAverageL2 hG inN log U).adjoint ∘ₗ h.siteAverageL2 hG inN log U) := by
  rw [constraintOp0, h.constraintOp0_weight_eq,
    compressL2_comp_mulW_const_comp hG _ (preservesLie_Qpseq hG hU),
    h.compressL2_QpseqStar_eq hG, h.compressL2_Qpseq hG,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearMap.smul_adjoint_comp_comp_smul_symm_comp,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]

omit [NeZero N] in
/-- **`Q^*𝖺Q = 𝖺 a_p⁻² Q̃ᵀQ̃`** on a full sequence of the order `p` (Core `def:operators`(i),
the first constraint form), where `Q(U)` preserves the `𝔤`-valued forms, with `Q̃` the average in
the units of the levels. -/
theorem compressL2_constraintOp
    (hQ : PreservesLie G (Qseq S inN log U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap))
    (aa : ℝ) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (constraintOp S inN log U (aa : ℂ))).restrictScalars ℝ) =
      (aa / sp S.L S.k p ^ 2) •
        ((h.bondAverageL2 hG inN log U).adjoint ∘ₗ h.bondAverageL2 hG inN log U) := by
  have e : (curryF (SequenceAverages.N0 S)).symm.conj (constraintOp S inN log U (aa : ℂ)) =
      ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ QseqStar S inN log U) ∘ₗ
        ConcretePairing.mulW (fun _ : LBond S ↦ ((aa / sp S.L S.k p ^ 2 : ℝ) : ℂ)) ∘ₗ
          (Qseq S inN log U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap) := by
    rw [LinearEquiv.conj_apply, constraintOp, h.constraintOp_weight_eq]
    rfl
  have hq := h.layerAverageL2_eq hG (inN := inN) (log := log) U
  rw [layerAverageL2] at hq
  rw [e, compressL2_comp_mulW_const_comp hG _ hQ, h.compressL2_QseqStar_eq hG, hq,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearMap.smul_adjoint_comp_comp_smul_symm_comp,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]

/-! ### The operators -/

/-- **`Δ'_𝖺(U) = a₀⁻² (DᵀD + 𝖺_p L^{-2p} P̃ᵀP̃)`** on a full sequence of the order `p` (Core
`def:operators`(ii)): the abstract `Δ'_𝖺` of `D = D_U` at the spacing `1` and of the average `P̃` in
the units of the levels. -/
theorem compressL2_DeltaP_eq (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG ((DeltaP S inN log U aa).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • constraintLaplacian (covariantDerivative hG 1 U)
        (h.siteAverageL2 hG inN log U) (aseq aa S.L p / (S.L : ℝ) ^ (2 * p)) := by
  rw [compressL2_DeltaP hG hV, h.compressL2_constraintOp0 hG hU, constraintLaplacian, smul_add,
    smul_smul, div_sp_sq]
  rfl

/-- **`G'(U) = a₀² (DᵀD + 𝖺_p L^{-2p} P̃ᵀP̃)⁻¹`** on a full sequence of the order `p` (Core
`def:operators`(ii); `compressL2_DeltaP_eq`). -/
theorem compressL2_Gp_eq (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG ((Gp S hG inN log U aa Set.univ).restrictScalars ℝ) =
      a0 S ^ 2 • Ring.inverse (constraintLaplacian (covariantDerivative hG 1 U)
        (h.siteAverageL2 hG inN log U) (aseq aa S.L p / (S.L : ℝ) ^ (2 * p))) := by
  rw [compressL2_Gp hG hV hU, h.compressL2_DeltaP_eq hG hV hU,
    Ring.inverse_smul (inv_ne_zero (pow_ne_zero 2 (a0_pos S).ne')), inv_inv]

/-- **`R(U) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`** on a full sequence of the order `p` (Core
`def:operators`(iii): `R` is the orthogonal projection onto `Δ(ker Q')`): the abstract `R` of the
same maps as `Δ'_𝖺` in `compressL2_DeltaP_eq`.  The isometry of the layer and all the scalars
cancel. -/
theorem compressL2_Rs_eq (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) =
      landauProjection (covariantDerivative hG 1 U) (h.siteAverageL2 hG inN log U)
        (aseq aa S.L p / (S.L : ℝ) ^ (2 * p)) := by
  have hL := L_pow_ne_zero S (2 * p)
  have ha : (a0 S ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (a0_pos S).ne')
  rw [compressL2_Rs hG hV hU, h.compressL2_QpseqStar_eq hG, h.compressL2_Qpseq hG]
  refine (congrArg (LinearMap.id - ·) (LinearMap.comp_smul_comp_ringInverse_comp_smul_comp _ _ _
    (h.bptL2 hG).symm.toLinearEquiv hL (inv_ne_zero hL))).trans ?_
  rw [h.compressL2_DeltaP_eq hG hV hU]
  exact congrArg (LinearMap.id - ·)
    (LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul ha _ _)

/-- **`a₀⁻² (h + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃) = a₀⁻² h + D R(U) D^* + Q^*𝖺Q`** on a full sequence of
the order `p` (Core `def:operators`(iv)), for every operator `h` of the `𝔤`-valued `1`-forms in the
place of the Hessian: `a₀⁻²` times the abstract `landauOperator` of `h`, of `D = D_U` at the
spacing `1` and of the averages `Q̃`, `P̃` in the units of the levels is `a₀⁻² h` plus the real
compressions of the operators `D R(U) D^*` and `Q^*𝖺Q` of the sequence
(`compressL2_D0L_comp_Rs_comp_Ds1L`, `compressL2_Rs_eq`, `compressL2_constraintOp`). -/
theorem inv_a0_sq_smul_landauOperator (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U)
    (hQ : PreservesLie G (Qseq S inN log U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap))
    (aa : ℝ) (H : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))) :
    (a0 S ^ 2)⁻¹ • landauOperator H (covariantDerivative hG 1 U)
        (h.bondAverageL2 hG inN log U) (h.siteAverageL2 hG inN log U)
        (aseq aa S.L p / (S.L : ℝ) ^ (2 * p)) (aa / (S.L : ℝ) ^ (2 * p)) =
      (a0 S ^ 2)⁻¹ • H +
        compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj (D0L ((a0 S : ℝ) : ℂ) U ∘ₗ
          Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U)).restrictScalars ℝ) +
        compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
          (constraintOp S inN log U (aa : ℂ))).restrictScalars ℝ) := by
  rw [compressL2_D0L_comp_Rs_comp_Ds1L hG hV hU, h.compressL2_Rs_eq hG hV hU,
    h.compressL2_constraintOp hG hQ, landauOperator, smul_add, smul_add, smul_smul, div_sp_sq]
  rfl

/-- **`Δ_𝖺(U) = a₀⁻² (𝐇(U) + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃)`** on a full sequence of the order `p` (Core
`def:operators`(iv)), the `1`-forms read through the currying: the abstract `Δ_𝖺` of the Hessian
`𝐇`, of `D = D_U` at the spacing `1` and of the averages `Q̃`, `P̃` in the units of the levels
(`compressL2_DeltaA`, `inv_a0_sq_smul_landauOperator`). -/
theorem compressL2_DeltaA_eq (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U)
    (hQ : PreservesLie G (Qseq S inN log U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap))
    (aa : ℝ) (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (DeltaA S hG inN log U aa Set.univ ha)).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • landauOperator (levelHessian hG U) (covariantDerivative hG 1 U)
        (h.bondAverageL2 hG inN log U) (h.siteAverageL2 hG inN log U)
        (aseq aa S.L p / (S.L : ℝ) ^ (2 * p)) (aa / (S.L : ℝ) ^ (2 * p)) := by
  rw [compressL2_DeltaA hG hV hU, ← compressL2_D0L_comp_Rs_comp_Ds1L hG hV hU,
    h.inv_a0_sq_smul_landauOperator hG hV hU hQ]

end Lattices.SeqDom.IsFull

end CoreLean
