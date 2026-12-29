module

public import CoreLean.WilsonLoop.Core.StepBlockOperatorRealForm
public import CoreLean.WilsonLoop.Core.StepHessianBridge

/-!
# The real form of `G₁(U, 0)⁻¹`

The operator of the first term of the form of a step at the current `0` (Supplement
`S-prop:current-terms`(b), `S-eq:g-one-inverse`) is built from
`G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` (`PairConcrete.Data.stepG1Inv` at `0`: the defect `X(U, j)` is
linear in `j`).  On a full sequence of the order `p`, on the torus and at a configuration with
values in `G` whose averages have transports in `G` and whose steps preserve `𝔤`, its compression
to `𝔤^c` on the `𝔤`-valued forms is `a₀⁻²` times the abstract Landau operator
`h + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃` (`landauOperator`) of the real gauge invariant Hessian `h(U)`, of
`D = D_U` at the spacing `1` and of the averages `Q̃`, `P̃` in the units of the levels:

* the complex `h` is `a₀⁻² h(U)` (`PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`);
* `D R D^*` preserves `𝔤`, and `π Q^*𝖺Q` does where `Q` does
  (`SequenceAverages.preservesLie_piFun_QseqStar`); their real compressions are those of the
  Landau operator (`Lattices.SeqDom.IsFull.inv_a0_sq_smul_landauOperator`).

This is the hypothesis `hT` of `Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin` for
`T = G₁(U, 0)⁻¹`.  It is the analogue of `Lattices.SeqDom.IsFull.compressL2_DeltaA_eq` with the
gauge invariant Hessian `h(U)` in place of the Hessian `𝐇(U)`; the two agree at `U = 1`.

## Main statements

* `GaugeGroup.LieSpace.piFun_conj_valL2_of_piF1`: a real form on the `1`-forms of the torus, read on
  the functions on the bonds.
* `PairConcrete.Data.stepG1Inv_zero`: `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q`.
* `PairConcrete.Data.piFun_gaugeInvariantHessian_valL2`: the complex `h` is `a₀⁻² h(U)`, on the
  functions on the bonds.
* `Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`: **the real form of `G₁(U, 0)⁻¹` is
  `a₀⁻² (h(U) + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃)`**.

## References

* Supplement `S-eq:g-one-inverse`, `S-eq:gauge-invariant-hessian`, `S-prop:current-terms`(b);
  Core `def:operators`(iv), `def:landau-operators`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators GaugeGroup GaugeGroup.LieSpace
  MultiscaleAverages PairConcrete WilsonLoop

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

omit [NeZero N] in
/-- **A real form on the `1`-forms of the torus, read on the functions on the bonds**: if
`π_D T val A = val (T_ℝ A)` for the compression `π_D` of the `1`-forms on the torus, then
`π T' val f = val (T_ℝ f)` for `T'` the operator `T` read through the currying
(`SequenceOperators.piF1_univ_eq_conj`). -/
theorem piFun_conj_valL2_of_piF1 {T : Module.End ℂ (Form1 N n)}
    {Tr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n))}
    (h : ∀ A, piF1 hG Set.univ (T (valForm1L2 hG n A)) = valForm1L2 hG n (Tr A))
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    piFun hG _ ((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).symm.conj T
      (valL2 hG _ f)) = valL2 hG _ (Tr f) := by
  refine (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).injective
    (Eq.trans ?_ (h f))
  rw [piF1_univ_eq_conj]
  rfl

end GaugeGroup.LieSpace

namespace PairConcrete.Data

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} (d : Data S N)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

/-- **`G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q`** (Supplement `S-eq:g-one-inverse` at `j = 0`): the defect
`X(U, j)` is linear in `j` (`stepDefect`). -/
theorem stepG1Inv_zero :
    d.stepG1Inv hG 0 = d.gaugeInvariantHessian hG + DRD S hG d +
      constraintOp S d.inN d.log d.U (d.aa : ℂ) := by
  rw [stepG1Inv, map_zero, add_zero]

variable {d}

/-- **The complex `h` is `a₀⁻² h(U)`** on the `𝔤`-valued functions on the bonds (Supplement
`S-eq:gauge-invariant-hessian`), on the torus at a configuration with values in `G`:
`piF1_gaugeInvariantHessian_valForm1L2` read through the currying. -/
theorem piFun_gaugeInvariantHessian_valL2 (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piFun hG _ ((curryF).symm.conj (d.gaugeInvariantHessian hG) (valL2 hG _ f)) =
      valL2 hG _ (((a0 S ^ 2)⁻¹ • WilsonLoop.gaugeInvariantHessian hG d.U) f) := by
  refine piFun_conj_valL2_of_piF1 hG (fun A ↦ ?_) f
  rw [← hΩ, piF1_gaugeInvariantHessian_valForm1L2 hG hΩ hU, LinearMap.smul_apply, map_smul, aC,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.coe_smul]

end PairConcrete.Data

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {d : PairConcrete.Data S N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

include h

/-- **The real form of `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` is
`a₀⁻² (h(U) + D R Dᵀ + 𝖺 L^{-2p} Q̃ᵀQ̃)`** (Supplement `S-eq:g-one-inverse`,
`S-prop:current-terms`(b); Core `def:operators`(iv)): on a full sequence of the order `p`, on the
torus, at a configuration `U` with values in `G` whose averages have transports in `G` and at which
`Q(U)` preserves `𝔤`, `π G₁(U, 0)⁻¹ val f = val (T_ℝ f)` with
`T_ℝ = a₀⁻² landauOperator(h(U), D_U, Q̃, P̃, 𝖺_p L^{-2p}, 𝖺 L^{-2p})`, the real gauge invariant
Hessian `h(U)` (`PairConcrete.Data.piFun_gaugeInvariantHessian_valL2`) in the place of the Hessian
of `compressL2_DeltaA_eq`.  `D R D^*` preserves `𝔤` (`preservesLie_D0L_comp_Rs_comp_Ds1L`), and so
does `π Q^*𝖺Q` (`SequenceAverages.preservesLie_piFun_QseqStar`). -/
theorem piFun_stepG1Inv_zero_valL2 (hΩ : d.ΩD = Set.univ) (hV : LatticeKappa.IsGField G d.U)
    (hU : HasTransportsIn G S d.inN d.log d.U)
    (hQ : PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ (curryF).toLinearMap))
    (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piFun hG _ ((curryF).symm.conj (d.stepG1Inv hG 0) (valL2 hG _ f)) =
      valL2 hG _ (((a0 S ^ 2)⁻¹ • landauOperator (WilsonLoop.gaugeInvariantHessian hG d.U)
        (covariantDerivative hG 1 d.U) (h.bondAverageL2 hG d.inN d.log d.U)
        (h.siteAverageL2 hG d.inN d.log d.U) (aseq d.aa S.L p / (S.L : ℝ) ^ (2 * p))
        (d.aa / (S.L : ℝ) ^ (2 * p))) f) := by
  have hDRD : PreservesLie G (piFun hG _ ∘ₗ (curryF).symm.conj (DRD S hG d)) := by
    rw [DRD, hΩ]
    exact (preservesLie_piFun hG).comp (preservesLie_D0L_comp_Rs_comp_Ds1L hG hV hU d.aa)
  have hC : PreservesLie G (piFun hG _ ∘ₗ
      (curryF).symm.conj (constraintOp S d.inN d.log d.U (d.aa : ℂ))) :=
    (preservesLie_piFun_QseqStar hG S hQ).comp
      ((ConcretePairing.preservesLie_mulW hG fun c ↦ by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.star_def,
          Complex.conj_ofReal]).comp hQ)
  rw [h.inv_a0_sq_smul_landauOperator hG hV hU hQ, PairConcrete.Data.stepG1Inv_zero, map_add,
    map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    PairConcrete.Data.piFun_gaugeInvariantHessian_valL2 hG hΩ hV,
    piFun_apply_valL2_of_preservesLie hG hDRD, piFun_apply_valL2_of_preservesLie hG hC,
    LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, DRD, hΩ]

end Lattices.SeqDom.IsFull

end CoreLean
