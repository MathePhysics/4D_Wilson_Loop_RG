module

public import CoreLean.PairDirichletG1Layer
public import CoreLean.RetainedFunctionalData
public import CoreLean.WilsonLoop.Core.PairConcreteBridge
public import CoreLean.WilsonLoop.Core.RetainedLayerInverse

/-!
# Upstream's Dirichlet operators through the compressed inverse, and on the torus

Upstream has two formalisations of the operators of `def:landau-operators` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) at a pair `(U, J)`:

* the concrete layer (`PairConcrete.lean`): `Gpi`, `Hpi`, `Delta2`, `Pcal`, `PcalT`, `G1`, `H1` at
  any `PairConcrete.Data`, with the layer inverse `cinv (piFun hG (LBond S)) (Q F Q^*)`; our form of
  the unit lattice (`CoreLean.WilsonLoop.unitForm`, `Core/UnitForm.lean`) is written with these;
* the Dirichlet operators on a domain `Ω_D` of the torus (`PairDirichlet*.lean`):
  `PairConcrete.dirichletGpi`, `WalkLocal.dirichletHpi`, `dirichletDelta2`, `dirichletPcal`,
  `dirichletPcalT`, `dirichletG1`, `dirichletH1`, with the retained layer inverse
  `WalkLocal.retainedLayerInverseL`; all of upstream's analytic bounds on `G_1`, `H_1` and
  `(Q G_1 Q^*)^{-1}` (`thm:landau-operators`, `lem:unit-form-trivial`, the steps of
  `thm:unit-lattice`) are stated for these.

The Dirichlet operators are taken at upstream's pair `WalkLocal.retainedFunctionalData Ω_D U J`
(`RetainedFunctionalData.lean`): averages with the logarithm `LogM` on all units, `𝖺 = 1`, and the
Dirichlet domain the fine sites in `Ω_D`.  For every `Ω_D` the layer inverses of `H`, `H_1` and
`(Q G_1 Q^*)^{-1}` are the compressed inverses on the retained bonds
(`WalkLocal.retainedLayerInverseL_eq_cinv`, `Core/RetainedLayerInverse.lean`), so that `H` and
`H_1` are upstream's `CompressedInverse.Hop` for the compression `piFunOn` of the retained bonds.
On the torus (`Ω_D = 𝕋`) every bond is retained, and every Dirichlet operator is the concrete
operator at `retainedFunctionalData`.  This identifies upstream's two definitions of `H_1` and
`(Q G_1 Q^*)^{-1}` on the torus, so that upstream's bounds apply to the concrete operators at
`retainedFunctionalData`.

## Main statements

* `CoreLean.WalkLocal.dirichletHpi_eq_hop`, `retainedLayerInverseL_dirichletG1_eq_cinv`,
  `dirichletH1_eq_hop`: for every `Ω_D`, `H`, `(Q G_1 Q^*)^{-1}` and `H_1` through the compressed
  inverse on the retained bonds.
* `CoreLean.WalkLocal.dirichletPcal_torus`, `dirichletPcalT_torus`: the gauge projections.
* `CoreLean.WalkLocal.dirichletHpi_torus`: `H = G_π Q^*(Q G_π Q^*)^{-1}`.
* `CoreLean.WalkLocal.dirichletHpiTransposeCurrent_torus`: `H^T J`.
* `CoreLean.WalkLocal.dirichletDelta2_torus`, `dirichletDelta2pi_torus`: `Δ^{(2)}`, `Δ^{(2)}_π`.
* `CoreLean.WalkLocal.dirichletG1Operator_torus`, `dirichletG1_torus`: `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`
  and `G_1`.
* `CoreLean.WalkLocal.retainedLayerInverseL_dirichletG1_torus`: `(Q G_1 Q^*)^{-1}`, upstream's
  retained version, is `PairConcrete.blockFormInverse`.
* `CoreLean.WalkLocal.dirichletH1_torus`: `H_1 = G_1 Q^*(Q G_1 Q^*)^{-1}`.

## Implementation notes

The statements on the gauge projections take any `PairConcrete.Data` whose Dirichlet domain is
the whole fine lattice, as upstream's `dirichletDeltaPi_torus` and `dirichletGpi_torus` do; the
others are about operators which upstream defines at `retainedFunctionalData` only.

## References

* Core, `def:operators`, `def:dirichlet-domain`, `def:landau-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse ConcretePairing
  SFBounds BlockFormDirichlet PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WalkLocal

variable {S : SeqDom}

local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

/-- On the torus the Dirichlet domain of upstream's pair is the whole fine lattice. -/
theorem retainedFunctionalData_ΩD_univ (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) :
    (retainedFunctionalData Set.univ U J).ΩD = Set.univ :=
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### Every Dirichlet domain -/

section Domain

variable (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
  (J : Form1 N (SequenceAverages.N0 S))

/-- **The supported minimiser `H = G_π Q^*(Q G_π Q^*)^{-1}` through the compressed inverse**: for
every `Ω_D` it is upstream's `Hop` for the compression onto the functions on the retained bonds. -/
theorem dirichletHpi_eq_hop :
    dirichletHpi hG ΩD U J =
      Hop (piFunOn hG (retainedLayerBonds S ΩD)) (dirichletGpi S hG (retainedFunctionalData ΩD U J))
        Q[U] Qs[U] := by
  rw [dirichletHpi, retainedLayerInverseL_eq_cinv]
  rfl

/-- **The retained `(Q G_1 Q^*)^{-1}` is the compressed inverse on the retained bonds**, for every
`Ω_D`. -/
theorem retainedLayerInverseL_dirichletG1_eq_cinv :
    retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U J) =
      cinv (piFunOn hG (retainedLayerBonds S ΩD)) (Q[U] ∘ₗ dirichletG1 hG ΩD U J ∘ₗ Qs[U]) :=
  retainedLayerInverseL_eq_cinv hG ΩD U _

/-- **The supported response `H_1 = G_1 Q^*(Q G_1 Q^*)^{-1}` through the compressed inverse**: for
every `Ω_D` it is upstream's `Hop` for the compression onto the functions on the retained bonds. -/
theorem dirichletH1_eq_hop :
    dirichletH1 hG ΩD U J =
      Hop (piFunOn hG (retainedLayerBonds S ΩD)) (dirichletG1 hG ΩD U J) Q[U] Qs[U] := by
  rw [dirichletH1, retainedLayerInverseL_eq_cinv]
  rfl

end Domain

/-! ### The torus -/

/-- On the torus the supported gauge projection `𝒫 = I - Dλ` is the concrete one. -/
theorem dirichletPcal_torus (d : Data S N) (hΩ : d.ΩD = Set.univ) :
    dirichletPcal hG d = Pcal S hG d := by
  rw [dirichletPcal, dirichletGaugeFunction_torus S hG d hΩ]
  rfl

/-- On the torus the transposed supported gauge projection `𝒫^T = I - DRG'D^*` is the concrete
one. -/
theorem dirichletPcalT_torus (d : Data S N) (hΩ : d.ΩD = Set.univ) :
    dirichletPcalT hG d = PcalT S hG d := by
  rw [dirichletPcalT, PcalT, hΩ, RsD_univ]

variable (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))

/-- **On the torus the supported minimiser `H = G_π Q^*(Q G_π Q^*)^{-1}` is the concrete one.** -/
theorem dirichletHpi_torus :
    dirichletHpi hG Set.univ U J = Hpi S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletHpi_eq_hop, retainedLayerBonds_univ, piFunOn_univ,
    dirichletGpi_torus S hG _ (retainedFunctionalData_ΩD_univ U J)]
  rfl

/-- On the torus the transposed supported minimiser applied to the current is the transpose of the
concrete `H` applied to the current. -/
theorem dirichletHpiTransposeCurrent_torus :
    dirichletHpiTransposeCurrent hG Set.univ U J =
      transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
        (Hpi S hG (retainedFunctionalData Set.univ U J)) J := by
  rw [dirichletHpiTransposeCurrent, dirichletHpi_torus]

/-- **On the torus the supported quadratic correction `Δ^{(2)}` is the concrete one**, the
symmetric operator of `(A, B) ↦ 2 ⟨H 𝖢^{(2)}(A, B), J⟩`. -/
theorem dirichletDelta2_torus :
    dirichletDelta2 hG Set.univ U J = Delta2 S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletDelta2, Delta2, beta2, dirichletHpiTransposeCurrent_torus]
  congr 2
  refine LinearMap.ext fun μ ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul, transpose_spec]
  rw [pairForm1_symm]
  rfl

/-- On the torus the projected supported quadratic correction `𝒫^T Δ^{(2)} 𝒫` is the concrete
one. -/
theorem dirichletDelta2pi_torus :
    dirichletDelta2pi hG Set.univ U J = Delta2pi S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletDelta2pi, Delta2pi, dirichletDelta2_torus,
    dirichletPcal_torus hG _ (retainedFunctionalData_ΩD_univ U J),
    dirichletPcalT_torus hG _ (retainedFunctionalData_ΩD_univ U J)]

/-- On the torus the supported operator `Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is the concrete one. -/
theorem dirichletG1Operator_torus :
    dirichletG1Operator hG Set.univ U J =
      DA S hG (retainedFunctionalData Set.univ U J) -
        DeltaPi S hG (retainedFunctionalData Set.univ U J) -
        Delta2pi S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletG1Operator, dirichletDelta2pi_torus,
    dirichletDeltaPi_torus S hG _ (retainedFunctionalData_ΩD_univ U J), sub_add_eq_sub_sub]
  change DeltaAD S hG _ _ U 1 Set.univ (aC_ne S) - _ - _ =
    DeltaA S hG _ _ U 1 Set.univ (aC_ne S) - _ - _
  rw [DeltaAD_univ]

/-- **On the torus the supported fluctuation Green operator is the concrete `G_1`**,
`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}` on the compressed `1`-forms. -/
theorem dirichletG1_torus :
    dirichletG1 hG Set.univ U J = G1 S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletG1, dirichletG1Operator_torus]
  rfl

/-- **On the torus upstream's retained `(Q G_1 Q^*)^{-1}` is the concrete one**,
`PairConcrete.blockFormInverse`. -/
theorem retainedLayerInverseL_dirichletG1_torus :
    retainedLayerInverseL hG Set.univ U (dirichletG1 hG Set.univ U J) =
      blockFormInverse hG S (retainedFunctionalData Set.univ U J) := by
  rw [retainedLayerInverseL_dirichletG1_eq_cinv, retainedLayerBonds_univ, piFunOn_univ,
    dirichletG1_torus]
  rfl

/-- **On the torus the supported response `H_1 = G_1 Q^*(Q G_1 Q^*)^{-1}` is the concrete
`H_1`.** -/
theorem dirichletH1_torus :
    dirichletH1 hG Set.univ U J = H1 S hG (retainedFunctionalData Set.univ U J) := by
  rw [dirichletH1_eq_hop, retainedLayerBonds_univ, piFunOn_univ, dirichletG1_torus]
  rfl

end WalkLocal

end CoreLean
