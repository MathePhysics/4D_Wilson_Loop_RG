module

public import CoreLean.WilsonLoop.Core.DirichletTorus
public import CoreLean.WilsonLoop.Core.PairConeAverages

/-!
# Upstream's Dirichlet operators at the Core's pairs on the torus

Upstream's analytic bounds on `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:landau-operators`(iv), `thm:landau-operators`) are
stated for the Dirichlet operators `WalkLocal.dirichletG1`, `WalkLocal.dirichletH1` and
`WalkLocal.retainedLayerInverseL` at upstream's pair `WalkLocal.retainedFunctionalData Ω_D U J`,
with the holomorphic averages (`inN = True`, the series `LogM`).  On the torus these are the
concrete operators at that pair (`Core/DirichletTorus.lean`), and that pair is the Core's pair
`pairData S r U J 1` with its averages replaced by the holomorphic ones
(`pairData_withAverages_holomorphic`).  When the averages of a pair agree with the holomorphic ones
on the cones of the layers (`PairConcrete.Data.AgreesWithHolomorphic`, at the background of a step
by `DomainSeq.stepBackgroundData_pair_agreesWithHolomorphic`), upstream's Dirichlet operators on the
torus are therefore the Core's operators of the pair.

## Main statements

* `CoreLean.WilsonLoop.pairData_withAverages_holomorphic`: the Core's pair with the holomorphic
  averages is upstream's `retainedFunctionalData` on the torus.
* `CoreLean.PairConcrete.Data.AgreesWithHolomorphic.dirichletG1_univ`, `dirichletH1_univ`,
  `retainedLayerInverseL_univ`: upstream's `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` on the
  torus at the pair `(d.U, d.J)` are `G1`, `H1` and `blockFormInverse` of `d`, for a pair `d` with
  `𝖺 = 1` and the Dirichlet domain `𝕋` whose averages agree with the holomorphic ones on the cones.
* `CoreLean.PairConcrete.Data.AgreesWithHolomorphic.H1_torus`, `blockOperator_torus`: `H1` and
  `blockOperator` at upstream's pair of the torus are those of `d`.

## References

* Core, `def:average`, `def:dirichlet-domain`, `def:landau-operators`(iv), `def:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ} {S : Lattices.SeqDom}


namespace WilsonLoop

/-- **The Core's pair with the holomorphic averages is upstream's pair of the torus**:
`pairData S r U J 1`, with the domain `True` and the series `LogM` in the place of the Core's
average, is upstream's `WalkLocal.retainedFunctionalData` with the Dirichlet domain `𝕋`. -/
theorem pairData_withAverages_holomorphic (r : ℝ) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) :
    (pairData S r U J 1).withAverages (fun _ ↦ True)
        (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) =
      WalkLocal.retainedFunctionalData Set.univ U J :=
  rfl

end WilsonLoop

namespace PairConcrete

/-- A pair with `𝖺 = 1` and the Dirichlet domain `𝕋`, with the holomorphic averages, is upstream's
`WalkLocal.retainedFunctionalData` of the torus at its configuration and current. -/
theorem Data.withAverages_holomorphic_eq (d : Data S N) (haa : d.aa = 1)
    (hΩ : d.ΩD = Set.univ) :
    d.withAverages (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) =
      WalkLocal.retainedFunctionalData Set.univ d.U d.J := by
  obtain ⟨inN, log, U, J, aa, ΩD⟩ := d
  subst haa hΩ
  rfl

namespace Data.AgreesWithHolomorphic

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}
  (h : d.AgreesWithHolomorphic) (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)

include h haa hΩ

/-- **Upstream's `G_1` on the torus is the Core's**: at a pair with `𝖺 = 1` and the Dirichlet
domain `𝕋` whose averages agree with the holomorphic ones on the cones of the layers, upstream's
`WalkLocal.dirichletG1` on the torus is `G1` of the pair (Core, `def:landau-operators`(iv)). -/
theorem dirichletG1_univ : WalkLocal.dirichletG1 hG Set.univ d.U d.J = G1 S hG d := by
  rw [WalkLocal.dirichletG1_torus, ← d.withAverages_holomorphic_eq haa hΩ, G1_withAverages hG h]

/-- **Upstream's `H_1` on the torus is the Core's**: at a pair with `𝖺 = 1` and the Dirichlet
domain `𝕋` whose averages agree with the holomorphic ones on the cones of the layers, upstream's
`WalkLocal.dirichletH1` on the torus is `H1` of the pair (Core, `def:landau-operators`(iv)). -/
theorem dirichletH1_univ : WalkLocal.dirichletH1 hG Set.univ d.U d.J = H1 S hG d := by
  rw [WalkLocal.dirichletH1_torus, ← d.withAverages_holomorphic_eq haa hΩ, H1_withAverages hG h]

/-- **Upstream's `(Q G_1 Q^*)^{-1}` on the torus is the Core's**: at a pair with `𝖺 = 1` and the
Dirichlet domain `𝕋` whose averages agree with the holomorphic ones on the cones of the layers,
upstream's retained layer inverse of `WalkLocal.dirichletG1` on the torus is `blockFormInverse` of
the pair (Core, `def:landau-operators`(iv)). -/
theorem retainedLayerInverseL_univ :
    WalkLocal.retainedLayerInverseL hG Set.univ d.U (WalkLocal.dirichletG1 hG Set.univ d.U d.J) =
      blockFormInverse hG S d := by
  rw [WalkLocal.retainedLayerInverseL_dirichletG1_torus, ← d.withAverages_holomorphic_eq haa hΩ,
    blockFormInverse_withAverages hG h]

/-- **`H_1` at upstream's pair of the torus is the Core's**, under the hypotheses of
`dirichletH1_univ` (`H1_withAverages`). -/
theorem H1_torus :
    H1 S hG (WalkLocal.retainedFunctionalData Set.univ d.U d.J) = H1 S hG d := by
  rw [← d.withAverages_holomorphic_eq haa hΩ, H1_withAverages hG h]

/-- **`(Q G_1 Q^*)^{-1} - 𝖺` at upstream's pair of the torus is the Core's**, under the hypotheses
of `dirichletH1_univ` (`blockOperator_withAverages`). -/
theorem blockOperator_torus :
    blockOperator hG S (WalkLocal.retainedFunctionalData Set.univ d.U d.J) =
      blockOperator hG S d := by
  rw [← d.withAverages_holomorphic_eq haa hΩ, blockOperator_withAverages hG h]

end Data.AgreesWithHolomorphic

end PairConcrete

end CoreLean
