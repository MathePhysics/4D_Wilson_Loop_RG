module

public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.PairConcreteBridge

/-!
# The operators of a pair depend on the averages only on the cones of the layers

Upstream's operators of a pair of a sequence (`PairConcrete`, `SequenceOperators`,
`SequenceAverages`: `Q`, `Q^*`, `Q'`, `Q'^*`, `𝖢^{(2)}`, `G'`, `R`, `Δ_𝖺`, `G`, `G_π`, `H`,
`Δ^{(2)}`, `G_1`, `H_1`, `𝔓`, `𝔊`, `H_0`, `G_c`, `G̃`, `(Q G_1 Q^*)^{-1}`, …) take the group mean
of the averages `M` (the domain `inN` and the logarithm `log` of `MultiscaleAverages.Mpow`) as
data.  They read it only through the iterated averages `M^l(𝐔)`, and these only on the cones below
the bonds and the points of the layers (`Core/ConeAveragesCongr.lean`).  This file names that
condition (`AgreeOnLayerCones`) and proves that two group means which satisfy it give the same
operators.

The Core's operators (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`,
`def:landau-operators`) are built on the average `M` of `def:average`, with the logarithm on the
ball of radius `r_G` (`pairData`); upstream's analytic bounds are stated for the holomorphic
average (`inN = True`, the series `LogM`; upstream's `WalkLocal.retainedFunctionalData`).  On the
cones on which `M` takes the first branch of `eq:average` the two agree
(`Core/PairConeAverages.lean`), and then upstream's operators are the Core's.

## Main definitions

* `CoreLean.WilsonLoop.AgreeOnLayerCones S inN inN' log log' U`: below every bond and every point
  of the layers of the sequence there is a cone of agreement (`MultiscaleAverages.AgreeCone`) of
  the iterated averages of the two group means; it is reflexive and symmetric
  (`AgreeOnLayerCones.refl`, `AgreeOnLayerCones.symm`).
* `CoreLean.PairConcrete.Data.withAverages d inN log`: the pair `d` with the group mean of its
  averages replaced by `(inN, log)`.
* `CoreLean.PairConcrete.Data.AgreesWithHolomorphic d`: the averages of `d` agree with upstream's
  holomorphic averages (`inN = True`, `LogM`) on the cones of the layers.

## Main statements

* `CoreLean.WilsonLoop.AgreeOnLayerCones.Qseq_eq`,
  `CoreLean.WilsonLoop.AgreeOnLayerCones.Qpseq_eq` and
  `CoreLean.WilsonLoop.AgreeOnLayerCones.remMap_eq` give equality of the averages `Q`, `Q'`
  and the forms `B^{(j)}` read at the layers. This gives equality of the operators of a sequence
  built on them, including the adjoints, constraint operators and compressed inverses.
* `CoreLean.PairConcrete.lamL_withAverages`, …, `CoreLean.PairConcrete.G1_withAverages`,
  `CoreLean.PairConcrete.H1_withAverages`, `CoreLean.PairConcrete.blockFormInverse_withAverages`
  and `CoreLean.PairConcrete.blockOperator_withAverages` show that every operator of a pair is
  unchanged when the group mean of its averages is replaced by one whose iterated averages agree
  with it on the cones of the layers.

## Implementation notes

* **Cones as sets of sites.** For each layer bond or point, `AgreeOnLayerCones` asks for a
  family closed under blocks on which the averages agree. It must contain both ends of the
  bond or the given point.
  `DomainSeq.agreeOnLayerCones_pairData` in `Core/PairConeAverages.lean` uses `sitesWithBlocksIn`
  for the blocks of a bond and for the domains. At the background of a step,
  `DomainSeq.IsStepSetting.agreeCone_stepBackground` in `Core/StepUnitFormSetting.lean` still
  gives agreement on `Scales.centresIn`. On unions of cells, `Scales.centresIn_eq_sitesWithBlocksIn`
  and `MultiscaleAverages.AgreeCone.congr_family` transfer agreement through the given order.
* **Equalities of operators.**  The operators are total (compressed inverses,
  `CompressedInverse.cinv`), so the conclusions are equalities of linear maps, with no hypothesis
  of invertibility.

## References

* Core, `def:average`, `def:operators`, `def:relative-average-order`, `def:landau-operators`,
  `eq:fluctuation-propagator`, `eq:second-operators`, `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex MultiscaleAverages SequenceAverages SequenceOperators PairConcrete

namespace WilsonLoop

variable (S : SeqDom) (inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
  (U : Config N (SequenceAverages.N0 S))

/-- **The iterated averages of two group means agree on the cones of the layers** (Core,
`def:operators`, `def:landau-operators`: the operators of a pair read the averages `M^l(𝐔)` only
on the cones below the bonds and the points of the layers): below every bond `c` of a layer `Γ_j`
there is a cone of agreement up to the scale `j` (`MultiscaleAverages.AgreeCone`) containing both
ends of `c`, and below every point `y` of `𝐁 ∩ Γ_j` one containing `y`.  Under this condition all
the operators of the pairs of the sequence at `𝐔` are the same for the two group means
(`AgreeOnLayerCones.Qseq_eq`, `PairConcrete.G1_withAverages`, …). -/
structure AgreeOnLayerCones : Prop where
  /-- Below every bond of the layers there is a cone of agreement containing its ends. -/
  layerBond : ∀ c : LBond S, ∃ X, AgreeCone (hS S) S.mT S.k inN inN' log log' U c.1.1 X ∧
    (c.1.2.2, crd S c.1.1 c.1.2.1) ∈ Form1.bondsIn (· ∈ X c.1.1)
  /-- Below every point of `𝐁` there is a cone of agreement containing it. -/
  layerPoint : ∀ y : BPt S, ∃ X, AgreeCone (hS S) S.mT S.k inN inN' log log' U y.1.1 X ∧
    crd S y.1.1 y.1.2 ∈ X y.1.1

namespace AgreeOnLayerCones

variable {S inN inN' log log' U}

/-- A group mean agrees with itself on the cones of the layers (the cone of every bond and every
point is the whole lattice at every scale). -/
theorem refl : AgreeOnLayerCones S inN inN log log U where
  layerBond _ :=
    ⟨fun _ ↦ Set.univ, AgreeCone.refl fun _ _ _ _ ↦ Set.subset_univ _, trivial, trivial⟩
  layerPoint _ := ⟨fun _ ↦ Set.univ, AgreeCone.refl fun _ _ _ _ ↦ Set.subset_univ _, trivial⟩

/-- Agreement on the cones of the layers is symmetric in the two group means. -/
theorem symm (h : AgreeOnLayerCones S inN inN' log log' U) :
    AgreeOnLayerCones S inN' inN log' log U where
  layerBond c := (h.layerBond c).imp fun _ hX ↦ ⟨hX.1.symm, hX.2⟩
  layerPoint y := (h.layerPoint y).imp fun _ hX ↦ ⟨hX.1.symm, hX.2⟩

variable (h : AgreeOnLayerCones S inN inN' log log' U)

include h

/-- **The averages `Q` of the two group means agree** (Core, `def:operators`(i)). -/
theorem Qseq_eq : Qseq S inN log U = Qseq S inN' log' U := by
  refine LinearMap.ext fun A ↦ funext fun c ↦ ?_
  obtain ⟨X, hX, hc⟩ := h.layerBond c
  rw [Qseq_apply, Qseq_apply]
  exact hX.Qcomp_apply_eq c.2.1 A le_rfl hc

/-- **The averages `Q'` of the two group means agree** (Core, `def:operators`(i)). -/
theorem Qpseq_eq : Qpseq S inN log U = Qpseq S inN' log' U := by
  refine LinearMap.ext fun lam ↦ funext fun y ↦ ?_
  obtain ⟨X, hX, hy⟩ := h.layerPoint y
  rw [Qpseq_apply, Qpseq_apply]
  exact hX.Qpcomp_apply_eq y.2.1 lam le_rfl hy

/-- **The forms `B^{(j)}` read at the bonds of the layers agree** (Core,
`def:relative-average-order`, `def:landau-operators`(iii)). -/
theorem remMap_eq : remMap S inN log U = remMap S inN' log' U := by
  refine funext fun c ↦ funext fun A ↦ ?_
  obtain ⟨X, hX, hc⟩ := h.layerBond c
  exact hX.Bseq_apply_eq c.2.1 _ le_rfl hc

/-- The transposes `Q^*` agree. -/
theorem QseqStar_eq : QseqStar S inN log U = QseqStar S inN' log' U := by
  rw [QseqStar, QseqStar, h.Qseq_eq]

/-- The constraint operators `Q^* 𝖺 Q` agree. -/
theorem constraintOp_eq (aa : ℂ) : constraintOp S inN log U aa = constraintOp S inN' log' U aa := by
  rw [constraintOp, constraintOp, h.Qseq_eq, h.QseqStar_eq]

/-- The transposes `Q'^*` agree. -/
theorem QpseqStar_eq : QpseqStar S inN log U = QpseqStar S inN' log' U := by
  rw [QpseqStar, QpseqStar, h.Qpseq_eq]

/-- The constraint operators `Q'^* 𝖺 Q'` agree. -/
theorem constraintOp0_eq (aa : ℝ) :
    constraintOp0 S inN log U aa = constraintOp0 S inN' log' U aa := by
  rw [constraintOp0, constraintOp0, h.Qpseq_eq, h.QpseqStar_eq]

/-- The operators `Δ'_𝖺 = Δ_U + Q'^* 𝖺 Q'` agree. -/
theorem DeltaP_eq (aa : ℝ) : DeltaP S inN log U aa = DeltaP S inN' log' U aa := by
  rw [DeltaP, DeltaP, h.constraintOp0_eq]

/-- The bilinear maps `𝖢^{(2)}` agree (Core, `def:landau-operators`(iii)). -/
theorem C2_eq : C2 S inN log U = C2 S inN' log' U := by
  refine LinearMap.ext₂ fun A₁ A₂ ↦ funext fun c ↦ ?_
  simp only [C2, LinearMap.mk₂_apply, h.remMap_eq]

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The operators `G' = (Δ'_𝖺)^{-1}` agree. -/
theorem Gp_eq (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Gp S hG inN log U aa ΩD = Gp S hG inN' log' U aa ΩD := by
  rw [Gp, Gp, h.DeltaP_eq]

/-- The projections `P` agree. -/
theorem Ps_eq (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Ps S hG inN log U aa ΩD = Ps S hG inN' log' U aa ΩD := by
  rw [Ps, Ps, h.Gp_eq hG, h.Qpseq_eq, h.QpseqStar_eq]

/-- The projections `R = I - P` agree. -/
theorem Rs_eq (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Rs S hG inN log U aa ΩD = Rs S hG inN' log' U aa ΩD := by
  rw [Rs, Rs, h.Gp_eq hG, h.Qpseq_eq, h.QpseqStar_eq]

variable [NeZero N]

/-- The operators `Δ_𝖺 = Δ(U) + D R D^* + Q^* 𝖺 Q` agree. -/
theorem DeltaA_eq (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaA S hG inN log U aa ΩD ha = DeltaA S hG inN' log' U aa ΩD ha := by
  rw [SequenceOperators.DeltaA, SequenceOperators.DeltaA, h.Rs_eq hG, h.constraintOp_eq]

/-- The operators `G = (Δ_𝖺)^{-1}` agree. -/
theorem Gs_eq (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    Gs S hG inN log U aa ΩD ha = Gs S hG inN' log' U aa ΩD ha := by
  rw [Gs, Gs, h.DeltaA_eq hG]

end AgreeOnLayerCones

end WilsonLoop

/-! ### The operators of a pair -/

namespace PairConcrete

variable {S : SeqDom}

/-- **The pair `d` with the group mean of its averages replaced** by the domain `inN` and the
logarithm `log`: the same configuration, current, constant `𝖺` and Dirichlet domain. -/
@[simps -fullyApplied]
def Data.withAverages (d : Data S N) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) : Data S N :=
  { d with inN := inN, log := log }

/-- Replacing the group mean of a pair by its own does not change it. -/
@[simp] theorem Data.withAverages_self (d : Data S N) : d.withAverages d.inN d.log = d := rfl

/-- **The averages of a pair agree with upstream's holomorphic ones on the cones of the layers**
(Core, `def:average`, `def:operators`): the iterated averages of the group mean of `d` and those
with the domain `True` and the series `LogM` (upstream's `WalkLocal.retainedFunctionalData`) agree
on the cones of the layers (`WilsonLoop.AgreeOnLayerCones`).  Then every operator of `d` is the
operator of the holomorphic pair `d.withAverages (fun _ ↦ True) (fun W ↦ LogM W)`
(`PairConcrete.G1_withAverages`, `PairConcrete.H1_withAverages`, …, applied to the hypothesis). -/
def Data.AgreesWithHolomorphic (d : Data S N) : Prop :=
  WilsonLoop.AgreeOnLayerCones S d.inN (fun _ ↦ True) d.log
    (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) d.U

open WilsonLoop

variable {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  (h : AgreeOnLayerCones S d.inN inN d.log log d.U)

include h

/-- `λ_A = G' R D^* A` is unchanged. -/
theorem lamL_withAverages : lamL S hG (d.withAverages inN log) = lamL S hG d := by
  simp only [lamL, Data.withAverages, ← h.Gp_eq hG, ← h.Rs_eq hG]

/-- The gauge defect `X(A, B)` (`eq:gauge-defect`) is unchanged. -/
theorem gaugeDefect_withAverages :
    gaugeDefect S hG (d.withAverages inN log) = gaugeDefect S hG d := by
  rw [gaugeDefect, gaugeDefect, lamL_withAverages hG h, Data.withAverages_U]

/-- `Δ'_π` is unchanged. -/
theorem DeltaPi_withAverages : DeltaPi S hG (d.withAverages inN log) = DeltaPi S hG d := by
  rw [DeltaPi, DeltaPi, betaPi, betaPi, gaugeDefect_withAverages hG h, Data.withAverages_J]

/-- `D R D^*` is unchanged. -/
theorem DRD_withAverages : DRD S hG (d.withAverages inN log) = DRD S hG d := by
  simp only [DRD, Data.withAverages, ← h.Rs_eq hG]

/-- `𝒫 = I - D G' R D^*` is unchanged. -/
theorem Pcal_withAverages : Pcal S hG (d.withAverages inN log) = Pcal S hG d := by
  rw [Pcal, Pcal, lamL_withAverages hG h, Data.withAverages_U]

/-- `𝒫^T = I - D R G' D^*` is unchanged. -/
theorem PcalT_withAverages : PcalT S hG (d.withAverages inN log) = PcalT S hG d := by
  simp only [PcalT, Data.withAverages, ← h.Rs_eq hG, ← h.Gp_eq hG]

variable [NeZero N]

/-- `Δ_𝖺` is unchanged. -/
theorem DA_withAverages : DA S hG (d.withAverages inN log) = DA S hG d := by
  simp only [DA, Data.withAverages, ← h.DeltaA_eq hG]

/-- `G_π = (Δ_𝖺 - Δ'_π)^{-1}` is unchanged. -/
theorem Gpi_withAverages : Gpi S hG (d.withAverages inN log) = Gpi S hG d := by
  rw [Gpi, Gpi, DA_withAverages hG h, DeltaPi_withAverages hG h, Data.withAverages_ΩD]

/-- `H = G_π Q^* (Q G_π Q^*)^{-1}` is unchanged. -/
theorem Hpi_withAverages : Hpi S hG (d.withAverages inN log) = Hpi S hG d := by
  simp only [Hpi, Gpi_withAverages hG h, Data.withAverages_U, Data.withAverages_inN,
    Data.withAverages_log, ← h.Qseq_eq, ← h.QseqStar_eq]

/-- `Δ^{(2)}` is unchanged. -/
theorem Delta2_withAverages : Delta2 S hG (d.withAverages inN log) = Delta2 S hG d := by
  simp only [Delta2, beta2, Hpi_withAverages hG h, Data.withAverages_J, Data.withAverages_U,
    Data.withAverages_inN, Data.withAverages_log, ← h.C2_eq]

/-- `Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫` is unchanged. -/
theorem Delta2pi_withAverages : Delta2pi S hG (d.withAverages inN log) = Delta2pi S hG d := by
  rw [Delta2pi, Delta2pi, PcalT_withAverages hG h, Delta2_withAverages hG h,
    Pcal_withAverages hG h]

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}` is unchanged** (Core, `def:landau-operators`(iv)). -/
theorem G1_withAverages : G1 S hG (d.withAverages inN log) = G1 S hG d := by
  rw [G1, G1, DA_withAverages hG h, DeltaPi_withAverages hG h, Delta2pi_withAverages hG h,
    Data.withAverages_ΩD]

/-- **`H_1 = G_1 Q^* (Q G_1 Q^*)^{-1}` is unchanged** (Core, `def:landau-operators`(iv)). -/
theorem H1_withAverages : H1 S hG (d.withAverages inN log) = H1 S hG d := by
  simp only [H1, G1_withAverages hG h, Data.withAverages_U, Data.withAverages_inN,
    Data.withAverages_log, ← h.Qseq_eq, ← h.QseqStar_eq]

/-- `𝔓` of `eq:fluctuation-propagator` is unchanged. -/
theorem Pfrak_withAverages : Pfrak S hG (d.withAverages inN log) = Pfrak S hG d := by
  simp only [Pfrak, H1_withAverages hG h, G1_withAverages hG h, DRD_withAverages hG h,
    Data.withAverages_U, Data.withAverages_inN, Data.withAverages_log, ← h.Qseq_eq]

/-- `𝔊` of `eq:fluctuation-propagator` is unchanged. -/
theorem Gfrak_withAverages : Gfrak S hG (d.withAverages inN log) = Gfrak S hG d := by
  simp only [Gfrak, H1_withAverages hG h, G1_withAverages hG h, DRD_withAverages hG h,
    Data.withAverages_U, Data.withAverages_inN, Data.withAverages_log, ← h.Qseq_eq]

/-- `H_0 = G Q^* (Q G Q^*)^{-1}` of `eq:second-operators` is unchanged. -/
theorem H0_withAverages : H0 S hG (d.withAverages inN log) = H0 S hG d := by
  simp only [H0, Data.withAverages, ← h.Gs_eq hG, ← h.Qseq_eq, ← h.QseqStar_eq]

/-- `G_c = (Δ_𝖺 - Δ^{(2)})^{-1}` of `eq:second-operators` is unchanged. -/
theorem Gc_withAverages : Gc S hG (d.withAverages inN log) = Gc S hG d := by
  rw [Gc, Gc, DA_withAverages hG h, Delta2_withAverages hG h, Data.withAverages_ΩD]

/-- `G̃` of `eq:second-operators` is unchanged. -/
theorem Gtil_withAverages : Gtil S hG (d.withAverages inN log) = Gtil S hG d := by
  simp only [Gtil, Gc_withAverages hG h, Data.withAverages_U, Data.withAverages_inN,
    Data.withAverages_log, ← h.Qseq_eq, ← h.QseqStar_eq]

/-- **`(Q G_1 Q^*)^{-1}` is unchanged** (Core, `def:landau-operators`(iv)). -/
theorem blockFormInverse_withAverages :
    blockFormInverse hG S (d.withAverages inN log) = blockFormInverse hG S d := by
  simp only [blockFormInverse, G1_withAverages hG h, Data.withAverages_U, Data.withAverages_inN,
    Data.withAverages_log, ← h.Qseq_eq, ← h.QseqStar_eq]

omit h [NeZero N] in
/-- The constant `𝖺` of the constraint forms does not depend on the averages. -/
theorem constraintMul_withAverages :
    constraintMul S (d.withAverages inN log) = constraintMul S d :=
  rfl

/-- **The operator `(Q G_1 Q^*)^{-1} - 𝖺` of the first term of `eq:unit-form` is unchanged.** -/
theorem blockOperator_withAverages :
    blockOperator hG S (d.withAverages inN log) = blockOperator hG S d := by
  rw [blockOperator, blockOperator, blockFormInverse_withAverages hG h,
    constraintMul_withAverages]

end PairConcrete

end CoreLean
