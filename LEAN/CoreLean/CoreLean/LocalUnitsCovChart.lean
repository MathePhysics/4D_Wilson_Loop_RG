module

public import CoreLean.LocalUnitsCovOps
public import CoreLean.SFDirichletCov

@[expose] public section

/-! # `thm:propagators`(iii) with the cone conditions at both configurations

The covariance lemmas `*_gauge_loc` (`SFCovarianceLoc`) assume `‖Ad_{u(x)}‖ ≤ 2` at every site to carry the cone
conditions from `U` to `U^u`. For the walk families (W2) the gauge transformation is any `G^c`-valued `u` mapping an
admissible pair to an admissible pair, and the cone conditions hold at both configurations. Here the same chain with
the chart lemmas (`Qpseq_gauge_chart`) in place of `Qpseq_gauge_loc`: `QpseqStar_gauge_chart`,
`constraintOp0_gauge_chart`, `DeltaP_gauge_chart`, `Gp_gauge_chart`, `Mop_gauge_chart`. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFCov

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (S : Lattices.SeqDom)

/-- The cone conditions of `Q'` at both configurations, at every point of `𝐁`. -/
def ChartBoth (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN) : Prop :=
  ∀ y : SequenceIndex.BPt S, QChart (SequenceAverages.hS S) S.mT S.k U y.1.1 (SequenceAverages.crd S y.1.1 y.1.2) ∧
    QChart (SequenceAverages.hS S) S.mT S.k (U.gauge u) y.1.1 (SequenceAverages.crd S y.1.1 y.1.2)

/-- **The covariance of `Q'^*`** with the cone conditions at both configurations. -/
theorem QpseqStar_gauge_chart (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hYc : ChartBoth S U u) (μ : SequenceIndex.BPt S → Mat) :
    SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
        (fun y => Ad (uB S u y) (μ y)) =
      fun x => Ad (u x) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ x) := by
  have hnd := SequenceOperators.pairForm0_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun lam => ?_
  set lam0 : Form0 N (SequenceAverages.N0 S) := fun x => Ad (u x)⁻¹ (lam x)
  have hlam : lam = fun x => Ad (u x) (lam0 x) := by
    funext x; simp only [lam0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceOperators.QpseqStar_spec, hlam]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun x => Ad (u x) (lam0 x)) =
      fun y => Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam0 y) :=
    funext fun y => Qpseq_gauge_chart S U u lam0 y (hYc y).1 (hYc y).2
  rw [hQ]
  simp only [SequenceIndex.pairB, CriticalConcrete.pairF]
  rw [wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairB, ← SequenceOperators.QpseqStar_spec]
  simp only [SequenceOperators.pairForm0]
  rw [wpair_Ad]

/-- **The covariance of `Q'^*𝖺Q'`** with the cone conditions at both configurations. -/
theorem constraintOp0_gauge_chart (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hYc : ChartBoth S U u) (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa
        (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U aa lam x) := by
  simp only [SequenceOperators.constraintOp0, LinearMap.comp_apply]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun z => Ad (u z) (lam z)) =
      fun y => Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam y) :=
    funext fun y => Qpseq_gauge_chart S U u lam y (hYc y).1 (hYc y).2
  rw [hQ]
  have hW : ∀ (w : SequenceIndex.BPt S → ℂ) (q : SequenceIndex.BPt S → Mat),
      ConcretePairing.mulW w (fun y => Ad (uB S u y) (q y)) = fun y => Ad (uB S u y) (ConcretePairing.mulW w q y) :=
    fun w q => by funext y; simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, QpseqStar_gauge_chart S U u hYc]

/-- **The covariance of `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`** with the cone conditions at both configurations. -/
theorem DeltaP_gauge_chart (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hYc : ChartBoth S U u) (aa : ℝ) :
    SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa * AdL0 S u =
      AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa := by
  refine LinearMap.ext fun lam => ?_
  simp only [Module.End.mul_apply, SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply, AdL0_apply]
  rw [constraintOp0_gauge_chart S U u hYc aa lam, SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  have h1 := D0_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u lam
  have h2 := Ds1_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u (D0 (((SequenceAverages.a0 S : ℝ) : ℂ)) U lam)
  rw [show (fun z => Ad (u z) (lam z)) = AdF0 u lam from rfl, h1, h2]
  funext x
  simp only [AdF0, Pi.add_apply, Ad_add]

/-- **`thm:propagators`(iii) for `G'`** with the cone conditions at both configurations. -/
theorem Gp_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  have hPA : SequenceOperators.piF0 hG ΩD * AdL0 S u = AdL0 S u * SequenceOperators.piF0 hG ΩD := by
    refine LinearMap.ext fun l => ?_
    funext x
    simp only [Module.End.mul_apply, AdL0_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx : x ∈ ΩD
    · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
    · simp only [Set.indicator_of_notMem hx]
      have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
      rw [this]
  exact cinv_conj (SequenceOperators.piF0 hG ΩD)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa)
    (AdL0 S u) (AdL0 S (fun x => (u x)⁻¹)) (AdL0_mul_inv S u) (AdL0_inv_mul S u) hPA
    (DeltaP_gauge_chart S U u hYc aa) lam

/-- **The covariance of `Q'G'²Q'^*`** with the cone conditions at both configurations. -/
theorem Mop_gauge_chart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : ChartBoth S U u)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)) * AdLB S u =
      AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) := by
  refine LinearMap.ext fun μ => ?_
  simp only [Module.End.mul_apply, CompressedInverse.Mop, LinearMap.comp_apply, AdLB_apply]
  rw [QpseqStar_gauge_chart S U u hYc, Gp_gauge_chart S hG U u huG hYc, Gp_gauge_chart S hG U u huG hYc]
  funext y
  exact Qpseq_gauge_chart S U u _ y (hYc y).1 (hYc y).2

end SFCov
end CoreLean

end
