/-
`thm:propagators`(iii) for the operators of a sequence with the smallness of the averaged configurations required
only where the averages are read: the value of `Q'_j(U)λ` at a point depends on `λ` through the chain of block
averages below it, and the covariance of a block average needs the exponents of the transports at its centre to be
small (`blockAvg_gauge`). `QGood U j y` is this condition on the cone of points below `y`; `Qpcomp_gauge_at` is the
covariance of `Q'_j` at `y` under it, and the operators `Q'`, `Q'^*`, `Δ'_𝖺`, `G'`, `Q'G'²Q'^*`, its compressed
inverse, `P`, `R` are covariant when `QGood` holds at the points of `𝐁` (`*_gauge_loc`).
-/
module

public import CoreLean.SFCovariance

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFCov

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The cone condition**: the exponents of the transports of `M^l(U)` are small at the centres of the block
averages below `y` (`y` at the level `j`). -/
def QGood (h m k : ℕ) (U : Config N (nn h m k 0)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => (∀ x i, ‖expsG (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h x i‖ ≤
      1 / 1024) ∧ ∀ x : Pts h, QGood h m k U j (ofs (up h m k j y) (offP h x))

/-- **The covariance of `Q'_j` at a point, for any averages and any cone condition**:
`Q'_j(U^u)Ad_uλ(y) = Ad_{u(L^jy)}Q'_j(U)λ(y)` for every point `y` at which a predicate `C` holds which, at a point
of the level `j + 1`, gives the smallness of the exponents of the transports of `M^j(U)` at its centre and itself at
the points of its block, when the averaged configurations are covariant (`hM`, `Mpow_gauge` for `inN = True`,
`log = LogM`). -/
theorem Qpcomp_gauge_at_of (h m k : ℕ) {inN : GLN → Prop} {log : GLN → Mat} (U : Config N (nn h m k 0))
    (u : Site (nn h m k 0) → GLN) (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hM : ∀ j, j < k → Mpow h m k inN log (U.gauge u) j = (Mpow h m k inN log U j).gauge (u ∘ ups h m k j))
    (C : ∀ j, Site (nn h m k j) → Prop)
    (hC : ∀ j y, C (j + 1) y → (∀ x i, ‖expsG (Mpow h m k inN log U j) (up h m k j y) h x i‖ ≤ 1 / 1024) ∧
      ∀ x : Pts h, C j (ofs (up h m k j y) (offP h x)))
    (lam : Form0 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ y, C j y →
      SequenceOperators.Qpcomp h m k inN log (U.gauge u) j (fun z => Ad (u z) (lam z)) y =
        Ad (u (ups h m k j y)) (SequenceOperators.Qpcomp h m k inN log U j lam y) := by
  intro j
  induction j with
  | zero => intro _ y _; rfl
  | succ j ih =>
      intro hj y hg
      obtain ⟨hY, hrest⟩ := hC j y hg
      rw [SequenceOperators.Qpcomp_succ, SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply, hM j (by omega)]
      have hloc : blockAvg ((Mpow h m k inN log U j).gauge (u ∘ ups h m k j))
          (SequenceOperators.Qpcomp h m k inN log (U.gauge u) j (fun z => Ad (u z) (lam z))) (up h m k j y) h =
          blockAvg ((Mpow h m k inN log U j).gauge (u ∘ ups h m k j))
            (fun z => Ad ((u ∘ ups h m k j) z) (SequenceOperators.Qpcomp h m k inN log U j lam z))
            (up h m k j y) h := by
        unfold blockAvg
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih (by omega) _ (hrest x)]
        rfl
      rw [hloc]
      exact blockAvg_gauge (Mpow h m k inN log U j) (u ∘ ups h m k j)
        (SequenceOperators.Qpcomp h m k inN log U j lam) (up h m k j y) h (fun X => hu _ X) hY

/-- **The covariance of `Q'_j` at a point**: `Q'_j(U^u)Ad_uλ(y) = Ad_{u(L^jy)}Q'_j(U)λ(y)` under the cone condition
at `y`. -/
theorem Qpcomp_gauge_at (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (lam : Form0 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ y, QGood h m k U j y →
      SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
          (fun z => Ad (u z) (lam z)) y =
        Ad (u (ups h m k j y)) (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam y) :=
  Qpcomp_gauge_at_of h m k U u hu (fun j hj => Mpow_gauge h m k U u j hj.le) (QGood h m k U)
    (fun _ _ hg => hg) lam

variable (S : Lattices.SeqDom)

/-- **The covariance of `Q'` under the cone condition at the points of `𝐁`**. -/
theorem Qpseq_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (lam : Form0 N (SequenceAverages.N0 S)) (y : SequenceIndex.BPt S) :
    SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam y) := by
  rw [SequenceOperators.Qpseq_apply, SequenceOperators.Qpseq_apply,
    Qpcomp_gauge_at (SequenceAverages.hS S) S.mT S.k U u hu lam y.1.1 y.2.1 _ (hY y)]
  rfl

/-- **The covariance of `Q'^*`**: `Q'^*(U^u)Ad_{u_𝐁}μ = Ad_uQ'^*(U)μ`, by the invariance of the pairings and the
characterisation of the transpose. -/
theorem QpseqStar_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (μ : SequenceIndex.BPt S → Mat) :
    SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
        (fun y => Ad (uB S u y) (μ y)) =
      fun x => Ad (u x) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ x) :=
  QpseqStar_gauge_of S (Qpseq_gauge_loc S U u hu hY) μ

/-- **The covariance of the constraint operator** `Q'^*𝖺Q'`. -/
theorem constraintOp0_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa
        (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U aa lam x) :=
  constraintOp0_gauge_of S (Qpseq_gauge_loc S U u hu hY) aa lam

/-- **The covariance of `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`**. -/
theorem DeltaP_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) :
    SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa * AdL0 S u =
      AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa :=
  DeltaP_gauge_of S (Qpseq_gauge_loc S U u hu hY) aa

/-- **`thm:propagators`(iii) for `G'`**: for a gauge transformation `u` with values in `G^c`, bounded on `Ad`, and
the exponents of the transports of the averaged configurations of `U` small, `G'(U^u)Ad_u = Ad_uG'(U)`. -/
theorem Gp_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Gp_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge_loc S U u hu hY) aa ΩD lam

/-- **The covariance of `Q'G'²Q'^*`**. -/
theorem Mop_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)) * AdLB S u =
      AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) :=
  Mop_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge_loc S U u hu hY) aa ΩD

/-- **`thm:propagators`(iii), the block inverse**: the kernel of `(Q'G'²Q'^*)^{-1}` is conjugated by the values of `u`
at the points of `𝐁`. -/
theorem blockInv_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (μ : SequenceIndex.BPt S → Mat) :
    CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)))
        (fun y => Ad (uB S u y) (μ y)) =
      fun y => Ad (uB S u y) (CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U)) μ y) :=
  blockInv_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge_loc S U u hu hY) aa ΩD μ

/-- **`thm:propagators`(iii) for `P`**: `P(U^u)Ad_u = Ad_uP(U)`. -/
theorem Ps_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Ps_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge_loc S U u hu hY) aa ΩD lam

/-- **`thm:propagators`(iii) for `R = Π₀ - P`**. -/
theorem Rs_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Rs_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge_loc S U u hu hY) aa ΩD lam

end SFCov
end CoreLean

end
