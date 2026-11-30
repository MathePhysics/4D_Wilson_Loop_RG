/-
`thm:propagators`(iii) for the operators of a sequence with the smallness of the averaged configurations required
only where the averages are read: the value of `Q'_j(U)λ` at a point depends on `λ` through the chain of block
averages below it, and the covariance of a block average needs the exponents of the transports at its centre to be
small (`blockAvg_gauge`). `QGood U j y` is this condition on the cone of points below `y`; `Qpcomp_gauge_at` is the
covariance of `Q'_j` at `y` under it, and the operators `Q'`, `Q'^*`, `Δ'_𝖺`, `G'`, `Q'G'²Q'^*`, its compressed
inverse, `P`, `R` are covariant when `QGood` holds at the points of `𝐁` (`*_gauge_loc`).
-/
import CoreLean.SFCovariance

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

set_option maxHeartbeats 1600000 in
/-- **The covariance of `Q'_j` at a point**: `Q'_j(U^u)Ad_uλ(y) = Ad_{u(L^jy)}Q'_j(U)λ(y)` under the cone condition
at `y`. -/
theorem Qpcomp_gauge_at (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (lam : Form0 N (nn h m k 0)) :
    ∀ j, j ≤ k → ∀ y, QGood h m k U j y →
      SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
          (fun z => Ad (u z) (lam z)) y =
        Ad (u (ups h m k j y)) (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam y) := by
  intro j
  induction j with
  | zero => intro _ y _; rfl
  | succ j ih =>
      intro hj y hg
      obtain ⟨hY, hrest⟩ := hg
      rw [SequenceOperators.Qpcomp_succ, SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply, Mpow_gauge h m k U u j (by omega)]
      have hloc : blockAvg ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
          (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
            (fun z => Ad (u z) (lam z))) (up h m k j y) h =
          blockAvg ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j))
            (fun z => Ad ((u ∘ ups h m k j) z)
              (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam z))
            (up h m k j y) h := by
        unfold blockAvg
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih (by omega) _ (hrest x)]
        rfl
      rw [hloc]
      have hb := blockAvg_gauge (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (u ∘ ups h m k j)
        (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam) (up h m k j y) h
        (fun X => hu _ X) hY
      exact hb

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
      fun x => Ad (u x) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ x) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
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
    funext fun y => Qpseq_gauge_loc S U u hu hY lam0 y
  rw [hQ]
  simp only [SequenceIndex.pairB, CriticalConcrete.pairF]
  rw [wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairB, ← SequenceOperators.QpseqStar_spec]
  simp only [SequenceOperators.pairForm0]
  rw [wpair_Ad]




/-- **The covariance of the constraint operator** `Q'^*𝖺Q'`. -/
theorem constraintOp0_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa
        (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U aa lam x) := by
  simp only [SequenceOperators.constraintOp0, LinearMap.comp_apply]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun z => Ad (u z) (lam z)) =
      fun y => Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam y) :=
    funext fun y => Qpseq_gauge_loc S U u hu hY lam y
  rw [hQ]
  have hW : ∀ (w : SequenceIndex.BPt S → ℂ) (q : SequenceIndex.BPt S → Mat),
      ConcretePairing.mulW w (fun y => Ad (uB S u y) (q y)) = fun y => Ad (uB S u y) (ConcretePairing.mulW w q y) :=
    fun w q => by funext y; simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, QpseqStar_gauge_loc S U u hu hY]


/-- **The covariance of `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`**. -/
theorem DeltaP_gauge_loc (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) :
    SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa * AdL0 S u =
      AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa := by
  refine LinearMap.ext fun lam => ?_
  simp only [Module.End.mul_apply, SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply, AdL0_apply]
  rw [constraintOp0_gauge_loc S U u hu hY aa lam, SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  have h1 := D0_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u lam
  have h2 := Ds1_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u (D0 (((SequenceAverages.a0 S : ℝ) : ℂ)) U lam)
  rw [show (fun z => Ad (u z) (lam z)) = AdF0 u lam from rfl, h1, h2]
  funext x
  simp only [AdF0, Pi.add_apply, Ad_add]


/-- **`thm:propagators`(iii) for `G'`**: for a gauge transformation `u` with values in `G^c`, bounded on `Ad`, and
the exponents of the transports of the averaged configurations of `U` small, `G'(U^u)Ad_u = Ad_uG'(U)`. -/
theorem Gp_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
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
  have h := cinv_conj (SequenceOperators.piF0 hG ΩD)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa)
    (AdL0 S u) (AdL0 S (fun x => (u x)⁻¹)) (AdL0_mul_inv S u) (AdL0_inv_mul S u) hPA (DeltaP_gauge_loc S U u hu hY aa) lam
  exact h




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
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) := by
  refine LinearMap.ext fun μ => ?_
  simp only [Module.End.mul_apply, CompressedInverse.Mop, LinearMap.comp_apply, AdLB_apply]
  rw [QpseqStar_gauge_loc S U u hu hY, Gp_gauge_loc S hG U u huG hu hY, Gp_gauge_loc S hG U u huG hu hY]
  funext y
  exact Qpseq_gauge_loc S U u hu hY _ y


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
  cinv_conj (SequenceOperators.piFun hG (SequenceIndex.BPt S)) _ _ (AdLB S u) (AdLB S (fun x => (u x)⁻¹))
    (AdLB_mul_inv S u) (AdLB_inv_mul S u) (piFun_AdLB S hG u huG) (Mop_gauge_loc S hG U u huG hu hY aa ΩD) μ


/-- **`thm:propagators`(iii) for `P`**: `P(U^u)Ad_u = Ad_uP(U)`. -/
theorem Ps_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [SequenceOperators.Ps, CompressedInverse.Xop_apply]
  rw [Gp_gauge_loc S hG U u huG hu hY]
  have hQ : SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
      (fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x)) =
      fun y => Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam) y) :=
    funext fun y => Qpseq_gauge_loc S U u hu hY _ y
  rw [hQ, blockInv_gauge_loc S hG U u huG hu hY aa ΩD, QpseqStar_gauge_loc S U u hu hY, Gp_gauge_loc S hG U u huG hu hY]


/-- **`thm:propagators`(iii) for `R = Π₀ - P`**. -/
theorem Rs_gauge_loc [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : SequenceIndex.BPt S, QGood (SequenceAverages.hS S) S.mT S.k U y.1.1
      (SequenceAverages.crd S y.1.1 y.1.2))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) := by
  simp only [SequenceOperators.Rs, CompressedInverse.Rop, LinearMap.sub_apply]
  have hP := Ps_gauge_loc S hG U u huG hu hY aa ΩD lam
  simp only [SequenceOperators.Ps] at hP
  rw [hP]
  funext x
  simp only [Pi.sub_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Ad_sub]
  by_cases hx : x ∈ ΩD
  · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
  · simp only [Set.indicator_of_notMem hx]
    have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
    rw [this]



end SFCov
end CoreLean

end
