module

public import CoreLean.GB2
public import CoreLean.SupW9

@[expose] public section

/-! # `lem:g-walks`: (W2) of `ℬ_{□,κ}`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms are local, holomorphic and covariant at
the admissible pairs. `ℬ_{□,κ} = 𝒜_{□,κ}·χC_□χQ'`. For `χC_□χQ'`: `χQ'f` reads only the sources on the blocks of the
points of `□` (`inC_Qd_blkI`), so the averages enter only at points of `□ ⊆ □̃⁴`, whose blocks lie in `□̃⁵` (`ball_enl5`)
and where the cone condition holds (`qgood_pts_of_cone`): `Q'` is local, holomorphic and covariant there
(`Qd_congr_near`, `Qpseq_analyticAt_cone`, `Qd_cov_near`); `C_□` by `localInv_loc`, `localInv_analyticAt`,
`localInv_gauge`; `χ` is a multiplication. The product with `𝒜_{□,κ}` (`gwA_loc`, `gwA_analyticAt`, `gwA_gauge`) follows.
* `inC_Qd_eq`, `gwCQ_loc`, `gwCQ_analyticAt`, `gwCQ_gauge`, `gwB_loc`, `gwB_analyticAt`, `gwB_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

open scoped Classical in
/-- The sources restricted to the blocks of the points of `□` vanish on the blocks of the other points. -/
lemma blkI_van {q : Cube S hM hR} (f : Fine → Mat) (y : Bp S) (hy : ¬ inC hM hR (q := q) y.1 ≠ 0) :
    ∀ x ∈ blockOf y, hmul (blkI S (inF hM hR (q := q))) f x = 0 := by
  intro x hx
  have h1 := blkI_of_mem (inF hM hR (q := q)) (y := y) hx
  have h2 : y ∉ inF hM hR (q := q) := fun h => hy (Finset.mem_filter.1 h).2
  change ((blkI S (inF hM hR (q := q)) x : ℝ) : ℂ) • f x = 0
  rw [h1, if_neg h2]; simp

open scoped Classical in
/-- **`χQ'` reads the configuration on the bonds of `□̃⁵`.** -/
lemma inC_Qd_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) (f : Fine → Mat) :
    hmulL (inC hM hR (q := q)) (Qd S U f) = hmulL (inC hM hR (q := q)) (Qd S U' f) := by
  show hmul (inC hM hR (q := q)) (Qd S U f) = hmul (inC hM hR (q := q)) (Qd S U' f)
  rw [← inC_Qd_blkI hM hR U f, ← inC_Qd_blkI hM hR U' f]
  congr 1
  exact Qd_congr_near hnn _ (X := {z | inC hM hR (q := q) z ≠ 0}) hUU (fun y hy => blkI_van f y hy)
    (fun y _ hyX z hz => ball_enl5 hD hq (inC_mem_enl4 hyX) z hz)

/-- **`χC_□χQ'` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwCQ_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwCQ hme heM hD hG U q = gwCQ hme heM hD hG U' q := by
  refine LinearMap.ext fun f => ?_
  show hmulL (inC hM hR (q := q)) (blockDirichletLocalInv hM hR hme heM hD hG U q
      (hmulL (inC hM hR (q := q)) (Qd S U f))) =
    hmulL (inC hM hR (q := q)) (blockDirichletLocalInv hM hR hme heM hD hG U' q
      (hmulL (inC hM hR (q := q)) (Qd S U' f)))
  rw [localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU, inC_Qd_eq hD hq hnn U U' hUU f]

open scoped Classical in
/-- **`χQ'f` is analytic along the moves** under the cone conditions near `□`. -/
lemma inC_Qd_analyticAt {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U) (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => hmulL (inC hM hR (q := q)) (Qd S (Quad.move U v').U f)) v := by
  refine SFBounds.pi_analyticAt fun y => ?_
  change AnalyticAt ℂ (fun v' => ((inC hM hR (q := q) y : ℝ) : ℂ) • Qd S (Quad.move U v').U f y) v
  by_cases h0 : inC hM hR (q := q) y = 0
  · simp only [h0]
    simp only [Complex.ofReal_zero, zero_smul]
    exact analyticAt_const
  · refine AnalyticAt.fun_const_smul ?_
    by_cases hy : y ∈ detB S.toDomSeq
    · have e : ∀ v', Qd S (Quad.move U v').U f y =
          SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (Quad.move U v').U f
            (SFBounds.toBP S y hy) := fun v' => dif_pos hy
      simp only [e]
      have hQ := qgood_pts_of_cone hD hq hQG hy (inC_mem_enl4 h0)
      exact SFCov.Qpseq_analyticAt_cone S (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
        (fun l _ => hnn l) (fun _ => f) (fun z => analyticAt_const) _ 0 hQ
    · have e : ∀ v', Qd S (Quad.move U v').U f y = 0 := fun v' => Qd_off _ _ hy
      simp only [e]
      exact analyticAt_const

/-- **`χC_□χQ'` is analytic along the moves.** -/
lemma gwCQ_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwCQ hme heM hD hG (Quad.move U v').U q f) v := by
  have hg := inC_Qd_analyticAt hD hq hnn U v hQG f
  have hC : AnalyticAt ℂ (fun v' => eclm (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q)) v :=
    eclm_analyticAt (localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM)
  exact linear_analyticAt (hmulL (inC hM hR (q := q))) (clm_apply_analyticAt hC hg)

open scoped Classical in
include hme heM in
/-- **`χC_□χQ'` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwCQ_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwCQ hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwCQ hme heM hD hG U q f x) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hQ : hmulL (inC hM hR (q := q)) (Qd S (U.gauge u) (fun x => Ad (u x) (f x))) =
      fun x => Ad (u x) (hmulL (inC hM hR (q := q)) (Qd S U f) x) := by
    have e1 : hmul (blkI S (inF hM hR (q := q))) (fun x => Ad (u x) (f x)) =
        fun x => Ad (u x) (hmul (blkI S (inF hM hR (q := q))) f x) := hmulL_gauge _ u f
    have hcov := Qd_cov_near hnn U u (hmul (blkI S (inF hM hR (q := q))) f)
      (X := {z | inC hM hR (q := q) z ≠ 0}) (fun y hy => blkI_van f y hy)
      (fun y hy hyX => qgood_pts_of_cone hD hq hQU hy (inC_mem_enl4 hyX))
      (fun y hy hyX => qgood_pts_of_cone hD hq hQV hy (inC_mem_enl4 hyX))
    show hmul (inC hM hR (q := q)) (Qd S (U.gauge u) (fun x => Ad (u x) (f x))) =
      fun x => Ad (u x) (hmul (inC hM hR (q := q)) (Qd S U f) x)
    rw [← inC_Qd_blkI hM hR (U.gauge u), e1, hcov, ← inC_Qd_blkI hM hR U f]
    exact hmulL_gauge _ u _
  show hmulL (inC hM hR (q := q)) (blockDirichletLocalInv hM hR hme heM hD hG (U.gauge u) q
      (hmulL (inC hM hR (q := q)) (Qd S (U.gauge u) (fun x => Ad (u x) (f x))))) = _
  rw [hQ, localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV]
  exact hmulL_gauge _ u _

/-- **`ℬ_{□,κ}` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwB_loc {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwB hme heM hD hG κ U hq = gwB hme heM hD hG κ U' hq := by
  unfold gwB
  rw [gwA_loc hme heM hD hG κ hq he hnn hRMT hnT U U' hUU, gwCQ_loc hme heM hD hG hq he hnn hRMT hnT U U' hUU]

/-- **`ℬ_{□,κ}` is analytic along the moves.** -/
theorem gwB_analyticAt {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwB hme heM hD hG κ (Quad.move U v').U hq f) v := by
  have hA : AnalyticAt ℂ (fun v' => eclm (gwA hme heM hD hG κ (Quad.move U v').U hq)) v :=
    eclm_analyticAt (gwA_analyticAt hme heM hD hG κ hq he hmM hnn U v hQG hK)
  have hC := gwCQ_analyticAt hme heM hD hG hq he hmM hnn U v hQG hKF hKM f
  have e : (fun v' => gwB hme heM hD hG κ (Quad.move U v').U hq f) = fun v' =>
      eclm (gwA hme heM hD hG κ (Quad.move U v').U hq) (gwCQ hme heM hD hG (Quad.move U v').U q f) := by
    funext v'
    rfl
  rw [e]
  exact clm_apply_analyticAt hA hC

/-- **`ℬ_{□,κ}` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwB_gauge {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwB hme heM hD hG κ (U.gauge u) hq (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwB hme heM hD hG κ U hq f x) := by
  show gwA hme heM hD hG κ (U.gauge u) hq (gwCQ hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x))) = _
  rw [gwCQ_gauge hme heM hD hG hq he hnn U u huG hQU hQV f]
  exact gwA_gauge hme heM hD hG κ hq he hmM hnn U u huG hQU hQV _

end WalkFamilies
end CoreLean

end
