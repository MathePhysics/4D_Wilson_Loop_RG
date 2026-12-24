module

public import CoreLean.GV2
public import CoreLean.SBW36
public import CoreLean.SBW38

@[expose] public section

/-! # `lem:g-walks`: `ρ₁` at a configuration with the frame data, and its (W2)

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration with the clipped frame of the
local sequence, the unit of the local operator, the commutation of `π` and the kernel bound of `C_□`: the block bound
`(K_l, 4, (7/16)δ_sf,0)` of `X_□` (`Xl_BB`), the sums at the rate `θ_C/8` in the blocks of the local sequence
(`block_sum_of_rate_le'`, from `r₁(1, θ_C/8) ≤ L^e`), and `rho1X_BB` with `δ = θ_C` give the block bound
`(rho1Const, 0, θ_C/4)` of `ρ₁` in `□̃⁴`. `ρ₁` reads `𝐔` on `□̃⁵` (`localOp_loc`, `localInv_loc`), is analytic along the
moves (`X_analyticAt`, `localInv_analyticAt`) and covariant (`X_gauge`, `localInv_gauge`, `chi_gauge`, `hmulL_gauge`).
* `gwRho1_HB_frame`, `gwRho1_loc`, `gwRho1_analyticAt`, `gwRho1_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc SFAnalytic

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

open scoped Classical in
/-- **The block bound of `ρ₁` in `□̃⁴`**, `(rho1Const, 0, θ_C/4)`, at a configuration with the clipped frame of the
local sequence, the unit of its operator, the commutation of `π`, and the kernel bound of `C_□`. -/
theorem gwRho1_HB_frame (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {α : ℝ}
    (hlRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hεT : 4 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ thetaC S N / 8)
    (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ f, piF0 hG Set.univ (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) f) =
      DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (piF0 hG Set.univ f))
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        KcC S N * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(thetaC S N * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwRho1 hG hM hR hme heM hD U q) (enl q 4)
      (rho1Const S N) 0 (thetaC S N / 4) := by
  have hqt := inD_of_inDdir S hM hR hD hq
  have hX := Xl_BB hG hM hR hme heM hD U q hq hlRM hframe hK hWT hcommT
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hX
  have hθ := thetaC_pos S N
  have hη : 0 < dirichletBlockRate S N := div_pos hθ (by norm_num)
  have hm : (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
      (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
    change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
    rw [← pow_add]
    congr 1
    omega
  have hTRM : ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toContSeq).r1 1 (dirichletBlockRate S N) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
    rw [hm, r1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM]
    exact hlRM
  have hεT' : 4 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) ≤ thetaC S N / 8 := by
    rw [hm, L_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM]
    exact hεT
  have hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(thetaC S N / 8 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤
          (S.toContSeq).c1 1 (dirichletBlockRate S N) := fun y =>
    (CoreLean.WalkLocal.block_sum_of_rate_le (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hη (le_of_eq rfl) hTRM y).trans_eq
      (c1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM _ _)
  have hδq : thetaC S N / 2 ≤ 7 / 16 * dsf0 S := by
    have h1 : thetaC S N ≤ 1 / 64 * dsf0 S := by unfold thetaC; exact min_le_left _ _
    have h2 := dsf0_pos S
    linarith
  have hBB := rho1X_BB hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U
    (blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
    (KcC_nonneg S N) (xlConst_nonneg S N) hθ.le le_rfl hδq hloc
    (by rw [show ((2 : ℤ) + 2) = 4 by norm_num]; exact hX) hεT' hsumT
  exact gwRho1_HB_of_BB hG hM hR hme heM hD U hq (rho1Const_nonneg S N) hBB

/-- **`ρ₁` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwRho1_loc {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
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
    gwRho1 hG hM hR hme heM hD U q = gwRho1 hG hM hR hme heM hD U' q := by
  unfold gwRho1
  rw [localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU, localOp_loc hme heM hD hG hq he hRMT hnT U U' hUU]

/-- **`ρ₁` is analytic along the moves.** -/
theorem gwRho1_analyticAt {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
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
    AnalyticAt ℂ (fun v' => gwRho1 hG hM hR hme heM hD (Quad.move U v').U q f) v := by
  have hC := localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM (hmulL (inC hM hR (q := q)) f)
  have hX : AnalyticAt ℂ (fun v' => eclm (blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q)) v :=
    eclm_analyticAt (X_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM)
  have e : ∀ v', gwRho1 hG hM hR hme heM hD (Quad.move U v').U q f =
      chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q
        (hmulL (fun z => 1 - chiC hM hR (q := q) z)
          (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q (hmulL (inC hM hR (q := q)) f)))) :=
    fun v' => rfl
  simp only [e]
  exact linear_analyticAt _ (clm_apply_analyticAt hX (linear_analyticAt _ hC))

include hme heM in
/-- **`ρ₁` is covariant** under the cone conditions near `□` at both configurations. -/
theorem gwRho1_gauge {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwRho1 hG hM hR hme heM hD (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwRho1 hG hM hR hme heM hD U q f x) := by
  have hX := X_gauge hme heM hD hG hq he hmM U u huG hQU hQV
  have hC := localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV
  have e : ∀ V g, gwRho1 hG hM hR hme heM hD V q g =
      chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG V q
        (hmulL (fun z => 1 - chiC hM hR (q := q) z)
          (blockDirichletLocalInv hM hR hme heM hD hG V q (hmulL (inC hM hR (q := q)) g)))) := fun V g => rfl
  rw [e, e, hmulL_gauge, hC, hmulL_gauge, hX, chi_gauge]

end WalkFamilies
end CoreLean

end
