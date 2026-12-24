module

public import CoreLean.WalkBlockDirichletSeries
public import CoreLean.WalkBlockDirichletComm
public import CoreLean.WalkProjDiffBB

@[expose] public section

/-! A resolvent identity for the retained block inverses near a cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)

private theorem chiq_idem (q : (WalkBridge.toScales S hM hR).Idx) :
    (chiq hM hR q : Op) * chiq hM hR q = chiq hM hR q := by
  classical
  refine LinearMap.ext fun f => funext fun x => ?_
  change (chiC hM hR (q := q) x : ℂ) • ((chiC hM hR (q := q) x : ℂ) • f x) =
    (chiC hM hR (q := q) x : ℂ) • f x
  unfold chiC
  split_ifs <;> simp

-- Both data inverses act on the common fine sites.
/-- Between two near-cube cutoffs, the difference of the block inverses
equals the global inverse applied to three defects of the local inverse.
The defects isolate the two far terms and the mixed scalar discrepancy. -/
theorem block_inverse_clip_difference (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let Xl : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
    let χ : Op := chiq hM hR q
    IsUnit (ckern (piB S hG D)
      (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dl)
      (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    χ * (C - Cl) * χ * E =
      -(χ * C * (-(χ * Xl * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cl * χ * E) := by
  classical
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let E := blockSiteCorner hG S D
  let El : Op := blockSiteCorner hG T Dl
  let X := blockSiteOp hG S D U
  let Xl : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let C := blockSiteInverse hG S D U
  let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
  let χ : Op := chiq hM hR q
  intro hK hKl
  have hχχ : χ * χ = χ := chiq_idem hM hR q
  have hE : E * E = E := blockSiteCorner_idem hG S D
  have hχE : χ * El = χ * E := block_chiq_corner hM hR hme heM hD hG q hq
  have hEχ : E * χ = χ * E := blockSiteCorner_hmul hG S D (chiC hM hR (q := q))
  have hElχ : El * χ = χ * El := blockSiteCorner_hmul hG T Dl (chiC (S := S) hM hR (q := q))
  have hCX : C * X = E := blockSiteInverse_op hG S D U hK
  have hXl : Xl = blockSiteOp hG T Dl U := by
    dsimp only [Xl, blockDirichletLocalOp]
    exact dite_eq_left hq
  have hCl : Cl = blockSiteInverse hG T Dl U := by
    dsimp only [Cl, blockDirichletLocalInv]
    exact dite_eq_left hq
  have hXlCl : Xl * Cl = El := by
    rw [hXl, hCl]
    exact blockSiteOp_inverse hG T Dl U hKl
  have hElCl : El * Cl = Cl := by rw [hCl]; exact blockSiteCorner_inverse hG T Dl U
  have hmid : χ * Y * χ = χ * Xl * χ := block_mixed_chi hM hR hme heM hD hG U q hq
  -- The identity is ring algebra in the relations above; it is carried out in a general ring.
  have key : ∀ {R : Type} [Ring R] (χ E El X Xl Y C Cl : R), χ * χ = χ → E * E = E →
      χ * El = χ * E → E * χ = χ * E → El * χ = χ * El → C * X = E → Xl * Cl = El →
      El * Cl = Cl → χ * Y * χ = χ * Xl * χ →
      χ * (C - Cl) * χ * E =
        -(χ * C * (-(χ * Xl * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cl * χ * E) := by
    intro R _ χ E El X Xl Y C Cl hχχ hE hχE hEχ hElχ hCX hXlCl hElCl hmid
    have hr : -(χ * Xl * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ =
        X * χ - χ * Xl := by
      calc
        _ = X * χ - χ * Xl + (χ * Xl * χ - χ * Y * χ) := by noncomm_ring
        _ = _ := by rw [hmid, sub_self, add_zero]
    have hleft : χ * E * χ * Cl = χ * Cl := by
      rw [← hχE]
      calc
        _ = (χ * χ) * (El * Cl) := by rw [mul_assoc χ El χ, hElχ]; noncomm_ring
        _ = _ := by rw [hχχ, hElCl]
    have hright : χ * El * χ * E = χ * E := by
      rw [hχE]
      calc
        _ = (χ * χ) * (E * E) := by rw [mul_assoc χ E χ, hEχ]; noncomm_ring
        _ = _ := by rw [hχχ, hE]
    rw [hr]
    have hs : χ * C * (X * χ - χ * Xl) * Cl * χ * E = χ * Cl * χ * E - χ * C * χ * E := by
      calc
        _ = χ * (C * X) * χ * Cl * χ * E - (χ * C) * (χ * (Xl * Cl) * χ * E) := by noncomm_ring
        _ = _ := by rw [hCX, hXlCl, hleft, hright]; noncomm_ring
    rw [hs]
    noncomm_ring
  exact key χ E El X Xl Y C Cl hχχ hE hχE hEχ hElχ hCX hXlCl hElCl hmid

-- The inner cutoff lies inside the domain of agreement of the data corners.
/-- The local inverse comparison with the inner cutoffs used in the
projection difference. -/
theorem block_inverse_clip_difference_inner (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let Xl : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    IsUnit (ckern (piB S hG D)
      (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dl)
      (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    J * (C - Cl) * J =
      -(J * C * (-(χ * Xl * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cl * J) := by
  classical
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let E := blockSiteCorner hG S D
  let El : Op := blockSiteCorner hG T Dl
  let X := blockSiteOp hG S D U
  let Xl : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let C := blockSiteInverse hG S D U
  let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
  let χ : Op := chiq hM hR q
  let ψ := inC hM hR (q := q)
  let J : Op := hmulL ψ
  let r := -(χ * Xl * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ
  intro hK hKl
  have hχJ : χ * J = J := by
    refine LinearMap.ext fun f => funext fun x => ?_
    change (chiC hM hR (q := q) x : ℂ) • ((ψ x : ℂ) • f x) = (ψ x : ℂ) • f x
    by_cases hx : ψ x = 0
    · simp [hx]
    · have hr := inC_near hM hR (q := q) x hx
      rw [show chiC hM hR (q := q) x = 1 from ite_eq_left hr, Complex.ofReal_one, one_smul]
  have hJχ : J * χ = J := by
    refine LinearMap.ext fun f => funext fun x => ?_
    have h := congrFun (LinearMap.congr_fun hχJ f) x
    change (chiC hM hR (q := q) x : ℂ) • ((ψ x : ℂ) • f x) = (ψ x : ℂ) • f x at h
    change (ψ x : ℂ) • ((chiC hM hR (q := q) x : ℂ) • f x) = (ψ x : ℂ) • f x
    exact (smul_comm _ _ _).trans h
  have hχE : χ * El = χ * E := block_chiq_corner hM hR hme heM hD hG q hq
  have hEχ : E * χ = χ * E := blockSiteCorner_hmul hG S D (chiC hM hR (q := q))
  have hEJ : E * J = J * E := blockSiteCorner_hmul hG S D ψ
  have hEl' : El * J = J * El := blockSiteCorner_hmul hG T Dl ψ
  have hElJ : El * J = E * J := by
    calc
      _ = (J * χ) * El := by rw [hEl', hJχ]
      _ = J * (χ * E) := by rw [mul_assoc, hχE]
      _ = _ := by rw [← mul_assoc, hJχ, hEJ]
  have hCJ : C * E * J = C * J := by rw [blockSiteInverse_corner hG S D U]
  have hClJ : Cl * E * J = Cl * J := by
    have hCl : Cl = blockSiteInverse hG T Dl U := by
      dsimp only [Cl, blockDirichletLocalInv]
      exact dite_eq_left hq
    have hfix : Cl * El = Cl := by
      rw [hCl]
      exact blockSiteInverse_corner hG T Dl U
    rw [mul_assoc Cl E J, ← hElJ, ← mul_assoc Cl El J, hfix]
  have hχEJ : χ * E * J = E * J := by rw [← hEχ, mul_assoc, hχJ]
  have he : χ * (C - Cl) * χ * E = -(χ * C * r * Cl * χ * E) :=
    block_inverse_clip_difference hM hR hme heM hD hG U q hq hK hKl
  -- The identity is ring algebra in the relations above; it is carried out in a general ring.
  have key : ∀ {R : Type} [Ring R] (J χ E C Cl r : R), J * χ = J → χ * E * J = E * J →
      C * E * J = C * J → Cl * E * J = Cl * J → χ * (C - Cl) * χ * E = -(χ * C * r * Cl * χ * E) →
      J * (C - Cl) * J = -(J * C * r * Cl * J) := by
    intro R _ J χ E C Cl r hJχ hχEJ hCJ hClJ he
    have hDJE : (C - Cl) * E * J = (C - Cl) * J := by simp only [sub_mul, hCJ, hClJ]
    calc
      _ = J * (χ * (C - Cl) * χ * E) * J := by
        symm
        calc
          _ = (J * χ) * (C - Cl) * (χ * E * J) := by noncomm_ring
          _ = J * ((C - Cl) * E * J) := by rw [hJχ, hχEJ]; noncomm_ring
          _ = _ := by rw [hDJE]; noncomm_ring
      _ = _ := by
        rw [he]
        calc
          _ = -((J * χ) * C * r * (Cl * (χ * E * J))) := by noncomm_ring
          _ = _ := by rw [hJχ, hχEJ, ← mul_assoc Cl E J, hClJ]; noncomm_ring
  change J * (C - Cl) * J = -(J * C * r * Cl * J)
  exact key J χ E C Cl r hJχ hχEJ hCJ hClJ he

open scoped Classical in
-- Evaluate the clipped inverse at the given determining point.
/-- Between the inner and outer cutoffs, the local inverse has its
order-minus-four kernel bound on the given sequence. Its output is
supported on the retained outer cutoff data. -/
theorem block_inverse_clip_near_bound_from_kernel (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
      BB (aB T) (dB T) (blockSiteInverse hG T Dl U) (nrmD T) (nrmD T)
        Finset.univ Finset.univ K (-4) θ) :
    let D := S.ef ⁻¹' ΩD
    let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
    BB (aB S) (dB S) (χ * Cl * J : Op) (nrmD S) (nrmD S) I
      (Finset.univ.filter (fun y : Bp S => inC hM hR (q := q) y.1 ≠ 0))
      K (-4) θ := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let Cl : Op := blockSiteInverse hG T Dl U
  let χ : Op := chiq hM hR q
  let ψ := inC hM hR (q := q)
  let J : Op := hmulL ψ
  let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
  have hCl : blockDirichletLocalInv hM hR hme heM hD hG U q = Cl := by
    dsimp only [blockDirichletLocalInv]
    exact dite_eq_left hq
  rw [hCl]
  have hT := BB_pre_hmul T (ψ := ψ) (inC_abs hM hR) hK hkernel
  have hS := BB_given_of_local hM hR hqt hme heM
    (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) hK hθ hT
  change BB (aB S) (dB S) (χ * Cl * J : Op) (nrmD S) (nrmD S) I
    (Finset.univ.filter (fun y : Bp S => ψ y.1 ≠ 0))
    K (-4) θ
  intro f y
  refine ⟨fun hy => ?_, fun hy => (hS f y).2 ?_⟩
  · by_cases hyχ : chiC hM hR (q := q) y.1 = 0
    · change ‖(chiC hM hR (q := q) y.1 : ℂ) • Cl (J f) y.1‖ = 0
      simp [hyχ]
    · have hyD : y.1 ∉ BD S D := fun h =>
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyχ, h⟩)
      have hn := chiC_near hM hR y.1 hyχ
      have hyl : (y.1 : Site (SequenceAverages.N0 T)) ∉ BD T Dl := fun h =>
        hyD ((block_data_clip_near_iff hM hR hme heM hD hq hn).1 h)
      let u : Site (SequenceAverages.N0 T) → Mat := J f
      let t : Site (SequenceAverages.N0 T) := y.1
      let v := blockSiteInverse hG T Dl U u
      have hv : blockSiteCorner hG T Dl v t = v t :=
        congrFun (LinearMap.congr_fun (blockSiteCorner_inverse hG T Dl U) u) t
      have hzero : blockSiteCorner hG T Dl v t = 0 :=
        (blockSiteCorner_apply hG T Dl v t).trans (ite_eq_right hyl)
      have he : Cl (J f) y.1 = 0 := hv.symm.trans hzero
      change ‖(chiC hM hR (q := q) y.1 : ℂ) • Cl (J f) y.1‖ = 0
      rw [he, smul_zero, norm_zero]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩

open scoped Classical in
-- Evaluate the clipped inverse at the given determining point.
/-- Between the inner and outer cutoffs, the local inverse has its
order-minus-four kernel bound on the given sequence. Its output is
supported on the retained outer cutoff data. -/
theorem block_inverse_clip_near_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl (Pi.single b' Z) b) ≤
          K * (((T.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    let D := S.ef ⁻¹' ΩD
    let Cl : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
    BB (aB S) (dB S) (χ * Cl * J : Op) (nrmD S) (nrmD S) I
      (Finset.univ.filter (fun y : Bp S => inC hM hR (q := q) y.1 ≠ 0))
      (Real.sqrt N * K) (-4) θ := by
  classical
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  exact block_inverse_clip_near_bound_from_kernel hM hR hme heM hD hG U q hq
    (mul_nonneg (Real.sqrt_nonneg _) hK) hθ (block_site_inverse_bound hG T Dl U hK hloc)

end WalkLocal
end CoreLean
