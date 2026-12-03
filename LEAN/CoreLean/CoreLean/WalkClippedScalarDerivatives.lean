import CoreLean.WalkScalarDirichletWeightedSeries
import CoreLean.WalkProjInstG
import CoreLean.WalkGpTKerD
import CoreLean.WalkDirichletProjectionDiff

/-! Physical scalar derivative kernels on clipped walk cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2400000 in
-- The scalar operator is projected to the Lie algebra after applying the fine kernel.
/-- On a clipped cube the actual scalar Green operator gains one power
of spacing with either the forward output derivative or the backward
source derivative. -/
theorem clipped_scalar_green_derivative_bounds (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    {α δ : ℝ} (frame : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D frame.field)).gauge frame.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (κ : Fin 4) :
    let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N
    let Bg := Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α
    BB (aB T) (dB T) (fun f => Dfw 1 U κ (F f)) (nrmB T) (nrmB T)
        Finset.univ Finset.univ (B * Bg) 1 (7 / 8 * δ) ∧
      BB (aB T) (dB T) (fun f => F (Dbw 1 U κ f)) (nrmB T) (nrmB T)
        Finset.univ Finset.univ (B * scalarValueCoeff T N δ) 1 (7 / 8 * δ) := by
  classical
  dsimp only
  let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let K := Gp' T.toDomSeq U (Wf T U) D
  let a : ℂ := (SequenceAverages.a0 T : ℝ)
  let b := SequenceAverages.a0 T ^ 2 * Real.sqrt N
  let Bg := Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hF (f : Site (SequenceAverages.N0 T) → Mat) :
      F f = a ^ 2 • piF0 hG Set.univ (K f) := by
    rw [show F = Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D from rfl,
      Gp_eq T hG U D hcomm hK] <;> rfl
  constructor
  · intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    have hd : Dfw 1 U κ (F f) = a ^ 2 • piF0 hG Set.univ (Dfw 1 U κ (K f)) := by
      rw [hF]
      change Dd true U κ (a ^ 2 • piF0 hG Set.univ (K f)) =
        a ^ 2 • piF0 hG Set.univ (Dd true U κ (K f))
      calc
        _ = a ^ 2 • Dd true U κ (piF0 hG Set.univ (K f)) :=
          Dd_smul' true U κ _ _
        _ = _ := congrArg (fun v : Site (SequenceAverages.N0 T) → Mat => a ^ 2 • v)
          (Dd_comm_pi (S := T) hG U hU true κ (K f))
    change nrmB T (Dfw 1 U κ (F f)) y ≤ _
    rw [hd]
    have hv := Gp_clip_ker_Dfw T D U frame.field frame.gauge frame.unitary
      frame.estimate frame.inverse_cov hbond κ f y
    refine (nrmB_Gp_le (S := T) hG _ y).trans ?_
    refine (mul_le_mul_of_nonneg_left hv hb).trans_eq ?_
    simp only [aB, dB, zpow_one, b, Bg]
    ring
  · intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    change nrmB T (F (Dbw 1 U κ f)) y ≤ _
    rw [hF]
    have hv := Gp_clip_ker_Dbw T D U frame.field frame.gauge frame.unitary
      frame.estimate frame.inverse_cov hbond κ f y
    refine (nrmB_Gp_le (S := T) hG _ y).trans ?_
    refine (mul_le_mul_of_nonneg_left hv hb).trans_eq ?_
    simp only [aB, dB, zpow_one, b, scalarValueCoeff]
    ring

set_option maxHeartbeats 3200000 in
-- The frame retains the gauge agreement on every bond needed by the two derivatives.
/-- Smallness on the enlarged cube yields both derivative kernels on its
clipped Dirichlet domain. -/
theorem clipped_cube_scalar_derivative_bounds (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              (∀ μ x, U μ x ∈ G.complexified) →
              (∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
                DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) →
              ∀ κ : Fin 4,
                let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N
                let Bg := Real.sqrt N * Cg T (dsf0 S) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α
                BB (aB T) (dB T) (fun f => Dfw 1 U κ (F f)) (nrmB T) (nrmB T)
                    Finset.univ Finset.univ (B * Bg) 1 (7 / 8 * dsf0 S) ∧
                  BB (aB T) (dB T) (fun f => F (Dbw 1 U κ f)) (nrmB T) (nrmB T)
                    Finset.univ Finset.univ (B * scalarValueCoeff T N (dsf0 S)) 1 (7 / 8 * dsf0 S) := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  dsimp only
  intro hU hcomm κ
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  obtain ⟨key, F, hbond⟩ := hF S hSL hM hR hme heM he hm hRe hD hwide
    U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  have hop : scalarCubeOp hM hR hme heM hD U q =
      (show Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) from DeltaS T.toDomSeq U (Wf T U)) := by
    simp only [scalarCubeOp, dite_eq_left hq]
    rfl
  rw [hop] at key
  exact clipped_scalar_green_derivative_bounds hG T D U F hbond hU hcomm key κ

set_option maxHeartbeats 2300000 in
-- The two scalar derivatives each contribute one power of the spacing.
/-- A forward output derivative and a backward source derivative of the
clipped projection have a block bound of order minus two. -/
theorem clipped_scalar_projection_two_derivative_bound (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    {α δ : ℝ} (frame : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D frame.field)).gauge frame.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (κ ν : Fin 4) {ρ c bC : ℝ} (hbC : 0 ≤ bC) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 7 / 8 * δ)
    (hεR : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ / 4)
    (hεCR : 3 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c)
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hC : BB (aB T) (dB T) (blockSiteInverse hG T D U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bC (-4) ρ) :
    let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N
    let bL := B * (Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α)
    let bR := B * scalarValueCoeff T N δ
    BB (aB T) (dB T) (fun f => Dfw 1 U κ (P (Dbw 1 U ν f))) (nrmB T) (nrmB T)
      Finset.univ Finset.univ (c * (T.L : ℝ) ^ 3 * (bL * (c * (T.L : ℝ) * (2 * (bC * 2) * bR))))
      (-2) (ρ / 4) := by
  classical
  dsimp only
  let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N
  let bL := B * (Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α)
  let bR := B * scalarValueCoeff T N δ
  have hbL : 0 ≤ bL := by
    have := (consts_nonneg frame.estimate).2
    dsimp only [bL, B]
    positivity
  have hbR : 0 ≤ bR := by
    have := frame.estimate.Cv_nonneg
    dsimp only [bR, B, scalarValueCoeff]
    positivity
  have hL := (clipped_scalar_green_derivative_bounds hG T D U frame hbond hU hcomm hK κ).1
  have hR := (clipped_scalar_green_derivative_bounds hG T D U frame hbond hU hcomm hK ν).2
  have hL' := BB_rate_mono (dB_nonneg T) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos T y) _).le) hρ hL
  have hR' := BB_rate_mono (dB_nonneg T) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbR (zpow_pos (aB_pos T y) _).le) hρ hR
  have hP := block_site_projection_chain_bound hG T D U (DdL true U κ) (DdL false U ν)
    hW hbL hbR hbC hρ₀
    (by simpa only [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hεR)
    (by simpa only [show (-4 + 1 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat] using hεCR)
    hsum hL' hR' hC
  intro f y
  simpa only [Module.End.mul_apply, DdL_apply, Dd_true, Dd_false, bL, bR, B,
    show (-4 + 1 : ℤ).natAbs = 3 by norm_num, show (1 : ℤ).natAbs = 1 by norm_num,
    pow_one, show 1 + (-4 + 1 : ℤ) = -2 by norm_num] using hP f y

end WalkLocal
end CoreLean
