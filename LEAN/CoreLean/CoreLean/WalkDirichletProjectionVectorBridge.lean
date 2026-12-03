import CoreLean.WalkVectorDirichletFactors
import CoreLean.WalkBBSingle
import CoreLean.WalkProjIIIBB

/-! Taking the gradient and divergence around a scalar projection. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SFBounds SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A gradient and divergence around a scalar operator sum the four
source derivatives in each output component. -/
theorem D0L_scalar_Ds1L_component (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (K : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) (a : ℂ)
    (v : Form1 N (SequenceAverages.N0 T)) (κ : Fin 4) :
    D0L a U (K (Ds1L a U v)) κ =
      a⁻¹ ^ 2 • ∑ ν, (DfwL T U κ * K * DbwL T U ν : Module.End ℂ
        (Site (SequenceAverages.N0 T) → Mat)) (v ν) := by
  have hDiv : Ds1L 1 U v = ∑ ν, DbwL T U ν (v ν) := by
    funext x
    simp only [Ds1L_apply, Ds1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ν _ => (DbwL_apply T U ν (v ν) x).symm
  calc
    _ = a⁻¹ ^ 2 • D0L 1 U (K (Ds1L 1 U v)) κ := by
      rw [Ds1L_scale a U, D0L_scale a U]
      simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply,
        smul_smul, pow_two]
    _ = _ := by
      congr 1
      change DfwL T U κ (K (Ds1L 1 U v)) = _
      rw [hDiv, map_sum, map_sum] <;> rfl

open scoped Classical in
set_option maxHeartbeats 2100000 in
-- The vector block seminorm sums the four output component estimates.
/-- A common bound for the mixed scalar derivatives gives the masked
gradient-projection-divergence estimate on bond forms. -/
theorem BB_vector_of_mixed_scalar (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (K : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) (a : ℂ)
    (Yo Yi : Finset (Bp T)) {b ρ : ℝ} (hb : 0 ≤ b)
    (h : ∀ κ ν : Fin 4, BB (aB T) (dB T)
      (fun f => hmul (blkI T Yo) ((DfwL T U κ * K * DbwL T U ν : Module.End ℂ
        (Site (SequenceAverages.N0 T) → Mat)) (hmul (blkI T Yi) f)))
      (nrmB T) (nrmB T) Yo Yi b (-2) ρ) :
    BB (aB T) (dB T)
      (fun v : Form1 N (SequenceAverages.N0 T) => fun κ => hmul (blkI T Yo)
        ((D0L a U (K (Ds1L a U (fun ν => hmul (blkI T Yi) (v ν))))) κ))
      (nrmB1 T) (nrmB1 T) Yo Yi (4 * ‖a⁻¹‖ ^ 2 * b) (-2) ρ := by
  classical
  intro v y
  let M (κ ν : Fin 4) (f : Site (SequenceAverages.N0 T) → Mat) :=
    hmul (blkI T Yo) ((DfwL T U κ * K * DbwL T U ν : Module.End ℂ
      (Site (SequenceAverages.N0 T) → Mat)) (hmul (blkI T Yi) f))
  have he (κ : Fin 4) :
      hmul (blkI T Yo) ((D0L a U (K (Ds1L a U (fun ν => hmul (blkI T Yi) (v ν))))) κ) =
        a⁻¹ ^ 2 • ∑ ν, M κ ν (v ν) := by
    rw [D0L_scalar_Ds1L_component T U K]
    change (hmulL (blkI T Yo)) (a⁻¹ ^ 2 • _) = _
    rw [map_smul, map_sum] <;> rfl
  have hsmul (c : ℂ) (f : Site (SequenceAverages.N0 T) → Mat) :
      nrmB T (c • f) y ≤ ‖c‖ * nrmB T f y := by
    refine nrmB_le_of (mul_nonneg (norm_nonneg _) (nrmB_nonneg f y)) fun z hz => ?_
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le_nrmB f y hz) (norm_nonneg _)
  have hsum (κ : Fin 4) :
      nrmB T (a⁻¹ ^ 2 • ∑ ν, M κ ν (v ν)) y ≤
        ‖a⁻¹‖ ^ 2 * (∑ ν, nrmB T (M κ ν (v ν)) y) := by
    rw [← norm_pow]
    exact (hsmul _ _).trans
      (mul_le_mul_of_nonneg_left (nrmB_sum_le _ _ _) (norm_nonneg _))
  constructor
  · intro hy
    unfold nrmB1
    refine Finset.sum_eq_zero fun κ _ => le_antisymm ?_ (nrmB_nonneg _ _)
    simp only [he κ]
    refine (hsum κ).trans_eq ?_
    rw [Finset.sum_eq_zero (fun ν _ => (h κ ν (v ν) y).1 hy), mul_zero]
  · intro hy
    unfold nrmB1
    calc
      _ ≤ ∑ κ : Fin 4, ‖a⁻¹‖ ^ 2 *
          ∑ ν : Fin 4, b * aB T y ^ (-2 : ℤ) *
            ∑ z ∈ Yi, Real.exp (-(ρ * dB T y z)) * nrmB T (v ν) z := by
        refine Finset.sum_le_sum fun κ _ => ?_
        simp only [he κ]
        exact (hsum κ).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ν _ => (h κ ν (v ν) y).2 hy) (by positivity))
      _ = _ := by
        simp only [← Finset.mul_sum]
        have hinner :
            ∑ ν : Fin 4, ∑ z ∈ Yi, Real.exp (-(ρ * dB T y z)) * nrmB T (v ν) z =
              ∑ z ∈ Yi, Real.exp (-(ρ * dB T y z)) * ∑ ν : Fin 4, nrmB T (v ν) z := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

open WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
set_option maxHeartbeats 1700000 in
-- Both sequences have the same fine spacing in the physical differences.
/-- The mixed scalar projection comparison gives the actual projection
difference in the vector remainder with physical gradient and divergence. -/
theorem vector_dirichlet_projection_difference_BB
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yo Yi : Finset (Bp S)) {b ρ : ℝ} (hb : 0 ≤ b) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := vectorDirichletDP hG S U D
    let Al : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U Dl
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Yo) ((DfwL S U κ * (P - Pl) * DbwL S U ν : Op) (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) Yo Yi b (-2) ρ) →
    BB (aB S) (dB S)
      (fun v : Form1 N (SequenceAverages.N0 S) =>
        fun κ => hmul (blkI S Yo) (((A - Al) (fun ν => hmul (blkI S Yi) (v ν))) κ))
      (nrmB1 S) (nrmB1 S) Yo Yi
      (4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b) (-2) ρ := by
  dsimp only
  intro h
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let a : ℂ := (SequenceAverages.a0 S : ℝ)
  let A := vectorDirichletDP hG S U D
  let Al : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U Dl
  have hval (v : Form1 N (SequenceAverages.N0 S)) :
      D0L a U ((P - Pl) (Ds1L a U v)) = (A - Al) v := by
    rw [LinearMap.sub_apply, map_sub]
    rfl
  refine BB_congr (fun v => ?_) (BB_vector_of_mixed_scalar S U (P - Pl) a Yo Yi hb h)
  funext κ
  rw [hval]

end WalkLocal
end CoreLean
