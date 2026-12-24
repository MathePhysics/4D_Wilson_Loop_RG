module

public import CoreLean.RetainedProjectionDifferenceBlocks
public import CoreLean.WalkBlockDirichletMiddle

@[expose] public section

/-! The middle block defect from the exact squared Green comparison. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SmallFieldDecay
  SequenceOperators BlockCalc RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => SequenceAverages.a0 S
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- A site representation of Lie-algebra-valued data. -/
abbrev RetainedProjectionLieData (S : SeqDom) (G : GaugeGroup N) :=
  {f : (Site (SequenceAverages.N0 S) → Mat) // ∀ x, f x ∈ G.lieC}

/-- The block norm of a datum restricted to the Lie algebra. -/
def retainedProjectionLieDataNorm (S : SeqDom) (G : GaugeGroup N)
    (f : RetainedProjectionLieData S G) := nrmD S f.1

include hG in
omit [NeZero N] in
/-- The block average preserves the Lie-algebra values. -/
theorem retained_projection_Qd_lie
    (U : Config N (SequenceAverages.N0 S))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (f : Form) (hf : ∀ x, f x ∈ G.lieC) (y : Bp S) :
    Qd S U f y.1 ∈ G.lieC := by
  have hVal : Qd S U f y.1 = avgW S.toDomSeq (Wf S U) y.1 f := by
    show extB S (Qpseq S (fun _ => True) logM U f) y.1 = _
    refine (dite_eq_left y.2).trans ((Qpseq_eq S U f (toBP S y.1 y.2)).trans ?_)
    rw [ptOfBP_toBP S y.1 y.2]
  rw [hVal, avgW_blk S.toDomSeq (Wf S U) y.2]
  exact (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sum_mem fun x hx => GaugeGroup.Ad_mem_lieC hG (hW y.1 y.2 x hx) (hf x))

/-- The compressed physical Green operator has Lie-algebra-valued range. -/
theorem retained_projection_green_lie
    (T : SeqDom) (D : Set (Fine[T])) (U : Config N (SequenceAverages.N0 T))
    (u : Fine[T] → Mat) (x : Fine[T]) :
    Gp T hG (fun _ => True) logM U 1 D u x ∈ G.lieC := by
  have h := congrFun (Gp_supp T hG U 1 D (fun _ => True) logM u).1 x
  change D.indicator (fun v => piProj hG (Gp T hG (fun _ => True) logM U 1 D u v)) x = _ at h
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx] at h
    exact h ▸ proj_mem hG _
  · rw [Set.indicator_of_notMem hx] at h
    exact h ▸ (G.lieCSubmodule hG).zero_mem

include hG in
/-- The block transpose preserves the Lie-algebra values. -/
theorem retained_projection_Qsd_lie
    (U : Config N (SequenceAverages.N0 S))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (f : Form) (hf : ∀ x, f x ∈ G.lieC) (x : Fine) :
    Qsd S U f x ∈ G.lieC := by
  have hq : Qsd S U f = QpStar S (Wf S U) (extB S (RpL S f)) :=
    QpseqStar_eq S U (RpL S f)
  rw [hq]
  let y := bc S.toDomSeq x
  have hy := bc_mem_detB S x
  change Ad (Wf S U y x)⁻¹ (extB S (RpL S f) y) ∈ G.lieC
  rw [extB_RpL, ite_eq_left hy]
  exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hW y hy x (mem_blk_bc S x))) (hf y)

private theorem retained_projection_lie_data_BBon_of_single
    (D : Set Fine) (A : Op) (hA : A * blockSiteCorner hG S D = A) (I : Finset (Bp S))
    {B ρ : ℝ} {p : ℤ}
    (hEntry : ∀ y z : Bp S, z ∈ I → ∀ Z : Mat, Z ∈ G.lieC →
      ‖A (Pi.single z.1 Z) y.1‖ ≤ B * aB S y ^ p * (Real.exp (-(ρ * dB S y z)) * ‖Z‖)) :
    BBon (aB S) (dB S) (fun f : RetainedProjectionLieData S G => A f.1)
      (retainedProjectionLieDataNorm S G) (nrmD S) Finset.univ I I B p ρ := by
  classical
  intro f hf y
  refine ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => ?_⟩
  let g : Form := ∑ z ∈ I, Pi.single z.1 (f.1 z.1)
  let E := blockSiteCorner hG S D
  have he : E g = E f.1 := by
    funext x
    change blockSiteCorner hG S D g x = blockSiteCorner hG S D f.1 x
    rw [blockSiteCorner_apply, blockSiteCorner_apply]
    by_cases hx : x ∈ BD S D
    · rw [ite_eq_left hx, ite_eq_left hx]
      let z : Bp S := ⟨x, BD_sub S D hx⟩
      have hothers (u : Bp S) (_ : u ∈ I) (hu : u ≠ z) : (Pi.single u.1 (f.1 u.1) : Form) x = 0 :=
        Pi.single_eq_of_ne (fun h => hu (Subtype.ext h.symm)) _
      have hval : g x = f.1 x := by
        dsimp only [g]
        rw [Finset.sum_apply, Finset.sum_eq_single z hothers]
        · exact Pi.single_eq_same _ _
        · intro hz
          have h0 : ‖f.1 x‖ = 0 := hf z hz
          rw [show z.1 = x from rfl, Pi.single_eq_same]
          exact norm_eq_zero.mp h0
      rw [hval]
    · rw [ite_eq_right hx, ite_eq_right hx]
  have hEq : A g = A f.1 := by
    calc
      _ = (A * E) g := congrArg (fun F : Op => F g) hA.symm
      _ = (A * E) f.1 := congrArg (fun v : Form => A v) he
      _ = _ := congrArg (fun F : Op => F f.1) hA
  change ‖A f.1 y.1‖ ≤ B * aB S y ^ p * ∑ z ∈ I, Real.exp (-(ρ * dB S y z)) * ‖f.1 z.1‖
  rw [← hEq]
  dsimp only [g]
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => hEntry y z hz (f.1 z.1) (f.2 _))

private theorem retained_projection_middle_identity {R : Type*} [Ring R]
    (χ E Q Qt F Fl : R) :
    χ * (E * Q * F * F * Qt * E - E * Q * Fl * Fl * Qt * E) =
      χ * E * Q * (F * F - Fl * Fl) * Qt * E := by
  noncomm_ring

set_option maxHeartbeats 1800000 in
/-- The middle block defect inherits the squared Green bound on the
retained Lie data, using the exact norm bounds of the two averages. -/
theorem retained_projection_middle_window
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {δ Kd : ℝ} (hKd : 0 ≤ Kd)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let D := S.ef ⁻¹' ΩD
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) logM U 1 D
    let Fl : Op := Gp T hG (fun _ => True) logM U 1 Dl
    let X := blockSiteOp hG S D U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
    RetainedDomainDifferenceEstimates G U F Fl q.1 (cubeC hM hR (q := q)) δ Kd →
    BBon (aB S) (dB S) (fun f : RetainedProjectionLieData S G => ((chiq hM hR q : Op) * (X - Y)) f.1)
      (retainedProjectionLieDataNorm S G) (nrmD S) Finset.univ I I
      (a^4 * (2^8 * Kd * Real.exp (-(δ / 4 * gap)))) 4 (δ / 8) := by
  classical
  intro D T Dl F Fl X Y I hSq
  let E := blockSiteCorner hG S D
  let χ : Op := chiq hM hR q
  let A : Op := χ * (X - Y)
  have hY : Y = blockSiteKernel hG S D U Fl := dite_eq_left hq
  have hX : X = blockSiteKernel hG S D U F := rfl
  have hA : A = χ * E * Qd S U * (F * F - Fl * Fl) * Qsd S U * E := by
    change χ * (X - Y) = _
    rw [hX, hY]
    exact retained_projection_middle_identity χ E (Qd S U) (Qsd S U) F Fl
  have hAE : A * E = A := by
    have he : E * E = E := blockSiteCorner_idem hG S D
    simp only [hA, mul_assoc _ E E, he]
  refine retained_projection_lie_data_BBon_of_single hG D A hAE I ?_
  intro y p hp Z hZG
  let f : Form := Pi.single p.1 Z
  let w : Form := Qsd S U f
  let v : Form := (F * F - Fl * Fl) w
  obtain ⟨_, hcutp, hpD⟩ := Finset.mem_filter.mp hp
  have hf (z : Fine) (hz : z ≠ p.1) : f z = 0 := by
    change (Pi.single p.1 Z : Form) z = 0
    rw [Pi.single_eq_of_ne hz]
  have hE : E f = f := by
    funext z
    change blockSiteCorner hG S D f z = f z
    rw [blockSiteCorner_apply]
    by_cases hz : z = p.1
    · subst z
      rw [ite_eq_left hpD, show f p.1 = Z from Pi.single_eq_same _ _, piProj_self hG hZG]
    · by_cases hD' : z ∈ BD S D
      · rw [ite_eq_left hD', hf z hz, piProj_self hG (G.lieCSubmodule hG).zero_mem]
      · rw [ite_eq_right hD', hf z hz]
  have hwS (z : Fine) (hz : z ∉ blk[p]) : w z = 0 := by
    change Qsd S U (Pi.single p.1 Z) z = 0
    rw [block_transpose_single_apply U p Z z, ite_eq_right hz]
  have hwG (z : Fine) : w z ∈ G.lieC := by
    change Qsd S U (Pi.single p.1 Z) z ∈ G.lieC
    rw [block_transpose_single_apply U p Z z]
    split_ifs with hz
    · exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hW p.1 p.2 z hz).1) hZG
    · exact (G.lieCSubmodule hG).zero_mem
  have hwN : ‖w‖ ≤ 2 * ‖Z‖ := by
    have h := block_transpose_single_bounds U p Z (fun x hx => (hW p.1 p.2 x hx).2 Z |>.2)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr h.2
  have hvG (z : Fine) : v z ∈ G.lieC := by
    exact (G.lieCSubmodule hG).sub_mem
      (retained_projection_green_lie hG S D U _ z) (retained_projection_green_lie hG T Dl U _ z)
  have hAf : A f = χ (E (Qd S U v)) := by
    rw [hA]
    simp only [mul_apply_eq_comp, hE, v, w]
  change ‖A f y.1‖ ≤ _
  rw [hAf]
  by_cases hcuty : chiC hM hR (q := q) y.1 = 0
  · change ‖((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • E (Qd S U v) y.1‖ ≤ _
    rw [hcuty, Complex.ofReal_zero, zero_smul, norm_zero]
    positivity
  have hyNear := chiC_near hM hR y.1 hcuty
  have hy1 : chiC hM hR (q := q) y.1 = 1 := ite_eq_left hyNear
  change ‖((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • E (Qd S U v) y.1‖ ≤ _
  rw [hy1, Complex.ofReal_one, one_smul]
  by_cases hyD : y.1 ∈ BD S D
  · change ‖blockSiteCorner hG S D (Qd S U v) y.1‖ ≤ _
    rw [blockSiteCorner_apply, ite_eq_left hyD,
      piProj_self hG (retained_projection_Qd_lie hG U (fun y hy x hx => (hW y hy x hx).1) v hvG y)]
    have hyCube : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3 := by
      change dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((3 : ℕ) : ℝ) + 1) * sM S q.1
      rw [Nat.cast_ofNat]
      linarith only [hyNear, sM_pos (S := S) q.1]
    have hpCube : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 1 := by
      have h := chiC_near hM hR p.1 hcutp
      change dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1
      rw [Nat.cast_one]
      linarith only [h]
    have hV : nrmB S v y ≤ (a * aB S y)^4 *
        (Kd * Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖w‖) := by
      refine nrmB_le_of (by positivity) fun z hz => ?_
      exact (hSq y p hyCube hpCube z hz w hwG hwS).2.2.2
    have hQ := Qd_le S U (fun y hy x hx => (hW y hy x hx).2) v y
    refine (hQ.trans (mul_le_mul_of_nonneg_left hV (by norm_num))).trans ?_
    let b := (a * aB S y)^4 * (Kd * Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)))
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    rw [← mul_assoc ((a * aB S y)^4)
      (Kd * Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p))) ‖w‖]
    calc
      2 * (b * ‖w‖) ≤ 2 * (b * (2 * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwN hb) (by norm_num)
      _ = 4 * (b * ‖Z‖) := by ring
      _ ≤ 2^8 * (b * ‖Z‖) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by
        dsimp only [b]
        simp only [zpow_ofNat, mul_pow]
        ring
  · change ‖blockSiteCorner hG S D (Qd S U v) y.1‖ ≤ _
    rw [blockSiteCorner_apply, ite_eq_right hyD, norm_zero]
    positivity

end

end CoreLean.WalkLocal
