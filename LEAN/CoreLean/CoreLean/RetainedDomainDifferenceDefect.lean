module

public import CoreLean.RetainedDomainDifference
public import CoreLean.WalkDomDiffGlue

@[expose] public section

/-! The physical scalar defect on the two determining blocks and the
boundary stencil. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SmallFieldDecay
  SequenceAverages SequenceOperators RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "a" => (SequenceAverages.a0 S)

private theorem deltaS_mem_lieC (hG : G.LieInput) (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq ((T).toDomSeq.sc y) y,
      Wf T U y x ∈ G.complexified)
    (w : Site (SequenceAverages.N0 T) → Mat) (hw : ∀ x, w x ∈ G.lieC)
    (x : Site (SequenceAverages.N0 T)) :
    DeltaS (T).toDomSeq U (Wf T U) w x ∈ G.lieC := by
  have hπ : piF0 hG Set.univ w = w := by
    funext z
    change Set.univ.indicator (fun u => piProj hG (w u)) z = w z
    rw [Set.indicator_of_mem (Set.mem_univ z), piProj_self hG (hw z)]
  have hComm := DeltaS_comm_pi T hG U (Wf T U) (fun μ z => proj_Ad hG (hU μ z))
    (fun y hy z hz => proj_Ad hG (hW y hy z hz)) w
  rw [hπ] at hComm
  have hAt := congrFun hComm x
  change Set.univ.indicator (fun z => piProj hG (DeltaS (T).toDomSeq U (Wf T U) w z)) x = _ at hAt
  rw [Set.indicator_of_mem (Set.mem_univ x)] at hAt
  exact hAt ▸ proj_mem hG _

section Cube

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (U : Config N (SequenceAverages.N0 S))
variable (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
local notation "hqt" => inD_of_inDdir S hM hR hD hq
local notation "T" => cubeT hM hR hqt hme heM
local notation "C" => scalarCubeDir (S := S) hM hR hme heM hD q
local notation "Q" => cubeD (S := S) hM hR hqt hme heM
local notation "defect" => blockScalarDefect hM hR hme heM hD hG U q hq

omit [NeZero N] in
private theorem dcube_constraint_bound (T' : SeqDom)
    (U' : Config N (SequenceAverages.N0 T'))
    (hW : ∀ y ∈ detB T'.toDomSeq, ∀ x ∈ Blk T'.toDomSeq (T'.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T' U' y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T' U' y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (w : Site (SequenceAverages.N0 T') → Mat) (x : Site (SequenceAverages.N0 T')) (p : ℝ)
    (h : ∀ z ∈ Blk T'.toDomSeq (T'.toDomSeq.sc (bc T'.toDomSeq x)) (bc T'.toDomSeq x),
      ‖w z‖ ≤ (T'.L : ℝ) ^ (2 * T'.toDomSeq.sc x) * p) :
    ‖Ncon T'.toDomSeq (Wf T' U') w x‖ ≤ 4 * p := by
  refine (ncon_norm_le T' (Wf T' U') hW w x h).trans_eq ?_
  have hL : (T'.L : ℝ) ≠ 0 := by exact_mod_cast T'.Lpos.ne'
  field_simp

set_option maxHeartbeats 4500000 in
/-- The defect costs a factor of 32 and the exponential of four weighted
distance units. Its Lie-algebra projection acts as the identity. -/
theorem retained_domain_difference_defect_profile
    (hUN : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq ((T).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hGS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hGT : ∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq ((T).toDomSeq.sc y) y,
      Wf T U y x ∈ G.complexified)
    (y₀ : Fine) {ρ m : ℝ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (w : Form)
    (hwG : ∀ z, w z ∈ G.lieC) (hwQ : ∀ z ∉ C, w z = 0)
    (hw : ∀ z : Fine, ‖w z‖ ≤ (a * (S.L : ℝ)^(T).toDomSeq.sc z)^2 *
      (m * Real.exp (-(ρ * S.dF (bc (T).toDomSeq z) y₀)))) (x : Fine) :
    ‖defect w x‖ ≤ 32 * Real.exp (4 * ρ) * m *
      Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀)) := by
  classical
  let D := S.ef ⁻¹' ΩD
  let y := bc S.toDomSeq x
  let p := a^2 * (m * Real.exp (4 * ρ) * Real.exp (-(ρ * S.dF y y₀)))
  let Z := Zq hM hR hqt hme heM U w x
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hT : (T).L = S.L := rfl
  have hC : C = D ∩ Q := by simp only [scalarCubeDir, dite_eq_left hq, cubeD, D]
  have hSupp (z : Fine) (hz : z ∉ Q) : w z = 0 := hwQ z (fun hc => hz (hC ▸ hc).2)
  have hxdy : S.dF y x ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x
  have hLocal (z : Fine) : S.dF z (bc (T).toDomSeq z) ≤ 2 :=
    dF_bcT_le hM hR hqt hme heM z
  have hkey (z : Fine) (hz : S.dF y (bc (T).toDomSeq z) ≤ 4) :
      ‖w z‖ ≤ (S.L : ℝ)^(2 * (T).toDomSeq.sc z) * p := by
    have htri := S.dF_triangle y (bc (T).toDomSeq z) y₀
    have hDist : S.dF y y₀ ≤ 4 + S.dF (bc (T).toDomSeq z) y₀ := by linarith
    have hWeight : Real.exp (-(ρ * S.dF (bc (T).toDomSeq z) y₀)) ≤
        Real.exp (4 * ρ) * Real.exp (-(ρ * S.dF y y₀)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDist hρ])
    refine (hw z).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hWeight hm) (sq_nonneg _)).trans_eq ?_)
    rw [pow_mul, mul_pow]
    dsimp only [p]
    ring
  have hNS : ‖Ncon S.toDomSeq (Wf S U) w x‖ ≤ 4 * p := by
    refine dcube_constraint_bound S U hWS w x p fun z hz => ?_
    have hzbc : bc S.toDomSeq z = y := bc_of_mem_blk S.toDomSeq (bc_mem_detB S x) hz
    have hzy := dF_bc_le S z
    rw [hzbc, S.dF_comm] at hzy
    have hnear : S.dF y (bc (T).toDomSeq z) ≤ 4 := by
      linarith only [S.dF_triangle y z (bc (T).toDomSeq z), hzy, hLocal z]
    have hsc := (sc_of_mem_blk S (bc_mem_detB S x) hz).trans (sc_bc S.toDomSeq x)
    have hscT := (sc_cube_le hM hR hqt hme heM z).trans_eq hsc
    exact (hkey z hnear).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.mul_le_mul_left _ hscT)) hp)
  have hNorm : ‖Z‖ ≤ 32 * p := by
    by_cases hxQ : x ∈ Q
    · have hNT : ‖Ncon (T).toDomSeq (Wf T U) w x‖ ≤ 4 * p := by
        refine dcube_constraint_bound T U hWT w x p fun z hz => ?_
        have hzbc : bc (T).toDomSeq z = bc (T).toDomSeq x :=
          bc_of_mem_blk (T).toDomSeq (bc_mem_detB T x) hz
        have hnear : S.dF y (bc (T).toDomSeq z) ≤ 4 := by
          erw [hzbc]
          exact (S.dF_triangle y x _).trans
            ((add_le_add hxdy (hLocal x)).trans_eq (by norm_num))
        have hsc := (sc_of_mem_blk T (bc_mem_detB T x) hz).trans (sc_bc (T).toDomSeq x)
        exact (hkey z hnear).trans_eq (congrArg (fun i : ℕ => (S.L : ℝ) ^ (2 * i) * p) hsc)
      change ‖Zq hM hR hqt hme heM U w x‖ ≤ _
      rw [Zq_in hM hR hqt hme heM U w hxQ]
      exact (norm_sub_le _ _).trans (by linarith only [hNS, hNT, hp])
    · have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
        have hR₂ : 2 * S.L ≤ S.R := by omega
        exact_mod_cast hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
      have hNbr (z : Fine) (hDist : dist (S.ef x) (S.ef z) ≤ sp S.L S.k 0)
          (hWeight : S.dF x z ≤ 1) : ‖w z‖ ≤ p := by
        by_cases hzQ : z ∈ Q
        · have hOuter : (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 <
              dist (S.ef x) (cubeC hM hR (q := q)) := lt_of_not_ge hxQ
          have hsc : (T).toDomSeq.sc z = 0 := sc_cube_zero_bdry hM hR hqt hme heM (by
            linarith only [hOuter, hDist, dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))])
          have hbc : bc (T).toDomSeq z = z := by
            unfold bc
            rw [hsc]
            exact cen_zero T z
          have hz : S.dF y (bc (T).toDomSeq z) ≤ 4 := by
            erw [hbc]
            linarith only [S.dF_triangle y x z, hxdy, hWeight]
          simpa only [hsc, mul_zero, pow_zero, one_mul] using hkey z hz
        · rw [hSupp z hzQ, norm_zero]
          exact hp
      have hLap := lap_norm_le_of_zero U hUN w x (hSupp x hxQ) (P := p) fun μ => by
        refine ⟨hNbr _ ?_ (dF_nbr_le hRM x μ).1, hNbr _ ?_ (dF_nbr_le hRM x μ).2⟩
        · rw [ef_add_unit S x μ]
          exact S.dist_bend 0 _ μ
        · have hstep : S.ef x = S.bend 0 (S.ef (x - unit _ μ)) μ := by
            rw [← ef_add_unit S (x - unit _ μ) μ, sub_add_cancel]
          rw [hstep, dist_comm]
          exact S.dist_bend 0 _ μ
      change ‖Zq hM hR hqt hme heM U w x‖ ≤ _
      rw [Zq_out hM hR hqt hme heM U w hxQ]
      exact (norm_add_le _ _).trans (by linarith only [hLap, hNS, hp])
  have hZ : Z ∈ G.lieC := by
    have hS := deltaS_mem_lieC hG S U hU hGS w hwG x
    have hT := deltaS_mem_lieC hG T U hU hGT w hwG x
    change (DeltaS S.toDomSeq U (Wf S U) w x -
      piD Q (DeltaS (T).toDomSeq U (Wf T U) w) x) ∈ G.lieC
    erw [piD_apply]
    split_ifs
    · exact (G.lieCSubmodule hG).sub_mem hS hT
    · simpa only [sub_zero] using hS
  rw [block_scalar_defect_apply hM hR hme heM hD hG U q hq w x]
  split_ifs
  · change ‖((a : ℂ)^2)⁻¹ • piProj hG Z‖ ≤ _
    rw [piProj_self hG hZ, norm_smul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le]
    refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq ?_
    dsimp only [p, y]
    field_simp [(a0_pos S).ne']
  · simp only [norm_zero]
    positivity

end Cube
end

end CoreLean.WalkLocal
