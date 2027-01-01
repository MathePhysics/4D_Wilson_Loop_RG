module

public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.RetainedUnitCurrent
import CoreLean.SFShellDecay
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.FormDefectCurlLocality
import CoreLean.WilsonLoop.Core.IncrementFormTransport
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.ScalarDefect
import CoreLean.WilsonLoop.Core.TwoRunCurlHolder
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.WeightedNormSums

/-!
# Pairing the curls of a test field on two lattices

## Main definitions

* `TwoRunStep.weightedNormB` is the run B response norm with a growing exponential weight.
* `TwoRunStep.decayB` is the reciprocal weight evaluated at the block of a fine site.

## Main statements

* `TwoRunStep.exists_pair_curl_sub_le` bounds the curl terms in the comparison of
  `μ₁` and `μ₂` in Supplement `prop:two-run-gradients`.

## Implementation notes

Insert the pairing of the coarse curl with the averaged fine two-form. Transposing the
average combines the oscillation and the curl remainder in a single fine pairing.
The coarse error then needs only a bound on the coarse curl. Both estimates use the
same sum over the fine lattice, with the coarse sites identified with block centres.

## References

Supplement `prop:two-run-gradients`, `lem:average-square`, `lem:curl-average`,
`eq:two-form-average` and Core `eq:summation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  PairConcrete ConcretePairing LatticePaths BlockHolonomies RelativeAverage RegularAverages
  Blocks SmallFieldBlocks Transports RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The run B norm `‖w‖_{1,β₀}` with weight `e^{θ d(y, y₀)}` on blocks `y`
in Supplement `prop:two-run-gradients`. -/
def weightedNormB (T : TwoRunStep hG ν) (y₀ : Bp T.shift.fine)
    (w : Form1 N (SequenceAverages.N0 T.shift.fine)) : ℝ :=
  retainedTripleResponseNorm (S := T.shift.fine) T.quadB.U
    (fun y ↦ Real.exp (ν.θ * dB T.shift.fine y y₀)) ν.β₀ w

variable (T : TwoRunStep hG ν) (y₀ : Bp T.shift.fine)
  (w : Form1 N (SequenceAverages.N0 T.shift.fine))

local notation "Fine" => SequenceAverages.N0 T.shift.fine
local notation "Coarse" => nn (hS T.A) T.A.mT (T.A.k + 1) 1
local notation "centre" => up (hS T.A) T.A.mT (T.A.k + 1) 0
local notation "toA" => nn_succ_succ (hS T.A) T.A.mT T.A.k 0

/-- The decay `e^{-θ d(y, y₀)}` at the block `y` of `x`, reciprocal to the weight of
`weightedNormB` in Supplement `prop:two-run-gradients`. -/
def decayB (x : Site Fine) : ℝ :=
  landauSiteWeight (WalkFamilies.pfWeight T.shift.fine ν.θ y₀) x

theorem decayB_pos (x : Site Fine) : 0 < T.decayB y₀ x := Real.exp_pos _

/-- At a fine site the weight in `weightedNormB` is reciprocal to the decay in
Supplement `prop:two-run-gradients`. -/
theorem decayB_eq_inv_landauSiteWeight (x : Site Fine) :
    T.decayB y₀ x =
      (landauSiteWeight (fun y ↦ Real.exp (ν.θ * dB T.shift.fine y y₀)) x)⁻¹ :=
  Real.exp_neg _

/-- The weight expressed in the fine metric for summation over blocks. -/
theorem decayB_eq (x : Site Fine) :
    T.decayB y₀ x = Real.exp (-(ν.θ * T.shift.fine.dF y₀.val (bc T.shift.fine.toDomSeq x))) := by
  rw [decayB_eq_inv_landauSiteWeight, T.shift.fine.dF_comm, Real.exp_neg]
  rfl

theorem weightedNormB_nonneg : 0 ≤ T.weightedNormB y₀ w :=
  (landauFieldNorm_nonneg _ _ (fun _ ↦ (Real.exp_pos _).le) _).trans
    (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ Real.exp_pos _) _ _)

/-- The fine volume sum of the weight in Supplement `prop:two-run-gradients`,
in the units of the common layer (Core `eq:summation`). -/
theorem sum_decayB_le :
    (a0 T.shift.fine / T.spacing) ^ 4 * ∑ x, T.decayB y₀ x ≤
      Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4 := by
  classical
  have ha := a0_pos T.shift.fine
  rw [UnitSchur.sum_cells (blockC T.shift.fine) (blockC_partition T.shift.fine),
    Finset.mul_sum]
  refine le_of_eq_of_le ?_ (T.isFullB.sum_exp_neg_dF_le ν.θ_pos y₀.val)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-(ν.θ * T.shift.fine.dF y₀.val y.val)))
    fun x hx ↦ by rw [decayB_eq, bc_eq_of_mem_blockC _ y hx], Finset.sum_const,
    nsmul_eq_mul, card_blockC, ← mul_assoc, ← mul_pow, aB, T.isFullB.sc_eq,
    ← T.a0_fine_mul_pow]
  have hL := T.A.Lpos
  field_simp

/-- Value, gradient and one-bond gradient increment from the weighted norm,
for the local averages in Supplement `prop:two-run-gradients`. -/
theorem bounds_le_weightedNormB (x z : Site Fine) (hd : dinf z x ≤ 4 * T.A.L) {P : ℝ}
    (hP : Real.exp (ν.θ * (16 * ν.L + 4)) * T.weightedNormB y₀ w * T.decayB y₀ x ≤ P) :
    (∀ i, T.spacing * ‖w i z‖ ≤ P) ∧
    (∀ i j, T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U i (w j) z‖ ≤ P) ∧
    ∀ i j l, T.spacing ^ 2 *
      ‖Ad (T.quadB.U l z) (Dfw (aC T.shift.fine) T.quadB.U i (w j) (z + unit _ l)) -
        Dfw (aC T.shift.fine) T.quadB.U i (w j) z‖ ≤
        P * (a0 T.shift.fine / T.spacing) ^ ν.β₀ := by
  let y : Bp T.shift.fine := ⟨bc T.shift.fine.toDomSeq z, SFBounds.bc_mem_detB T.shift.fine z⟩
  let W : Bp T.shift.fine → ℝ := fun v ↦ Real.exp (ν.θ * dB T.shift.fine v y₀)
  have hW (v) : 0 < W v := Real.exp_pos _
  have hfield : 0 ≤ landauFieldNorm T.quadB.U W w :=
    landauFieldNorm_nonneg _ _ (fun v ↦ (hW v).le) _
  have hcap : T.weightedNormB y₀ w ≤ W y * P := by
    let S := T.shift.fine
    have hd₁ : S.dF z x ≤ 16 * ν.L := by
      refine (S.dF_le_d1 z x).trans ?_
      rw [← T.L_eq]
      exact_mod_cast (S.d1_le_four_dinf z x).trans (by omega)
    have hd₂ : S.dF y₀.val (bc S.toDomSeq x) ≤ dB S y y₀ + (16 * ν.L + 4) := by
      change _ ≤ S.dF y.val y₀.val + _
      rw [S.dF_comm y.val y₀.val]
      have hy : S.dF y.val z ≤ 2 := by rw [S.dF_comm]; exact SFBounds.dF_bc_le S z
      linarith only [hy, hd₁, SFBounds.dF_bc_le S x, S.dF_triangle y₀.val y.val z,
        S.dF_triangle y₀.val z x, S.dF_triangle y₀.val x (bc S.toDomSeq x)]
    have h1 : 1 ≤ W y * Real.exp (ν.θ * (16 * ν.L + 4)) * T.decayB y₀ x := by
      unfold W
      rw [decayB_eq, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hd₂ ν.θ_pos.le])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (hW y).le)
    exact (le_mul_of_one_le_left (T.weightedNormB_nonneg y₀ w) h1).trans_eq (by ring)
  have hf := (retainedTripleResponseNorm_field_le T.quadB.U W hW ν.β₀ w).trans hcap
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · have h := (landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm
      T.quadB.U W w i z).trans hf
    rw [T.vectorBlockSpacing_B, mul_assoc] at h
    exact (mul_le_mul_iff_right₀ (hW y)).1 h
  · have h := (landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm
      T.quadB.U W w i j z).trans hf
    rw [T.vectorBlockSpacing_B, mul_assoc] at h
    exact (mul_le_mul_iff_right₀ (hW y)).1 h
  obtain ⟨A, H, hA, _, hAH, _, hinc⟩ :=
    local_box_envelopes T.quadB.U W hW ν.β₀ (-2) (gradU (aC T.shift.fine) T.quadB.U w) y
  have ht := T.spacing_pos
  have he : a0 T.shift.fine * aB T.shift.fine y = T.spacing := by
    rw [aB, T.isFullB.sc_eq]
    exact T.a0_fine_mul_pow
  have hH : T.spacing ^ 2 * H ≤ P := by
    rw [he, Real.rpow_neg ht.le, Real.rpow_two, ← div_eq_inv_mul, le_div_iff₀' (by positivity),
      mul_left_comm] at hAH
    have h := hAH.trans ((le_add_of_nonneg_left hfield).trans hcap)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (sq_nonneg _)).trans
      ((mul_le_mul_iff_right₀ (hW y)).1 h)
  have hn : 2 < Fine := by
    have hsize := four_mul_add_two_le_nn (hS T.A) T.A.mT (T.A.k + 1) 0 T.A.k.succ_pos
    have hl := T.twelve_le_L
    have := L_eq T.A
    change 2 < nn (hS T.A) T.A.mT (T.A.k + 1) 0
    omega
  have hl : d1 z (z + unit _ l) = 1 := d1_site_plus hn ⟨z, l, true⟩
  have hpow : 3 ≤ T.shift.fine.L ^ T.shift.fine.toDomSeq.sc z := by
    rw [T.isFullB.sc_eq]
    exact T.shift.fine.three_le_L.trans (Nat.le_self_pow (by omega) _)
  have hhalf := two_half_add_one T.shift.fine.L_odd (T.shift.fine.toDomSeq.sc z)
  have hz : dinf z y.val ≤ half T.shift.fine.L (T.shift.fine.toDomSeq.sc z) :=
    WalkFamilies.dinf_bc_le (S := T.shift.fine) z
  have hsc : T.shift.fine.toDomSeq.sc y.val = T.shift.fine.toDomSeq.sc z :=
    sc_bc T.shift.fine.toDomSeq z
  have hstep := norm_Ad_sub_le_of_forall_isShortest (U := T.quadB.U)
    (f := Dfw (aC T.shift.fine) T.quadB.U i (w j)) (x := z) (l := l) hn fun γ hγ ↦
      hinc (i, j) z _ γ (by rw [hsc]; omega)
        ((dinf_triangle _ z _).trans_lt (by rw [hsc]; have := dinf_add_unit z l; omega))
        (add_unit_ne (by omega) z l).symm (by rw [hsc]; omega) hγ
  rw [hl, Nat.cast_one, show 1 / aB T.shift.fine y = a0 T.shift.fine / T.spacing by
    rw [← he]; field_simp [ne_of_gt (a0_pos T.shift.fine)]] at hstep
  refine (mul_le_mul_of_nonneg_left hstep (sq_nonneg _)).trans ?_
  rw [mul_comm _ H, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hH
    (Real.rpow_nonneg (div_nonneg (a0_pos T.shift.fine).le ht.le) _)

/-- Comparing the one-bond Hölder gain with `ε_n` in Supplement `prop:two-run-gradients`. -/
theorem a0_fine_div_spacing_rpow_le_ε :
    (a0 T.shift.fine / T.spacing) ^ ν.β₀ ≤ T.ε :=
  (Real.rpow_le_rpow (div_nonneg (a0_pos _).le T.spacing_pos.le)
    (div_le_div_of_nonneg_right T.shift.a0_fine_le_a0 T.spacing_pos.le)
    (ν.β_pos.trans ν.β_lt_β₀).le).trans T.rpow_β₀_le_ε

/-- The run A curl in the indices of the first averaging step of run B
(Supplement `lem:curl-average`). -/
private def coarseCurl : Form2 N Coarse :=
  D1 (aC T.A)
    (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True) (fun V ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ))
      0 T.quadB.U)
    (Qstep (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U w)

local notation "curlB" =>
  D1 (n := nn (hS T.A) T.A.mT (T.A.k + 1) 0) (aC T.shift.fine) T.quadB.U w
local notation "box" => fun (i j : Fin 4) (y : Site Coarse) ↦
  boxR (centre y) (loD (hS T.A)) (hiD (hS T.A) i j)

private theorem dist_le_of_mem_plaqBox {i j : Fin 4} {y : Site Coarse} {z : Site Fine}
    (hz : z ∈ box i j y) :
    dist (T.shift.fine.ef z) (T.A.ef (y.cast toA)) ≤ 2 * a0 T.A := by
  have hd := dinf_le_of_mem_plaqBox_up hz
  have hL := L_eq T.A
  rw [T.shift.dist_fine_ef_ef_cast, T.shift.a0_eq_mul_a0_fine, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd.trans (by omega)) (a0_pos _).le

/-- Outside the comparison region both the coarse curl and all the fine curls
in its box vanish (Supplement `prop:two-run-gradients`). -/
private theorem curl_eq_zero_of_far {Z : Set (Tor (ellT T.A.L T.A.mT))}
    (hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG Z)
    {i j : Fin 4} (hij : i ≠ j) {y : Site Coarse}
    (hy : ¬ ∃ p ∈ Z, dist (T.A.ef (y.cast toA)) p ≤ 4 * a0 T.A) :
    T.coarseCurl w i j y = 0 ∧ ∀ z ∈ box i j y, curlB i j z = 0 := by
  have hzero (l) (z : Site Fine) (hz : z ∈ box i j y) :
      w l z = 0 ∧ ∀ r, w l (z + unit _ r) = 0 := by
    have hd := T.dist_le_of_mem_plaqBox hz
    rw [dist_comm] at hd
    have h₀ := ((mem_retainedTripleFineSpace_iff _).1 hw).2
    constructor
    · exact h₀ _ _ fun h ↦ hy ⟨_, h.1, by linarith [a0_pos T.A]⟩
    · intro r
      refine h₀ _ _ fun h ↦ hy ⟨_, h.1, (dist_triangle _ (T.shift.fine.ef z) _).trans ?_⟩
      rw [dist_comm (T.shift.fine.ef z)]
      linarith only [T.shift.a0_fine_le_a0, hd,
        WalkFamilies.dist_ef_add_unit (S := T.shift.fine) z r, a0_pos T.A]
  have hB (z) (hz : z ∈ box i j y) : curlB i j z = 0 := by
    change D1 (aC T.shift.fine) T.quadB.U w i j z = 0
    simp [D1, Dfw, (hzero i z hz).1, (hzero j z hz).1, (hzero i z hz).2,
      (hzero j z hz).2, Ad]
  refine ⟨?_, hB⟩
  unfold coarseCurl
  have hr := curlRemainder_eq_zero T.A.k.succ_pos T.quadB.U
    (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun V ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ)) 0 T.quadB.U)
    (aC T.shift.fine) (aC T.A) (A := w) (y := y) hij fun l z hz _ ↦ (hzero l z hz).1
  refine (sub_eq_zero.mp hr).trans ?_
  refine norm_le_zero_iff.mp (norm_Q2step_apply_le T.gauge.gauge hij le_rfl fun z hz ↦ ?_)
  exact norm_le_zero_iff.mpr (hB z hz.1)

variable (hG ν) in
/-- Comparison at one reader, by Supplement `lem:curl-average` and the
oscillation estimate in `prop:two-run-gradients`. -/
private theorem exists_norm_curl_sub_transport :
    ∃ c > 0, ∃ C ≥ 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine) (w : Form1 N (SequenceAverages.N0 T.shift.fine))
        (i j : Fin 4), i ≠ j →
      ∀ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
        (∃ p ∈ T.zB Yc σ, dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤
          4 * a0 T.A) →
      ∀ z ∈ boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) i j),
        T.spacing ^ 2 * ‖T.coarseCurl w i j y -
          Ad (uG T.quadB.U (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (hS T.A) z)
            (D1 (aC T.shift.fine) T.quadB.U w i j z)‖ ≤
          C * T.ε * T.weightedNormB y₀ w * T.decayB y₀ z := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_D1_Qstep_sub_Q2step_le N ((ν.L - 1) / 2)
  let E := Real.exp (ν.θ * (16 * ν.L + 4))
  have hE : 0 < E := Real.exp_pos _
  refine ⟨c, hc, (C + 24 * ν.L) * E, by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w i j hij y hy z hz
  obtain ⟨p, hp, hd⟩ := hy
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  have hL := L_eq T.A
  have h12 := T.twelve_le_L
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    four_mul_add_four_le_nn (by omega) (by have := T.A.one_le_mT; omega) (Nat.succ_pos _)
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hα := T.α_nonneg
  have hq := (div_le_one ht).2 T.a0_fine_le_spacing
  have hβ : ν.β₀ ≤ 1 := by unfold TwoRunNumbers.β₀; linarith [ν.β_lt_one]
  have hε := T.a0_fine_div_spacing_rpow_le_ε
  have hqε : a0 T.shift.fine / T.spacing ≤ T.ε := by
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos ha ht) hq hβ
    rw [Real.rpow_one] at h
    exact h.trans hε
  let P := E * T.weightedNormB y₀ w * T.decayB y₀ z
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hE.le (T.weightedNormB_nonneg y₀ w))
    (T.decayB_pos y₀ z).le
  have hdz := dinf_le_of_mem_plaqBox_up hz
  have hb (x) (hx : dinf x (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 3 * hS T.A + 1) :=
    T.bounds_le_weightedNormB y₀ w z x
      ((dinf_triangle x (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) z).trans
        (by rw [dinf_comm _ z]; omega)) (P := P) le_rfl
  -- The box of the coarse plaquette lies in the curvature region.
  have hY (x) (hx : x ∈ boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y)
      (loD (hS T.A)) (hiD (hS T.A) i j)) : T.shift.fine.ef x ∈ T.Y := by
    refine hs.fine_mem_of_dist_zB hp ((dist_triangle _ _ _).trans
      ((add_le_add (T.dist_le_of_mem_plaqBox hx) hd).trans ?_))
    have : a0 T.A ≤ T.spacing := T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)
    linarith only [this, ht]
  have hω := (mul_le_of_le_one_right hα (pow_le_one₀ (n := 2) (by positivity) hq)).trans hT
  have hr := H T.A.k.succ_pos hn T.gauge.gauge (A := w) (y := y) (aC T.shift.fine)
    hij (by positivity) hω (by positivity : 0 ≤ P / T.spacing)
    (T.curvature.mono hY le_rfl) (Mcfg_LogM _ _ _ _ _ i y) (Mcfg_LogM _ _ _ _ _ j y)
    fun l x hx _ ↦ (le_div_iff₀' ht).2 ((hb x (dinf_le_of_mem_plaqBox_up hx)).1 l)
  have hosc := sq_mul_norm_Q2step_D1_sub_le hn T.gauge.gauge w hij hz
    (a := a0 T.shift.fine) (t := T.spacing) (ρ := P) (β := ν.β₀)
    fun k l r x hx _ ↦ (hb x hx).2.2 k l r
  have hc' : (2 * (hS T.A : ℝ) + 1) = ν.L := by exact_mod_cast hL.symm.trans T.L_eq
  rw [hc'] at hosc
  rw [coarseCurl, T.shift.aC_eq_mul_aC_fine, mul_comm _ (aC T.shift.fine)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U (D1 (aC T.shift.fine) T.quadB.U w)
      i j y) _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) hosc).trans ?_
  rw [show ‖aC T.shift.fine‖ = a0 T.shift.fine by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]]
  calc
    _ = C * T.α * (a0 T.shift.fine / T.spacing) * P +
        24 * ν.L * (P * (a0 T.shift.fine / T.spacing) ^ ν.β₀) := by field_simp
    _ ≤ C * 1 * T.ε * P + 24 * ν.L * (P * T.ε) := by gcongr; exact T.α_le_one
    _ = _ := by unfold P; ring

/-- Sum a two-form pairing with decay on either lattice, using the injection
of its sites into the fine lattice (Supplement `prop:two-run-gradients`). -/
private theorem norm_pair2_le_of_injective {n : ℕ} [NeZero n] (f : Site n → Site Fine)
    (hf : Function.Injective f) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ a0 T.A)
    (F K : Form2 N n) {P M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    (h : ∀ i j, i ≠ j → ∀ z, F i j z ≠ 0 →
      T.spacing ^ 2 * ‖F i j z‖ ≤ P * T.decayB y₀ (f z) ∧ T.spacing ^ 2 * ‖K i j z‖ ≤ M) :
    ‖pair2 (a : ℂ) F K‖ ≤ 6 * ((ν.L : ℝ) ^ 4 * (P * M) *
      (Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4)) := by
  classical
  let D := Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4
  have hdec (x) := (T.decayB_pos y₀ x).le
  have ht := T.spacing_pos
  have hs : (a / T.spacing) ^ 4 * ∑ z, T.decayB y₀ (f z) ≤ (ν.L : ℝ) ^ 4 * D := by
    have hf' : ∑ z, T.decayB y₀ (f z) ≤ ∑ x, T.decayB y₀ x := by
      refine (Finset.sum_map (Finset.univ : Finset (Site n)) ⟨f, hf⟩ (T.decayB y₀)).symm.trans_le ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ ↦ hdec x)
    refine le_trans (b := (a0 T.A / T.spacing) ^ 4 * ∑ x, T.decayB y₀ x) ?_ ?_
    · gcongr
      exact Finset.sum_nonneg fun x _ ↦ hdec _
    rw [T.shift.a0_eq_mul_a0_fine, T.L_eq, mul_div_assoc, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.sum_decayB_le y₀) (by positivity)
  have hplane (i j : Fin 4) :
      ‖if i < j then pair0 (a : ℂ) (F i j) (K i j) else 0‖ ≤
        if i < j then (ν.L : ℝ) ^ 4 * (P * M) * D else 0 := by
    split_ifs with hij
    · refine (norm_sum_le_of_le _ (fun z _ ↦ show _ ≤
        (a / T.spacing) ^ 4 * (P * M) * T.decayB y₀ (f z) from ?_)).trans ?_
      · by_cases hz : F i j z = 0
        · have := hdec (f z)
          simp only [hz, zero_mul, ntr, Matrix.trace_zero, mul_zero, norm_zero]
          positivity
        obtain ⟨hF, hK⟩ := h i j hij.ne z hz
        exact (norm_pow_four_mul_ntr_le ha ht hF hK).trans_eq (by ring)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_right hs (mul_nonneg hP hM)).trans_eq' (by ring) |>.trans_eq
        (by ring)
    · rw [norm_zero]
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ hplane i j).trans_eq ?_
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceLT, ite_true, ite_false]
  unfold D
  ring

omit [NeZero N] in
private theorem pair2_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (a : ℂ)
    (F K : Form2 N m) :
    pair2 a F K = pair2 a (fun i j x ↦ F i j (x.cast e)) (fun i j x ↦ K i j (x.cast e)) := by
  subst e
  rfl

omit [NeZero N] in
/-- The two pairing errors after inserting the averaged two-form
(Supplement `prop:two-run-gradients`, `lem:curl-average`). -/
private theorem pair2_sub_average {h m k j : ℕ} (hj : j < k)
    (U : Config N (nn h m k j)) {a b : ℂ} (hab : a * (2 * h + 1 : ℕ) = b)
    (B kB : Form2 N (nn h m k j)) (A kA : Form2 N (nn h m k (j + 1))) :
    pair2 a B kB - pair2 b A kA =
      pair2 a (B - Q2stepT hj U A) kB + pair2 b A (Q2step h m k j U kB - kA) := by
  rw [pair2_sub_left, pair2_sub_right, pair2_Q2stepT, hab, sub_add_sub_cancel]

local notation "Q₂" => Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U
local notation "Q₂T" =>
  Q2stepT (h := hS T.A) (m := T.A.mT) T.A.k.succ_pos T.quadB.U

/-- Insert the pairing with the averaged two-form in Supplement `prop:two-run-gradients`
and transpose the average in the fine error. -/
private theorem pair_curl_sub_eq (kB : Form2 N Fine) (kA : Form2 N (SequenceAverages.N0 T.A))
    (hB : ∀ i j z, kB j i z = -kB i j z) (hA : ∀ i j x, kA j i x = -kA i j x) :
    pairForm1 (aC T.shift.fine) w (Ds2 (aC T.shift.fine) T.quadB.U kB) -
        pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w) (Ds2 (aC T.A) T.quadA.U kA) =
      pair2 (n := nn (hS T.A) T.A.mT (T.A.k + 1) 0) (aC T.shift.fine)
        (curlB - Q₂T (T.coarseCurl w)) kB +
        pair2 (aC T.A) (T.coarseCurl w) (Q₂ kB - fun i j y ↦ kA i j (y.cast toA)) := by
  have hcurl : (fun i j (y : Site Coarse) ↦
      D1 (aC T.A) T.quadA.U (T.shift.fieldMap T.quadB.U w) i j (y.cast toA)) =
      T.coarseCurl w := by
    funext i j y
    exact D1_cast toA _ (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun V ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ)) 0 T.quadB.U)
      (Qstep (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U w) i j y
  have ha : aC T.shift.fine * (2 * hS T.A + 1 : ℕ) = aC T.A :=
    (mul_comm _ _).trans T.shift.aC_eq_mul_aC_fine.symm
  rw [pairForm1_apply, pairForm1_apply, ← pair2_D1 _ _ _ _ (fun i j _ ↦ funext (hB i j)),
    ← pair2_D1 _ _ _ _ (fun i j _ ↦ funext (hA i j)), pair2_cast toA, hcurl]
  exact pair2_sub_average (h := hS T.A) (m := T.A.mT) T.A.k.succ_pos T.quadB.U ha
    curlB kB (T.coarseCurl w) (fun i j y ↦ kA i j (y.cast toA))

/-- A nonzero fine error lies within the support margin for the fine two-form.
The oscillation estimate is needed only on readers near the support
(Supplement `prop:two-run-gradients`). -/
private theorem norm_Q2stepT_sub_of_ne_zero {Z : Set (Tor (ellT T.A.L T.A.mT))}
    (hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG Z)
    {i j : Fin 4} (hij : i ≠ j) (z : Site Fine)
    (hz : (curlB - Q₂T (T.coarseCurl w)) i j z ≠ 0) {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ y : Site Coarse, (∃ p ∈ Z, dist (T.A.ef (y.cast toA)) p ≤ 4 * a0 T.A) →
      z ∈ box i j y → T.spacing ^ 2 * ‖T.coarseCurl w i j y -
        Ad (uG T.quadB.U (centre y) (hS T.A) z) (curlB i j z)‖ ≤ P) :
    T.spacing ^ 2 * ‖(curlB - Q₂T (T.coarseCurl w)) i j z‖ ≤ P ∧
      ∃ p ∈ Z, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A := by
  have hfar (y : Site Coarse) (hzy : z ∈ box i j y)
      (hy : ¬ ∃ p ∈ Z, dist (T.A.ef (y.cast toA)) p ≤ 4 * a0 T.A) :
      T.coarseCurl w i j y - Ad (uG T.quadB.U (centre y) (hS T.A) z) (curlB i j z) = 0 := by
    obtain ⟨h₁, h₂⟩ := T.curl_eq_zero_of_far w hw hij hy
    rw [h₁, h₂ z hzy, BlockAverageTransports.Ad_zero, sub_self]
  have hT {b : ℝ} := norm_Q2stepT_sub_le (b := b) (h := hS T.A) (m := T.A.mT) T.A.k.succ_pos
    T.gauge.gauge (T.coarseCurl w) hij z (curlB i j z)
  change curlB i j z - Q₂T (T.coarseCurl w) i j z ≠ 0 at hz
  refine ⟨?_, ?_⟩
  · change T.spacing ^ 2 * ‖curlB i j z - Q₂T (T.coarseCurl w) i j z‖ ≤ P
    rw [norm_sub_rev]
    refine (le_div_iff₀' (pow_pos T.spacing_pos 2)).mp (hT fun y hzy ↦ ?_)
    rw [le_div_iff₀' (pow_pos T.spacing_pos 2)]
    by_cases hy : ∃ p ∈ Z, dist (T.A.ef (y.cast toA)) p ≤ 4 * a0 T.A
    · exact h y hy hzy
    exact (mul_le_mul_of_nonneg_left (norm_le_zero_iff.mpr (hfar y hzy hy)) (sq_nonneg _)).trans
      ((mul_zero _).trans_le hP)
  · by_contra hno
    refine hz (sub_eq_zero.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp (hT fun y hzy ↦ ?_))).symm)
    refine norm_le_zero_iff.mpr (hfar y hzy ?_)
    rintro ⟨p, hp, hd⟩
    refine hno ⟨p, hp, (dist_triangle _ _ _).trans
      ((add_le_add (T.dist_le_of_mem_plaqBox hzy) hd).trans ?_)⟩
    linarith [a0_pos T.A]

/-- Bound the averaged curl by comparing at the centre, where the transport
is isometric (Supplement `prop:two-run-gradients`). -/
private theorem norm_coarseCurl_le {i j : Fin 4} (hij : i ≠ j) (y : Site Coarse)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ box i j y, T.spacing ^ 2 * ‖T.coarseCurl w i j y -
      Ad (uG T.quadB.U (centre y) (hS T.A) z) (curlB i j z)‖ ≤
        C * T.ε * T.weightedNormB y₀ w * T.decayB y₀ z) :
    T.spacing ^ 2 * ‖T.coarseCurl w i j y‖ ≤
      (C + 2 * Real.exp (ν.θ * (16 * ν.L + 4))) * T.weightedNormB y₀ w *
        T.decayB y₀ (centre y) := by
  have hmem : centre y ∈ box i j y :=
    (regB_corners_subset_boxR T.A.k.succ_pos hij y).1
      ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  have hu : IsU (uG T.quadB.U (centre y) (hS T.A) (centre y)) := hol_isU T.gauge.gauge _
  have hgrad := (T.bounds_le_weightedNormB y₀ w (centre y) (centre y)
    ((dinf_self _).trans_le (Nat.zero_le _)) le_rfl).2.1
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
    (Ad (uG T.quadB.U (centre y) (hS T.A) (centre y)) (curlB i j (centre y))))
    (sq_nonneg _)).trans ?_
  rw [mul_add, SupportCont.opNorm_Ad_unitary hu]
  have h₁ := (h _ hmem).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC T.ε_le_one)
      (T.weightedNormB_nonneg y₀ w)) (T.decayB_pos y₀ _).le)
  rw [add_mul, add_mul]
  refine add_le_add h₁ ?_
  unfold D1
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (hgrad i j) (hgrad j i)).trans_eq (by ring)

variable (hG ν) in
/-- The curl pairings against a common test field in Supplement `prop:two-run-gradients`.
The fine two-form bound and the error of its average are assumed here, within `8a₀`
and `4a₀` of the run B support set respectively. For `μ₁` they are expected from
`eq:moved-curvature` and `lem:average-curvature`, and for `μ₂` from `def:two-run-step`(ii). -/
theorem exists_pair_curl_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      ∀ (kB : Form2 N (SequenceAverages.N0 T.shift.fine)) (kA : Form2 N (SequenceAverages.N0 T.A))
        {M : ℝ}, 0 ≤ M → (∀ μ μ' z, kB μ' μ z = -kB μ μ' z) → (∀ μ μ' x, kA μ' μ x = -kA μ μ' x) →
        (∀ μ μ' z, (∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) →
          T.spacing ^ 2 * ‖kB μ μ' z‖ ≤ M) →
        (∀ μ μ' x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * a0 T.A) →
          T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U (kB, 0, 0)).1 μ μ' x - kA μ μ' x‖ ≤
            T.ε * M) →
        ‖pairForm1 (aC T.shift.fine) w (Ds2 (aC T.shift.fine) T.quadB.U kB) -
            pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w) (Ds2 (aC T.A) T.quadA.U kA)‖ ≤
          C * T.ε * M * T.weightedNormB y₀ w := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_curl_sub_transport hG ν
  let K := C + 2 * Real.exp (ν.θ * (16 * ν.L + 4))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨c, hc, 6 * (ν.L : ℝ) ^ 4 * (C + K) *
    (Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4), by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw kB kA M hM hB hA hkB hkA
  have hW := T.weightedNormB_nonneg y₀ w
  have hε := T.ε_pos
  have h := H T hT Yc σ s hs y₀ w
  rw [T.pair_curl_sub_eq w kB kA hB hA]
  refine (norm_add_le _ _).trans ((add_le_add
    (T.norm_pair2_le_of_injective y₀ id Function.injective_id (a0_pos _).le
      T.shift.a0_fine_le_a0 _ kB (by positivity : 0 ≤ C * T.ε * T.weightedNormB y₀ w) hM ?_)
    (T.norm_pair2_le_of_injective y₀ _ (up_injective (hS T.A) T.A.mT _ _ T.A.k.succ_pos)
      (a0_pos _).le le_rfl (T.coarseCurl w) _ (mul_nonneg hK hW) (mul_nonneg hε.le hM)
      ?_)).trans_eq (by ring))
  · intro i j hij z hz
    have hd := T.decayB_pos y₀ z
    obtain ⟨h₁, h₂⟩ := T.norm_Q2stepT_sub_of_ne_zero w hw hij z hz
      (by positivity : 0 ≤ C * T.ε * T.weightedNormB y₀ w * T.decayB y₀ z)
      fun y hy ↦ h i j hij y hy z
    exact ⟨h₁, hkB i j z h₂⟩
  · intro i j hij y hy
    have hnear : ∃ p ∈ T.zB Yc σ, dist (T.A.ef (y.cast
        (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤ 4 * a0 T.A :=
      Classical.byContradiction fun hfar ↦ hy (T.curl_eq_zero_of_far w hw hij hfar).1
    refine ⟨T.norm_coarseCurl_le y₀ w hij y hC (h i j hij y hnear), ?_⟩
    have he : (T.shift.sourceMap T.quadB.U (kB, 0, 0)).1 i j
        (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) =
        Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U kB i j y :=
      Form2.cast_apply_cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)
        (Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U kB) i j y
    have h₂ := hkA i j _ hnear
    rw [he] at h₂
    exact h₂

end CoreLean.WilsonLoop.TwoRunStep
