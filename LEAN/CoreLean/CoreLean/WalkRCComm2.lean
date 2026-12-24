/-
The commutator part `[χ_□X_□, h_□]C'_□h_□` of the remainder `R_C` on the given data (BALABAN_CORE.tex, the proof of
the statements of `thm:walks` on the block inverse: "the third, `[χ_□X_□, h_□]C_□h_□`, gives `(…, 0, ⅛δ)` in the local
sequence, which is a block bound in the given sequence because its points `y` lie in `□̃^1`, its arguments are
supported in `□`, and `d_□ ≥ d`"): `lem:composition` in the local sequence (`BB_comp`) of `comm_kernel_T` and
`Cq_kernel_T`, then the passage to the given data: the values vanish outside `2Ma_j` from the centre (the factor
`χ_□`), where the two determining sets coincide (`detB_near_iff`); the arguments `h_□f` vanish outside the support of
`h_□`, where they coincide too (`sum_BpT_le`); and `d ≤ d_□` (`dF_cube_ge`).

* `comm_apply`: the value of `[χ_□X_□, h_□]ν` at a site;
* `sum_BpT_le`: a sum over the local points of `𝐁` of a function supported near the cube is at most the sum over `𝐁`;
* `RC_comm`.
-/
module

public import CoreLean.WalkRCComm

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The value of `[χ_□X_□, h_□]ν` at a site**: `χ_□(z)((X_□h_□ν)(z) - h_□(z)(X_□ν)(z))`. -/
lemma comm_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (ν : Site (SequenceAverages.N0 S) → Mat) (z : Site (SequenceAverages.N0 S)) :
    ((chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
        CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) z =
      ((chiC hM hR (q := q) z : ℝ) : ℂ) • ((XqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q ν)) z -
        ((hW S hM hR q z : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U ν) z) := by
  show ((chiC hM hR (q := q) z : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q ν)) z -
      ((hW S hM hR q z : ℝ) : ℂ) • (((chiC hM hR (q := q) z : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U ν) z) = _
  rw [smul_sub, smul_comm ((hW S hM hR q z : ℝ) : ℂ)]

include hq in
/-- **A sum over the local points of `𝐁` of a function supported near the cube is at most the sum over `𝐁`.** -/
lemma sum_BpT_le (F : Site (SequenceAverages.N0 S) → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    (hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    ∑ y' : Bp (cubeT hM hR hq hme heM), F y'.1 ≤ ∑ y' : Bp S, F y'.1 := by
  classical
  rw [Finset.sum_coe_sort (detB (cubeT hM hR hq hme heM).toDomSeq) F, Finset.sum_coe_sort (detB S.toDomSeq) F]
  calc ∑ z ∈ detB (cubeT hM hR hq hme heM).toDomSeq, F z
      = ∑ z ∈ (detB (cubeT hM hR hq hme heM).toDomSeq).filter (fun z => F z ≠ 0), F z :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ z ∈ detB S.toDomSeq, F z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hF0 z
        obtain ⟨hzT, hz0⟩ := Finset.mem_filter.1 hz
        exact (detB_near_iff hM hR hq hme heM (hFs z hz0)).1 hzT

open scoped Classical in
include hq in
/-- **The commutator part of `R_C`**: `[χ_□X_□, h_□]C'_□h_□` has the block bound
`(c_□L⁴b_X C_hL/M · 2/ρ · √N K_c, 0, ½min{ρ/2, θ})` from `ptsB(□)` to `𝐁`. -/
theorem RC_comm [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {bX ρ C Kc θ c : ℝ} (hbX : 0 ≤ bX) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hX : BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bX (2 + 2) ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hε : (-4 : ℤ).natAbs * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ 1 / 2 * min (ρ / 2) θ / 2)
    (hsum : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(1 / 2 * min (ρ / 2) θ / 2 * dB (cubeT hM hR hq hme heM) y z)) ≤ c) :
    BB (aB S) (dB S)
      ((fun ν => (chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
          CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
            Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) ∘
        (fun f => CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q)
      (c * ((cubeT hM hR hq hme heM).L : ℝ) ^ (-4 : ℤ).natAbs *
        ((bX * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / ρ)) * (Real.sqrt N * Kc)))
      (2 + 2 + -4) ((1 - 1 / 2) * min (ρ / 2) θ) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ (cubeT hM hR hq hme heM).L := by exact_mod_cast (cubeT hM hR hq hme heM).Lpos
  have hε0 : 0 ≤ Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnT : ∀ (v : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) y,
      0 ≤ nrmD (cubeT hM hR hq hme heM) v y := fun v y => nrmD_nonneg _ v y
  have hδ0 : 0 ≤ min (ρ / 2) θ := le_min (by positivity) hθ
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hKh0 : 0 ≤ (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have hb1 : 0 ≤ bX * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / ρ) := by positivity
  have hb2 : 0 ≤ Real.sqrt N * Kc := by positivity
  -- `lem:composition` in the local sequence
  have h1 := comm_kernel_T hM hR hq hme heM hG U hbX hρ hC0 hC hX
  have h1' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (cubeT hM hR hq hme heM) y; positivity) (min_le_left (ρ / 2) θ) h1
  have h2 := Cq_kernel_T hM hR hq hme heM hG U hKc hloc
  have h2' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (cubeT hM hR hq hme heM) y; positivity) (min_le_right (ρ / 2) θ) h2
  have h12 := BB_comp (aB_pos (cubeT hM hR hq hme heM)) (fun y z => dB_nonneg _ y z)
    (fun x y z => (cubeT hM hR hq hme heM).dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up (cubeT hM hR hq hme heM)) (aB_dn (cubeT hM hR hq hme heM)) hnT hnT hb1 hb2 hδ0
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hε hsum h1' h2'
  -- the passage to the given data
  set b := c * ((cubeT hM hR hq hme heM).L : ℝ) ^ (-4 : ℤ).natAbs *
    ((bX * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / ρ)) * (Real.sqrt N * Kc)) with hbd
  set δ' := (1 - 1 / 2) * min (ρ / 2) θ with hδ'
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; positivity
  have hc0 : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR hq hme heM) 0⟩⟩ : Nonempty (Bp (cubeT hM hR hq hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hb0 : 0 ≤ b := by rw [hbd]; positivity
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  have hz : ((2 : ℤ) + 2 + -4) = 0 := by norm_num
  have hRHS0 : 0 ≤ ∑ y' ∈ ptsB hM hR q, Real.exp (-(δ' * dB S y y')) * nrmD S f y' :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (by unfold nrmD; positivity)
  rw [hz, zpow_zero, mul_one]
  by_cases hcy : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · have hsM := sM_pos (S := S) q.1
    have hyT : y.1 ∈ detB (cubeT hM hR hq hme heM).toDomSeq :=
      (detB_near_iff hM hR hq hme heM (y := y.1) (by linarith)).2 y.2
    have h := (h12 (CoreLean.WalkLocal.hq hM hR q f) ⟨y.1, hyT⟩).2 (Finset.mem_univ _)
    rw [hz, zpow_zero, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hb0)
    -- the arguments vanish outside the support of `h_□`
    have hhq : ∀ z, ‖CoreLean.WalkLocal.hq hM hR q f z‖ ≤ ‖f z‖ := fun z => by
      show ‖((hW S hM hR q z : ℝ) : ℂ) • f z‖ ≤ ‖f z‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_mem S hM hR q z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hW_mem S hM hR q z).2
    have hhq0 : ∀ z, hW S hM hR q z = 0 → CoreLean.WalkLocal.hq hM hR q f z = 0 := fun z h0 => by
      show ((hW S hM hR q z : ℝ) : ℂ) • f z = 0
      rw [h0]; simp
    set F : Site (SequenceAverages.N0 S) → ℝ := fun z =>
      Real.exp (-(δ' * (cubeT hM hR hq hme heM).dF y.1 z)) * ‖CoreLean.WalkLocal.hq hM hR q f z‖ with hFd
    have hF0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := fun z hz0 => by
      by_contra hfar
      apply hz0
      have hW0 : hW S hM hR q z = 0 := by
        by_contra hne
        have := dist_lt_of_hW_ne hM hR (q := q) hne
        linarith
      simp only [hFd, hhq0 z hW0, norm_zero, mul_zero]
    have hstep1 := sum_BpT_le hM hR hq hme heM F hF0 hFs
    have hzero : ∀ y' ∈ (Finset.univ : Finset (Bp S)), y' ∉ ptsB hM hR q →
        Real.exp (-(δ' * dB S y y')) * ‖CoreLean.WalkLocal.hq hM hR q f y'.1‖ = 0 := by
      intro y' _ hy'
      have h0 : hW S hM hR q y'.1 = 0 := by
        by_contra hW0
        exact hy' ((mem_ptsB hM hR).2 (Finset.mem_filter.2
          ⟨y'.2, y'.1, bc_of_detB S y'.2, y'.1, by rw [dinf_self'' S]; omega, hW0⟩))
      rw [hhq0 _ h0, norm_zero, mul_zero]
    calc ∑ y' : Bp (cubeT hM hR hq hme heM), Real.exp (-(δ' * dB (cubeT hM hR hq hme heM) ⟨y.1, hyT⟩ y')) *
          nrmD (cubeT hM hR hq hme heM) (CoreLean.WalkLocal.hq hM hR q f) y'
        = ∑ y' : Bp (cubeT hM hR hq hme heM), F y'.1 := rfl
      _ ≤ ∑ y' : Bp S, F y'.1 := hstep1
      _ ≤ ∑ y' : Bp S, Real.exp (-(δ' * dB S y y')) * ‖CoreLean.WalkLocal.hq hM hR q f y'.1‖ := by
          refine Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine Real.exp_le_exp.2 ?_
          have hdd : S.dF y.1 y'.1 ≤ (cubeT hM hR hq hme heM).dF y.1 y'.1 :=
            dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
          have := mul_le_mul_of_nonneg_left hdd hδ'0
          unfold dB
          linarith
      _ = ∑ y' ∈ ptsB hM hR q, Real.exp (-(δ' * dB S y y')) * ‖CoreLean.WalkLocal.hq hM hR q f y'.1‖ :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
      _ ≤ _ := Finset.sum_le_sum fun y' _ =>
          mul_le_mul_of_nonneg_left (hhq y'.1) (Real.exp_pos _).le
  · -- beyond `2Ma_j` the factor `χ_□` vanishes
    have h0 : chiC hM hR (q := q) y.1 = 0 := by unfold chiC; rw [if_neg hcy]
    show ‖((chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
        CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
        (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))) y.1‖ ≤ _
    rw [comm_apply hM hR hq hme heM hG U, h0]
    simp only [Complex.ofReal_zero, zero_smul, norm_zero]
    exact mul_nonneg hb0 hRHS0

end WalkLocal
end CoreLean

end
