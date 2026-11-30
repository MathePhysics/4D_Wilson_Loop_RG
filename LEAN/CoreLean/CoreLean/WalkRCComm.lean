/-
The commutator part of the remainder `R_C` of the block inverse, in the local sequence (BALABAN_CORE.tex, the proof of
the statements of `thm:walks` on the block inverse, "The commutator": `([χ_□X_□, h_□]ν)(y)` is `χ_□(y)` times
`X_□` applied to `(h_□ - h_□(y))ν` at `y`; by `lem:partition-of-unity`(ii), `|h_□(y₁) - h_□(y)| ≤ C_hL d_□(y, y₁)/M`,
the weight of the local sequence being at least `(La_j)⁻¹`; with `te^{-ρt} ≤ (2/ρ)e^{-ρt/2}`, `[χ_□X_□, h_□]` has the
block bound `(b_X C_hL/M · 2/ρ, 4, ρ/2)` in the local sequence).

* `cubeT_Ω_empty`: the layers of the local sequence stop at `j + 1`;
* `hW_lip_dT`: `|h_□(x) - h_□(x')| ≤ C_hL d_□(x, x')/M`;
* `XqD_eq`, `Xq_kernel`: the kernel of `X_□` in the local sequence (`X_BB_fine`);
* `mul_exp_le`: `te^{-ρt} ≤ (2/ρ)e^{-ρt/2}`;
* `comm_kernel_T`: the kernel of `[χ_□X_□, h_□]` in the local sequence;
* `Cq_kernel_T`: the kernel of `C'_□` in the local sequence.
-/
import CoreLean.WalkRCMid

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

include hq in
/-- **The layers of the local sequence stop at `j + 1`.** -/
lemma cubeT_Ω_empty : (cubeT hM hR hq hme heM).Ω ((q.1 : ℕ) + 1 + 1) = ∅ := by
  refine Set.eq_empty_of_subset_empty fun z hz => ?_
  have h := (cubeLoc hM hR hme heM (r := 0) hq).Ωl_subset_tgt (n := (q.1 : ℕ) + 1 + 1) (by omega) hz
  have hj : (cubeLoc hM hR hme heM (r := 0) hq).j = (q.1 : ℕ) := rfl
  rwa [(cubeLoc hM hR hme heM (r := 0) hq).tgt_gt (by rw [hj]; omega)] at h

include hq in
/-- **`lem:partition-of-unity`(ii) in the local weighted distance**: `|h_□(x) - h_□(x')| ≤ C_hL d_□(x, x')/M`. -/
lemma hW_lip_dT {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (x x' : Site (SequenceAverages.N0 S)) :
    |hW S hM hR q x - hW S hM hR q x'| ≤
      (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM * (cubeT hM hR hq hme heM).dF x x' := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have heta := eta_pos (k := S.k) S.Lpos
  have hK : 0 ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have h1 := hW_lip S hM hR hC0 hC q x x'
  have h2 := SeqDom.dF_ge_dinf (cubeT hM hR hq hme heM) (cubeT_Ω_empty hM hR hq hme heM) x x'
  refine h1.trans ?_
  have hs : (WalkBridge.toScales S hM hR).s q.1 = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
    show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 = _
    unfold sp; push_cast; ring
  rw [hs]
  calc (776 * max C 3 * S.L + 3) / ((S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)) *
        ((Blocks.dinf x x' : ℝ) * eta S.L S.k)
      = (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM *
          ((Blocks.dinf x x' : ℝ) / (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) := by
        field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **`X_□ = Q'_□(πG'_□)^2Q'^*_□`** with `π = a₀²π_𝔤` and `G'_□` the Dirichlet inverse of the local sequence. -/
lemma XqD_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v)) :
    ⇑(XqD hM hR hq hme heM hG U) =
      (fun g => extB (cubeT hM hR hq hme heM) (piFun hG (SequenceIndex.BPt (cubeT hM hR hq hme heM))
          (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U g))) ∘
        (((fun (v : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) =>
              ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘
            (fun v => Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
              (cubeD (S := S) hM hR hq hme heM) v)) ∘
          ((fun (v : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) =>
              ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘
            (fun v => Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
              (cubeD (S := S) hM hR hq hme heM) v))) ∘
        (fun f => QpStar (cubeT hM hR hq hme heM) (Wf (cubeT hM hR hq hme heM) U)
          (extB (cubeT hM hR hq hme heM) (RpL (cubeT hM hR hq hme heM) f))) := by
  funext f
  show extB (cubeT hM hR hq hme heM) (piFun hG _ (Qpseq (cubeT hM hR hq hme heM) (fun _ => True)
    (fun W => LogM (W : Mat)) U (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (cubeD (S := S) hM hR hq hme heM) (Gp (cubeT hM hR hq hme heM) hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U
          (RpL (cubeT hM hR hq hme heM) f)))))) = _
  rw [QpseqStar_eq (cubeT hM hR hq hme heM) U, hGpT, hGpT]
  rfl

/-- **The kernel of `X_□` in the local sequence**, from the block bound of `G'_□`. -/
theorem Xq_kernel [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v))
    (hWS : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {BG ρ c : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hGk : ∀ (μ : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) (y : Bp (cubeT hM hR hq hme heM)),
      nrmB (cubeT hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
          (cubeD (S := S) hM hR hq hme heM) μ) y ≤
        BG * ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * ((cubeT hM hR hq hme heM).toDomSeq).sc y.1) *
          ∑ y' : Bp (cubeT hM hR hq hme heM), Real.exp (-(ρ * (cubeT hM hR hq hme heM).dF y.1 y'.1)) *
            nrmB (cubeT hM hR hq hme heM) μ y')
    (hε : 2 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ 1 / 2 * ρ / 2)
    (hsum : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(1 / 2 * ρ / 2 * dB (cubeT hM hR hq hme heM) y z)) ≤ c) :
    BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ
      (Real.sqrt N * 2 * (c * ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 : ℤ).natAbs *
        (((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BG) * ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BG)) * 2))
      (2 + 2) ((1 - 1 / 2) * ρ) := by
  rw [XqD_eq hM hR hq hme heM hG U hGpT]
  exact X_BB_fine (cubeT hM hR hq hme heM) hG U
    (fun v => Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
      (cubeD (S := S) hM hR hq hme heM) v)
    (SequenceAverages.a0_pos S) hWS hBG hρ hc hGk hε hsum

/-- **`te^{-ρt} ≤ (2/ρ)e^{-ρt/2}`** for `t ≥ 0`, `ρ > 0`. -/
lemma mul_exp_le {ρ t : ℝ} (hρ : 0 < ρ) :
    t * Real.exp (-(ρ * t)) ≤ 2 / ρ * Real.exp (-(ρ / 2 * t)) := by
  have h1 : ρ / 2 * t + 1 ≤ Real.exp (ρ / 2 * t) := Real.add_one_le_exp _
  have h2 : t ≤ 2 / ρ * Real.exp (ρ / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [Real.exp_pos (ρ / 2 * t)]
  calc t * Real.exp (-(ρ * t)) ≤ 2 / ρ * Real.exp (ρ / 2 * t) * Real.exp (-(ρ * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 / ρ * Real.exp (-(ρ / 2 * t)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 3200000 in
/-- **The kernel of `[χ_□X_□, h_□]` in the local sequence.** -/
theorem comm_kernel_T [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {bX ρ C : ℝ} (hbX : 0 ≤ bX) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hX : BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bX (2 + 2) ρ) :
    BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM))
      (fun ν => (chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
        CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ
      (bX * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / ρ)) (2 + 2) (ρ / 2) := by
  set Kh : ℝ := (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM with hKh
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hKh0 : 0 ≤ Kh := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    rw [hKh]; positivity
  intro ν y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  -- the value at `y`
  set g : Site (SequenceAverages.N0 S) → Mat :=
    CoreLean.WalkLocal.hq hM hR q ν - ((hW S hM hR q y.1 : ℝ) : ℂ) • (ν : Site (SequenceAverages.N0 S) → Mat)
    with hgd
  have hval : ((chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
      CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) y.1 =
      ((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U g) y.1 := by
    rw [hgd, map_sub, map_smul]
    show ((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q ν)) y.1 -
        ((hW S hM hR q y.1 : ℝ) : ℂ) • (((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U ν) y.1) =
      ((chiC hM hR (q := q) y.1 : ℝ) : ℂ) • ((XqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q ν)) y.1 -
        ((hW S hM hR q y.1 : ℝ) : ℂ) • (XqD hM hR hq hme heM hG U ν) y.1)
    rw [smul_sub, smul_comm ((hW S hM hR q y.1 : ℝ) : ℂ)]
  have hchi : |chiC hM hR (q := q) y.1| ≤ 1 := by unfold chiC; split_ifs <;> norm_num
  -- the values of `g`
  have hg : ∀ y1 : Bp (cubeT hM hR hq hme heM), nrmD (cubeT hM hR hq hme heM) g y1 ≤
      Kh * dB (cubeT hM hR hq hme heM) y y1 * nrmD (cubeT hM hR hq hme heM) ν y1 := by
    intro y1
    have e : g y1.1 = ((hW S hM hR q y1.1 - hW S hM hR q y.1 : ℝ) : ℂ) • ν y1.1 := by
      show ((hW S hM hR q y1.1 : ℝ) : ℂ) • ν y1.1 - ((hW S hM hR q y.1 : ℝ) : ℂ) • ν y1.1 = _
      rw [← sub_smul, Complex.ofReal_sub]
    have hlip := hW_lip_dT hM hR hq hme heM hC0 hC y1.1 y.1
    rw [(cubeT hM hR hq hme heM).dF_comm] at hlip
    unfold nrmD dB
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
  have hd0 : ∀ y1 : Bp (cubeT hM hR hq hme heM), 0 ≤ dB (cubeT hM hR hq hme heM) y y1 :=
    fun y1 => ENNReal.toReal_nonneg
  have hn0 : ∀ y1 : Bp (cubeT hM hR hq hme heM), 0 ≤ nrmD (cubeT hM hR hq hme heM) ν y1 :=
    fun y1 => by unfold nrmD; positivity
  have ha4 : 0 ≤ aB (cubeT hM hR hq hme heM) y ^ ((2 : ℤ) + 2) := by
    have := aB_pos (cubeT hM hR hq hme heM) y; positivity
  calc nrmD (cubeT hM hR hq hme heM) ((chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
        CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) y
      = |chiC hM hR (q := q) y.1| * nrmD (cubeT hM hR hq hme heM) (XqD hM hR hq hme heM hG U g) y := by
        unfold nrmD
        rw [hval, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * nrmD (cubeT hM hR hq hme heM) (XqD hM hR hq hme heM hG U g) y :=
        mul_le_mul_of_nonneg_right hchi (by unfold nrmD; positivity)
    _ ≤ bX * aB (cubeT hM hR hq hme heM) y ^ ((2 : ℤ) + 2) *
          ∑ y1 : Bp (cubeT hM hR hq hme heM), Real.exp (-(ρ * dB (cubeT hM hR hq hme heM) y y1)) *
            nrmD (cubeT hM hR hq hme heM) g y1 := by
        rw [one_mul]; exact (hX g y).2 (Finset.mem_univ _)
    _ ≤ bX * aB (cubeT hM hR hq hme heM) y ^ ((2 : ℤ) + 2) *
          ∑ y1 : Bp (cubeT hM hR hq hme heM), Kh * (2 / ρ) *
            (Real.exp (-(ρ / 2 * dB (cubeT hM hR hq hme heM) y y1)) * nrmD (cubeT hM hR hq hme heM) ν y1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y1 _ => ?_) (mul_nonneg hbX ha4)
        calc Real.exp (-(ρ * dB (cubeT hM hR hq hme heM) y y1)) * nrmD (cubeT hM hR hq hme heM) g y1
            ≤ Real.exp (-(ρ * dB (cubeT hM hR hq hme heM) y y1)) *
                (Kh * dB (cubeT hM hR hq hme heM) y y1 * nrmD (cubeT hM hR hq hme heM) ν y1) :=
              mul_le_mul_of_nonneg_left (hg y1) (Real.exp_pos _).le
          _ = Kh * (dB (cubeT hM hR hq hme heM) y y1 * Real.exp (-(ρ * dB (cubeT hM hR hq hme heM) y y1))) *
                nrmD (cubeT hM hR hq hme heM) ν y1 := by ring
          _ ≤ Kh * (2 / ρ * Real.exp (-(ρ / 2 * dB (cubeT hM hR hq hme heM) y y1))) *
                nrmD (cubeT hM hR hq hme heM) ν y1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_exp_le hρ) hKh0) (hn0 y1)
          _ = _ := by ring
    _ = _ := by
        rw [← Finset.mul_sum]; ring

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The kernel of `C'_□` in the local sequence**, from a kernel bound of the local block inverse. -/
theorem Cq_kernel_T [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) :
    BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (CqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ
      (Real.sqrt N * Kc) (-4) θ := by
  classical
  set T := cubeT hM hR hq hme heM
  set C := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) with hCd
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hsN := Real.sqrt_nonneg (N : ℝ)
  intro ν y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  set b := toBP T y.1 y.2 with hbd
  have hpb : ptOfBP T b = y.1 := ptOfBP_toBP T y.1 y.2
  have hval : (CqD hM hR hq hme heM hG U ν) y.1 = C (RpL T ν) b := dif_pos y.2
  set μ := RpL T ν with hμd
  have hdec : μ = ∑ b' : SequenceIndex.BPt T, Pi.single b' (μ b') := (Finset.univ_sum_single μ).symm
  have hCsum : C μ b = ∑ b' : SequenceIndex.BPt T, C (Pi.single b' (μ b')) b := by
    conv_lhs => rw [hdec]
    rw [map_sum, Finset.sum_apply]
  set F : Site (SequenceAverages.N0 S) → ℝ := fun z => Real.exp (-(θ * T.dF y.1 z)) * ‖ν z‖ with hFd
  have hLi : (0 : ℝ) ≤ ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ := by positivity
  have hterm : ∀ b' : SequenceIndex.BPt T, ‖C (Pi.single b' (μ b')) b‖ ≤
      Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ * F (ptOfBP T b') := by
    intro b'
    have h1 := hloc b b' (μ b')
    rw [hpb] at h1
    have hν : hs (μ b') ≤ ‖ν (ptOfBP T b')‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
    calc ‖C (Pi.single b' (μ b')) b‖ ≤ Real.sqrt N * hs (C (Pi.single b' (μ b')) b) := norm_le_sqrt_hs _
      _ ≤ Real.sqrt N * (Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ *
            (Real.exp (-(θ * T.dF y.1 (ptOfBP T b'))) * hs (μ b'))) :=
          mul_le_mul_of_nonneg_left h1 hsN
      _ ≤ Real.sqrt N * (Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ *
            (Real.exp (-(θ * T.dF y.1 (ptOfBP T b'))) * ‖ν (ptOfBP T b')‖)) := by gcongr
      _ = _ := by simp only [hFd]; ring
  have hsumF : ∑ b' : SequenceIndex.BPt T, F (ptOfBP T b') = ∑ y' : Bp T, F y'.1 := by
    rw [sum_BPt T (fun b' => F (ptOfBP T b')), Finset.sum_coe_sort (detB T.toDomSeq) F]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [dif_pos hz, ptOfBP_toBP T z hz]
  have hpow : aB T y ^ (-4 : ℤ) = ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ := by
    unfold aB
    rw [zpow_neg, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_mul, mul_comm]
  have hK0 : 0 ≤ Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ := by positivity
  show ‖(CqD hM hR hq hme heM hG U ν) y.1‖ ≤ _
  rw [hval, hCsum, hpow]
  calc ‖∑ b' : SequenceIndex.BPt T, C (Pi.single b' (μ b')) b‖
      ≤ ∑ b' : SequenceIndex.BPt T, ‖C (Pi.single b' (μ b')) b‖ := norm_sum_le _ _
    _ ≤ ∑ b' : SequenceIndex.BPt T, Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ *
          F (ptOfBP T b') := Finset.sum_le_sum fun b' _ => hterm b'
    _ = Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc y.1))⁻¹ * ∑ y' : Bp T, F y'.1 := by
        rw [← Finset.mul_sum, hsumF]
    _ = _ := by
        simp only [hFd, dB, nrmD]
        rfl

end WalkLocal
end CoreLean

end
