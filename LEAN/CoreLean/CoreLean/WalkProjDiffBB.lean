/-
Block bounds used in the proof of `lem:projection-difference` (BALABAN_CORE.tex): the gain of a block bound from a
distance between its outputs and the support of its inputs ("the local points outside `□̃¹` are at the distance
`d_□ ≥ d ≥ M/L³` from the points of `□`, so that `(1 - χ₁)C_□`, on the functions supported in `□`, has … the block
bound `(B_sf e^{-½δM/L³}, -4, ½δ)`"), a multiplication of the outputs, and the passage of a local block bound to the
given data ("which holds in the given sequence, its points lying in `□̃¹` and `d_□ ≥ d`").

* `BBon_gain`, `BB_gain`; `BB_hmul_out`, `BB_pre_hmul`;
* `inC`, `inC_near`, `dF_far_in`: the indicator of the points of `□` (the sites within `Ma_j` of the centre), and the
  distance `M/L³` between these and the sites beyond `2Ma_j`;
* `BB_given_of_local`: a local block bound of `T`, read as a bound of `φTψ` in the given data, for multipliers `φ`, `ψ`
  supported within `2Ma_j` of the centre.
-/
module

public import CoreLean.WalkProjDiffAlg

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace BlockCalc

variable {β : Type*} {V₁ V₂ : Type*}

/-- **The gain from a distance**: if the outputs in `Xo` lie at a distance at least `D` from the support `Ys` of the
inputs, a block bound at the rate `δ` gives one at the rate `δ/2` with the factor `e^{-(δ/2)D}`. -/
theorem BBon_gain {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : V₁ → V₂} {Xo Xi Ys : Finset β} {b δ D : ℝ} {p : ℤ} (hδ : 0 ≤ δ)
    (hba : ∀ y ∈ Xo, 0 ≤ b * a y ^ p) (hfar : ∀ y ∈ Xo, ∀ y' ∈ Ys, D ≤ d y y')
    (h : BBon a d T nrm₁ nrm₂ Xo Xi Ys b p δ) :
    BBon a d T nrm₁ nrm₂ Xo Xi Ys (b * Real.exp (-(δ / 2 * D))) p (δ / 2) := by
  intro f hf y
  refine ⟨(h f hf y).1, fun hy => ((h f hf y).2 hy).trans ?_⟩
  have hE := (Real.exp_pos (-(δ / 2 * D))).le
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (b := ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y')
    (c := Real.exp (-(δ / 2 * D)) * ∑ y' ∈ Xi, Real.exp (-(δ / 2 * d y y')) * nrm₁ f y') ?_ (hba y hy)) (by ring)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y' _ => ?_
  by_cases hy' : y' ∈ Ys
  · have hD := hfar y hy y' hy'
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hn₁ _ _)
    nlinarith
  · simp [hf y' hy']

end BlockCalc

namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma nrmD_hmul (T : SeqDom) (φ : Site (SequenceAverages.N0 T) → ℝ) (v : Site (SequenceAverages.N0 T) → Mat)
    (y : Bp T) : nrmD T (hmul φ v) y = |φ y.1| * nrmD T v y := by
  unfold nrmD hmul; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

open scoped Classical in
/-- **A multiplication of the outputs** by `φ` with `|φ| ≤ 1`: the outputs lie where `φ` does not vanish. -/
theorem BB_hmul_out (T : SeqDom) {Top : (Site (SequenceAverages.N0 T) → Mat) → (Site (SequenceAverages.N0 T) → Mat)}
    {φ : Site (SequenceAverages.N0 T) → ℝ} (hφ1 : ∀ z, |φ z| ≤ 1) {Xi : Finset (Bp T)} {b δ : ℝ} {p : ℤ}
    (h : BB (aB T) (dB T) Top (nrmD T) (nrmD T) Finset.univ Xi b p δ) :
    BB (aB T) (dB T) (fun f => hmul φ (Top f)) (nrmD T) (nrmD T) (Finset.univ.filter fun y => φ y.1 ≠ 0) Xi b p δ := by
  intro f y
  refine ⟨fun hy => ?_, fun _ => ?_⟩
  · have h0 : φ y.1 = 0 := by
      by_contra h0; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    rw [nrmD_hmul, h0, abs_zero, zero_mul]
  · rw [nrmD_hmul]
    exact (mul_le_of_le_one_left (nrmD_nonneg _ _ _) (hφ1 y.1)).trans ((h f y).2 (Finset.mem_univ _))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The indicator of `□`**: the sites within `Ma_j` of the centre. -/
def inC (x : Site (SequenceAverages.N0 S)) : ℝ :=
  if dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 then 1 else 0

lemma inC_near : NearSupp hM hR (q := q) (inC hM hR (q := q)) := fun z hz => by
  have hs := sM_pos (S := S) q.1
  unfold inC at hz
  by_cases h : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1
  · linarith
  · exact absurd (if_neg h) hz

lemma inC_abs (x : Site (SequenceAverages.N0 S)) : |inC hM hR (q := q) x| ≤ 1 := by
  unfold inC; split_ifs <;> norm_num

lemma chiC_abs (x : Site (SequenceAverages.N0 S)) : |chiC hM hR (q := q) x| ≤ 1 := by
  unfold chiC; split_ifs <;> norm_num

lemma one_sub_chiC_abs (x : Site (SequenceAverages.N0 S)) : |1 - chiC hM hR (q := q) x| ≤ 1 := by
  unfold chiC; split_ifs <;> norm_num

lemma inC_ne {x : Site (SequenceAverages.N0 S)} (h : inC hM hR (q := q) x ≠ 0) :
    dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
  unfold inC at h
  by_contra h'
  exact h (if_neg h')

lemma one_sub_chiC_ne {x : Site (SequenceAverages.N0 S)} (h : 1 - chiC hM hR (q := q) x ≠ 0) :
    2 * sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q)) := by
  unfold chiC at h
  by_contra h'
  exact h (by rw [if_pos (not_lt.1 h')]; ring)

include hq in
/-- **A site beyond `2Ma_j` and a site of `□` are at the weighted distance at least `M/L³`.** -/
theorem dF_far_in {y z : Site (SequenceAverages.N0 S)} (hy : 2 * sM S q.1 < dist (S.ef y) (cubeC hM hR (q := q)))
    (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1) : (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF y z := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hs := sM_pos (S := S) q.1
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    nlinarith
  have hsc : (S.toDomSeq).sc z ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  have hd1 : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ dist1 (S.ef z) (S.ef y) := by
    have htri := dist_triangle (S.ef y) (S.ef z) (cubeC hM hR (q := q))
    have h1 : sM S q.1 ≤ dist (S.ef z) (S.ef y) := by rw [dist_comm]; linarith
    have e : 1 * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = sM S q.1 := by
      rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
      unfold sM; push_cast; ring
    rw [e]
    exact h1.trans (dist_le_dist1 _ _)
  have hscale : (S.toContSeq).D.scale (S.ef z) ≤ (q.1 : ℕ) + 1 := by rw [scale_ef]; exact hsc
  have h1 := (S.toContSeq).cube_distance_i hM0 hMR one_pos le_rfl hscale hd1
  rw [S.dF_comm]
  show _ ≤ (wdist (S.toContSeq).D (S.ef z) (S.ef y)).toReal
  rw [one_mul] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h1

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- The spacings of the two sequences agree within `3Ma_j` of the centre. -/
lemma aB_local_eq {y : Site (SequenceAverages.N0 S)} (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1)
    (hyS : y ∈ detB S.toDomSeq) (hyT : y ∈ detB (TT).toDomSeq) : aB TT ⟨y, hyT⟩ = aB S ⟨y, hyS⟩ := by
  unfold aB
  rw [sc_near_eq hM hR hq hme heM hy]

open scoped Classical in
include hq in
/-- **A local block bound read in the given data**: if `Tψ` has, in the local sequence, the block bound `(b, p, δ)`
from the points where `ψ` does not vanish, then `φTψ` has the block bound `(b, p, δ)` in the given data, from the
points where `ψ` does not vanish to those where `φ` does not vanish, for multipliers `φ`, `ψ` supported within `2Ma_j`
of the centre and `|φ| ≤ 1`: there the two determining sets and the spacings coincide, and `d ≤ d_□`. -/
theorem BB_given_of_local {Top : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {φ ψ : Site (SequenceAverages.N0 S) → ℝ} (hφ : NearSupp hM hR (q := q) φ) (hψ : NearSupp hM hR (q := q) ψ)
    (hφ1 : ∀ z, |φ z| ≤ 1) {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hT : BB (aB TT) (dB TT) (fun f => Top (hmul ψ f)) (nrmD TT) (nrmD TT) Finset.univ
      (Finset.univ.filter fun y' : Bp TT => ψ y'.1 ≠ 0) b p δ) :
    BB (aB S) (dB S) (fun f => hmul φ (Top (hmul ψ f))) (nrmD S) (nrmD S)
      (Finset.univ.filter fun y : Bp S => φ y.1 ≠ 0) (Finset.univ.filter fun y : Bp S => ψ y.1 ≠ 0) b p δ := by
  have hs := sM_pos (S := S) q.1
  intro f y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h0 : φ y.1 = 0 := by
      by_contra h0; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    rw [nrmD_hmul, h0, abs_zero, zero_mul]
  have hφy : φ y.1 ≠ 0 := (Finset.mem_filter.1 hy).2
  have hyc := hφ y.1 hφy
  have hyT : y.1 ∈ detB (TT).toDomSeq := (detB_near_iff hM hR hq hme heM (y := y.1) (by linarith)).2 y.2
  have hT' := (hT f ⟨y.1, hyT⟩).2 (Finset.mem_univ _)
  have haB : aB TT ⟨y.1, hyT⟩ = aB S y := aB_local_eq hM hR hq hme heM (by linarith) y.2 hyT
  rw [haB] at hT'
  have hba : 0 ≤ b * aB S y ^ p := mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  rw [nrmD_hmul]
  refine (mul_le_of_le_one_left (nrmD_nonneg _ _ _) (hφ1 y.1)).trans ?_
  refine (le_of_eq_of_le rfl hT').trans (mul_le_mul_of_nonneg_left ?_ hba)
  -- the sum over the local points
  set F : Site (SequenceAverages.N0 S) → ℝ := fun z =>
    if ψ z ≠ 0 then Real.exp (-(δ * (TT).dF y.1 z)) * ‖f z‖ else 0 with hFd
  have hF0 : ∀ z, 0 ≤ F z := fun z => by
    simp only [hFd]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · exact le_rfl
  have hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := fun z hz0 => by
    have hψz : ψ z ≠ 0 := fun h0 => hz0 (by simp only [hFd, h0, ne_eq, not_true_eq_false, if_false])
    have := hψ z hψz
    linarith
  calc ∑ y' ∈ Finset.univ.filter (fun y' : Bp TT => ψ y'.1 ≠ 0), Real.exp (-(δ * dB TT ⟨y.1, hyT⟩ y')) * nrmD TT f y'
      = ∑ y' : Bp TT, F y'.1 := by
        rw [Finset.sum_filter]; rfl
    _ ≤ ∑ y' : Bp S, F y'.1 := sum_BpT_le hM hR hq hme heM F hF0 hFs
    _ ≤ ∑ y' ∈ Finset.univ.filter (fun y : Bp S => ψ y.1 ≠ 0), Real.exp (-(δ * dB S y y')) * nrmD S f y' := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y' _ => ?_
        simp only [hFd]
        split_ifs
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have hdd : S.dF y.1 y'.1 ≤ (TT).dF y.1 y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
          have := mul_le_mul_of_nonneg_left hdd hδ
          unfold dB
          linarith
        · exact le_rfl

open scoped Classical in
/-- **A multiplication of the inputs** by `ψ` with `|ψ| ≤ 1`: the inputs lie where `ψ` does not vanish. -/
theorem BB_pre_hmul (T : SeqDom) {Top : (Site (SequenceAverages.N0 T) → Mat) → (Site (SequenceAverages.N0 T) → Mat)}
    {ψ : Site (SequenceAverages.N0 T) → ℝ} (hψ1 : ∀ z, |ψ z| ≤ 1) {Xo : Finset (Bp T)} {b δ : ℝ} {p : ℤ}
    (hb : 0 ≤ b) (h : BB (aB T) (dB T) Top (nrmD T) (nrmD T) Xo Finset.univ b p δ) :
    BB (aB T) (dB T) (fun f => Top (hmul ψ f)) (nrmD T) (nrmD T) Xo (Finset.univ.filter fun y => ψ y.1 ≠ 0) b p δ := by
  intro f y
  refine ⟨(h (hmul ψ f) y).1, fun hy => ((h (hmul ψ f) y).2 hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb (zpow_pos (aB_pos T y) _).le)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun y' _ => ?_
  rw [nrmD_hmul]
  split_ifs with h0
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (nrmD_nonneg _ _ _) (hψ1 _)) (Real.exp_pos _).le
  · push_neg at h0
    rw [h0, abs_zero, zero_mul, mul_zero]

/-- **The gain from a distance** for a block bound: outputs in `Xo` at a distance at least `D` from the inputs in
`Xi`. -/
theorem BB_gain {β : Type*} {V₁ V₂ : Type*} {a : β → ℝ} {d : β → β → ℝ}
    {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : V₁ → V₂} {Xo Xi : Finset β}
    {b δ D : ℝ} {p : ℤ} (hδ : 0 ≤ δ) (hba : ∀ y ∈ Xo, 0 ≤ b * a y ^ p) (hfar : ∀ y ∈ Xo, ∀ y' ∈ Xi, D ≤ d y y')
    (h : BB a d T nrm₁ nrm₂ Xo Xi b p δ) : BB a d T nrm₁ nrm₂ Xo Xi (b * Real.exp (-(δ / 2 * D))) p (δ / 2) := by
  intro f y
  refine ⟨(h f y).1, fun hy => ((h f y).2 hy).trans ?_⟩
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (b := ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y')
    (c := Real.exp (-(δ / 2 * D)) * ∑ y' ∈ Xi, Real.exp (-(δ / 2 * d y y')) * nrm₁ f y') ?_ (hba y hy)) (by ring)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y' hy' => ?_
  have hD := hfar y hy y' hy'
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hn₁ _ _)
  nlinarith

end WalkLocal
end CoreLean

end
