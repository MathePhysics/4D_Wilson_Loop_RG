/-
The term `K(h_□)v` of the factor `V_□` at a site (BALABAN_CORE.tex, the proof of `thm:walks` for `G`: "The value
`(K(h_□)v)(x)` vanishes unless `x` lies within the distance `2La_j` of the support of `h_□`, in which case `y ∈ □`"),
on the fine model:
* `K_far`: at a site at the distance more than `Ma_j` from the centre, `(K(h_□)v)(x) = -(A_s(h_□v))(x) = 0`
  (`Asop_zero_near`): the sites within `2` of `x` lie outside the support of `h_□`, and a box through `(x, κ)` which meets
  the support has the scale at most `j + 2` (`Xc_scale`, `sc_le_of_near`), so that it lies within `4L^{j+2}a₀` of `x`;
  this uses `12L² ≤ M`;
* `K_near_eq`: at a site within `Ma_j` of the centre, `K(h_□)v` of the given sequence is that of the local one
  (`constraintOp_local`), which `Kterm_site` bounds.

* `K_far`, `K_near_eq`.
-/
module

public import CoreLean.WalkAsLocal

@[expose] public section

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
include hq in
/-- **`K(h_□)v` vanishes far from the centre.** -/
theorem K_far_of_support [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    (hsupport : ∀ z, h z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1)
    (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q))) :
    (HL (h) (Asop S hG U v) - Asop S hG U (HL (h) v)) κ x = 0 := by
  have hsM := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- the distance of a site from the centre through the `ℓ^∞`-distance
  have hd : ∀ z z' : Site (SequenceAverages.N0 S), dist (S.ef z) (cubeC hM hR (q := q)) ≤
      dist (S.ef z') (cubeC hM hR (q := q)) + (Blocks.dinf z z' : ℝ) * eta S.L S.k := fun z z' => by
    have e : dist (S.ef z) (S.ef z') = (Blocks.dinf z z' : ℝ) * eta S.L S.k := by
      rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) z z'
    have := dist_triangle (S.ef z) (S.ef z') (cubeC hM hR (q := q))
    linarith
  have hsMe : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hML' : 12 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
  have hLq : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
  have hη12 : 12 * eta S.L S.k ≤ sM S q.1 := by
    rw [hsMe]
    have h1 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := le_trans (by nlinarith) hML'
    have := mul_le_mul h1 hLq zero_le_one (by positivity)
    nlinarith
  -- `h_□ = 0` at `x`
  have hx0 : h x = 0 := by
    by_contra h0
    have := hsupport _ h0
    linarith
  rw [Pi.sub_apply, Pi.sub_apply]
  show ((h x : ℝ) : ℂ) • Asop S hG U v κ x - Asop S hG U (HL (h) v) κ x = 0
  rw [hx0, Complex.ofReal_zero, zero_smul, zero_sub, neg_eq_zero]
  -- the support of `h_□v`
  have hz0 : ∀ ν z, h z = 0 → (HL (h) v) ν z = 0 := fun ν z hz => by
    show ((h z : ℝ) : ℂ) • v ν z = 0
    rw [hz, Complex.ofReal_zero, zero_smul]
  refine Asop_zero_near S hG hn U _ x κ (fun ν z hz => hz0 ν z ?_) (fun q' hq' hxq b hb => hz0 _ _ ?_)
  · -- the sites near `x`
    by_contra h0
    have h1 := hsupport _ h0
    have h2 := hd x z
    have hzx : (Blocks.dinf x z : ℝ) ≤ 2 := by rw [Blocks.dinf_comm]; exact_mod_cast hz
    have : (Blocks.dinf x z : ℝ) * eta S.L S.k ≤ 2 * eta S.L S.k := mul_le_mul_of_nonneg_right hzx heta.le
    linarith
  · -- the boxes through `(x, κ)`
    by_contra h0
    obtain ⟨j, y, μ'⟩ := q'
    have hb1 : b.1 ∈ Xc S j y μ' := (Finset.mem_filter.1 hb).2.1
    have hx1 : x ∈ Xc S j y μ' := (Finset.mem_filter.1 hxq).2.1
    have h1 := hsupport _ h0
    have hsc := sc_le_of_near hM hR hq (x := b.1) (by linarith)
    have hj := Xc_scale S hRMS hq' hb1
    have hj2 : j ≤ (q.1 : ℕ) + 2 := by omega
    have hdxy := (dinf_Xc S hx1).1
    have hdby := (dinf_Xc S hb1).1
    have hdxb : (Blocks.dinf x b.1 : ℝ) ≤ 4 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      have h3 : Blocks.dinf x b.1 ≤ Blocks.dinf x y + Blocks.dinf y b.1 := Blocks.dinf_triangle _ _ _
      rw [Blocks.dinf_comm y b.1] at h3
      have h4 : (Blocks.dinf x b.1 : ℝ) ≤ 4 * (S.L : ℝ) ^ j := by
        have : Blocks.dinf x b.1 ≤ 4 * S.L ^ j := by omega
        exact_mod_cast this
      exact h4.trans (by gcongr)
    have h5 := hd x b.1
    have h6 : 4 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * eta S.L S.k ≤ sM S q.1 / 3 := by
      rw [hsMe, pow_add]
      have : 4 * ((S.L : ℝ) ^ (q.1 : ℕ) * (S.L : ℝ) ^ 2) * eta S.L S.k * 3 ≤
          (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by
        have := mul_le_mul_of_nonneg_left hML' (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)
        nlinarith
      linarith
    have : (Blocks.dinf x b.1 : ℝ) * eta S.L S.k ≤ 4 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * eta S.L S.k :=
      mul_le_mul_of_nonneg_right hdxb heta.le
    linarith

include hq in
/-- **Near the centre `K(h_□)v` is that of the local sequence.** -/
theorem K_near_eq_for_cutoff [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hM2 : 2 ≤ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) :
    (HL (h) (Asop S hG U v) - Asop S hG U (HL (h) v)) κ x =
      (HL (h) (AsT hM hR hq hme heM hG U v) - AsT hM hR hq hme heM hG U (HL (h) v)) κ x := by
  have hloc : ∀ w : Fin 4 → Site (SequenceAverages.N0 S) → Mat,
      Asop S hG U w κ x = AsT hM hR hq hme heM hG U w κ x := fun w => by
    have hc := constraintOp_local hM hR hq hme heM hM2 hRMS hRMT hn U ((1 : ℝ) : ℂ) w hx κ
    have e1 : Asop S hG U w κ x = hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') U w κ x +
        (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U) w κ x +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) w κ x := rfl
    have e2 : AsT hM hR hq hme heM hG U w κ x = hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') U w κ x +
        (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U) w κ x +
        SequenceAverages.constraintOp TT (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) w κ x := rfl
    rw [e1, e2, hc]
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  show ((h x : ℝ) : ℂ) • Asop S hG U v κ x - Asop S hG U (HL (h) v) κ x =
    ((h x : ℝ) : ℂ) • AsT hM hR hq hme heM hG U v κ x - AsT hM hR hq hme heM hG U (HL (h) v) κ x
  rw [hloc, hloc]

open scoped Classical in
include hq in
/-- The elliptic commutator of the torus walk cutoff vanishes outside its cube. -/
theorem K_far [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q))) :
    (HL (hW S hM hR q) (Asop S hG U v) - Asop S hG U (HL (hW S hM hR q) v)) κ x = 0 := by
  exact K_far_of_support hM hR hq hG hML hRMS hn U (hW S hM hR q)
    (fun _ hz => dist_lt_of_hW_ne hM hR hz) v κ hx

include hq in
/-- The elliptic commutator of the torus walk cutoff uses the local sequence inside its cube. -/
theorem K_near_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hM2 : 2 ≤ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) :
    (HL (hW S hM hR q) (Asop S hG U v) - Asop S hG U (HL (hW S hM hR q) v)) κ x =
      (HL (hW S hM hR q) (AsT hM hR hq hme heM hG U v) - AsT hM hR hq hme heM hG U (HL (hW S hM hR q) v)) κ x := by
  exact K_near_eq_for_cutoff hM hR hq hme heM hG hM2 hRMS hRMT hn U (hW S hM hR q) v κ hx

end WalkLocal
end CoreLean

end
