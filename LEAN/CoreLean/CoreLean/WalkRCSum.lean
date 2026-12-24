/-
The block bound of the remainder `R_C` of the block inverse on the corner (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse: "A point of `𝐁` lies in at most `48` cubes of `𝒟`, so that at most
`48` cubes contribute at a pair of points, those which contain the second point; hence `R_C` has the block bound
`(C_rc M⁻¹, 0, δ/16)`"): each term of `R_C = -Σ_□((1 - χ_□)Xh_□ + χ_□(X - Y_□)h_□ + [χ_□X_□, h_□])C_□h_□` is the sum
of the far, the middle, and the commutator part (`RCterm_eq`), whose block bounds from `ptsB(□)` (`RC_far`, `RC_mid`,
`RC_comm`) add up (`BB_add`); the projection `E` costs `√N` (`nrmD_EB_le`); the indices which are not cubes of `𝒟`
contribute `0`; and the sum over the cubes counts each source point at most `48` times (`BB_sum_count`,
`card_ptsB_le`).

* `nrmD_EB_le`, `RCterm_eq`, `RC_term_E`, `RCtot`, `RC_E_total`.
-/
module

public import CoreLean.WalkRCComm2
public import CoreLean.WalkBlockIdentityFine
public import CoreLean.WalkCount

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The projection `E` on the data costs `√N`.** -/
lemma nrmD_EB_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (f : Site (SequenceAverages.N0 S) → Mat)
    (y : Bp S) : nrmD S (EB hG f) y ≤ Real.sqrt N * nrmD S f y := by
  show ‖extB S (piFun hG _ (RpL S f)) y.1‖ ≤ _
  rw [show extB S (piFun hG _ (RpL S f)) y.1 = piProj hG (RpL S f (toBP S y.1 y.2)) from dif_pos y.2]
  show ‖piProj hG (f (ptOfBP S (toBP S y.1 y.2)))‖ ≤ _
  rw [ptOfBP_toBP S y.1 y.2]
  exact opNorm_proj_le hG _

/-- **One term of `R_C` is the sum of the far, the middle, and the commutator part.** -/
lemma RCterm_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Mat) :
    (RCterm' (XgD S hG U) (YqD hM hR hq hme heM hG U) (XqD hM hR hq hme heM hG U) (chiq hM hR q)
      (CoreLean.WalkLocal.hq hM hR q) (CqD hM hR hq hme heM hG U) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) g =
      ((fun g => hmul (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U g)) ∘
          (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)))) g +
        ((fun w => hmul (chiC hM hR (q := q)) (XgD S hG U w - YqD hM hR hq hme heM hG U w)) ∘
          (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)))) g +
        ((fun ν => (chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
            CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) ∘
          (fun f => CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))) g := by
  unfold RCterm'
  simp only [LinearMap.add_apply, Module.End.mul_apply, Function.comp]
  congr 2
  funext z
  show (XgD S hG U _) z - ((chiC hM hR (q := q) z : ℝ) : ℂ) • (XgD S hG U _) z =
    ((1 - chiC hM hR (q := q) z : ℝ) : ℂ) • (XgD S hG U _) z
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

/-- **The block bound of one term of `R_CE` from `ptsB(□)`**, from those of its three parts. -/
theorem RC_term_E [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {b1 b2 b3 δ1 δ2 δ3 δ : ℝ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hδ1 : δ ≤ δ1) (hδ2 : δ ≤ δ2)
    (hδ3 : δ ≤ δ3)
    (hfar : BB (aB S) (dB S)
      ((fun g => hmul (fun z => 1 - chiC hM hR (q := q) z) (XgD S hG U g)) ∘
        (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))))
      (nrmD S) (nrmD S) (farF hM hR (q := q)) (ptsB hM hR q) b1 (2 + 2 + -4) δ1)
    (hmid : BB (aB S) (dB S)
      ((fun w => hmul (chiC hM hR (q := q)) (XgD S hG U w - YqD hM hR hq hme heM hG U w)) ∘
        (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) b2 (2 + 2 + -4) δ2)
    (hcomm : BB (aB S) (dB S)
      ((fun ν => (chiq hM hR q * XqD hM hR hq hme heM hG U * CoreLean.WalkLocal.hq hM hR q -
          CoreLean.WalkLocal.hq hM hR q * (chiq hM hR q * XqD hM hR hq hme heM hG U) :
            Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) ν) ∘
        (fun f => CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f)))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) b3 (2 + 2 + -4) δ3) :
    BB (aB S) (dB S)
      (fun f => (RCterm' (XgD S hG U) (YqD hM hR hq hme heM hG U) (XqD hM hR hq hme heM hG U) (chiq hM hR q)
        (CoreLean.WalkLocal.hq hM hR q) (CqD hM hR hq hme heM hG U) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) ((b1 + b2 + b3) * Real.sqrt N) (2 + 2 + -4) δ := by
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hap : ∀ y, 0 < aB S y ^ ((2 : ℤ) + 2 + -4) := fun y => zpow_pos (aB_pos S y) _
  have hsub : ∀ (u v : Site (SequenceAverages.N0 S) → Mat) y, nrmD S (u + v) y ≤ nrmD S u y + nrmD S v y :=
    fun u v y => norm_add_le _ _
  have h1 := BB_rate_mono hd hnD (fun y _ => mul_nonneg hb1 (hap y).le) hδ1
    (BB_out_univ hnD (fun y => mul_nonneg hb1 (hap y).le) hfar)
  have h2 := BB_rate_mono hd hnD (fun y _ => mul_nonneg hb2 (hap y).le) hδ2 hmid
  have h3 := BB_rate_mono hd hnD (fun y _ => mul_nonneg hb3 (hap y).le) hδ3 hcomm
  have h123 := BB_add hsub hnD (BB_add hsub hnD h1 h2) h3
  have hE := BB_diag_right (fun y => dF_self S y.1) hnD hnD (Real.sqrt_nonneg (N : ℝ)) h123
    (fun f y => nrmD_EB_le hG f y) (fun y _ => mul_nonneg (by positivity) (hap y).le)
  convert hE using 1
  funext f
  exact RCterm_eq hM hR hq hme heM hG U (EB hG f)

open scoped Classical in
/-- **`R_C`**: `-Σ_□((1 - χ_□)Xh_□ + χ_□(X - Y_□)h_□ + [χ_□X'_□, h_□])C'_□h_□` over all indices. -/
def RCtot [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  -∑ q, RCterm' (XgD S hG U) (YqA hM hR hme heM hG U q) (XqA hM hR hme heM hG U q) (chiq hM hR q)
    (CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U q)

open scoped Classical in
/-- **The block bound of `R_CE`**: the sum over the cubes, each source point in at most `48` sets `ptsB(□)`. -/
theorem RC_E_total [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {bR δ : ℝ} (hbR : 0 ≤ bR)
    (hterm : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      BB (aB S) (dB S)
        (fun f => (RCterm' (XgD S hG U) (YqD hM hR hq hme heM hG U) (XqD hM hR hq hme heM hG U) (chiq hM hR q)
          (CoreLean.WalkLocal.hq hM hR q) (CqD hM hR hq hme heM hG U) :
            Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f))
        (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) bR (2 + 2 + -4) δ) :
    BB (aB S) (dB S) (fun f => RCtot hM hR hme heM hG U (EB hG f)) (nrmD S) (nrmD S) Finset.univ Finset.univ
      (48 * bR) (2 + 2 + -4) δ := by
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hap : ∀ y, 0 < aB S y ^ ((2 : ℤ) + 2 + -4) := fun y => zpow_pos (aB_pos S y) _
  -- every index, the non-cubes contributing `0`
  have hT : ∀ q, BB (aB S) (dB S)
      (fun f => (RCterm' (XgD S hG U) (YqA hM hR hme heM hG U q) (XqA hM hR hme heM hG U q) (chiq hM hR q)
        (CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U q) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) bR (2 + 2 + -4) δ := fun q => by
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [YqA, XqA, CqA, dif_pos hq]
      exact hterm q hq
    · intro f y
      refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
      have h0 : (RCterm' (XgD S hG U) (YqA hM hR hme heM hG U q) (XqA hM hR hme heM hG U q) (chiq hM hR q)
          (CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U q) :
            Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) = 0 := by
        unfold RCterm'; rw [hq_zero hM hR hq]; simp
      rw [h0]
      show ‖((0 : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f)) y.1‖ ≤ _
      rw [LinearMap.zero_apply, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hbR (hap y).le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hnD _ _))
  have hsum := BB_sum_count hnD (fun y => mul_nonneg hbR (hap y).le)
    (fun f y => by unfold nrmD; rw [Finset.sum_apply]; exact norm_sum_le _ _) hT (card_ptsB_le hM hR hM3)
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun hy => ?_⟩
  have h := (hsum f y).2 hy
  have e : nrmD S (RCtot hM hR hme heM hG U (EB hG f)) y =
      nrmD S (∑ q, (RCterm' (XgD S hG U) (YqA hM hR hme heM hG U q) (XqA hM hR hme heM hG U q) (chiq hM hR q)
        (CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U q) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f)) y := by
    unfold RCtot nrmD
    rw [LinearMap.neg_apply, LinearMap.sum_apply, Pi.neg_apply, norm_neg]
  rw [e]
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end WalkLocal
end CoreLean

end
