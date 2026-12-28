module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import CoreLean.WilsonLoop.Core.TailPotentials

@[expose] public section

/-!
# The bounds of the mean and of the localised mean

`lem:mean-admissible` and `eq:inner-mean` of `lem:inner-mean` (Core, `BALABAN_CORE.tex`).

* `IsWalkFamily.norm_tsum_le_split`: the value at a bond `c` of the sum of a family of walk terms at data which are at most `t₁` within the weighted
  distance `D` of `c` and at most `t₂` everywhere is at most `N_𝒟Bc₁(¼, δ)(t₁ + e^{-δD/4}t₂)`.
* `ActStep.norm_localMean_le` (`lem:mean-admissible`(i)), at every admissible pair; `ActStep.IsInnerMean.norm_le` (`eq:inner-mean`), at the background.
  The constant is `ActNums.meanBd`, the number `C_W` of the Core.
* `norm_sub_conjTranspose_le`: a holomorphic function in a disc of the radius `R` which is Hermitean on the real axis and at most `B` has at an
  imaginary point `z` an anti-Hermitean part of at most `B|z|/R` (`lem:mean-admissible`(ii), with half of the constant of the Core).
* `ActStep.norm_localMean_sub_conjTranspose_le`: `lem:mean-admissible`(ii).
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The part in `i𝔤` -/

/-- **The anti-Hermitean part at an imaginary point** of a holomorphic function which is Hermitean on the real axis. -/
theorem norm_sub_conjTranspose_le {φ : ℂ → Mat} {R B : ℝ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R))
    (hr : ∀ x : ℝ, |x| < R → (φ x)ᴴ = φ x) (hB : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖φ z‖ ≤ B) {z : ℂ} (hz : ‖z‖ < R) (hzi : star z = -z) :
    ‖φ z - (φ z)ᴴ‖ ≤ 2 * (B / R * ‖z‖) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have hball : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) R ↔ ‖w‖ < R := fun w => mem_ball_zero_iff
  -- the reflected function
  set ψ : ℂ → Mat := star ∘ φ ∘ (starRingEnd ℂ) with hψ
  have hψd : DifferentiableOn ℂ ψ (Metric.ball 0 R) := fun w hw => by
    have hw' : (starRingEnd ℂ) w ∈ Metric.ball (0 : ℂ) R := (hball _).2 (by rw [RCLike.norm_conj]; exact (hball w).1 hw)
    have h1 := ((hφ _ hw').differentiableAt (Metric.isOpen_ball.mem_nhds hw')).star_conj
    rw [Complex.conj_conj] at h1
    exact h1.differentiableWithinAt
  have hE : Set.EqOn φ ψ (Metric.ball 0 R) := by
    refine (hφ.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hψd.analyticOnNhd Metric.isOpen_ball)
      (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) ?_
    have h1 : Filter.Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [Complex.ofReal_zero] at this
      · exact Complex.ofReal_ne_zero.2 (by positivity)
    refine h1.frequently (Filter.Eventually.frequently ?_)
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hR)
    filter_upwards [h2] with k hk
    show φ _ = (φ ((starRingEnd ℂ) _))ᴴ
    rw [Complex.conj_ofReal, hr _ (by rw [abs_of_pos (by positivity)]; exact hk)]
  -- the odd part
  have hneg : ∀ w ∈ Metric.ball (0 : ℂ) R, -w ∈ Metric.ball (0 : ℂ) R := fun w hw => (hball _).2 (by rw [norm_neg]; exact (hball w).1 hw)
  have hz' := (hball z).2 hz
  have h1 : (φ z)ᴴ = φ (-z) := by
    rw [hE (hneg z hz')]
    show _ = (φ ((starRingEnd ℂ) (-z)))ᴴ
    rw [map_neg, show (starRingEnd ℂ) z = -z from hzi, neg_neg]
  have hd : DifferentiableOn ℂ (fun w => φ w - φ (-w)) (Metric.ball 0 R) :=
    hφ.fun_sub (hφ.fun_comp differentiable_neg.differentiableOn hneg)
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * B) hd (fun w hw => by
    rw [neg_zero, sub_self, mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hB w hw, hB _ (hneg w hw)]) hz'
  rw [neg_zero, sub_self, dist_zero_right, dist_zero_right] at h2
  rw [h1]
  exact h2.trans (le_of_eq (by ring))

/-! ### The bound of a sum of walk terms -/

section Split

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
  {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

theorem IsWalkFamily.norm_tsum_le_split [NeZero N] (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {Φ : Quad S N} (hΦ : ∀ ι, Admissible hD RW 𝔔 (ω ι).X Φ)
    {f : LBond S → Mat} {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (c : LBond S) (h1 : ∀ c', S.dF (cm c) (cm c') < D → ‖f c'‖ ≤ t₁)
    (h2 : ∀ c', ‖f c'‖ ≤ t₂) : (Summable fun ι => K ι Φ f) ∧
      ‖(∑' ι, K ι Φ f) c‖ ≤ countND RW * B * (S.toContSeq).c1 (1 / 4) δ * (t₁ + Real.exp (-(δ / 4 * D)) * t₂) := by
  have hbn := dataKind_isBlockNorm (N := N) S hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := S)
  obtain ⟨hs, -, -, hb⟩ := cparam_block_bound_on (cf := fun _ => 1) (κp := 0) hsep hK hbn hbn hsn hsn hδ (fun ι y y' => norm_one_le_exp hδ _ y y')
    (fun ι _ => hΦ ι) (X := Set.univ) (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)
  simp only [one_smul] at hs hb
  refine ⟨hs f, ?_⟩
  have h3 := hb f (layerInitialCenter c) (Set.mem_univ _)
  have hB := majorant_nonneg hK
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  rw [mul_zero, Real.exp_zero, one_mul, zpow_zero, mul_one] at h3
  have h4 : ∑ y' : Bp S, Real.exp (-(δ / 4 * S.dF (layerInitialCenter c).1 y'.1)) ≤ (S.toContSeq).c1 (1 / 4) δ := by
    refine le_trans (le_of_eq ?_) (S.summation_fine (α := 1 / 4) (by norm_num) hδ hr1 (layerInitialCenter c).2)
    exact (Finset.sum_congr rfl fun y' _ => by rw [one_div, inv_mul_eq_div]).trans
      (Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq) fun x => Real.exp (-(1 / 4 * δ * S.dF (layerInitialCenter c).1 x)))
  have hE := (Real.exp_pos (-(δ / 4 * D))).le
  -- one site
  have h5 : ∀ y' : Bp S, Real.exp (-(δ / 2 * S.dF (layerInitialCenter c).1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y' ≤
      Real.exp (-(δ / 4 * S.dF (layerInitialCenter c).1 y'.1)) * (t₁ + Real.exp (-(δ / 4 * D)) * t₂) := fun y' => by
    have hd := S.dF_nonneg (layerInitialCenter c).1 y'.1
    by_cases hD : S.dF (layerInitialCenter c).1 y'.1 < D
    · have h6 : (dataKind (N := N) S).blk Φ.U f y' ≤ t₁ := dataKind_blk_le S Φ.U f y' (fun c' hc' => h1 c' (by
        rw [← hc', layerInitialCenter_val S hRM c, layerInitialCenter_val S hRM c'] at hD
        exact hD)) ht₁
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (h6.trans (le_add_of_nonneg_right (mul_nonneg hE ht₂))) (hbn.nonneg _ _ _) (Real.exp_pos _).le
      have := mul_nonneg hδ.le hd
      linarith only [this]
    · have h6 : (dataKind (N := N) S).blk Φ.U f y' ≤ t₂ := dataKind_blk_le S Φ.U f y' (fun c' _ => h2 c') ht₂
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_
      calc Real.exp (-(δ / 2 * S.dF (layerInitialCenter c).1 y'.1)) * t₂
          ≤ Real.exp (-(δ / 4 * S.dF (layerInitialCenter c).1 y'.1)) * Real.exp (-(δ / 4 * D)) * t₂ := by
            refine mul_le_mul_of_nonneg_right ?_ ht₂
            rw [← Real.exp_add, Real.exp_le_exp]
            have := mul_le_mul_of_nonneg_left (not_lt.1 hD) (show 0 ≤ δ / 4 by linarith only [hδ])
            linarith only [this]
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht₁) (Real.exp_pos _).le
  refine (le_dataKind_blk S Φ.U _ rfl).trans (h3.trans ?_)
  rw [mul_assoc (countND RW * B)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hND hB)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ) (fun _ _ => Finset.mem_univ _) fun y' _ _ =>
    mul_nonneg (Real.exp_pos _).le (hbn.nonneg _ _ _)).trans ((Finset.sum_le_sum fun y' _ => h5 y').trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h4 (add_nonneg ht₁ (mul_nonneg hE ht₂))

end Split

/-! ### The mean and the localised mean -/

variable [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {r : ℝ}

/-- **The number `C_W = N_𝒟C'_Kc₁(¼, ½δ_Γ)`** of `lem:mean-admissible`. -/
def _root_.CoreLean.WalkFamilies.ActNums.meanBd (F : ActNums) (T : SeqDom) (CD : ℝ) : ℝ :=
  countND F.RW * F.meanC T CD * T.toContSeq.c1 (1 / 4) (F.δI / 2)

/-- The terms of the mean read the data on the outer bonds only. -/
theorem meanK_restr (ι) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) :
    A.meanK Sb ι Φ (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f) = A.meanK Sb ι Φ f := by
  show restrBonds _ (A.KI Sb ι.1.1 Φ (restrBonds _ (A.KΓ (bStarO S n) ι.1.2 Φ (restrBonds _ (restrBonds _ f))))) = _
  rw [restr_twice]
  rfl

theorem norm_restr_le {R : Set (LBond (TT))} {f : LBond (TT) → Mat} {t : ℝ} (ht : 0 ≤ t) {c : LBond (TT)} (h : c ∈ R → ‖f c‖ ≤ t) :
    ‖restrBonds R f c‖ ≤ t := by
  rw [restr_apply]
  split_ifs with hc
  · exact h hc
  · rw [norm_zero]; exact ht

variable {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} {t₁ t₂ D : ℝ} {c : LBond (TT)} (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
  (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h1 : ∀ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), (TT).dF (cm c) (cm c') < D → ‖f c'‖ ≤ t₁)
  (h2 : ∀ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), ‖f c'‖ ≤ t₂)

include hγr hSb ht₁ ht₂ h1 h2

/-- **`lem:mean-admissible`(i)** (`eq:mean-admissible`): if the outer field is at most `t₁` at the bonds within the weighted distance `D` of `b` and at
most `t₂` everywhere, `‖ã(b)‖ ≤ C_W(t₁ + e^{-δ_ΓD/8}t₂)` at every pair which is admissible on `X_r(b)`. -/
theorem norm_localMean_le {Φ : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ) :
    ‖A.localMean Sb r Φ f c‖ ≤ F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂) := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb (A.r1_of (by linarith only [F.δI_pos]))
  have h := ((hb.subtypeP fun ι => (A.meanω Sb ι).Within r ∧ cm c ∈ enl (A.meanω Sb ι).first.1 ((A.meanω Sb ι).first.2 + 4)).norm_tsum_le_split
    A.hRM A.hsep (by linarith only [F.δI_pos]) (A.r1_of (by linarith only [F.δI_pos]))
    (fun ι => hΦ.mono (NearIdx.X_sub (r := r) (y := cm c) A.hsep ι)) ht₁ ht₂ c
    (f := restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f) (fun c' hd => norm_restr_le ht₁ fun hc' => h1 c' hc' hd)
    fun c' => norm_restr_le ht₂ (h2 c')).2
  rw [show F.δI / 2 / 4 = F.δI / 8 by ring] at h
  simp only [A.meanK_restr] at h
  exact h

/-- **`eq:inner-mean`**: the bound of the mean itself, at the background. -/
theorem IsInnerMean.norm_le {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ)
    {a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ‖a c‖ ≤ F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have h3 := (hb.norm_tsum_le_split
    A.hRM A.hsep (by linarith only [F.δI_pos]) (A.r1_of (by linarith only [F.δI_pos]))
    (fun ι => h.good.1.mono (Set.subset_univ _)) ht₁ ht₂ c
    (f := restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f) (fun c' hd => norm_restr_le ht₁ fun hc' => h1 c' hc' hd)
    fun c' => norm_restr_le ht₂ (h2 c')).2
  rw [show F.δI / 2 / 4 = F.δI / 8 by ring] at h3
  simp only [A.meanK_restr] at h3
  rwa [(ha.hasSum A h h' hγr hSb hr1 hf).tsum_eq] at h3

omit hγr hSb ht₁ ht₂ h1 h2 in
/-- **`lem:mean-admissible`(ii)**: along a complex line of pairs which are real for real parameters, admissible on `X_r(b)` for `|z| < R`, and at which
`‖ã(b)‖ ≤ B`, the part of `ã(b)` in `i𝔤` at the parameter `i` has a norm of at most `B/R`. -/
theorem norm_localMean_sub_conjTranspose_le (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (φ : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))) (hv : ∀ z, LieCQuad G (v + φ z)) {R B : ℝ} (hR : 1 < R)
    (hadm : ∀ z : ℂ, ‖z‖ < R →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (Quad.move U (v + φ z)))
    (hreal : ∀ x : ℝ, |x| < R → (Quad.move U (v + φ x)).conj = Quad.move U (v + φ x)) (hf : ∀ c, f c ∈ G.lie)
    (hB : ∀ z : ℂ, ‖z‖ < R → ‖A.localMean Sb r (Quad.move U (v + φ z)) f c‖ ≤ B) :
    ‖A.localMean Sb r (Quad.move U (v + φ Complex.I)) f c - (A.localMean Sb r (Quad.move U (v + φ Complex.I)) f c)ᴴ‖ ≤ 2 * (B / R) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have h := norm_sub_conjTranspose_le (φ := fun z => A.localMean Sb r (Quad.move U (v + φ z)) f c) (R := R) (B := B) (fun z hz => ?_)
    (fun x hx => ?_) (fun z hz => hB z (mem_ball_zero_iff.1 hz)) (z := Complex.I) (by rwa [Complex.norm_I]) Complex.conj_I
  · rwa [Complex.norm_I, mul_one] at h
  · have hz' := mem_ball_zero_iff.1 hz
    have h3 := A.localMean_analyticAt hγr hSb hr1 (r := r) (c := c) U (v + φ z) f φ (fun w => by
      rw [add_assoc, ← map_add]; exact hv _) (hadm z hz')
    have h4 : AnalyticAt ℂ (fun w => A.localMean Sb r (Quad.move U (v + φ z + φ (w - z))) f c) z :=
      AnalyticAt.comp_of_eq (g := fun w => A.localMean Sb r (Quad.move U (v + φ z + φ w)) f c) (f := fun w => w - z) h3
        (analyticAt_id.fun_sub analyticAt_const) (sub_self z)
    refine (h4.congr (Filter.Eventually.of_forall fun w => ?_)).differentiableAt.differentiableWithinAt
    show A.localMean Sb r (Quad.move U (v + φ z + φ (w - z))) f c = A.localMean Sb r (Quad.move U (v + φ w)) f c
    rw [add_assoc, ← map_add, add_sub_cancel]
  · have h5 := (A.localMean_mem hγr hSb hr1 (r := r) (c := c) (hadm x (by rwa [Complex.norm_real]))).2 (hreal x hx) hf
    exact (GaugeGroup.mem_lie_iff.1 h5).2

end ActStep

end WalkFamilies
end CoreLean

end
