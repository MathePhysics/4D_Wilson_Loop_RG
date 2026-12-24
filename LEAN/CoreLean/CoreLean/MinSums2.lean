module

public import CoreLean.MinSums1
public import CoreLean.ActionReal
public import CoreLean.CoverInfinite

@[expose] public section

/-! # `lem:minimal-sums`(iii), the invariance of `𝗌`, and `lem:minimal-sums`(iv)

BALABAN_CORE.tex, `lem:minimal-sums`(iii): "If `𝐄` has the property (iv) of Definition `def:regular-terms`, then
`𝗌(rB) = 𝗌(B)` for `‖B‖_∞ < ϱ`", and (iv): "If `𝗌(B) − 𝗌(0)` is real for the real `B` with `‖B‖_∞ < ϱ₀`, for some
`ϱ₀ > 0`, then it is real for all real `B` with `‖B‖_∞ < ϱ`; and if moreover `𝔤` is simple, then the numbers
`Π(b, b')` and the coefficient `β(𝐄)` of Definition `def:polarisation` are real."

(iii), the invariance. The proof of the core: for real `B` near `0`, `U_j(e^{iB})` and `rU_j(e^{iB})` are minimal
configurations for `e^{iB}` and `e^{irB}` and the property (iv) gives `𝗌(rB) = 𝗌(B)` (`zone_sum_iso`); the map
`B ↦ rB` is complex linear and preserves the norm, so `B ↦ 𝗌(rB) − 𝗌(B)` is holomorphic on the polydisc and vanishes at
the real points of a smaller polydisc, hence vanishes (`lem:real-points`(i), `real_points_lieC`) (`polPhi_iso_ball`).
Every family of regular terms of CoreLean has the property (iv) (`RegularTerms.sum_covariant`). The transport of the
data is `isoData` (`(rB)(rc) = ±B(c)`, the sign of a reflected direction).

(iv). Let `f = 𝗌 − 𝗌(0)`. The function `x ↦ Im f(ι x)` of the real fields `x` (`ι` the inclusion of the `𝔤`-valued
fields into the `𝔤^c`-valued ones, `realIncl`) is real analytic on the convex set `‖ιx‖ < ϱ`, and it vanishes near `0`;
by the identity theorem it vanishes there (`im_zero_of_real_ball`; the core argues with `f^♯(B) = f(B^*)^-` and
`lem:real-points`(i), which is the same statement). For a real field `u`, `Π(u, u) = D²𝗌(0)[u, u]` is the second
derivative at `0` of `g(s) = 𝗌(su)`, `s ∈ ℂ` (`iteratedFDerivWithin_comp_right`), and `g` has a constant imaginary part
on a real interval, so that its derivatives there are real (`im_deriv_zero`, `HasDerivAt.comp_ofReal`); so `Π(u, u)` is
real (`polForm_diag_real`). For `𝔤` simple the expansion `Π(B₁, B₂) = Σ_{b,b'}Π(b, b')tr B₁(b)B₂(b')` then has real
coefficients (`kernel_real_of_diag`, with a Hermitian `T₀ ≠ 0` of `𝔤^c`), and `β(𝐄) = Σ_xΠ₁₂(x)n₁(x)n₂(x)` is real
(`polBeta`).
* `polPhi_iso_ball`, `realIncl`, `im_zero_of_real_ball`, `im_deriv_zero`, `iteratedDeriv_two_im`,
  `iteratedFDeriv_two_diag_im`, `minimal_sums_iv`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:minimal-sums`(iii), `𝗌(rB) = 𝗌(B)` on a polydisc on which `𝗌` is holomorphic** (see the module
documentation). -/
theorem polPhi_iso_ball (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
    ∀ (F : RegularTerms Q j α₀ α₁ E₀ κ) {ϱ : ℝ},
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ → AnalyticAt ℂ (polPhi S c F.E) B) →
    ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      ‖B‖ < ϱ → polPhi S c F.E (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B) = polPhi S c F.E B := by
  classical
  obtain ⟨a₆s, ha₆s, hSI⟩ := zone_sum_iso G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ F ϱ hAn P t ht B hB
  obtain ⟨R, hRd⟩ : ∃ R : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ≃L[ℂ]
      (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), R = isoData (hG := hG) P (zoneT S Q univ j hj)
        (zone_isoData S Q hj P ht) := ⟨_, rfl⟩
  rw [← hRd]
  have hα₀' : 0 < min α₀ a₆s := lt_min hα₀ ha₆s
  have hα₁' : 0 < min α₁ a₆s := lt_min hα₁ ha₆s
  let F' := F.mono (min_le_left α₀ a₆s) (min_le_left α₁ a₆s)
  have hE : F'.E = F.E := rfl
  obtain ⟨ε, hε, hiso⟩ := hSI S Q hSL hSame hϱb hM hβd hj1 hj c hα₀' hα₁' (min_le_right _ _) (min_le_right _ _) F'
  have hϱ : 0 < ϱ := lt_of_le_of_lt (norm_nonneg B) hB
  have hRn : ∀ Z, ‖R Z‖ ≤ ‖Z‖ := fun Z => by rw [hRd]; exact norm_isoData_le _ _ _ Z
  have hball : ∀ Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ϱ,
      polPhi S c F.E (R Z) - polPhi S c F.E Z = 0 := by
    refine real_points_lieC G hGc hG (W := ℂ) (F := fun Z => polPhi S c F.E (R Z) - polPhi S c F.E Z)
      isOpen_ball (convex_ball _ _)
      (V := {Z | Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (min ϱ ε) ∧
        ∀ cb, (Z cb : Mat) ∈ G.lie})
      (fun Z hZ => ball_subset_ball (min_le_left _ _) hZ.1) (fun Z hZ => hZ.2) ?_
      ⟨0, mem_ball_self (lt_min hϱ hε), fun _ => G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨min ϱ ε - ‖Z₀‖, by linarith only [h0], fun Z hZr hZn => ⟨?_, hZr⟩⟩
      rw [mem_ball_zero_iff]
      have := norm_le_insert' Z Z₀
      linarith only [this, hZn]
    · intro Z hZ
      rw [mem_ball_zero_iff] at hZ
      have hRZ : ‖R Z‖ < ϱ := (hRn Z).trans_lt hZ
      exact (((hAn (R Z) hRZ).differentiableAt.comp Z R.differentiableAt).sub
        (hAn Z hZ).differentiableAt).differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      rw [mem_ball_zero_iff] at hZ
      have hZε : ‖Z‖ < ε := hZ.trans_le (min_le_right _ _)
      have hRZr : ∀ cb, (R Z cb : Mat) ∈ G.lie := fun cb' => by
        obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective cb'
        rw [P.lbEquiv_apply, hRd, isoData_lbImg]
        unfold lbSign
        split_ifs
        · rw [Submodule.coe_smul, neg_one_smul]; exact G.neg_mem_lie (hZr cb)
        · rw [Submodule.coe_smul, one_smul]; exact hZr cb
      have h := hiso P ht Z (R Z) hZr hRZr hZε ((hRn Z).trans_lt hZε) (fun y κ => by
          rw [hRd, isoData_lbImg]
          show ((lbSign P (zoneT S Q univ j hj) (zoneBond S Q hj y κ) • Z (zoneBond S Q hj y κ) :
            G.lieCSubmodule hG) : Mat) = _
          unfold lbSign
          show (((if P.neg κ then (-1 : ℂ) else 1) • Z (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
          split_ifs
          · rw [Submodule.coe_smul, neg_one_smul]
          · rw [Submodule.coe_smul, one_smul])
      show polPhi S c F.E (R Z) - polPhi S c F.E Z = 0
      rw [sub_eq_zero]
      unfold polPhi
      rw [sum_levelPoint S hj, sum_levelPoint S hj]
      exact h
  exact sub_eq_zero.1 (hball B (mem_ball_zero_iff.2 hB))

section Real

variable {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*} [Fintype ι]

/-- **The inclusion of the `𝔤`-valued fields into the `𝔤^c`-valued fields**, a real linear map. -/
def realIncl : (ι → G.lieSubmodule hG) →L[ℝ] (ι → G.lieCSubmodule hG) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => ⟨(x i : Mat), G.lie_subset_lieC (x i).2⟩
      map_add' := fun x y => funext fun i => Subtype.ext rfl
      map_smul' := fun r x => funext fun i => Subtype.ext rfl }

omit [NeZero N] in
lemma realIncl_apply (x : ι → G.lieSubmodule hG) (i : ι) : ((realIncl hG x i : G.lieCSubmodule hG) : Mat) = x i :=
  rfl

omit [NeZero N] in
/-- **The imaginary part of a holomorphic function which vanishes at the real fields near `0` vanishes at the real
fields of a ball on which it is holomorphic** (the identity theorem for the real analytic function `x ↦ Im F(ιx)` on the
convex set `‖ιx‖ < ϱ`). -/
theorem im_zero_of_real_ball {F : (ι → G.lieCSubmodule hG) → ℂ} {ϱ ϱ₀ : ℝ} (hϱ₀ : 0 < ϱ₀)
    (hF : ∀ Z, ‖Z‖ < ϱ → AnalyticAt ℂ F Z)
    (h0 : ∀ Z : ι → G.lieCSubmodule hG, (∀ i, (Z i : Mat) ∈ G.lie) → ‖Z‖ < ϱ₀ → (F Z).im = 0) :
    ∀ Z : ι → G.lieCSubmodule hG, (∀ i, (Z i : Mat) ∈ G.lie) → ‖Z‖ < ϱ → (F Z).im = 0 := by
  intro Z hZ hZϱ
  obtain ⟨U, hUd⟩ : ∃ U : Set (ι → G.lieSubmodule hG), U = realIncl hG ⁻¹' ball 0 ϱ := ⟨_, rfl⟩
  have hUo : IsOpen U := by rw [hUd]; exact isOpen_ball.preimage (realIncl hG).continuous
  have hUc : Convex ℝ U := by
    rw [hUd]; exact (convex_ball (0 : ι → G.lieCSubmodule hG) ϱ).linear_preimage (realIncl hG).toLinearMap
  have h0U : (0 : ι → G.lieSubmodule hG) ∈ U := by
    rw [hUd, mem_preimage, map_zero]; exact mem_ball_self (lt_of_le_of_lt (norm_nonneg Z) hZϱ)
  have hg : AnalyticOnNhd ℝ (fun x => (F (realIncl hG x)).im) U := by
    intro x hx
    rw [hUd, mem_preimage, mem_ball_zero_iff] at hx
    have h1 : AnalyticAt ℝ F (realIncl hG x) := (hF _ hx).restrictScalars
    exact Complex.imCLM.analyticAt _ |>.comp (h1.comp ((realIncl hG).analyticAt x))
  have hz : (fun x => (F (realIncl hG x)).im) =ᶠ[𝓝 0] 0 := by
    have hn : realIncl hG ⁻¹' ball 0 ϱ₀ ∈ 𝓝 (0 : ι → G.lieSubmodule hG) :=
      (realIncl hG).continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact ball_mem_nhds _ hϱ₀)
    filter_upwards [hn] with x hx
    rw [mem_preimage, mem_ball_zero_iff] at hx
    exact h0 _ (fun i => (x i).2) hx
  have heq := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected h0U hz
  obtain ⟨x, hx⟩ : ∃ x : ι → G.lieSubmodule hG, realIncl hG x = Z :=
    ⟨fun i => ⟨Z i, hZ i⟩, funext fun i => Subtype.ext rfl⟩
  have hxU : x ∈ U := by rw [hUd, mem_preimage, hx, mem_ball_zero_iff]; exact hZϱ
  have := heq hxU
  simp only [Pi.zero_apply] at this
  rw [← hx]
  exact this

end Real

/-- **A holomorphic function with a constant imaginary part on a real interval has real derivatives there.** -/
theorem im_deriv_zero {g : ℂ → ℂ} {r c : ℝ} (hg : ∀ x : ℝ, |x| < r → DifferentiableAt ℂ g x)
    (hc : ∀ x : ℝ, |x| < r → (g x).im = c) : ∀ x : ℝ, |x| < r → (deriv g x).im = 0 := by
  intro x hx
  have h0 : HasDerivAt (fun w => -(Complex.I * g w)) (-(Complex.I * deriv g x)) x :=
    ((hg x hx).hasDerivAt.const_mul Complex.I).neg
  have h2' := h0.real_of_complex
  have e1 : (fun y : ℝ => (-(Complex.I * g (y : ℂ))).re) = fun y : ℝ => (g (y : ℂ)).im := funext fun y => by simp
  have e2 : (-(Complex.I * deriv g x)).re = (deriv g x).im := by simp
  rw [e1, e2] at h2'
  have h2 : HasDerivAt (fun y : ℝ => (g y).im) (deriv g x).im x := h2'
  have hev : (fun y : ℝ => (g y).im) =ᶠ[𝓝 x] fun _ => c := by
    have hn : Ioo (-r) r ∈ 𝓝 x := Ioo_mem_nhds (by linarith only [neg_abs_le x, hx]) (by
      linarith only [le_abs_self x, hx])
    filter_upwards [hn] with y hy
    exact hc y (abs_lt.2 hy)
  have h3 : HasDerivAt (fun y : ℝ => (g y).im) 0 x := (hasDerivAt_const x c).congr_of_eventuallyEq hev
  exact h2.unique h3

/-- **The second derivative at `0` of a holomorphic function with a constant imaginary part on a real interval about
`0` is real.** -/
theorem iteratedDeriv_two_im {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hg : ∀ z : ℂ, ‖z‖ < r → AnalyticAt ℂ g z)
    (hc : ∀ x : ℝ, |x| < r → (g x).im = (g 0).im) : (iteratedDeriv 2 g 0).im = 0 := by
  have hreal : ∀ x : ℝ, |x| < r → ‖(x : ℂ)‖ < r := fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have h1 := im_deriv_zero (fun x hx => (hg x (hreal x hx)).differentiableAt) hc
  have h2 := im_deriv_zero (c := 0) (fun x hx => (hg x (hreal x hx)).deriv.differentiableAt) h1
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have := h2 0 (by rw [abs_zero]; exact hr)
  simpa using this

omit [NeZero N] in
/-- **`D²F(0)[u, u]` is real** for a real field `u`, when `F` is holomorphic on a ball about `0` and `F − F(0)` is real
at the real fields of the ball. -/
theorem iteratedFDeriv_two_diag_im {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {F : (ι → G.lieCSubmodule hG) → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ) (hF : ∀ Z, ‖Z‖ < ϱ → AnalyticAt ℂ F Z)
    (hre : ∀ Z : ι → G.lieCSubmodule hG, (∀ i, (Z i : Mat) ∈ G.lie) → ‖Z‖ < ϱ → (F Z - F 0).im = 0)
    (u : ι → G.lieCSubmodule hG) (hu : ∀ i, (u i : Mat) ∈ G.lie) :
    (iteratedFDeriv ℂ 2 F 0 ![u, u]).im = 0 := by
  obtain ⟨L, hLd⟩ : ∃ L : ℂ →L[ℂ] (ι → G.lieCSubmodule hG), L = (ContinuousLinearMap.id ℂ ℂ).smulRight u :=
    ⟨_, rfl⟩
  have hL : ∀ s : ℂ, L s = s • u := fun s => by rw [hLd]; rfl
  have hD : IsOpen (ball (0 : ι → G.lieCSubmodule hG) ϱ) := isOpen_ball
  have hDL : IsOpen (L ⁻¹' ball (0 : ι → G.lieCSubmodule hG) ϱ) := hD.preimage L.continuous
  have h0D : L 0 ∈ ball (0 : ι → G.lieCSubmodule hG) ϱ := by rw [map_zero]; exact mem_ball_self hϱ
  have hcd : ContDiffOn ℂ 2 F (ball (0 : ι → G.lieCSubmodule hG) ϱ) :=
    (fun Z hZ => hF Z (mem_ball_zero_iff.1 hZ)) |> fun h : AnalyticOnNhd ℂ F _ => h.contDiffOn hD.uniqueDiffOn
  have hcomp := L.iteratedFDerivWithin_comp_right hcd hD.uniqueDiffOn hDL.uniqueDiffOn h0D (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hDL (show (0 : ℂ) ∈ L ⁻¹' ball 0 ϱ from h0D),
    iteratedFDerivWithin_of_isOpen 2 hD h0D, map_zero] at hcomp
  have e1 : iteratedFDeriv ℂ 2 F 0 ![u, u] = iteratedDeriv 2 (F ∘ L) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp [hL]
  rw [e1]
  -- `F ∘ L` on a real interval
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = ϱ / (‖u‖ + 1) := ⟨_, rfl⟩
  have hu1 : 0 < ‖u‖ + 1 := by linarith only [norm_nonneg u]
  have hr : 0 < r := by rw [hrd]; exact div_pos hϱ hu1
  have hsmall : ∀ s : ℂ, ‖s‖ < r → ‖L s‖ < ϱ := fun s hs => by
    rw [hL, norm_smul]
    have h1 : ‖s‖ * ‖u‖ ≤ ‖s‖ * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith only) (norm_nonneg s)
    have h2 : ‖s‖ * (‖u‖ + 1) < r * (‖u‖ + 1) := mul_lt_mul_of_pos_right hs hu1
    have h3 : r * (‖u‖ + 1) = ϱ := by rw [hrd]; field_simp
    linarith only [h1, h2, h3]
  refine iteratedDeriv_two_im hr (fun z hz => (hF _ (hsmall z hz)).comp (L.analyticAt z)) fun x hx => ?_
  have hxr : ‖((x : ℂ))‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hLr : ∀ i, (L x i : Mat) ∈ G.lie := fun i => by
    rw [hL]
    show ((x : ℂ) • (u i : Mat)) ∈ G.lie
    exact G.smul_mem_lie (hu i) x
  have h := hre (L x) hLr (hsmall x hxr)
  show (F (L x)).im = (F (L 0)).im
  rw [map_zero]
  rw [Complex.sub_im, sub_eq_zero] at h
  exact h

section Iv

variable {G : GaugeGroup N} (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **`lem:minimal-sums`(iv)** (see the module documentation): for a chart `c` and terms `E` with `𝗌 = polPhi`
holomorphic on the polydisc `‖B‖ < ϱ`, `ϱ > 0`: if `𝗌(B) − 𝗌(0)` is real for the real `B` with `‖B‖ < ϱ₀`, `ϱ₀ > 0`,
then it is real for all real `B` with `‖B‖ < ϱ`; and if moreover `𝔤` is simple (`SimpleLie`), then the numbers
`Π(b, b')` of an expansion of the polarisation (`def:polarisation`(ii), symmetric by `prop:polarisation`(ii)) and the
coefficient `β(𝐄)` (`Cover.polBeta`) are real. -/
theorem minimal_sums_iv (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) {ϱ ϱ₀ : ℝ} (hϱ : 0 < ϱ)
    (hϱ₀ : 0 < ϱ₀) (hAn : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ →
      AnalyticAt ℂ (polPhi S c E) B)
    (h0 : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ₀ →
      (polPhi S c E B - polPhi S c E 0).im = 0) :
    (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
      (polPhi S c E B - polPhi S c E 0).im = 0) ∧
    (SimpleLie hG → ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
      (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
        polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      (∀ b b', P b b' = P b' b) →
      (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta S Q hj P).im = 0) := by
  classical
  have hreal := im_zero_of_real_ball hG (F := fun B => polPhi S c E B - polPhi S c E 0) hϱ₀
    (fun Z hZ => (hAn Z hZ).sub analyticAt_const) h0
  refine ⟨hreal, fun hsimple P hexp hsym => ?_⟩
  obtain ⟨-, X₀, hX₀, Y₀, -, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₀, hT₀, hT₀0, hT₀h⟩ := exists_herm _ hstar hX₀ hX₀0
  -- `Π(u, u)` is real for real `u`
  have hdiag : ∀ u : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (u cb : Mat) ∈ G.lie) →
      (polForm S c E u u).im = 0 := fun u hu => by
    unfold polForm
    exact iteratedFDeriv_two_diag_im hG hϱ hAn (fun Z hZ hZϱ => hreal Z hZ hZϱ) u hu
  have hP : ∀ b b', (P b b').im = 0 := fun b b' =>
    kernel_real_of_diag (polForm S c E) P hexp hsym hdiag ⟨T₀, hT₀⟩ hT₀h hT₀0 b b'
  refine ⟨hP, ?_⟩
  unfold Cover.polBeta
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Complex.mul_im]
  have h1 : (polK S Q hj P 1 2 x).im = 0 := hP _ _
  have h2 : ((Polarisation.nc x 1 : ℂ) * (Polarisation.nc x 2 : ℂ)).im = 0 := by
    rw [Complex.mul_im, Complex.intCast_im, Complex.intCast_im, zero_mul, mul_zero, add_zero]
  rw [h1, h2, mul_zero, zero_mul, add_zero]

end Iv

end RetainedSmallField
end CoreLean
