module

public import CoreLean.CubeCovExt

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-c3: the covariance under the complexified group

Proof of `prop:cube-gauge`, "The covariance (iii)": "For a complex `c` … the two sides agree on `G^c`; and the set
of the `B` in the polydisc with `Ad_cB` in it is star-shaped about `0`, so that the two sides agree on it." Let `Φ` be
holomorphic at the `𝔤^c`-valued data of norm `< r`, and `act` a representation of `GL(N, ℂ)` by continuous linear
maps, holomorphic along `M ↦ act(e^M)y`, with `Φ(Ad_cB) = act(c)Φ(B)` for `c ∈ G` on the ball (`hcovG`).
* *The germ at `0` for `c ∈ G^c`* (`germ_complexified`): the property "`Φ(Ad_cB) = act(c)Φ(B)` at the `𝔤^c`-valued
  `B` of norm `< ρ` for some `ρ > 0`" holds at `1`, is closed under products and inverses (`Ad_c` being bounded
  by `‖c‖‖c^{−1}‖` and mapping `𝔤^c` to itself), and holds at the generators `e^{iA}`, `A = X + iY ∈ 𝔤^c`,
  `X, Y ∈ 𝔤`, of `G^c`: along `z ↦ e^{i(X + zY)}`, `|z| < 2`, both sides are holomorphic for `‖B‖` small, and they
  agree at the real `z`, where `e^{i(X + zY)} ∈ G` (`eq_of_real_line`); at `z = i` this is `e^{iA}`.
* *The whole domain* (`cov_complexified`): for `B` and `Ad_cB` of norm `< r`, along `z ↦ zB` on the disc of radius
  `r/max(‖B‖, ‖Ad_cB‖) > 1` both sides are holomorphic, and they agree near `0`, hence at `z = 1` (`eq_of_line`).
* `norm_AdRows_le'`, `analyticAt_Ad_expU`, `analyticAt_AdRows_expU`, `expU_mem_of_lie`, `germ_complexified`,
  `cov_complexified`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `‖Ad_cB‖ ≤ ‖c‖‖c^{−1}‖‖B‖` on data. -/
theorem norm_AdRows_le' {ι : Type*} [Fintype ι] (c : GLN) (B : ι → Mat) :
    ‖(fun d => Ad c (B d))‖ ≤ ‖(c : Mat)‖ * ‖((c⁻¹ : GLN) : Mat)‖ * ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d => ?_
  calc ‖Ad c (B d)‖ ≤ ‖(c : Mat)‖ * ‖B d‖ * ‖((c⁻¹ : GLN) : Mat)‖ := GroupMean.norm_Ad_le c (B d)
    _ = ‖(c : Mat)‖ * ‖((c⁻¹ : GLN) : Mat)‖ * ‖B d‖ := by ring
    _ ≤ ‖(c : Mat)‖ * ‖((c⁻¹ : GLN) : Mat)‖ * ‖B‖ :=
      mul_le_mul_of_nonneg_left (norm_le_pi_norm B d) (by positivity)

/-- `M ↦ Ad_{e^M}X` is holomorphic. -/
theorem analyticAt_Ad_expU (X : Mat) (M₀ : Mat) : AnalyticAt ℂ (fun M : Mat => Ad (expU M) X) M₀ := by
  have e : (fun M : Mat => Ad (expU M) X) = fun M => NormedSpace.exp M * X * NormedSpace.exp (-M) := by
    funext M
    simp only [Ad, expU_inv, expU_val]
  rw [e]
  exact ((NormedSpace.exp_analytic M₀).mul analyticAt_const).mul
    (AnalyticAt.comp (g := NormedSpace.exp) (f := fun M : Mat => -M) (NormedSpace.exp_analytic _) analyticAt_id.neg)

/-- `M ↦ Ad_{e^M}B` is holomorphic on data. -/
theorem analyticAt_AdRows_expU {ι : Type*} [Fintype ι] (B : ι → Mat) (M₀ : Mat) :
    AnalyticAt ℂ (fun M : Mat => fun d => Ad (expU M) (B d)) M₀ :=
  AnalyticAt.pi fun d => analyticAt_Ad_expU (B d) M₀

/-- `e^{iA} ∈ G` for `A ∈ 𝔤`. -/
theorem expU_mem_of_lie {G : GaugeGroup N} {A : Mat} (hA : A ∈ G.lie) : expU (Complex.I • A) ∈ G.carrier := by
  have h := hA.2 1
  rwa [Complex.ofReal_one, mul_one] at h

/-- **The germ of the covariance at `0` for `c ∈ G^c`.** -/
theorem germ_complexified {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : GaugeGroup N} (hG : G.LieInput) (Φ : (ι → Mat) → Y) (act : GLN → Y →L[ℂ] Y) {r : ℝ} (hr : 0 < r)
    (hΦ : ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → AnalyticAt ℂ Φ B)
    (hone : act 1 = ContinuousLinearMap.id ℂ Y) (hmul : ∀ c d, act (c * d) = (act c).comp (act d))
    (han : ∀ (y : Y) (M₀ : Mat), AnalyticAt ℂ (fun M : Mat => act (expU M) y) M₀)
    (hcovG : ∀ c ∈ G.carrier, ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r →
      Φ (fun d => Ad c (B d)) = act c (Φ B)) :
    ∀ c ∈ G.complexified, ∃ ρ : ℝ, 0 < ρ ∧ ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < ρ →
      Φ (fun d => Ad c (B d)) = act c (Φ B) := by
  intro c hc
  induction hc using Subgroup.closure_induction with
  | mem c hc =>
    obtain ⟨A, hA, rfl⟩ := hc
    obtain ⟨X, hX, Y', hY, rfl, -, -⟩ := CoreLean.RelativeAverage.lieC_parts hA
    set s := ‖X‖ + 2 * ‖Y'‖ with hs
    have hs0 : 0 ≤ s := by positivity
    refine ⟨r * Real.exp (-(2 * s)), by positivity, fun B hB hBn => ?_⟩
    let e : ℂ → Mat := fun z => Complex.I • (X + z • Y')
    have he : ∀ z : ℂ, AnalyticAt ℂ e z := fun z => by
      show AnalyticAt ℂ (fun z : ℂ => Complex.I • (X + z • Y')) z
      fun_prop
    have hen : ∀ z : ℂ, ‖z‖ < 2 → ‖e z‖ ≤ s := fun z hz => by
      have h1 : ‖z • Y'‖ ≤ 2 * ‖Y'‖ := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
      calc ‖e z‖ = ‖X + z • Y'‖ := by simp only [e, norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖X‖ + ‖z • Y'‖ := norm_add_le _ _
        _ ≤ s := by linarith only [h1]
    have hemem : ∀ z : ℂ, expU (e z) ∈ G.complexified := fun z =>
      Subgroup.subset_closure ⟨X + z • Y', (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.add_mem _
        ((GaugeGroup.mem_lieCSubmodule hG).2 (GaugeGroup.lie_subset_lieC hX))
        (Submodule.smul_mem _ z ((GaugeGroup.mem_lieCSubmodule hG).2 (GaugeGroup.lie_subset_lieC hY)))), rfl⟩
    -- the moved data stay in the ball of radius `r`
    have hmove : ∀ z : ℂ, ‖z‖ < 2 → ‖(fun d => Ad (expU (e z)) (B d))‖ < r := fun z hz => by
      have h1 : ‖((expU (e z) : GLN) : Mat)‖ ≤ Real.exp s := by
        rw [expU_val]; exact (RegularAverages.norm_exp_le' (e z)).trans (Real.exp_le_exp.2 (hen z hz))
      have h2 : ‖(((expU (e z))⁻¹ : GLN) : Mat)‖ ≤ Real.exp s := by
        rw [expU_inv, expU_val]
        exact (RegularAverages.norm_exp_le' (-e z)).trans (Real.exp_le_exp.2 (by rw [norm_neg]; exact hen z hz))
      have hK : ‖((expU (e z) : GLN) : Mat)‖ * ‖(((expU (e z))⁻¹ : GLN) : Mat)‖ ≤ Real.exp s * Real.exp s :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos s).le
      have hB' : Real.exp s * Real.exp s * ‖B‖ < r := by
        have e2 : Real.exp s * Real.exp s * Real.exp (-(2 * s)) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp s * Real.exp s * ‖B‖ < Real.exp s * Real.exp s * (r * Real.exp (-(2 * s))) :=
              mul_lt_mul_of_pos_left hBn (by positivity)
          _ = r * (Real.exp s * Real.exp s * Real.exp (-(2 * s))) := by ring
          _ = r := by rw [e2, mul_one]
      exact ((norm_AdRows_le' _ B).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))).trans_lt hB'
    have hlie : ∀ z : ℂ, ∀ d, Ad (expU (e z)) (B d) ∈ G.lieC := fun z d => GaugeGroup.Ad_mem_lieC hG (hemem z) (hB d)
    have hF : AnalyticOnNhd ℂ (fun z => Φ (fun d => Ad (expU (e z)) (B d))) (ball 0 2) := fun z hz =>
      AnalyticAt.comp (g := Φ) (f := fun z => fun d => Ad (expU (e z)) (B d))
        (hΦ _ (hlie z) (hmove z (mem_ball_zero_iff.1 hz)))
        (AnalyticAt.comp (g := fun M : Mat => fun d => Ad (expU M) (B d)) (f := e)
          (analyticAt_AdRows_expU B (e z)) (he z))
    have hH : AnalyticOnNhd ℂ (fun z => act (expU (e z)) (Φ B)) (ball 0 2) := fun z _ =>
      AnalyticAt.comp (g := fun M : Mat => act (expU M) (Φ B)) (f := e) (han (Φ B) (e z)) (he z)
    have hreal : ∀ᶠ t : ℝ in 𝓝 0, (fun M : Mat => Φ (fun d => Ad (expU M) (B d))) (e t) =
        (fun M : Mat => act (expU M) (Φ B)) (e t) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hXt : X + (t : ℂ) • Y' ∈ G.lie := hG.add_mem _ hX _ (G.smul_mem_lie hY t)
      have hB' : ‖B‖ < r := hBn.trans_le (mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.2 (by linarith only [hs0])))
      exact hcovG _ (expU_mem_of_lie hXt) B hB hB'
    have hI := eq_of_real_line (fun M : Mat => Φ (fun d => Ad (expU M) (B d)))
      (fun M : Mat => act (expU M) (Φ B)) e (by norm_num : (1 : ℝ) < 2) hF hH hreal
    simpa only [e] using hI
  | one =>
    refine ⟨r, hr, fun B _ _ => ?_⟩
    simp only [Ad_one, hone, ContinuousLinearMap.id_apply]
  | mul c d hc hd ihc ihd =>
    obtain ⟨ρc, hρc, hc'⟩ := ihc
    obtain ⟨ρd, hρd, hd'⟩ := ihd
    set K := ‖(d : Mat)‖ * ‖((d⁻¹ : GLN) : Mat)‖ with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨min ρd (ρc / (K + 1)), lt_min hρd (div_pos hρc (by positivity)), fun B hB hBn => ?_⟩
    have hBd : ‖B‖ < ρd := hBn.trans_le (min_le_left _ _)
    have hBc : ‖(fun e => Ad d (B e))‖ < ρc := by
      have h1 : ‖B‖ < ρc / (K + 1) := hBn.trans_le (min_le_right _ _)
      have h2 : (K + 1) * ‖B‖ < ρc := by rwa [lt_div_iff₀ (by positivity), mul_comm] at h1
      calc ‖(fun e => Ad d (B e))‖ ≤ K * ‖B‖ := norm_AdRows_le' d B
        _ ≤ (K + 1) * ‖B‖ := mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _)
        _ < ρc := h2
    have e1 : (fun e => Ad (c * d) (B e)) = fun e => Ad c ((fun e => Ad d (B e)) e) :=
      funext fun e => Ad_mul c d (B e)
    rw [e1, hc' _ (fun e => GaugeGroup.Ad_mem_lieC hG hd (hB e)) hBc, hd' B hB hBd, hmul, ContinuousLinearMap.comp_apply]
  | inv c hc ihc =>
    obtain ⟨ρc, hρc, hc'⟩ := ihc
    set K := ‖((c⁻¹ : GLN) : Mat)‖ * ‖(((c⁻¹)⁻¹ : GLN) : Mat)‖ with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨ρc / (K + 1), div_pos hρc (by positivity), fun B hB hBn => ?_⟩
    have hB' : ‖(fun e => Ad c⁻¹ (B e))‖ < ρc := by
      have h2 : (K + 1) * ‖B‖ < ρc := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hBn
      calc ‖(fun e => Ad c⁻¹ (B e))‖ ≤ K * ‖B‖ := norm_AdRows_le' c⁻¹ B
        _ ≤ (K + 1) * ‖B‖ := mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _)
        _ < ρc := h2
    have h := hc' _ (fun e => GaugeGroup.Ad_mem_lieC hG (inv_mem hc) (hB e)) hB'
    have e1 : (fun e => Ad c ((fun e => Ad c⁻¹ (B e)) e)) = B := funext fun e => by
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [e1] at h
    rw [h, ← ContinuousLinearMap.comp_apply, ← hmul, inv_mul_cancel, hone, ContinuousLinearMap.id_apply]

/-- **The covariance under `G^c` on the whole domain.** -/
theorem cov_complexified {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : GaugeGroup N} (hG : G.LieInput) (Φ : (ι → Mat) → Y) (act : GLN → Y →L[ℂ] Y) {r : ℝ} (hr : 0 < r)
    (hΦ : ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → AnalyticAt ℂ Φ B)
    (hone : act 1 = ContinuousLinearMap.id ℂ Y) (hmul : ∀ c d, act (c * d) = (act c).comp (act d))
    (han : ∀ (y : Y) (M₀ : Mat), AnalyticAt ℂ (fun M : Mat => act (expU M) y) M₀)
    (hcovG : ∀ c ∈ G.carrier, ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r →
      Φ (fun d => Ad c (B d)) = act c (Φ B)) :
    ∀ c ∈ G.complexified, ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → ‖(fun d => Ad c (B d))‖ < r →
      Φ (fun d => Ad c (B d)) = act c (Φ B) := by
  intro c hc B hB hBr hAr
  obtain ⟨ρ, hρ, hgerm⟩ := germ_complexified hG Φ act hr hΦ hone hmul han hcovG c hc
  have hsmul : ∀ (z : ℂ) (B : ι → Mat), (∀ d, B d ∈ G.lieC) → ∀ d, (z • B) d ∈ G.lieC := fun z B hB d =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ z ((GaugeGroup.mem_lieCSubmodule hG).2 (hB d)))
  by_cases hB0 : B = 0
  · subst hB0
    exact hgerm 0 (fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)) (by rw [norm_zero]; exact hρ)
  have hBpos : 0 < ‖B‖ := norm_pos_iff.2 hB0
  set m := max ‖B‖ ‖(fun d => Ad c (B d))‖ with hm
  have hm0 : 0 < m := hBpos.trans_le (le_max_left _ _)
  have hρL : 1 < r / m := (one_lt_div hm0).2 (max_lt hBr hAr)
  have hAdz : ∀ z : ℂ, (fun d => Ad c ((z • B) d)) = z • fun d => Ad c (B d) := fun z =>
    funext fun d => by simp only [Pi.smul_apply]; exact Ad_smul c z (B d)
  have hzm : ∀ z : ℂ, ‖z‖ < r / m → ‖z‖ * m < r := fun z hz => (lt_div_iff₀ hm0).1 hz
  refine eq_of_line (E := ι → Mat) (F := Y) (fun B => Φ (fun d => Ad c (B d))) (fun B => act c (Φ B)) B hρL (fun z hz => ?_)
    (fun z hz => ?_) ?_
  · have hpt : AnalyticAt ℂ Φ (fun d => Ad c ((z • B) d)) := by
      rw [hAdz]
      refine hΦ _ (hsmul z _ fun d => GaugeGroup.Ad_mem_lieC hG hc (hB d)) ?_
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg z)).trans_lt (hzm z hz)
    exact AnalyticAt.comp (g := Φ) (f := fun B : ι → Mat => fun d => Ad c (B d)) hpt
      ((LinearMap.toContinuousLinearMap (AdRowsL (ι := ι) c)).analyticAt _)
  · have hpt : AnalyticAt ℂ Φ (z • B) := by
      refine hΦ _ (hsmul z B hB) ?_
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg z)).trans_lt (hzm z hz)
    exact AnalyticAt.comp (g := act c) (f := Φ) ((act c).analyticAt _) hpt
  · have hρ' : 0 < ρ / ‖B‖ := div_pos hρ hBpos
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with z hz
    rw [mem_ball_zero_iff] at hz
    refine hgerm _ (hsmul z B hB) ?_
    rw [norm_smul]
    exact (lt_div_iff₀ hBpos).1 hz

end RetainedSmallField
end CoreLean

end
