module

public import CoreLean.CubeNearFn2
public import CoreLean.CubeCovGc
public import CoreLean.RealPoints

@[expose] public section

/-! # `lem:cube-terms`(v): the functions of the data under constant conjugations

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v): "For a real `B''` with `‖B''‖_∞ < r_Z` … by Lemma
`lem:box-function`(i), `𝖥̃(Ad_gB'') = 𝖥̃(B'')`. Both sides are holomorphic on `𝒫`, and so the identity holds on `𝒫`
(Lemma `lem:real-points`(i)). Now fix `B''` … and let `φ(μ') ≔ 𝖥̃(Ad_{e^{iμ'}}B'' + εAd_{e^{iμ'}}δB) − 𝖥̃(B'' + εδB)` …
it vanishes for `μ' ∈ 𝔤`, hence identically (Lemma `lem:real-points`(i)). At `μ' = μ`, the derivative with respect to
`ε` at `ε = 0` is the identity sought."

For a function `𝖥` of the `𝔤^c`-valued data, analytic on `‖B‖ < r`:
* `inv_conj_real`: `InvReal` gives `𝖥(Ad_gB) = 𝖥(B)` for real `B`, `‖B‖ < r`, and constant `g ∈ G`.
* `inv_conj_lieC`: the identity at `𝔤^c`-valued `B` with `‖B‖ < r/(P + 1)`, `P = ‖lieCProj‖`, by `real_points_i` on
  the ball of radius `r/(P + 1)` (the composition with `projL` is analytic there).
* `inv_conj_complex`: for `c ∈ G^c` and `B`, `Ad_cB` of norm `< r/(P + 1)`, by `cov_complexified` with the trivial
  representation (this replaces the function `φ` of the core: the passage from `G` to `G^c` is that of
  `prop:cube-gauge`(iii)).
* `inv_conj_deriv`: `D𝖥(Ad_cB)[Ad_cδB] = D𝖥(B)[δB]`, from the identity along `B + εδB`.
* `inv_conj_real`, `inv_conj_lieC`, `inv_conj_complex`, `inv_conj_deriv`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖥(Ad_gB) = 𝖥(B)` at real data**, from `InvReal`. -/
theorem inv_conj_real {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} {r : ℝ} {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ} (hinv : InvReal Q Z j hj r Ft)
    (B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) (hBr : ∀ cb, (B cb : Mat) ∈ G.lie) (hB : ‖B‖ < r)
    {g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : g ∈ G.carrier) :
    Ft (projL hG (fun cb => Ad g (B cb : Mat))) = Ft B := by
  have hmem : ∀ cb, Ad g (B cb : Mat) ∈ G.lieC := fun cb => G.lie_subset_lieC (GaugeGroup.Ad_mem_lie (G := G) hg (hBr cb))
  have hcoe : ∀ cb, ((projL hG (fun cb => Ad g (B cb : Mat)) cb : G.lieCSubmodule hG) : Mat) = Ad g (B cb : Mat) :=
    fun cb => lieCProj_coe hG (hmem cb)
  refine hinv B _ hBr (fun cb => by rw [hcoe]; exact GaugeGroup.Ad_mem_lie (G := G) hg (hBr cb)) hB ?_
    (fun _ => g) (fun _ => hg) (fun cb _ => ?_)
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun cb => ?_) hB
    have e : ‖projL hG (fun cb => Ad g (B cb : Mat)) cb‖ = ‖(B cb : Mat)‖ := by
      rw [← norm_norm, Submodule.coe_norm, hcoe, SmallPlaquettes.norm_Ad_unitary G hg]
      exact norm_norm _
    rw [e]
    exact norm_le_pi_norm B cb
  · rw [hcoe, expU_conj]
    congr 1
    simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]

/-- The bound of the composition with `projL` on the ball of radius `r/(P + 1)`. -/
theorem norm_projL_lt (hG : G.LieInput) {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (Y : ι → Mat)
    (hY : ‖Y‖ < r / (‖lieCProj hG‖ + 1)) : ‖projL hG Y‖ < r := by
  have hP := norm_nonneg (lieCProj hG)
  have h1 := norm_projL_le hG Y
  have h2 : ‖lieCProj hG‖ * ‖Y‖ ≤ (‖lieCProj hG‖ + 1) * ‖Y‖ := by nlinarith only [norm_nonneg Y]
  have h3 : (‖lieCProj hG‖ + 1) * ‖Y‖ < r := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hY
  linarith only [h1, h2, h3]

/-- `Y ↦ Ad_gY` on data is complex differentiable. -/
theorem differentiableAt_AdRows {ι : Type*} [Fintype ι] (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) (Y : ι → Mat) :
    DifferentiableAt ℂ (fun Y : ι → Mat => fun i => Ad g (Y i)) Y :=
  differentiableAt_pi.2 fun i => differentiableAt_Ad (fun _ => g) (fun Y : ι → Mat => Y i) Y
    (differentiableAt_const _) (differentiableAt_apply i Y)

/-- **`𝖥(Ad_gB) = 𝖥(B)` at `𝔤^c`-valued data** of norm `< r/(P + 1)`, by `lem:real-points`(i). -/
theorem inv_conj_lieC (hGc : IsClosed G.mats) (hG : G.LieInput) {ι : Type*} [Fintype ι]
    (Ft : (ι → G.lieCSubmodule hG) → ℂ) {r : ℝ} (hr : 0 < r) (hAn : ∀ B, ‖B‖ < r → AnalyticAt ℂ Ft B)
    (hreal : ∀ B : ι → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ g ∈ G.carrier, ∀ Y : ι → Mat, (∀ i, Y i ∈ G.lieC) → ‖Y‖ < r / (‖lieCProj hG‖ + 1) →
      Ft (projL hG (fun i => Ad g (Y i))) = Ft (projL hG Y) := by
  intro g hg
  set ρ := r / (‖lieCProj hG‖ + 1) with hρ
  have hAdn : ∀ Y : ι → Mat, ‖(fun i => Ad g (Y i))‖ ≤ ‖Y‖ := fun Y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 fun i => by
      rw [SmallPlaquettes.norm_Ad_unitary G hg]; exact norm_le_pi_norm Y i
  set F : (ι → Mat) → ℂ := fun Y => Ft (projL hG (fun i => Ad g (Y i))) - Ft (projL hG Y) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := fun Y hY => by
    rw [mem_ball, dist_zero_right] at hY
    have h1 := norm_projL_lt hG hr Y hY
    have h2 := norm_projL_lt hG hr _ ((hAdn Y).trans_lt hY)
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ ?_)
    · exact (hAn _ h2).differentiableAt.comp Y ((projL hG).differentiableAt.comp Y (differentiableAt_AdRows g Y))
    · exact (hAn _ h1).differentiableAt.comp Y (projL hG).differentiableAt
  set V : Set (ι → Mat) := {Y | Y ∈ ball (0 : ι → Mat) ρ ∧ ∀ i, Y i ∈ G.lie} with hVdef
  have hVD : V ⊆ ball 0 ρ := fun Y hY => hY.1
  have hVr : ∀ Y ∈ V, ∀ i, Y i ∈ G.lie := fun Y hY => hY.2
  have hVo : ∀ Y₀ ∈ V, ∃ ε > 0, ∀ Y : ι → Mat, (∀ i, Y i ∈ G.lie) → ‖Y - Y₀‖ < ε → Y ∈ V := by
    intro Y₀ hY₀
    have h0 := hY₀.1
    rw [mem_ball, dist_zero_right] at h0
    refine ⟨ρ - ‖Y₀‖, by linarith only [h0], fun Y hY hYn => ⟨?_, hY⟩⟩
    rw [mem_ball, dist_zero_right]
    have := norm_le_insert' Y Y₀
    linarith only [this, hYn]
  have hVne : V.Nonempty := ⟨0, mem_ball_self (by positivity), fun _ => G.zero_mem_lie⟩
  have h0 : ∀ Y ∈ V, F Y = 0 := by
    intro Y hY
    obtain ⟨hYb, hYr⟩ := hY
    rw [mem_ball, dist_zero_right] at hYb
    have hcoe : ∀ i, ((projL hG Y i : G.lieCSubmodule hG) : Mat) = Y i :=
      fun i => lieCProj_coe hG (G.lie_subset_lieC (hYr i))
    have e : (fun i => Ad g ((projL hG Y i : G.lieCSubmodule hG) : Mat)) = fun i => Ad g (Y i) :=
      funext fun i => by rw [hcoe]
    show Ft (projL hG (fun i => Ad g (Y i))) - Ft (projL hG Y) = 0
    rw [sub_eq_zero, ← e]
    exact hreal _ (fun i => by rw [hcoe]; exact hYr i) (norm_projL_lt hG hr Y hYb) g hg
  have hzero := RealPoints.real_points_i G hGc (D := ball 0 ρ) (V := V) isOpen_ball (convex_ball _ _) hVD hVr hVo
    hVne hFd h0
  intro Y hYl hYn
  exact sub_eq_zero.1 (hzero Y (by rw [mem_ball, dist_zero_right]; exact hYn) hYl)

/-- **`𝖥(Ad_cB) = 𝖥(B)` for `c ∈ G^c`**, `B` and `Ad_cB` of norm `< r/(P + 1)` (`cov_complexified`). -/
theorem inv_conj_complex (hGc : IsClosed G.mats) (hG : G.LieInput) {ι : Type*} [Fintype ι]
    (Ft : (ι → G.lieCSubmodule hG) → ℂ) {r : ℝ} (hr : 0 < r) (hAn : ∀ B, ‖B‖ < r → AnalyticAt ℂ Ft B)
    (hreal : ∀ B : ι → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ c ∈ G.complexified, ∀ Y : ι → Mat, (∀ i, Y i ∈ G.lieC) → ‖Y‖ < r / (‖lieCProj hG‖ + 1) →
      ‖(fun i => Ad c (Y i))‖ < r / (‖lieCProj hG‖ + 1) →
      Ft (projL hG (fun i => Ad c (Y i))) = Ft (projL hG Y) := by
  have hρ : 0 < r / (‖lieCProj hG‖ + 1) := by positivity
  have h := cov_complexified hG (fun Y : ι → Mat => Ft (projL hG Y)) (fun _ => ContinuousLinearMap.id ℂ ℂ) hρ
    (fun B _ hB => (hAn _ (norm_projL_lt hG hr B hB)).comp ((projL hG).analyticAt B)) rfl
    (fun _ _ => rfl) (fun _ _ => analyticAt_const)
    (fun c hc B hB hBn => inv_conj_lieC hGc hG Ft hr hAn hreal c hc B hB hBn)
  intro c hc Y hY hYn hAn'
  exact h c hc Y hY hYn hAn'

omit [NeZero N] in
/-- The derivative along a line. -/
theorem hasDerivAt_line_projL (hG : G.LieInput) {ι : Type*} [Fintype ι] (Ft : (ι → G.lieCSubmodule hG) → ℂ)
    (X W : ι → Mat) (hd : DifferentiableAt ℂ Ft (projL hG X)) :
    HasDerivAt (fun ε : ℂ => Ft (projL hG (X + ε • W))) (fderiv ℂ Ft (projL hG X) (projL hG W)) 0 := by
  have hl : HasDerivAt (fun ε : ℂ => projL hG X + ε • projL hG W) (projL hG W) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (projL hG W)).const_add (projL hG X)
  have e : (fun ε : ℂ => Ft (projL hG (X + ε • W))) = fun ε => Ft (projL hG X + ε • projL hG W) := by
    funext ε; rw [map_add, map_smul]
  rw [e]
  have hfd : HasFDerivAt Ft (fderiv ℂ Ft (projL hG X)) (projL hG X + (0 : ℂ) • projL hG W) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  exact hfd.comp_hasDerivAt 0 hl

/-- **`D𝖥(Ad_cB)[Ad_cδB] = D𝖥(B)[δB]`** for `c ∈ G^c` (see the module documentation). -/
theorem inv_conj_deriv (hGc : IsClosed G.mats) (hG : G.LieInput) {ι : Type*} [Fintype ι]
    (Ft : (ι → G.lieCSubmodule hG) → ℂ) {r : ℝ} (hr : 0 < r) (hAn : ∀ B, ‖B‖ < r → AnalyticAt ℂ Ft B)
    (hreal : ∀ B : ι → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ c ∈ G.complexified, ∀ Y δY : ι → Mat, (∀ i, Y i ∈ G.lieC) → (∀ i, δY i ∈ G.lieC) →
      ‖Y‖ < r / (‖lieCProj hG‖ + 1) → ‖(fun i => Ad c (Y i))‖ < r / (‖lieCProj hG‖ + 1) →
      fderiv ℂ Ft (projL hG (fun i => Ad c (Y i))) (projL hG (fun i => Ad c (δY i))) =
        fderiv ℂ Ft (projL hG Y) (projL hG δY) := by
  intro c hc Y δY hY hδY hYn hAYn
  set ρ := r / (‖lieCProj hG‖ + 1) with hρdef
  -- the two lines
  have hlin : ∀ ε : ℂ, (fun i => Ad c ((Y + ε • δY) i)) = (fun i => Ad c (Y i)) + ε • fun i => Ad c (δY i) :=
    fun ε => funext fun i => by
      show Ad c (Y i + ε • δY i) = Ad c (Y i) + ε • Ad c (δY i)
      simp only [Ad, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcont1 : Continuous fun ε : ℂ => ‖Y + ε • δY‖ := by fun_prop
  have hcont2 : Continuous fun ε : ℂ => ‖(fun i => Ad c (Y i)) + ε • fun i => Ad c (δY i)‖ := by fun_prop
  have hev1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖Y + ε • δY‖ < ρ :=
    hcont1.continuousAt.eventually (gt_mem_nhds (by simpa using hYn))
  have hev2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖(fun i => Ad c (Y i)) + ε • fun i => Ad c (δY i)‖ < ρ :=
    hcont2.continuousAt.eventually (gt_mem_nhds (by simpa using hAYn))
  have heq : (fun ε : ℂ => Ft (projL hG ((fun i => Ad c (Y i)) + ε • fun i => Ad c (δY i)))) =ᶠ[𝓝 0]
      fun ε => Ft (projL hG (Y + ε • δY)) := by
    filter_upwards [hev1, hev2] with ε h1 h2
    rw [← hlin ε]
    refine inv_conj_complex hGc hG Ft hr hAn hreal c hc _ (fun i => ?_) h1 (by rwa [hlin ε])
    exact (G.lieCSubmodule hG).add_mem (hY i) ((G.lieCSubmodule hG).smul_mem ε (hδY i))
  have hd1 := hasDerivAt_line_projL hG Ft (fun i => Ad c (Y i)) (fun i => Ad c (δY i))
    (hAn _ (norm_projL_lt hG hr _ hAYn)).differentiableAt
  have hd2 := hasDerivAt_line_projL hG Ft Y δY (hAn _ (norm_projL_lt hG hr _ hYn)).differentiableAt
  exact hd1.unique (hd2.congr_of_eventuallyEq heq)

end RetainedSmallField
end CoreLean

end
