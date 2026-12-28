module

public import CoreLean.BoxTerms5
public import CoreLean.CubeAsm7

@[expose] public section

/-! # `lem:cube-terms`(v): the functions of the data on the set with two radii

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v): "Let `𝒫` be the domain on which the function is
holomorphic by Lemma `lem:box-function`(i), the polydisc `‖B''‖_∞ < 2r` in the first case and the set with the two radii
`2r_o` and `2r` in the second, a convex open set which is invariant under the conjugations by the constants of `G` …
let `φ(μ') ≔ 𝖥̃(Ad_{e^{iμ'}}B'' + εAd_{e^{iμ'}}δB) − 𝖥̃(B'' + εδB)` for `μ' ∈ 𝔤^c` with `‖μ'‖ < 1/4` and small complex
`ε`. Since `‖Ad_{e^{iμ'}}Z‖ ⩽ e^{2‖μ'‖}‖Z‖ < 2‖Z‖`, the arguments lie in `𝒫`, and `φ` is holomorphic on a ball of `𝔤^c`;
it vanishes for `μ' ∈ 𝔤`, hence identically (Lemma `lem:real-points`(i))."

For a function `𝖥` of the `𝔤^c`-valued data, analytic on the set `𝒫 = {‖B‖_{N} < r₁, ‖B‖ < r₂}` (the norm on the bonds
of a set `N` and the full norm) and invariant under the constants of `G` at the real data of a ball `‖B‖ < r₀`, `r₀ ⩽ r₁, r₂`:
* `inv_conj_two_lieC`: the invariance at the `𝔤^c`-valued data of the set with the radii `r_i/(P + 1)`
  (`real_points_i`, with the real points of the ball of radius `r₀/(P + 1)`: "for a real `B''` with
  `‖B''‖_∞ < r_Z` … both sides are holomorphic on `𝒫`, and so the identity holds on `𝒫`");
* `inv_conj_two_deriv`: `D𝖥(Ad_cB)[Ad_cδB] = D𝖥(B)[δB]` for `c = e^{iμ}`, `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 1/8`, and `B` in the
  set with the radii `r_i/(4(P + 1))`, by the function `φ` of the core (`real_points_i` on the ball `‖μ'‖ < 1/4`, with
  `e^{1/2} < 2`) and the derivative along `B + εδB`.
* `restrictBondsCL`, `restrictBonds_projL`, `restrictBonds_Ad`, `exp_half_lt_two`, `inv_conj_two_lieC`,
  `inv_conj_two_deriv`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- The restriction to the bonds of `N` as a continuous linear map. -/
def restrictBondsCL {T : SeqDom} (Nb : Set (LBond T)) : (LBond T → Mat) →L[ℂ] (LBond T → Mat) :=
  ContinuousLinearMap.pi fun c => if c ∈ Nb then ContinuousLinearMap.proj c else 0

omit [NeZero N] in
theorem restrictBondsCL_apply {T : SeqDom} (Nb : Set (LBond T)) (Y : LBond T → Mat) :
    restrictBondsCL Nb Y = restrictBonds Nb Y := by
  classical
  funext c
  unfold restrictBondsCL restrictBonds
  by_cases hc : c ∈ Nb <;> simp [hc]

/-- The restriction commutes with `projL`. -/
theorem restrictBonds_projL (hG : G.LieInput) {T : SeqDom} (Nb : Set (LBond T)) (Y : LBond T → Mat) :
    restrictBonds Nb (projL hG Y) = projL hG (restrictBonds Nb Y) := by
  classical
  funext c
  rw [projL_apply']
  unfold restrictBonds
  by_cases hc : c ∈ Nb
  · simp only [hc, ↓reduceIte]; rw [projL_apply']
  · simp only [hc, ↓reduceIte, map_zero]

/-- The restriction commutes with `Ad`. -/
theorem restrictBonds_Ad {T : SeqDom} (Nb : Set (LBond T)) (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Y : LBond T → Mat) : restrictBonds Nb (fun i => Ad g (Y i)) = fun i => Ad g (restrictBonds Nb Y i) := by
  classical
  funext c
  unfold restrictBonds
  by_cases hc : c ∈ Nb
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]; simp [Ad]

/-- `e^{1/2} < 2`. -/
theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  by_contra hge
  push Not at hge
  have : (2 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
  rw [h2] at this
  norm_num at this
  linarith only [this, he]

/-- **`𝖥(Ad_gB) = 𝖥(B)` at `𝔤^c`-valued data of the set with two radii** (see the module documentation). -/
theorem inv_conj_two_lieC (hGc : IsClosed G.mats) (hG : G.LieInput) {T : SeqDom} (Nb : Set (LBond T))
    (Ft : (LBond T → G.lieCSubmodule hG) → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ Ft B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond T → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ g ∈ G.carrier, ∀ Y : LBond T → Mat, (∀ i, Y i ∈ G.lieC) →
      ‖restrictBonds Nb Y‖ < r₁ / (‖lieCProj hG‖ + 1) → ‖Y‖ < r₂ / (‖lieCProj hG‖ + 1) →
      Ft (projL hG (fun i => Ad g (Y i))) = Ft (projL hG Y) := by
  intro g hg
  set ρ₁ := r₁ / (‖lieCProj hG‖ + 1) with hρ₁
  set ρ₂ := r₂ / (‖lieCProj hG‖ + 1) with hρ₂
  have hAdn : ∀ Y : LBond T → Mat, ‖(fun i => Ad g (Y i))‖ ≤ ‖Y‖ := fun Y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 fun i => by
      rw [SmallPlaquettes.norm_Ad_unitary G hg]; exact norm_le_pi_norm Y i
  have hnr : ∀ Y : LBond T → Mat, ‖restrictBonds Nb Y‖ < ρ₁ → ‖restrictBonds Nb (projL hG Y)‖ < r₁ := fun Y hY => by
    rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ hY
  have hnr' : ∀ Y : LBond T → Mat, ‖restrictBonds Nb Y‖ < ρ₁ →
      ‖restrictBonds Nb (projL hG (fun i => Ad g (Y i)))‖ < r₁ := fun Y hY => by
    rw [restrictBonds_projL, restrictBonds_Ad]
    exact norm_projL_lt hG hr₁ _ ((hAdn _).trans_lt hY)
  set D : Set (LBond T → Mat) := (restrictBondsCL Nb) ⁻¹' ball 0 ρ₁ ∩ ball 0 ρ₂ with hDdef
  have hmemD : ∀ Y, Y ∈ D ↔ ‖restrictBonds Nb Y‖ < ρ₁ ∧ ‖Y‖ < ρ₂ := fun Y => by
    rw [hDdef, mem_inter_iff, mem_preimage, mem_ball, dist_zero_right, mem_ball, dist_zero_right,
      restrictBondsCL_apply]
  have hDo : IsOpen D := ((restrictBondsCL Nb).continuous.isOpen_preimage _ isOpen_ball).inter isOpen_ball
  have hDc : Convex ℝ D :=
    ((convex_ball (0 : LBond T → Mat) ρ₁).linear_preimage ((restrictBondsCL Nb).toLinearMap.restrictScalars ℝ)).inter
      (convex_ball _ _)
  set F : (LBond T → Mat) → ℂ := fun Y => Ft (projL hG (fun i => Ad g (Y i))) - Ft (projL hG Y) with hF
  have hFd : DifferentiableOn ℂ F D := fun Y hY => by
    obtain ⟨h1, h2⟩ := (hmemD Y).1 hY
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ ?_)
    · exact (hAn _ (hnr' Y h1) (norm_projL_lt hG hr₂ _ ((hAdn Y).trans_lt h2))).differentiableAt.comp Y
        ((projL hG).differentiableAt.comp Y (differentiableAt_AdRows g Y))
    · exact (hAn _ (hnr Y h1) (norm_projL_lt hG hr₂ Y h2)).differentiableAt.comp Y (projL hG).differentiableAt
  set ρ₀ := r₀ / (‖lieCProj hG‖ + 1) with hρ₀
  have hρ₀1 : ρ₀ ≤ ρ₁ := div_le_div_of_nonneg_right hr₀₁ (by positivity)
  have hρ₀2 : ρ₀ ≤ ρ₂ := div_le_div_of_nonneg_right hr₀₂ (by positivity)
  set V : Set (LBond T → Mat) := {Y | Y ∈ ball (0 : LBond T → Mat) ρ₀ ∧ ∀ i, Y i ∈ G.lie} with hVdef
  have hVD : V ⊆ D := fun Y hY => by
    have h0 := hY.1
    rw [mem_ball, dist_zero_right] at h0
    exact (hmemD Y).2 ⟨(norm_restrictBonds_le Nb Y).trans_lt (h0.trans_le hρ₀1), h0.trans_le hρ₀2⟩
  have hVo : ∀ Y₀ ∈ V, ∃ ε > 0, ∀ Y : LBond T → Mat, (∀ i, Y i ∈ G.lie) → ‖Y - Y₀‖ < ε → Y ∈ V := by
    intro Y₀ hY₀
    have h0 := hY₀.1
    rw [mem_ball, dist_zero_right] at h0
    refine ⟨ρ₀ - ‖Y₀‖, by linarith only [h0], fun Y hY hYn => ⟨?_, hY⟩⟩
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
    exact hreal _ (fun i => by rw [hcoe]; exact hYr i) (norm_projL_lt hG hr₀ Y hYb) g hg
  have hzero := RealPoints.real_points_i G hGc (D := D) (V := V) hDo hDc hVD (fun Y hY => hY.2) hVo
    hVne hFd h0
  intro Y hYl h1 h2
  exact sub_eq_zero.1 (hzero Y ((hmemD Y).2 ⟨h1, h2⟩) hYl)

/-- **`D𝖥(Ad_cB)[Ad_cδB] = D𝖥(B)[δB]`, `c = e^{iμ}`, on the set with two radii** (see the module documentation). -/
theorem inv_conj_two_deriv (hGc : IsClosed G.mats) (hG : G.LieInput) {T : SeqDom} (Nb : Set (LBond T))
    (Ft : (LBond T → G.lieCSubmodule hG) → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ Ft B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond T → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ μ : Mat, μ ∈ G.lieC → ‖μ‖ ≤ 1 / 8 → ∀ Y δY : LBond T → Mat, (∀ i, Y i ∈ G.lieC) → (∀ i, δY i ∈ G.lieC) →
      ‖restrictBonds Nb Y‖ < r₁ / (‖lieCProj hG‖ + 1) / 4 → ‖Y‖ < r₂ / (‖lieCProj hG‖ + 1) / 4 →
      fderiv ℂ Ft (projL hG (fun i => Ad (expU (Complex.I • μ)) (Y i)))
          (projL hG (fun i => Ad (expU (Complex.I • μ)) (δY i))) =
        fderiv ℂ Ft (projL hG Y) (projL hG δY) := by
  intro μ hμ hμn Y δY hY hδY hYr hYn
  set ρ₁ := r₁ / (‖lieCProj hG‖ + 1) with hρ₁
  set ρ₂ := r₂ / (‖lieCProj hG‖ + 1) with hρ₂
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₂0 : 0 < ρ₂ := by positivity
  have hexp := exp_half_lt_two
  -- the bound of the conjugation by `e^{iM}`, `‖M‖ < 1/4`
  have hAdb : ∀ (M : Mat), ‖M‖ < 1 / 4 → ∀ X : LBond T → Mat,
      ‖(fun i => Ad (expU (Complex.I • M)) (X i))‖ ≤ 2 * ‖X‖ := fun M hM X => by
    have h1 := norm_AdRows_expU_le M X
    rw [AdRowsCL_apply] at h1
    have h2 : Real.exp (2 * ‖M‖) ≤ 2 :=
      (Real.exp_le_exp.2 (by linarith only [hM])).trans hexp.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg X))
  -- the identity at a point of the half set
  have key : ∀ X : LBond T → Mat, (∀ i, X i ∈ G.lieC) → ‖restrictBonds Nb X‖ < ρ₁ / 2 → ‖X‖ < ρ₂ / 2 →
      Ft (projL hG (fun i => Ad (expU (Complex.I • μ)) (X i))) = Ft (projL hG X) := by
    intro X hXl hXr hXn
    have hin : ∀ M : Mat, ‖M‖ < 1 / 4 →
        ‖restrictBonds Nb (fun i => Ad (expU (Complex.I • M)) (X i))‖ < ρ₁ ∧
          ‖(fun i => Ad (expU (Complex.I • M)) (X i))‖ < ρ₂ := fun M hM => by
      refine ⟨?_, ?_⟩
      · rw [restrictBonds_Ad]
        have := hAdb M hM (restrictBonds Nb X)
        linarith only [this, hXr]
      · have := hAdb M hM X
        linarith only [this, hXn]
    have hΦd : DifferentiableOn ℂ (fun M : Unit → Mat => Ft (projL hG (fun i => Ad (expU (Complex.I • M ())) (X i))) -
        Ft (projL hG X)) (ball 0 (1 / 4)) := fun M hM => by
      rw [mem_ball, dist_zero_right] at hM
      have hM' : ‖M ()‖ < 1 / 4 := (norm_le_pi_norm M ()).trans_lt hM
      obtain ⟨h1, h2⟩ := hin (M ()) hM'
      have hr1 : ‖restrictBonds Nb (projL hG (fun i => Ad (expU (Complex.I • M ())) (X i)))‖ < r₁ := by
        rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ h1
      have hA := hAn _ hr1 (norm_projL_lt hG hr₂ _ h2)
      have hlin : AnalyticAt ℂ (fun M' : Unit → Mat => Complex.I • M' ()) M := by
        have e : (fun M' : Unit → Mat => Complex.I • M' ()) =
            ⇑(Complex.I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => Mat) ()) := by
          funext M'; rfl
        rw [e]; exact ContinuousLinearMap.analyticAt _ _
      have hAd : AnalyticAt ℂ (fun M' : Unit → Mat => fun i => Ad (expU (Complex.I • M' ())) (X i)) M :=
        AnalyticAt.comp (g := fun M'' : Mat => fun i => Ad (expU M'') (X i))
          (f := fun M' : Unit → Mat => Complex.I • M' ()) (analyticAt_AdRows_expU X _) hlin
      refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub_const ?_ _)
      exact hA.differentiableAt.comp M ((projL hG).differentiableAt.comp M hAd.differentiableAt)
    set V : Set (Unit → Mat) := {M | M ∈ ball (0 : Unit → Mat) (1 / 4) ∧ ∀ i, M i ∈ G.lie} with hVdef
    have hVo : ∀ M₀ ∈ V, ∃ ε > 0, ∀ M : Unit → Mat, (∀ i, M i ∈ G.lie) → ‖M - M₀‖ < ε → M ∈ V := by
      intro M₀ hM₀
      have h0 := hM₀.1
      rw [mem_ball, dist_zero_right] at h0
      refine ⟨1 / 4 - ‖M₀‖, by linarith only [h0], fun M hM hMn => ⟨?_, hM⟩⟩
      rw [mem_ball, dist_zero_right]
      have := norm_le_insert' M M₀
      linarith only [this, hMn]
    have hVne : V.Nonempty := ⟨0, mem_ball_self (by norm_num), fun _ => G.zero_mem_lie⟩
    have h0 : ∀ M ∈ V, (fun M : Unit → Mat => Ft (projL hG (fun i => Ad (expU (Complex.I • M ())) (X i))) -
        Ft (projL hG X)) M = 0 := by
      intro M hM
      obtain ⟨hMb, hMr⟩ := hM
      rw [mem_ball, dist_zero_right] at hMb
      show Ft (projL hG (fun i => Ad (expU (Complex.I • M ())) (X i))) - Ft (projL hG X) = 0
      rw [sub_eq_zero]
      exact inv_conj_two_lieC hGc hG Nb Ft hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal _ (expU_mem_of_lie (hMr ())) X hXl
        (by linarith only [hXr, hρ₁0]) (by linarith only [hXn, hρ₂0])
    have hzero := RealPoints.real_points_i G hGc (D := ball (0 : Unit → Mat) (1 / 4)) (V := V) isOpen_ball
      (convex_ball _ _) (fun M hM => hM.1) (fun M hM => hM.2) hVo hVne hΦd h0
    have hμb : (fun _ : Unit => μ) ∈ ball (0 : Unit → Mat) (1 / 4) := by
      rw [mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg μ)).2 fun _ => le_rfl) ?_
      linarith only [hμn]
    have h := hzero _ hμb fun _ => hμ
    exact sub_eq_zero.1 h
  -- the derivative along `B + εδB`
  have hlin : ∀ ε : ℂ, (fun i => Ad (expU (Complex.I • μ)) ((Y + ε • δY) i)) = (fun i => Ad (expU (Complex.I • μ)) (Y i)) + ε • fun i => Ad (expU (Complex.I • μ)) (δY i) :=
    fun ε => funext fun i => by
      show Ad (expU (Complex.I • μ)) (Y i + ε • δY i) = Ad (expU (Complex.I • μ)) (Y i) + ε • Ad (expU (Complex.I • μ)) (δY i)
      simp only [Ad, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcont1 : Continuous fun ε : ℂ => ‖restrictBonds Nb (Y + ε • δY)‖ := by
    have e : (fun ε : ℂ => ‖restrictBonds Nb (Y + ε • δY)‖) = fun ε => ‖restrictBondsCL Nb (Y + ε • δY)‖ :=
      funext fun ε => by rw [restrictBondsCL_apply]
    rw [e]; fun_prop
  have hcont2 : Continuous fun ε : ℂ => ‖Y + ε • δY‖ := by fun_prop
  have hev1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖restrictBonds Nb (Y + ε • δY)‖ < ρ₁ / 2 :=
    hcont1.continuousAt.eventually (gt_mem_nhds (by simp only [zero_smul, add_zero]; linarith only [hYr, hρ₁0]))
  have hev2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖Y + ε • δY‖ < ρ₂ / 2 :=
    hcont2.continuousAt.eventually (gt_mem_nhds (by simp only [zero_smul, add_zero]; linarith only [hYn, hρ₂0]))
  have heq : (fun ε : ℂ => Ft (projL hG ((fun i => Ad (expU (Complex.I • μ)) (Y i)) + ε • fun i => Ad (expU (Complex.I • μ)) (δY i)))) =ᶠ[𝓝 0]
      fun ε => Ft (projL hG (Y + ε • δY)) := by
    filter_upwards [hev1, hev2] with ε h1 h2
    rw [← hlin ε]
    exact key _ (fun i => (G.lieCSubmodule hG).add_mem (hY i) ((G.lieCSubmodule hG).smul_mem ε (hδY i))) h1 h2
  have hAYr : ‖restrictBonds Nb (fun i => Ad (expU (Complex.I • μ)) (Y i))‖ < ρ₁ := by
    rw [restrictBonds_Ad]
    have := hAdb μ (by linarith only [hμn]) (restrictBonds Nb Y)
    linarith only [this, hYr, hρ₁0]
  have hAYn : ‖(fun i => Ad (expU (Complex.I • μ)) (Y i))‖ < ρ₂ := by
    have := hAdb μ (by linarith only [hμn]) Y
    linarith only [this, hYn, hρ₂0]
  have hr1 : ‖restrictBonds Nb (projL hG (fun i => Ad (expU (Complex.I • μ)) (Y i)))‖ < r₁ := by
    rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ hAYr
  have hr1' : ‖restrictBonds Nb (projL hG Y)‖ < r₁ := by
    rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ (by linarith only [hYr, hρ₁0])
  have hd1 := hasDerivAt_line_projL hG Ft (fun i => Ad (expU (Complex.I • μ)) (Y i)) (fun i => Ad (expU (Complex.I • μ)) (δY i))
    (hAn _ hr1 (norm_projL_lt hG hr₂ _ hAYn)).differentiableAt
  have hd2 := hasDerivAt_line_projL hG Ft Y δY
    (hAn _ hr1' (norm_projL_lt hG hr₂ _ (by linarith only [hYn, hρ₂0]))).differentiableAt
  exact hd1.unique (hd2.congr_of_eventuallyEq heq)

end RetainedSmallField
end CoreLean

end
