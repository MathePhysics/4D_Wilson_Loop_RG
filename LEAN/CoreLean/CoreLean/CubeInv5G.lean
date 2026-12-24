module

public import CoreLean.CubeInv5

@[expose] public section

/-! # `lem:cube-terms`(v) for the constants of `G`: the derivatives of the functions of the data

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v), last sentence: "For a gauge transformation `u` with
values in `G` the transformed pair is a representative with the transformed real part […]; the argument applies with
`c ∈ G`, for which the first identity of this step suffices." The first identity is `𝖥̃(Ad_gB'') = 𝖥̃(B'')` on `𝒫`
(`inv_conj_two_lieC`). Its derivative along `B + εδB`, the line staying among the `𝔤^c`-valued data and, `Ad_g` being an
isometry for `g ∈ G` (`norm_Ad_unitary`), in the set with the radii `r_i/(2(P + 1))`, is `D𝖥(Ad_gB)[Ad_gδB] = D𝖥(B)[δB]`
(`inv_conj_two_deriv_G`).
* `inv_conj_two_deriv_G`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`D𝖥(Ad_gB)[Ad_gδB] = D𝖥(B)[δB]` for `g ∈ G`** (see the module documentation). -/
theorem inv_conj_two_deriv_G (hGc : IsClosed G.mats) (hG : G.LieInput) {T : SeqDom} (Nb : Set (LBond T))
    (Ft : (LBond T → G.lieCSubmodule hG) → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ Ft B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond T → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ → ∀ g ∈ G.carrier,
      Ft (projL hG (fun i => Ad g (B i : Mat))) = Ft B) :
    ∀ g ∈ G.carrier, ∀ Y δY : LBond T → Mat, (∀ i, Y i ∈ G.lieC) → (∀ i, δY i ∈ G.lieC) →
      ‖restrictBonds Nb Y‖ < r₁ / (‖lieCProj hG‖ + 1) / 2 → ‖Y‖ < r₂ / (‖lieCProj hG‖ + 1) / 2 →
      fderiv ℂ Ft (projL hG (fun i => Ad g (Y i))) (projL hG (fun i => Ad g (δY i))) =
        fderiv ℂ Ft (projL hG Y) (projL hG δY) := by
  intro g hg Y δY hY hδY hYr hYn
  set ρ₁ := r₁ / (‖lieCProj hG‖ + 1) with hρ₁
  set ρ₂ := r₂ / (‖lieCProj hG‖ + 1) with hρ₂
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₂0 : 0 < ρ₂ := by positivity
  -- `Ad_g` is an isometry
  have hAdn : ∀ X : LBond T → Mat, ‖(fun i => Ad g (X i))‖ ≤ ‖X‖ := fun X =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2 fun i => by
      rw [SmallPlaquettes.norm_Ad_unitary G hg]; exact norm_le_pi_norm X i
  -- the derivative along `B + εδB`
  have hlin : ∀ ε : ℂ, (fun i => Ad g ((Y + ε • δY) i)) = (fun i => Ad g (Y i)) + ε • fun i => Ad g (δY i) :=
    fun ε => funext fun i => by
      show Ad g (Y i + ε • δY i) = Ad g (Y i) + ε • Ad g (δY i)
      simp only [Ad, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcont1 : Continuous fun ε : ℂ => ‖restrictBonds Nb (Y + ε • δY)‖ := by
    have e : (fun ε : ℂ => ‖restrictBonds Nb (Y + ε • δY)‖) = fun ε => ‖restrictBondsCL Nb (Y + ε • δY)‖ :=
      funext fun ε => by rw [restrictBondsCL_apply]
    rw [e]; fun_prop
  have hcont2 : Continuous fun ε : ℂ => ‖Y + ε • δY‖ := by fun_prop
  have hev1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖restrictBonds Nb (Y + ε • δY)‖ < ρ₁ / 2 :=
    hcont1.continuousAt.eventually (gt_mem_nhds (by simp only [zero_smul, add_zero]; exact hYr))
  have hev2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖Y + ε • δY‖ < ρ₂ / 2 :=
    hcont2.continuousAt.eventually (gt_mem_nhds (by simp only [zero_smul, add_zero]; exact hYn))
  have heq : (fun ε : ℂ => Ft (projL hG ((fun i => Ad g (Y i)) + ε • fun i => Ad g (δY i)))) =ᶠ[𝓝 0]
      fun ε => Ft (projL hG (Y + ε • δY)) := by
    filter_upwards [hev1, hev2] with ε h1 h2
    rw [← hlin ε]
    exact inv_conj_two_lieC hGc hG Nb Ft hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal g hg _
      (fun i => (G.lieCSubmodule hG).add_mem (hY i) ((G.lieCSubmodule hG).smul_mem ε (hδY i)))
      (by linarith only [h1, hρ₁0]) (by linarith only [h2, hρ₂0])
  have hAYr : ‖restrictBonds Nb (fun i => Ad g (Y i))‖ < ρ₁ := by
    rw [restrictBonds_Ad]
    have := hAdn (restrictBonds Nb Y)
    linarith only [this, hYr, hρ₁0]
  have hAYn : ‖(fun i => Ad g (Y i))‖ < ρ₂ := by
    have := hAdn Y
    linarith only [this, hYn, hρ₂0]
  have hr1 : ‖restrictBonds Nb (projL hG (fun i => Ad g (Y i)))‖ < r₁ := by
    rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ hAYr
  have hr1' : ‖restrictBonds Nb (projL hG Y)‖ < r₁ := by
    rw [restrictBonds_projL]; exact norm_projL_lt hG hr₁ _ (by linarith only [hYr, hρ₁0])
  have hd1 := hasDerivAt_line_projL hG Ft (fun i => Ad g (Y i)) (fun i => Ad g (δY i))
    (hAn _ hr1 (norm_projL_lt hG hr₂ _ hAYn)).differentiableAt
  have hd2 := hasDerivAt_line_projL hG Ft Y δY
    (hAn _ hr1' (norm_projL_lt hG hr₂ _ (by linarith only [hYn, hρ₂0]))).differentiableAt
  exact hd1.unique (hd2.congr_of_eventuallyEq heq)

end RetainedSmallField
end CoreLean
