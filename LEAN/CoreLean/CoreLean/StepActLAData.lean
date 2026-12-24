module

public import CoreLean.StepActLAGeo

@[expose] public section

/-! # The data of the fluctuation integral of a step

BALABAN_CORE.tex, proof of `thm:fluctuation-integral`, *The data*: the potentials of `prop:localised-action`, the cut-offs
`χ_b(g‖A(b)‖)`, and no marked factors are data of a fluctuation integral on `Λ` with the constants `(κ, E₀, ε_V)`,
`ε_V = C₁₀ε^fM^q`, and the threshold `ε^f/g`.
* `StepCut`: the functions `χ_b` of the theorem.
* `isRealField_of_small`: a real function on the bonds in `Y` with `‖A(b)‖ < ε^f/g` is a field of `prop:localised-action`.
* `StepGeometry.data`: the data, for potentials with the bounds of `prop:localised-action`(iii). -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open CoreLean.Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational
  RetainedSmallField Contracted Contracted.Grid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The functions `χ_b`** of `thm:fluctuation-integral`, on `[0, ∞)`: Borel functions with values in `[0, 1]` which equal
one on `[0, ½ε^f]` and vanish on `[ε^f, ∞)`. -/
structure StepCut (Bn : Type*) (εf : ℝ) where
  χ : Bn → ℝ → ℝ
  meas : ∀ b, Measurable (χ b)
  nonneg : ∀ b x, 0 ≤ χ b x
  le_one : ∀ b x, χ b x ≤ 1
  one : ∀ b x, 0 ≤ x → x ≤ 1 / 2 * εf → χ b x = 1
  zero : ∀ b x, εf ≤ x → χ b x = 0

omit [NeZero N] in
/-- The Borel sets of the fields are measurable for the product structure. -/
theorem opensMeasurable_fd {S : SeqDom} {n : ℕ} : OpensMeasurableSpace (Fd N S n) :=
  have h1 : OpensMeasurableSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin N → Fin N → ℂ))
  have h2 : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  have h3 : SecondCountableTopology (Site (nn (hS S) S.mT S.k n) → Matrix (Fin N) (Fin N) ℂ) := inferInstance
  have h4 : OpensMeasurableSpace (Site (nn (hS S) S.mT S.k n) → Matrix (Fin N) (Fin N) ℂ) := inferInstance
  inferInstanceAs (OpensMeasurableSpace (Fin 4 → Site (nn (hS S) S.mT S.k n) → Matrix (Fin N) (Fin N) ℂ))

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)

variable {𝒢}

theorem isRealField_of_small {g εf : ℝ} (hg : 0 < g) (hε : 0 < εf) {Sb : Set (Bd 𝒢.S n)} (hSb : Sb ⊆ 𝒢.bs)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} {A : Fd N 𝒢.S n} (hA : A ∈ SmallFd G (S₀ 𝒢.S n Sb Y) (εf / g)) :
    𝒢.IsRealField g εf A := by
  refine ⟨⟨fun μ x h => hA.2.1 μ x fun h' => h (hSb h'.1), fun μ x => G.lie_subset_lieC (hA.1 μ x), ?_⟩, hA.1⟩
  have h1 : ‖A‖ < εf / g := (pi_norm_lt_iff (by positivity)).2 fun μ => (pi_norm_lt_iff (by positivity)).2 fun x => hA.2.2 μ x
  rwa [lt_div_iff₀ hg, mul_comm] at h1

/-- **The data of the fluctuation integral of the step**, for potentials `W(Y; l)` with parameters which satisfy
`eq:localised-action-bounds`. -/
def StepGeometry.data (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (hj : n + 1 ≤ 𝒢.S.k)
    {g εf C₁₀ E₀ : ℝ} (hg : 0 < g) (hε : 0 < εf) (c : StepCut (Bd 𝒢.S n) εf)
    (Λ : Finset (scaleGrid 𝒢.S (n + 1)).Idx) {Sb : Set (Bd 𝒢.S n)} (hSb : Sb ⊆ 𝒢.bs) (q : ℕ)
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (𝓛 : Set Pr)
    (W : Finset (scaleGrid 𝒢.S n).Idx → Pr → Potential 𝒢)
    (hbd : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A, 𝒢.IsRealField g εf A → (W Y l).Bounds (gset 𝒢.S n Y) C₁₀ E₀ εf q A)
    (hcont : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ContinuousOn (W Y l).V {A | 𝒢.IsRealField g εf A})
    (hholo : ∀ Y, Meets Λ Y → ∀ A, 𝒢.IsRealField g εf A → AnalyticOnNhd ℂ (fun l => (W Y l).V A) 𝓛) :
    FluctData G 𝒢.S n Λ Sb 𝓛 ℂ PEmpty.{1} κ E₀ (C₁₀ * εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ q) (εf / g) where
  χ := fun b X => c.χ b (g * ‖X‖)
  χ_meas := fun b => (c.meas b).comp (continuous_const.mul continuous_norm).measurable
  χ_nonneg := fun _ _ => c.nonneg _ _
  χ_le := fun _ _ => c.le_one _ _
  χ_one := fun b X _ h => c.one b _ (by positivity) (by
    have h1 := mul_le_mul_of_nonneg_left h.le hg.le
    refine h1.trans (le_of_eq ?_)
    field_simp)
  χ_zero := fun b X _ h => c.zero b _ (by rwa [div_le_iff₀ hg, mul_comm] at h)
  V := fun Y l => (W Y l).V
  V_meas := fun Y hY l hl => by
    have h := (hcont Y hY l hl).mono fun A (hA : A ∈ SmallFd G (S₀ 𝒢.S n Sb Y) (εf / g)) =>
      isRealField_of_small hg hε hSb hA
    have : OpensMeasurableSpace (Fd N 𝒢.S n) := opensMeasurable_fd
    rw [← piecewise_eq_indicator]
    exact h.measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
  V_holo := fun Y hY A hA => hholo Y hY A (isRealField_of_small hg hε hSb hA)
  V_bd := fun Y hY l hl A hA => by
    have h := hbd Y hY l hl A (isRealField_of_small hg hε hSb hA)
    have hn : n ≤ 𝒢.S.k := by omega
    have eM : ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) = (R₀.L : ℝ) ^ mM := by rw [𝒢.L_eq, 𝒢.mM_eq]
    refine ⟨(W Y l).Qf A, (W Y l).V'' A, h.eq, fun b b' => ?_, ?_⟩
    · have h1 := h.form b b'
      rw [linearSize_gset hn, show 𝒢.card (gset 𝒢.S n Y) = Y.card from ncard_gset hn Y, ← eM] at h1
      exact h1
    · have h1 := h.rest
      rw [linearSize_gset hn, ← eM] at h1
      refine h1.trans (le_of_eq ?_)
      ring
  D := fun g => g.elim
  D_ne := fun g => g.elim
  D_sub := fun g => g.elim
  X := fun g => g.elim
  X_meas := fun g => g.elim
  X_holo := fun g => g.elim
  Xs := fun g => g.elim
  X_bd := fun g => g.elim

/-- A connected set of cubes which meets `Λ` is a domain which meets `Λ`. -/
theorem yMeets_gset (hn : n ≤ 𝒢.S.k) {Λ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hΛ : gset 𝒢.S (n + 1) Λ = 𝒢.Λ)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : Meets Λ Y) : 𝒢.YMeets (gset 𝒢.S n Y) :=
  ⟨isLocDomain_gset hn hY.1, hΛ ▸ hY.2⟩

end WalkFamilies
end CoreLean

end
