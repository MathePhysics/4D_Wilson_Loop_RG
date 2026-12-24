module

public import CoreLean.RetainedComplexCurrentProjectionAnalytic
public import CoreLean.MovedPlaquette
public import CoreLean.CauchyBanach

@[expose] public section

/-! Local Lipschitz control of the moved curvature at the scale of a plaquette. -/

namespace CoreLean.RetainedVariational

open LatticePaths LatticeKappa MovedPlaquette RelativeAverage Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Form1 N n
local notation "Cfg" => Config N n

/-- The scaled values and covariant differences read by a single plaquette. -/
def ComplexPlaquetteInputBound (U : Cfg) (η a : ℝ)
    (μ ν : Fin 4) (x : Site n) (A : Form) (d : ℝ) : Prop :=
  a * ‖A μ x‖ ≤ d ∧ a * ‖A ν (x + unit n μ)‖ ≤ d ∧
  a * ‖A μ (x + unit n ν)‖ ≤ d ∧ a * ‖A ν x‖ ≤ d ∧
  a^2 * ‖Dcov U A η μ ν x‖ ≤ d ∧ a^2 * ‖Dcov U A η ν μ x‖ ≤ d

theorem complexPlaquetteInputBound_add_smul
    (U : Cfg) {η a : ℝ} (ha : 0 ≤ a) (μ ν : Fin 4) (x : Site n)
    (A B : Form) {d d' : ℝ}
    (hA : ComplexPlaquetteInputBound U η a μ ν x A d)
    (hB : ComplexPlaquetteInputBound U η a μ ν x B d') (t : ℂ) :
    ComplexPlaquetteInputBound U η a μ ν x (A + t • B) (d + ‖t‖ * d') := by
  have hbound {p : ℝ} (hp : 0 ≤ p) (Y Z : Mat) (hY : p * ‖Y‖ ≤ d) (hZ : p * ‖Z‖ ≤ d') :
      p * ‖Y + t • Z‖ ≤ d + ‖t‖ * d' := by
    calc
      _ ≤ p * (‖Y‖ + ‖t • Z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hp
      _ = p * ‖Y‖ + ‖t‖ * (p * ‖Z‖) := by rw [norm_smul]; ring
      _ ≤ _ := add_le_add hY (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))
  have hD (i j : Fin 4) : Dcov U (A + t • B) η i j x =
      Dcov U A η i j x + t • Dcov U B η i j x := by
    simp only [Dcov, Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
    module
  obtain ⟨A₀, A₁, A₂, A₃, A₄, A₅⟩ := hA
  obtain ⟨B₀, B₁, B₂, B₃, B₄, B₅⟩ := hB
  refine ⟨hbound ha _ _ A₀ B₀, hbound ha _ _ A₁ B₁, hbound ha _ _ A₂ B₂, hbound ha _ _ A₃ B₃, ?_, ?_⟩
  · rw [hD]
    exact hbound (sq_nonneg a) _ _ A₄ B₄
  · rw [hD]
    exact hbound (sq_nonneg a) _ _ A₅ B₅

theorem ComplexPlaquetteInputBound.mono
    {U : Cfg} {η a d d' : ℝ} {μ ν : Fin 4} {x : Site n} {A : Form}
    (h : ComplexPlaquetteInputBound U η a μ ν x A d) (hle : d ≤ d') :
    ComplexPlaquetteInputBound U η a μ ν x A d' := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₀.trans hle, h₁.trans hle, h₂.trans hle, h₃.trans hle, h₄.trans hle, h₅.trans hle⟩

/-- The plaquette difference has the physical factor `(η/a)²`.
The coefficient is measured only on the values and differences of the
variation that are read by this plaquette. -/
theorem complexCurrent_local_plaquette_difference [NeZero N]
    (U : Cfg) (hU : IsGField G U) (μ ν : Fin 4) (x : Site n)
    {η a ε d : ℝ} (hη : 0 < η) (ha : η ≤ a) (hε : 0 ≤ ε)
    (hεs : Real.sqrt N * ε ≤ 1 / 512)
    (hP : hs ((plaq U μ ν x : Mat) - 1) ≤ ε * (η / a)^2)
    (A A' : Form) (hA : ComplexPlaquetteInputBound U η a μ ν x A (1 / 4096))
    (hd : 0 ≤ d) (hds : d ≤ 1 / 2048)
    (hD : ComplexPlaquetteInputBound U η a μ ν x (A' - A) d) :
    ‖(plaq (move U A' η) μ ν x : Mat) - (plaq (move U A η) μ ν x : Mat)‖ ≤
      40 * d * (η / a)^2 := by
  have hapos : 0 < a := hη.trans_le ha
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨D₀, D₁, D₂, D₃, _, _⟩ := hD
    have hzero (i : Fin 4) (z : Site n) (h : a * ‖(A' - A) i z‖ ≤ 0) : A' i z = A i z := by
      have h' : ‖(A' - A) i z‖ ≤ 0 :=
        (mul_le_mul_iff_of_pos_left hapos).mp (h.trans_eq (mul_zero a).symm)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h' (norm_nonneg _)))
    rw [plaq_eq, plaq_eq]
    simp only [move, hzero μ x D₀, hzero ν (x + unit n μ) D₁,
      hzero μ (x + unit n ν) D₂, hzero ν x D₃, sub_self, norm_zero, mul_zero, zero_mul, le_rfl]
  let D := A' - A
  let R := 1 / (1024 * d)
  let F (t : ℂ) := (plaq (move U (A + t • D) η) μ ν x : Mat) - (plaq U μ ν x : Mat)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : 2 ≤ R := by
    unfold R
    apply (le_div_iff₀ (show 0 < 1024 * d by positivity)).mpr
    linarith only [hds]
  have hAna (t₀ : ℂ) : AnalyticAt ℂ F t₀ := by
    let V (t : ℂ) := move U (A + t • D) η
    have hLine : AnalyticAt ℂ (fun t : ℂ => (η : ℂ) • (A + t • D)) t₀ :=
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).fun_const_smul
    have hV (i : Fin 4) (z : Site n) : AnalyticAt ℂ (fun t => (V t i z : Mat)) t₀ :=
      AnalyticAt.comp (g := fun p : Form => (AverageHolo.moveC U p i z : Mat))
        (f := fun t : ℂ => (η : ℂ) • (A + t • D))
        (RelativeAverage.moveC_analyticAt U ((η : ℂ) • (A + t₀ • D)) i z) hLine
    exact (hol_analyticAt V hV (plaqPath μ ν x)).sub analyticAt_const
  have hball (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ‖F t‖ ≤ 10 * (1 / 512) * (η / a)^2 := by
    have htn := mem_ball_zero_iff.mp ht
    have h := complexPlaquetteInputBound_add_smul U hapos.le μ ν x A D hA hD t
    have htd : ‖t‖ * d < 1 / 1024 := by
      have hlt := mul_lt_mul_of_pos_right htn hd
      have he : R * d = 1 / 1024 := by unfold R; field_simp
      rwa [he] at hlt
    have hs : (1 / 4096 : ℝ) + ‖t‖ * d ≤ 1 / 512 := by linarith only [htd]
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
    exact (moved_plaquette G (NeZero.pos N) U hU (A + t • D) μ ν x (ρ := 1 / 512) hη ha hε
      (by norm_num) hP (h₀.trans hs) (h₁.trans hs) (h₂.trans hs) (h₃.trans hs)
      (h₄.trans hs) (h₅.trans hs) hεs le_rfl).2
  have h := CauchyBanach.norm_sub_le_of_ball hR
    (fun t _ => (hAna t).differentiableAt.differentiableWithinAt) hball
    (A := (0 : ℂ)) (A' := (1 : ℂ)) (by rw [norm_zero]; positivity) (by
      rw [norm_one]
      linarith only [hR2])
  have hone : A + (1 : ℂ) • D = A' := by rw [one_smul]; dsimp [D]; abel
  have he : F 1 - F 0 =
      (plaq (move U A' η) μ ν x : Mat) - (plaq (move U A η) μ ν x : Mat) := by
    dsimp only [F]
    rw [hone, zero_smul, add_zero]
    abel
  rw [he, sub_zero, norm_one, mul_one] at h
  exact h.trans_eq (by
    unfold R
    field_simp
    <;> ring)

end

end CoreLean.RetainedVariational
