module

public import CoreLean.RetainedStepFamily
public import CoreLean.RetainedStepMinimiser
public import CoreLean.RetainedMinimalOrbitGauge

@[expose] public section

/-! # The step data exist for all regular data

`def:step-setting`(iii) takes the minimal configuration `U_{n+1}` of regular data `V`, in the axial gauge. The existence is
`thm:minimiser`, for the constants `a^v₀`, `a^v₁`, `B₃` of that theorem, and the regularity constant of the data is bounded
by a number which depends on these constants and on the range `ε_*` of the step.
* `StepDataExist`, `stepDataExist_of_orbit`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The step data exist for the regular data** with a small regularity constant, on every sequence whose cubes and
collars are large. -/
def StepDataExist {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (aV0 aV1 B₃ εBF : ℝ) : Prop :=
  ∃ (m R : ℕ) (a : ℝ), 0 < a ∧ ∀ S : SeqDom, S.L = L → ∀ hm : m ≤ S.mM,
    R ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (V : LBond S → GLN) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ a → RegularData S V ε →
      ∃ D : StepData hG S aV0 aV1 B₃ εBF, D.V = V ∧ D.ε₁ = ε

/-- **The existence**, from the minimal orbits for the block size `L^m` (`thm:minimiser`) and the gauges of
`lem:axial-representative`. -/
theorem stepDataExist_of_orbit {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {m R : ℕ} {aV0 aV1 B₃ εBF : ℝ} (haV0 : 0 < aV0)
    (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃) (hεBF : 0 < εBF) {CI : ℝ → ℝ}
    (hOrb : ∀ S : SeqDom, S.L = R₀.L → S.mM = m → R ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ V : LBond S → GLN, (∀ c, V c ∈ G.carrier) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
        RetainedMinimalOrbitAt hG S R₀.L m R aV0 aV1 B₃ ε V CI) :
    StepDataExist hG R₀.L aV0 aV1 B₃ εBF := by
  have hh : 1 ≤ hS R₀ := by unfold hS; have := R₀.three_le_L; omega
  obtain ⟨c, hc, hGauge⟩ := retained_minimal_orbit_gauge_chart hG hGc hconn (hS R₀) hh
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hB : 0 < B₃ := zero_lt_one.trans_le hB₃
  obtain ⟨a₀, ha₀⟩ : ∃ a, a = min aV0 (c / (R₀.L : ℝ) ^ (2 : ℕ)) := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact lt_min haV0 (by positivity)
  have ha₀V : a₀ ≤ aV0 := ha₀.trans_le (min_le_left _ _)
  have ha₀c : (R₀.L : ℝ) ^ (2 : ℕ) * a₀ ≤ c := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (R₀.L : ℝ) ^ (2 : ℕ))).1 (ha₀.trans_le (min_le_right _ _))
    rwa [mul_comm] at h
  refine ⟨m, R, min (min aV1 εBF) (min (aV1 / (4 * B₃)) (a₀ / B₃)),
    lt_min (lt_min haV1 hεBF) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSL hm hR h10 hRM V ε hV hε hεa hReg
  have h1 : ε ≤ aV1 := hεa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε ≤ εBF := hεa.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : 4 * B₃ * ε ≤ aV1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * B₃)).1 (hεa.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [mul_comm] at h
  have h4 : B₃ * ε ≤ a₀ := by
    have h := (le_div_iff₀ hB).1 (hεa.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [mul_comm] at h
  have hLS : (S.L : ℝ) = R₀.L := by rw [hSL]
  have hSh : hS S = hS R₀ := by simp only [hS, hSL]
  have h10' : 10 * S.L ^ m < S.L ^ S.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt h10
  have hAt := hOrb (retainedBaseReblock S m hm (retained_base_cells hm)) hSL rfl hR h10' V hV ε hε h1 hReg
  rw [← hSL] at hAt
  -- the minimal configuration in the axial gauge, in the class of the constant `a₀`
  obtain ⟨U, hRegU, hMin, hCrit, hAx⟩ := exists_axial_minimiser hGc hconn hG S (by omega) V
    (hGauge S hSh hRM a₀ ha₀0.le (by rw [hLS]; exact ha₀c)) h4 ha₀0.le
    (retained_background_reblocked_minimal_orbit' hm hG V ha₀V h4 hAt)
  -- it is minimal in the class of the constant `a^v₀`
  obtain ⟨U₁, hRegU₁, hMin₁, -, -⟩ := retained_background_reblocked_minimal_orbit' hm hG V le_rfl (h4.trans ha₀V) hAt
  have hMinV : MinimalField S hG aV0 V U :=
    ⟨hMin.1, retained_regularField_mono hG S U ha₀V hMin.2.1, fun W hW hRW =>
      (hMin.2.2 U₁ hMin₁.1 (retained_regularField_mono hG S U₁ h4 hRegU₁)).trans (hMin₁.2.2 W hW hRW)⟩
  exact ⟨⟨V, ε, hε, h2, h3, hV, hReg, U, hRegU, hMinV, hCrit, hAx⟩, rfl, rfl⟩

end

end RetainedUnit
end CoreLean

end
