module

public import CoreLean.RetainedStepFamily
public import CoreLean.RetainedStepMinimiser
public import CoreLean.RetainedMinimalOrbitGauge
public import CoreLean.SupportedOrbit
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv

@[expose] public section

/-! # The step data exist for all regular data

`def:step-setting`(iii) takes the minimal configuration `U_{n+1}` of regular data `V`, in the axial gauge. The existence is
`thm:minimiser`, for the constants `a^v₀`, `a^v₁`, `B₃` of that theorem, and the regularity constant of the data is bounded
by a number which depends on these constants and on the range `ε_*` of the step.
* `StepDataExist`, `minimal_orbit_of_support_univ`, `stepDataExist_of_orbit`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages WalkLocal
open RetainedAxialRepresentative (FixesDetermining)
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

/-- **The minimal configuration on the torus**, from the orbit theorem on supports with the whole torus as the support. -/
theorem minimal_orbit_of_support_univ {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    {aV0 B₃ ε a : ℝ} {V : LBond S → GLN} (h0 : 0 ≤ B₃ * ε) (ha : a ≤ aV0) (hSmall : B₃ * ε ≤ a)
    (hO : RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' Set.univ) V aV0 (B₃ * ε)) :
    ∃ U : Config N (SequenceAverages.N0 S), RegularField S hG U (B₃ * ε) ∧ MinimalField S hG a V U ∧
      CriticalField S hG U ∧
      ∀ W : Config N (SequenceAverages.N0 S), W ∈ DataFibre S G V → RegularField S hG W a → CriticalField S hG W →
        ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  have ha0 : 0 ≤ a := h0.trans hSmall
  have hV0 : 0 ≤ aV0 := ha0.trans ha
  obtain ⟨U₁, h1, h2, h3, h4⟩ := hO
  change SupportedRegularField S hG Set.univ U₁ (B₃ * ε) at h1
  change SupportedMinimalField S hG Set.univ aV0 V U₁ at h2
  have h5 : SupportedCriticalField S hG Set.univ U₁ := h4 _ h2
  obtain ⟨U, rfl⟩ : ∃ U, restrictSupport S Set.univ U = U₁ := ⟨_, support_config_restrict S Set.univ U₁⟩
  have hReg := (supportedRegularField_restrictSupport_univ_iff S hG h0 U).1 h1
  have hMin := (supportedMinimalField_restrictSupport_univ_iff S hG hV0 V U).1 h2
  refine ⟨U, hReg, ⟨hMin.1, retained_regularField_mono hG S U hSmall hReg, fun W hF hR =>
    hMin.2.2 W hF (retained_regularField_mono hG S W ha hR)⟩,
    (supportedCriticalField_restrictSupport_univ_iff S hG U).1 h5, fun W hF hR hC => ?_⟩
  obtain ⟨u, hu, hfix, e⟩ := (h3 (restrictSupport S Set.univ W)).1
    ⟨(restrictSupport_univ_mem_supportedDataFibre_iff S V W).2 hF.2,
      (supportedRegularField_restrictSupport_univ_iff S hG hV0 W).2 (retained_regularField_mono hG S W ha hR),
      (supportedCriticalField_restrictSupport_univ_iff S hG W).2 hC⟩
  refine ⟨u, hu, hfix, ?_⟩
  funext μ x
  have h := congrFun e ⟨(μ, x), ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
  change W μ x = ((supportedConfigValue S Set.univ (restrictSupport S Set.univ U)).gauge u) μ x at h
  rw [supportedConfigValue_restrictSupport_univ] at h
  exact h

/-- **The existence**, from the minimal orbits for the block size `L^m` (`thm:minimiser` on the torus as the support) and
the gauges of `lem:axial-representative`. -/
theorem stepDataExist_of_orbit {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {m R : ℕ} {aV0 aV1 B₃ εBF : ℝ} (haV0 : 0 < aV0)
    (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃) (hεBF : 0 < εBF)
    (hOrb : SupportedOrbitAt hG R₀.L m R aV0 aV1 B₃) :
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
  have h0 : 0 ≤ B₃ * ε := mul_nonneg hB.le hε
  have hAt := hOrb (retainedBaseReblock S m hm (retained_base_cells hm)) hSL rfl hR h10' Set.univ
    (fun x hx => (hx (Set.mem_univ x)).elim) V hV ε hε h1 ((supportedRegularData_univ_iff _ V ε).2 hReg)
  -- the minimal configuration in the axial gauge, in the class of the constant `a₀`
  obtain ⟨U, hRegU, hMin, hCrit, hAx⟩ := exists_axial_minimiser hGc hconn hG S (by omega) V
    (hGauge S hSh hRM a₀ ha₀0.le (by rw [hLS]; exact ha₀c)) h4 ha₀0.le
    (minimal_orbit_of_support_univ hG (retainedBaseReblock S m hm (retained_base_cells hm)) h0 ha₀V h4 hAt)
  -- it is minimal in the class of the constant `a^v₀`
  obtain ⟨U₁, hRegU₁, hMin₁, -, -⟩ := minimal_orbit_of_support_univ hG
    (retainedBaseReblock S m hm (retained_base_cells hm)) h0 le_rfl (h4.trans ha₀V) hAt
  have hMinV : MinimalField S hG aV0 V U :=
    ⟨hMin.1, retained_regularField_mono hG S U ha₀V hMin.2.1, fun W hW hRW =>
      (hMin.2.2 U₁ hMin₁.1 (retained_regularField_mono hG S U₁ h4 hRegU₁)).trans (hMin₁.2.2 W hW hRW)⟩
  exact ⟨.ofTorus V ε hε h2 h3 hV hReg U hRegU hMinV hCrit hAx, rfl, rfl⟩

end

end RetainedUnit
end CoreLean

end
