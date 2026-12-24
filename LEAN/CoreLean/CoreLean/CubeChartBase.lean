module

public import CoreLean.CubeData
public import CoreLean.LP5c

@[expose] public section

/-! # `prop:cube-gauge`, CG4a: the base of a chart at the trivial data

Proof of `prop:cube-gauge`, "The data and the form": "The trivial configuration is the minimal configuration of `𝖲` for
the trivial data, which is regular with every constant". For the base `U` equal to the trivial configuration on the bonds
of the support (`baseOne`), its data are trivial; the trivial configuration lies in its data fibre, is regular with every
constant `α ≥ 0` (`baseOne_regular`: plaquettes `id`, current `0`), and is critical (`baseOne_critical`: its current
vanishes), hence minimal in the orbit of the data (`RetainedSupportedMinimalOrbitAt.minimum_of_critical`). The base
configuration `U₀` of a chart at `U` is minimal for the same data and in the axial gauge, as is the trivial
configuration; by the uniqueness of the supported axial minimiser (`axial_minimum_unique`, which is `thm:minimiser`(ii)
on the support) `U₀` is trivial on the bonds of the support (`chart_base_one`).
* `baseOne`, `supportedConfigValue_baseOne`, `supportCurrent_oneC`, `baseOne_regular`, `baseOne_critical`,
  `chart_base_one`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The trivial configuration on the bonds of a support. -/
def baseOne (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) : SupportedConfig T W N :=
  restrictSupport T W RelativeAverage.oneC

theorem supportedConfigValue_baseOne (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) :
    supportedConfigValue T W (baseOne (N := N) T W) = RelativeAverage.oneC := by
  funext μ x
  unfold supportedConfigValue baseOne restrictSupport
  split_ifs <;> rfl

theorem supportCurrent_oneC (T : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T))) :
    supportCurrent T hG W (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) = 0 := by
  funext μ x
  unfold supportCurrent supportCurvature Ds2
  simp [Dbw, curv, LevelsBridge.plaq_oneC, imW, piProj, Ad]

/-- The trivial configuration is regular with every constant `α ≥ 0`. -/
theorem baseOne_regular (T : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T))) {α : ℝ}
    (hα : 0 ≤ α) : SupportedRegularField T hG W (baseOne (N := N) T W) α := by
  refine ⟨fun _ => G.carrier.one_mem, ?_⟩
  rw [supportedConfigValue_baseOne]
  intro j _
  refine ⟨fun μ ν x _ => ?_, fun μ x _ _ _ => ?_⟩
  · rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  · have H : current (a0 T : ℂ) hG (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) μ x = 0 := by
      unfold current Ds2
      simp [Dbw, curv, LevelsBridge.plaq_oneC, imW, piProj, Ad]
    rw [H, norm_zero]
    exact div_nonneg hα (pow_nonneg (Lattices.sp_pos T.Lpos _).le _)

/-- The trivial configuration is critical. -/
theorem baseOne_critical (T : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T))) :
    SupportedCriticalField T hG W (baseOne (N := N) T W) := by
  intro A _ _ _
  show ConcretePairing.pairForm1 (aC T) A (supportCurrent T hG W (supportedConfigValue T W (baseOne T W))) = 0
  rw [supportedConfigValue_baseOne, supportCurrent_oneC, map_zero]

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The base of a chart at the trivial configuration is trivial** (see the module documentation). -/
theorem chart_base_one {V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y (baseOne T Yf) V)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    {α : ℝ} (hα : 0 ≤ α) (hαc : (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax) (haV0 : 0 ≤ P.aV0)
    (hOrbit : RetainedSupportedMinimalOrbitAt hG T Yf (supportData hG Q P hm Y (baseOne T Yf)) P.aV0 α) :
    d.U₀ = baseOne T Yf := by
  have h₁ : SupportedMinimalField T hG Yf P.aV0 (supportData hG Q P hm Y (baseOne T Yf))
      (restrictSupport T Yf (supportedConfigValue T Yf d.U₀)) := by
    rw [support_config_restrict]; exact d.minimal
  have hfib : baseOne T Yf ∈ SupportedDataFibre T Yf (supportData hG Q P hm Y (baseOne T Yf)) :=
    fun _ _ => rfl
  have h₂ : SupportedMinimalField T hG Yf P.aV0 (supportData hG Q P hm Y (baseOne T Yf))
      (restrictSupport T Yf RelativeAverage.oneC) :=
    hOrbit.minimum_of_critical (baseOne T Yf) hfib (baseOne_regular T hG Yf haV0) (baseOne_critical T hG Yf)
  have hAx₂ : InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T))
      RelativeAverage.oneC := fun _ _ _ _ _ _ => rfl
  have hChart₁ : AxialTransportData G T .mean
      (supportedConfigValue T Yf (restrictSupport T Yf (supportedConfigValue T Yf d.U₀))) := by
    rw [support_config_restrict]
    obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hOrbit
    obtain ⟨u, hu, -, hX₁⟩ := (hRep _).mp ⟨d.minimal.1, d.minimal.2.1, hCrit _ d.minimal⟩
    refine hAxC _ α hα hαc ?_
    rw [hX₁]
    exact RetainedVariational.gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg
  have h : restrictSupport T Yf (supportedConfigValue T Yf d.U₀) = restrictSupport T Yf RelativeAverage.oneC :=
    RetainedSupportedMinimalOrbitAt.axial_minimum_unique (S := T) Yf hcol hRM hOrbit RelativeAverage.oneC
      (supportedConfigValue T Yf d.U₀) RelativeAverage.oneC (WalkFamilies.axialTransportData_oneC G T) hChart₁ h₁ h₂
      (inAxialGauge_oneC_of_axial T (fun _ _ _ _ _ _ => rfl) d.axial) hAx₂
  rw [support_config_restrict] at h
  exact h

end RetainedSmallField
end CoreLean

end
