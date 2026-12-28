module

public import CoreLean.LayerPairStatement
public import CoreLean.LP5a
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:layer-pair`(v), LP5b: the moved configuration of a chart is holomorphic in `B`

For a chart `d` and `B` with values in `𝔤^c`, `‖B‖_∞ < C_dε₁`, the configuration `U(B) = (e^{ia₀𝒜_B}U₀)^{u_B}`
(`supportMovedConfig`) is holomorphic in `B` at every bond (`lem:support-moved-minimiser`: `𝒜` and `u` are).
* `supportMovedConfig_analyticAt`, `chart_moved_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y
local notation "Ωi" => retainedSupportInner Q P.m₁ P.R₁ Y

/-- The configuration `U(B)` of a chart. -/
abbrev SupportChart.moved {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) : Config N (SequenceAverages.N0 T) :=
  supportMovedConfig hG Yf Ωi d.hΩ (supportedConfigValue T Yf d.U₀) (supportData hG Q P hm Y U) d.D d.F₀ B

/-- **`U(B)` is holomorphic in `B`** for any moved-minimiser data with the clauses of `lem:support-moved-minimiser`
(the general form of `chart_moved_analyticAt`; it covers the charts of the supports, the cubes, and the boxes). -/
theorem supportMovedConfig_analyticAt {S : SeqDom} (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT)))
    (hΩ : S.IsWide Ω) (U₀ : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)) {r a Cmm : ℝ}
    (hmv : RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ r a Cmm)
    (B : LBond S → Mat) (hB : ‖B‖ < r) (hBl : ∀ c, B c ∈ G.lieC) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun B' => ((supportMovedConfig hG W Ω hΩ U₀ V₀ D F₀ B' μ x : Matˣ) : Mat)) B := by
  obtain ⟨-, -, hAll⟩ := hmv
  obtain ⟨hA, -, hu, -⟩ := hAll B hB hBl
  set A := retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ with hAdef
  set u := fun B' => principalAdmissibleTransformation S .mean U₀ (AverageHolo.moveC U₀ (aC S • A B')) with hudef
  -- the moved configuration `Z`
  have hAμx : AnalyticAt ℂ (fun B' => A B' μ x) B := by
    have h1 := (analyticAt_pi_iff.1 hA) μ
    exact (analyticAt_pi_iff.1 h1) x
  have hZ : AnalyticAt ℂ (fun B' => ((AverageHolo.moveC U₀ (aC S • A B') μ x : Matˣ) : Mat)) B := by
    simp only [AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply]
    exact ((NormedSpace.exp_analytic _).comp_of_eq ((hAμx.fun_const_smul (c := aC _)).fun_const_smul
      (c := Complex.I)) rfl).fun_mul analyticAt_const
  -- the inverse of `u` at the second end
  have hu2 : AnalyticAt ℂ (fun B' => (u B' (x + unit _ μ) : Mat)) B := (hu (x + unit _ μ)).1
  have hInv : AnalyticAt ℂ (fun B' => (((u B' (x + unit _ μ))⁻¹ : Matˣ) : Mat)) B := by
    have hI := analyticAt_inverse (𝕜 := ℂ) (u B (x + unit _ μ))
    have e : (fun B' => (((u B' (x + unit _ μ))⁻¹ : Matˣ) : Mat)) =
        fun B' => Ring.inverse ((u B' (x + unit _ μ) : Matˣ) : Mat) := by
      funext B'
      rw [Ring.inverse_unit]
    rw [e]
    exact hI.comp_of_eq hu2 rfl
  have e : (fun B' => ((supportMovedConfig hG W Ω hΩ U₀ V₀ D F₀ B' μ x : Matˣ) : Mat)) = fun B' =>
      (u B' x : Mat) * ((AverageHolo.moveC U₀ (aC S • A B') μ x : Matˣ) : Mat) *
        (((u B' (x + unit _ μ))⁻¹ : Matˣ) : Mat) := by
    funext B'
    rfl
  rw [e]
  exact ((hu x).1.mul hZ).mul hInv

/-- **`U(B)` is holomorphic in `B`.** -/
theorem chart_moved_analyticAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) (hB : ‖B‖ < P.C_d * d.ε₁) (hBl : ∀ c, B c ∈ G.lieC) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun B' => ((d.moved B' μ x : Matˣ) : Mat)) B :=
  supportMovedConfig_analyticAt Yf Ωi d.hΩ _ _ d.D d.F₀ d.move B hB hBl μ x

end RetainedSmallField
end CoreLean

end
