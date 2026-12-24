module

public import CoreLean.RAF2
public import CoreLean.P3B8
public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.BlockFormLayerBump

@[expose] public section

/-! # `prop:action-fluctuation`, RAF3: the old data are regular (R3), and `U_{n+1}` is minimal for them (R4)

* `regularField_mono`.
* `regularData_of_plaq` (R3): the data of a gauge field whose plaquettes in `Ω_i` are at most `α₀(a₀/a_i)²` are regular
  with the constant `2L²α₀` (`supported_regular_data_of_plaq` on the support `𝕋`). In the normalisation of the library
  the data plaquettes of a layer `J` meet `Ω_{J-1}`, whence the factor `L²` against the core's `2B₃ε₁`.
* `minimal_of_orbit` (R4): a field in the data fibre, regular with `aV0` and critical, is minimal, by the orbit clause
  of `thm:minimiser` (`RetainedMinimalOrbitAt`) and the gauge invariance of the action. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem regularField_mono {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {α α' : ℝ} (hU : RegularField S hG U α) (h : α ≤ α') :
    RegularField S hG U α' := by
  refine ⟨hU.1, fun j hj => ⟨fun μ ν x hμν hP => ?_, fun μ x hx hx' => ?_⟩⟩
  · exact ((hU.2 j hj).1 μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · refine ((hU.2 j hj).2 μ x hx hx').trans (div_le_div_of_nonneg_right h ?_)
    exact pow_nonneg (Lattices.sp_pos S.Lpos j).le 3

/-- **(R3)** The data of a gauge field with small plaquettes are regular. -/
theorem regularData_of_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U → ∀ α₀ : ℝ, 0 ≤ α₀ →
      (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      RegularData T (layerData T U) (2 * ((T.L : ℝ) ^ 2 * α₀)) := by
  obtain ⟨c, hc, hR⟩ := supported_regular_data_of_plaq G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro T hTh hRM U hU α₀ hα₀ hαc hPl
  have hcol : SupportCollar T Set.univ := fun _ _ _ _ => Set.mem_univ _
  have hSR := hR T hTh Set.univ hcol hRM U hU α₀ hα₀ hαc (fun i μ ν x hμν hP => hPl i μ ν x hμν
    (by simpa only [Set.inter_univ] using hP))
  intro j μ ν x hp
  refine hSR j μ ν x hp fun a b => ⟨crd T 0 (levelPoint T j (dataCorner T j μ ν x a b)), Set.mem_univ _, ?_⟩
  exact BlockFormDirichlet.LayerBump.ef_crd0 T (SFBounds.T_zero_of_mem T (levelPoint_mem_lattice T hp.1 _))

/-- **(R4)** A field in the data fibre, regular with `aV0` and critical, is minimal, by the orbit clause. -/
theorem minimal_of_orbit {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {L m₁ R₂ : ℕ}
    {aV0 aV1 B₃ ε₁ : ℝ} {V : LBond S → GLN} {CI : ℝ → ℝ}
    (hOrb : RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε₁ V CI) {W : Config N (SequenceAverages.N0 S)}
    (hW : W ∈ DataFibre S G V) (hWr : RegularField S hG W aV0) (hWc : CriticalField S hG W) :
    MinimalField S hG aV0 V W := by
  obtain ⟨U, -, hUmin, hIff, -⟩ := hOrb
  obtain ⟨u, -, -, hWu⟩ := (hIff W).1 ⟨hW, hWr, hWc⟩
  refine ⟨hW, hWr, fun W' hW' hW'r => ?_⟩
  rw [hWu, action_gauge]
  exact hUmin.2.2 W' hW' hW'r

end

end RetainedUnit
end CoreLean
