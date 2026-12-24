module

public import CoreLean.LAQuadSub
public import CoreLean.SS6c
public import CoreLean.CubicCauchy
public import CoreLean.AverageHoloLogRel
public import CoreLean.LACritDefs

@[expose] public section

/-! # The quadruples of the critical pairs along a holomorphic family

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the fourth term of `eq:potential-pair` is formed
at the quadruple `(𝐔^Y, 0, 0, p″)` of the critical pair, `𝐔^Y = e^{ia₀𝓗}U₀` (`SupportChart.critical`) and `p″` the
current `J(𝐔^Y)` at the interior bonds (`critP`). This quadruple is `Quad.move U₀ (𝓗, 0, 0, p″)` (`critQuad_eq_move`),
the forms lie in `lieCQuadSub` when `𝓗` is `𝔤^c`-valued and `U₀` is `G^c`-valued (`critVec_mem`), and they depend
holomorphically on a parameter on which `𝓗` does (`critVec_family_analyticAt`: the entries of `e^{ia₀𝓗(t)}U₀` are
holomorphic, and so is the current, `current_family_analyticAt`).
* `critQuad_eq_move`, `critVec_mem`, `critVec_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **The quadruple of the critical pair is moved from `U₀`.** -/
theorem critQuad_eq_move (U₀ : Config N (SequenceAverages.N0 S)) (F c : Form1 N (SequenceAverages.N0 S)) :
    Quad.move (AverageHolo.moveC U₀ (aC S • F))
        ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
          (0 : Form0 N (SequenceAverages.N0 S)), c) =
      Quad.move U₀ (F, (0 : Form2 N (SequenceAverages.N0 S)), (0 : Form0 N (SequenceAverages.N0 S)), c) := by
  unfold Quad.move
  simp only [smul_zero, AverageHolo.moveC_zero]

/-- **The forms of the critical quadruple lie in `lieCQuadSub`.** -/
theorem critVec_mem {G : GaugeGroup N} (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 S)))
    {F : Form1 N (SequenceAverages.N0 S)} (hF : ∀ μ x, F μ x ∈ G.lieC) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.complexified) :
    ((F, (0 : Form2 N (SequenceAverages.N0 S)), (0 : Form0 N (SequenceAverages.N0 S)), critP S hG W U) : Q4) ∈
      lieCQuadSub (S := S) G hG := by
  refine ⟨⟨hF, fun _ _ _ => (G.lieCSubmodule hG).zero_mem, fun _ => (G.lieCSubmodule hG).zero_mem,
    fun μ x => ?_⟩, fun _ _ _ => by simp⟩
  show (if RetainedSmallField.IsInteriorBond S W μ x then current (aC S) hG U μ x else 0) ∈ G.lieC
  split_ifs
  · exact current_mem (aC S) hG hU μ x
  · exact (G.lieCSubmodule hG).zero_mem

/-- **The forms of the critical quadruple along a holomorphic family of fields are holomorphic.** -/
theorem critVec_family_analyticAt {G : GaugeGroup N} (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 S)))
    (U₀ : Config N (SequenceAverages.N0 S)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ff : E → Form1 N (SequenceAverages.N0 S)) {t₀ : E} (hF : AnalyticAt ℂ Ff t₀) :
    AnalyticAt ℂ (fun t => ((Ff t, (0 : Form2 N (SequenceAverages.N0 S)), (0 : Form0 N (SequenceAverages.N0 S)),
      critP S hG W (AverageHolo.moveC U₀ (aC S • Ff t))) : Q4)) t₀ := by
  have hF' : ∀ μ x, AnalyticAt ℂ (fun t => Ff t μ x) t₀ := fun μ x => by
    have := (analyticAt_pi_iff.1 hF) μ
    exact (analyticAt_pi_iff.1 this) x
  have hV : ∀ μ x, AnalyticAt ℂ (fun t => ((AverageHolo.moveC U₀ (aC S • Ff t) μ x : GLN) : Mat)) t₀ := fun μ x => by
    show AnalyticAt ℂ (fun t => ((expU (Complex.I • (aC S • Ff t) μ x) * U₀ μ x : GLN) : Mat)) t₀
    simp only [Units.val_mul, expU_val, Pi.smul_apply]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      ((analyticAt_const (v := Complex.I)).smul ((analyticAt_const (v := aC S)).smul (hF' μ x)))).mul analyticAt_const
  refine hF.prod (analyticAt_const.prod (analyticAt_const.prod ?_))
  rw [analyticAt_pi_iff]; intro μ
  rw [analyticAt_pi_iff]; intro x
  show AnalyticAt ℂ (fun t => if RetainedSmallField.IsInteriorBond S W μ x then
    current (aC S) hG (AverageHolo.moveC U₀ (aC S • Ff t)) μ x else 0) t₀
  split_ifs
  · exact RetainedSmallField.current_family_analyticAt (aC S) hG _ hV μ x
  · exact analyticAt_const

end RetainedUnit
end CoreLean
