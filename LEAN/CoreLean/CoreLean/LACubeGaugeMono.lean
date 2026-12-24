module

public import CoreLean.CubeGaugeDef
public import CoreLean.DT1

@[expose] public section

/-! # Gauges of the cubes for smaller constants

BALABAN_CORE.tex, `def:cube-gauge`: a gauge of a cube assigns to every representative of `𝔘^c_{n+1}(□₀; α'₀, α'₁)` a
gauge transformation and a form. The representatives for smaller constants are representatives for larger ones
(`CubePairRep.mono`: every condition is an upper bound by the constants), so a gauge of the cube for `(α₀, α₁)` is one for
every `(α'₀, α'₁) ⩽ (α₀, α₁)`, with the same transformation and form (`CubeGauge.mono`). The function of the pair and
the identity of `prop:localised-action`(i) are formed with gauges of different constants; this makes them one family.
* `CubePairRep.mono`, `CubeGauge.mono`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {hG : G.LieInput}

/-- **The representatives of the pair spaces of the cubes increase with the constants.** -/
theorem CubePairRep.mono {Q : PairSetting hG S} {j : ℕ} {hjk : j ≤ S.k} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ α₀' α₁' : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ} (h : CubePairRep Q j hjk X α₀ α₁ q U A') (h0 : α₀ ≤ α₀')
    (h1 : α₁ ≤ α₁') : CubePairRep Q j hjk X α₀' α₁' q U A' := by
  have hc : ∀ c : ℝ, α₀ * c ^ 2 ≤ α₀' * c ^ 2 := fun c => mul_le_mul_of_nonneg_right h0 (sq_nonneg c)
  have hs : 0 ≤ sp S.L S.k j := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  exact ⟨h.second_mem, h.rep, h.real_mem, fun μ ν x hμν hP => (h.real_plaq μ ν x hμν hP).trans (hc _), h.form_mem,
    h.form_sup.trans h1, h.form_grad.trans h1, fun μ ν x hμν hP => (h.plaq_bound μ ν x hμν hP).trans (hc _),
    h.second_size.mono h0, h.derived_def, fun μ ν x hμν hP => (h.derived_plaq μ ν x hμν hP).trans (hc _),
    fun μ x hx => (h.derived_current μ x hx).trans h0⟩

/-- **A gauge of the cube for larger constants is one for smaller constants.** -/
def CubeGauge.mono {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    {α₀ α₁ α₀' α₁' : ℝ} {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb) (h0 : α₀' ≤ α₀)
    (h1 : α₁' ≤ α₁) : CubeGauge Q n hn k α₀' α₁' xb where
  w := g.w
  h := g.h
  gauge_eq q U A' hr := g.gauge_eq q U A' (hr.mono h0 h1)
  holo U J := by
    obtain ⟨O, hO, hmem, hw, hh⟩ := g.holo U J
    exact ⟨O, hO, fun A' hr => hmem A' (hr.mono h0 h1), hw, hh⟩
  real q U A' hr hl := g.real q U A' (hr.mono h0 h1) hl
  lie q U A' hr := g.lie q U A' (hr.mono h0 h1)
  cov q U A' u U' A'' hu hr hr' := g.cov q U A' u U' A'' hu (hr.mono h0 h1) (hr'.mono h0 h1)

end RetainedSmallField
end CoreLean
