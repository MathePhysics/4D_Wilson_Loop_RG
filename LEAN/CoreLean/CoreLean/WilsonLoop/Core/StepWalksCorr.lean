module

public import CoreLean.LAStepGridPV
public import CoreLean.WilsonLoop.Core.RangedFieldGrid

@[expose] public section

/-!
# The walks of two steps correspond

Core (`BALABAN_CORE.tex`), `lem:walk-locality-layers`: the families of `H`, `H₀`, and `G̃` of two settings of the step with the same numbers correspond under
a grid map. `StepGrid.exists_walksCorr` states this in the form in which the created terms use it (`StepGrid.WalksCorr`).
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths WalkLocal
  BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC

/-- **The walk families of two settings of the step correspond** (`lem:walk-locality-layers`), for `M_w` and `m'` above thresholds and `c_□` below a constant,
which depend on `G`, `β`, and `R_w`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.exists_walksCorr {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (rM : ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (RW : ℕ) (hRW : 2 ≤ RW) :
    ∃ (mlow mwY : ℕ) (cY : ℝ), 0 < cY ∧
    ∀ {F : WalkNums} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
      {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
      {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ cΓ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇},
      F.RW = RW → F.β = β → 𝒢.S.L = R₀.L → 𝒢'.S.L = R₀.L → 27 ≤ 𝒢.S.R → 27 ≤ 𝒢'.S.R →
      (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM → mwY ≤ mw → F.e = F.m' + 2 → mlow ≤ F.m' →
      32 * R₀.L ≤ F.RX → F.RW ≠ F.RX → 0 < γ → F.ccube ≤ cY →
    ∀ {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr} (D : StepGrid 𝒢 𝒢' O O' Z Z'), D.WalksCorr cΓ := by
  obtain ⟨mlow, mwY, cY, hcY, H⟩ := StepGrid.transports hG hGc hconn R₀ hR₀ P₀ rM β hβ0 hβ1 RW hRW
  refine ⟨mlow, mwY, cY, hcY, ?_⟩
  intro F ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 𝒢' mw hmw hC hj hmw' hC' hj' γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ cΓ ΩD hWD O ΩD' hWD' O' h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 h11 h12 h13 h14 Z Z' D
  obtain ⟨a, b, c⟩ := H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 D
  exact ⟨by with_unfolding_none exact a, by with_unfolding_none exact b, by with_unfolding_none exact c⟩

end CoreLean.WilsonLoop

end
