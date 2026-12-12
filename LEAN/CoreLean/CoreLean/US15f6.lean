import CoreLean.US15f5

/-! # `lem:unit-second-entry` (core l. 10780) on the torus: the statement and its proof

`UnitSecondEntryStatementT'` is `UnitSecondEntryStatementT` with the constants `C^U_inv`, `θ_U`, `γ_r` of
`lem:unit-inverse-walks`(iv) quantified before the thresholds on `m_M` (FINDINGS 9 Dec 2026: part (iii) needs `m_M` large
for the rate `θ_U/8`), and its body written as `USEBody`.

`unit_second_entry_T'`: the numbers of the lemmata of the proof (`thm:walk-structure` at `R_W = 2`, `lem:landau-walks`,
`lem:local-units`, the frames, `𝖢^{(2)}`, the cones, `Q` in `𝔤^c`, `lem:block-inverse-walks` at `(c⁰_cube, a⁰_w)`,
`lem:vertex-walks`, `lem:scalar-walk-expansion`, `lem:projection-walks`, `lem:divergence-walks`, `lem:vector-unit`, the
configurations of `thm:walks`, the one-cube families of `𝒞^T_□`, `𝒞^U_□` and the unit-map inputs); `c⁰_cube`, `a⁰_w`,
`c⁰_E`, `c⁰_Γ` their minima; the rate `δ_u` below all rates of the inputs; the thresholds on `m_M` by `largeFor_thr`,
`mM_thr`; `C_I = X_O + X_O' + 2B_w + B_F + Ĉ` and `γ_U = (1 + 2Y₀ + 2XK_π + 2Y)^{-1}` on `R₀` (`useΘ`, `useXO`, `useĈ`,
`useY`); then `use_seq` on each walk sequence.
* `UnitSecondEntryStatementT'`, `unit_second_entry_T'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:unit-second-entry`** (core l. 10780), on the torus, with the constants of `lem:unit-inverse-walks`(iv) before
the thresholds (see the module documentation). -/
def UnitSecondEntryStatementT' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∀ (CinvU θU γr : ℝ), 0 ≤ CinvU → 0 < θU → 0 < γr →
  ∃ (m₀ e₀ mw : ℕ) (Mst cc₀ cE₀ cG₀ aw₀ δD : ℝ), 0 < cc₀ ∧ 0 < cE₀ ∧ 0 < cG₀ ∧ 0 < aw₀ ∧ 0 < δD ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (ccube cE cGam cGam' aw : ℝ), 0 < ccube → ccube ≤ cc₀ → 0 < cE → cE ≤ cE₀ → 0 < cGam → cGam ≤ cG₀ →
    0 < cGam' → cGam' ≤ cGam → 0 < aw → aw ≤ aw₀ →
  let δI := min δD θU / 2 ^ 24
  ∀ mM : ℕ, ∃ (CI γU : ℝ), 0 ≤ CI ∧ 0 < γU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 12 * S.L ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  (walkSeq S n mw' hmw hC).mM = mM →
  ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
    (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ},
    m' + 1 ≤ e → e + 1 ≤ (walkSeq S n mw' hmw hC).mM →
    WalkSetting R₀ m₀ e₀ mw Mst (walkSeq S n mw' hmw hC) e m' →
    27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
  ∀ (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR
    (Set.univ : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT)))),
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  USEBody mw' hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb

end WalkFamilies
end CoreLean

end
