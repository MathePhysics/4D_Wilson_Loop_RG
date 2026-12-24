module

public import CoreLean.GridDG28

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12a: the hypotheses of `def:derived-minimiser` hold together

For `U'`, `𝐔'` on the bonds of `Z'` equal to `U`, `𝐔` at corresponding bonds, the hypotheses of
`def:derived-minimiser` (`DerivedHypothesesOn`: an admissible `ε₁`, the data of `U` in `G` and regular with `ε₁`, the
deviation defined with `‖B‖_∞ < C_dε₁`) hold for `(U', 𝐔')` iff they hold for `(U, 𝐔)`, with the same `ε₁`
(`WGrid.derivedHypotheses_iff`): the data in `G` (`WGrid.data_mem_iff'`), their regularity
(`WGrid.supportedRegularData_iff`), the logarithms (`WGrid.devDefined_iff'`), and the norm of the deviation, which is
the carried deviation (`WGrid.devRow_push'`, `WGrid.norm_rowMap_le`, `WGrid.norm_le_rowMap`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The deviation of `def:derived-minimiser` is `devRow`. -/
lemma derivedDeviation_eq [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (S : SeqDom)
    (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc)
    (X : Set (Tor (ellT S.L S.mT)))
    (U V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) :
    derivedDeviation S hG P mc n hn hmc hm X U V = devRow (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U V := by
  funext c
  unfold derivedDeviation devRow
  split_ifs <;> rfl

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "M" => minimalSeq G.T P.m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' P.m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)
local notation "Yf" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z
local notation "Yf'" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z'
local notation "P'" => P.recast G.hL

/-- **The hypotheses of `def:derived-minimiser` hold in one setting iff in the other** (see the module
documentation). -/
theorem derivedHypotheses_iff (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T) (hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hrad3 : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x) :
    DerivedHypothesesOn G.T hG P mc m hm hmc hm₁ Z U V ↔
      DerivedHypothesesOn G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' := by
  have hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (A) (Yf) U)
      (supportedConfigValue (A') (Yf') U') x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (M)) j 3) :=
    fun j hj x₀ hx₀ => G.supported_agree' hZX U hZZ U' hU' hx₀ (hrad3 j hj).1 (hrad3 j hj).2
  have hmemI := G.data_mem_iff' (Gg := Gg) hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hsm hsm' hrad hcol hRM hRM' U
    hZZ hcol' U' hU'
  have hregI := fun ε => G.supportedRegularData_iff hm hm' hmc hmc' Z Z' hZX hZZ.symm hΩ hΩX hmM hsz hsz' _ _ hagr ε
  have hdefI := G.devDefined_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have e1 : derivedDeviation G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' = devRow (A') (Yf') U' V' :=
    derivedDeviation_eq G.T' (P') mc m hm' hmc' hm₁ Z' U' V'
  have e0 : derivedDeviation G.T hG P mc m hm hmc hm₁ Z U V = devRow (A) (Yf) U V :=
    derivedDeviation_eq G.T P mc m hm hmc hm₁ Z U V
  have e2 : devRow (A') (Yf') U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (devRow (A) (Yf) U V) :=
    G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have hn1 : ‖devRow (A') (Yf') U' V'‖ ≤ ‖devRow (A) (Yf) U V‖ := by
    rw [e2]; exact G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _
  have hn2 : ‖devRow (A) (Yf) U V‖ ≤ ‖devRow (A') (Yf') U' V'‖ := by
    rw [e2]
    refine G.norm_le_rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _ fun c hc => ?_
    unfold devRow
    split_ifs with h
    · exact absurd h hc
    · rfl
  constructor
  · rintro ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩
    refine ⟨ε₁, h0, hadm, hmemI.1 hmem, (hregI ε₁).1 hreg, hdefI.1 hdef, ?_⟩
    rw [e1]; rw [e0] at hsmall
    exact lt_of_le_of_lt hn1 hsmall
  · rintro ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩
    refine ⟨ε₁, h0, hadm, hmemI.2 hmem, (hregI ε₁).2 hreg, hdefI.2 hdef, ?_⟩
    rw [e0]; rw [e1] at hsmall
    exact lt_of_le_of_lt hn2 hsmall

end WGrid

end GridMaps
end CoreLean
