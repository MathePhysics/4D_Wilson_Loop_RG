module

public import CoreLean.GridDG24
public import CoreLean.GridDG25

@[expose] public section

/-! # The critical pairs of two charts under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "so the critical pair and the transports `T` are
carried". At the deviation `B` of a chart `d` at `(U, 𝐔)` the configuration `U(B)` is `(𝐔^Y)^{w_B}` (`chart_moved_self`),
and the deviation of the corresponding `(U', 𝐔')` is `τB` (`devRow_push'`); so `moved_identity` gives
`((𝐔'^Y)^{w'_B})(τb) = ((𝐔^Y)^{w_B})(b)` at the bonds `b` of the support (`critical_grid`), for any two charts (not
only the chosen ones of `derived_eq`): the critical pair of `d'` is the transport of that of `d` up to the transformation
`v(τx) = w'_B(τx)⁻¹w_B(x)`.
* `critical_grid`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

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

/-- **The critical pairs of two charts correspond up to `v = w'_B⁻¹w_B`** (see the module documentation). -/
theorem critical_grid (hGc : IsClosed Gg.mats) (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    {cax : ℝ} (hAxC : ∀ (X : SupportedConfig (A') (Yf') N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A') hG (Yf') X α → AxialTransportData Gg (A') .mean (supportedConfigValue (A') (Yf') X))
    (hAxG : G.τ.σ = 1 ∨ ∀ (X : SupportedConfig (A) (Yf) N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A) hG (Yf) X α → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (hComplex : Gg.carrier ≤ Gg.complexified)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x)
    (d : SupportChart hG (M) P hm₁ Z U V) (d' : SupportChart hG (M') (P') hm₁ Z' U' V')
    {r₀ : ℝ} (hOrbAll : ∀ B : LBond (A) → Mat, ‖B‖ < r₀ → ‖B‖ < P.C_d * d.ε₁ → ‖B‖ < P.C_d * d'.ε₁ →
      (∀ c, B c ∈ Gg.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (A') (Yf')
          (retainedBackgroundMovedData (supportData hG (M') (P') hm₁ Z' U')
            (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) P.aV0 α)
    (hdev0 : ‖supportDeviation hG (M) P hm₁ Z U V‖ < r₀)
    (hdev' : ‖supportDeviation hG (M) P hm₁ Z U V‖ < P.C_d * d'.ε₁)
    (hdl : ∀ c, supportDeviation hG (M) P hm₁ Z U V c ∈ Gg.lieC) :
    ∀ μ x, x ∈ bondsOf (Yf) μ → (d'.critical.gauge d'.wB) (G.τ.σ μ) (G.τ.map x) = (d.critical.gauge d.wB) μ x := by
  intro μ x hx
  have e0 : supportDeviation hG (M) P hm₁ Z U V = devRow (A) (Yf) U V := supportDeviation_eq U V
  have e1 : supportDeviation hG (M') (P') hm₁ Z' U' V' = devRow (A') (Yf') U' V' := supportDeviation_eq U' V'
  have e2 : devRow (A') (Yf') U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (devRow (A) (Yf) U V) :=
    G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have hdev : supportDeviation hG (M') (P') hm₁ Z' U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (supportDeviation hG (M) P hm₁ Z U V) := by
    rw [e1, e2, e0]
  have h := G.moved_identity P hm hm' hmc hmc' Z Z' hm₁ hGc hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr hcol hcol' hRM hRM'
    hAxC hAxG hComplex U V U' V' hU' d d' hOrbAll _ hdev0 d.small hdev' hdl μ x hx
  rw [← hdev] at h
  exact h

end WGrid
end GridMaps
end CoreLean
