module

public import CoreLean.GridDG29

@[expose] public section

/-! # `lem:derived-grid-maps`, DG13a: one derived configuration on corresponding sets

For gauge fields and configurations `U`, `𝐔` of the first torus and `U'`, `𝐔'` of the second, equal at the
corresponding bonds of `Z`: if the hypotheses of `def:derived-minimiser` hold for `(U, 𝐔)` on `Z`, they hold for
`(U', 𝐔')` on `Z'` (`WGrid.derivedHypotheses_iff`), and the derived configurations are equal at the corresponding bonds
(`WGrid.derived_transport_Z`): if there is a chart this is `eq:derived-grid-maps` (supplied as the hypothesis `hEq`,
from `derived_grid_maps`), and otherwise there is none in either setting (`hIff`) and both are the trivial
configuration.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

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

/-- **One derived configuration on corresponding sets** (see the module documentation). -/
theorem derived_transport_Z (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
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
    (U V : Config N (SequenceAverages.N0 G.T)) (U' V' : Config N (SequenceAverages.N0 G.T'))
    (hU : ∀ μ x, x ∈ bondsOf (Yf) μ → U' (G.τ.σ μ) (G.τ.map x) = U μ x)
    (hV : ∀ μ x, x ∈ bondsOf (Yf) μ → V' (G.τ.σ μ) (G.τ.map x) = V μ x)
    (hIff : Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z (restrictSupport (A) (Yf) U)
        (restrictSupport (A) (Yf) V)) ↔
      Nonempty (DerivedChart G.T' hG (P') mc m hm' hmc' hm₁ Z' (restrictSupport (A') (Yf') U')
        (restrictSupport (A') (Yf') V')))
    (hEq : Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z (restrictSupport (A) (Yf) U)
        (restrictSupport (A) (Yf) V)) → ∀ μ x, x ∈ bondsOf (Yf) μ →
      derivedMinimiserOn G.T' hG (P') mc m hm' hmc' hm₁ Z' (restrictSupport (A') (Yf') U')
          (restrictSupport (A') (Yf') V') (G.τ.σ μ) (G.τ.map x) =
        derivedMinimiserOn G.T hG P mc m hm hmc hm₁ Z (restrictSupport (A) (Yf) U) (restrictSupport (A) (Yf) V) μ x)
    (hD : DerivedHypotheses G.T hG P mc m hm hmc hm₁ Z U V) :
    DerivedHypotheses G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' ∧
      ∀ μ x, x ∈ bondsOf (Yf) μ →
        derivedMinimiser G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' (G.τ.σ μ) (G.τ.map x) =
          derivedMinimiser G.T hG P mc m hm hmc hm₁ Z U V μ x := by
  -- the restrictions correspond
  have hb : ∀ μ x, x ∈ bondsOf (Yf) μ → G.τ.map x ∈ bondsOf (Yf') (G.τ.σ μ) := fun μ x hx => by
    rw [← hZZ]; exact G.bondsOf_map hZX hx
  have hrel : ∀ (F : Config N (SequenceAverages.N0 G.T)) (F' : Config N (SequenceAverages.N0 G.T')),
      (∀ μ x, x ∈ bondsOf (Yf) μ → F' (G.τ.σ μ) (G.τ.map x) = F μ x) → ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') (restrictSupport (A') (Yf') F') (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (Yf) (restrictSupport (A) (Yf) F) μ x := by
    intro F F' hF μ x hx
    exact (support_config_value_on (A') (Yf') F' (G.τ.σ μ) _ (hb μ x hx)).trans
      ((hF μ x hx).trans (support_config_value_on (A) (Yf) F μ x hx).symm)
  refine ⟨?_, fun μ x hx => ?_⟩
  · exact (G.derivedHypotheses_iff P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hcol
      hcol' hRM hRM' _ _ _ _ (hrel U U' hU) (hrel V V' hV)).1 hD
  · by_cases hc : Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z (restrictSupport (A) (Yf) U)
        (restrictSupport (A) (Yf) V))
    · exact hEq hc μ x hx
    · have hc' := mt hIff.2 hc
      show derivedMinimiserOn G.T' hG (P') mc m hm' hmc' hm₁ Z' _ _ (G.τ.σ μ) (G.τ.map x) =
        derivedMinimiserOn G.T hG P mc m hm hmc hm₁ Z _ _ μ x
      unfold derivedMinimiserOn
      split_ifs
      all_goals first
        | rfl
        | (exfalso; exact hc' ‹_›)

end WGrid

end GridMaps
end CoreLean
