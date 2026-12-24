module

public import CoreLean.GridDetLoc5
public import CoreLean.GridDG19

@[expose] public section

/-! # `lem:derived-grid-maps`, DG7d: functions on the layer bonds and the deviations

* `WGrid.rowMap`: a function `B` on the layer bonds of the minimal sequence of `Z` carried to those of `Z'`: its value
  at the image of a retained layer bond of `W` is the value at the bond (`WGrid.rowMap_apply`), and it vanishes at the
  other bonds (`WGrid.rowMap_off`). It is linear, hence holomorphic (`WGrid.rowMap_analyticAt`), it keeps values in
  `𝔤` and `𝔤^c`, and `‖rowMap B‖_∞ ≤ ‖B‖_∞`, with equality if `B` vanishes off the retained bonds.
* `devMat`, `devRow`: the matrix `M^i(𝐔)(c)V₀(c)⁻¹` and the deviation `B(c) = (1/i)log` of it on the retained bonds
  (`eq:data-deviation`), in the form of `supportDeviation`; `WGrid.devRow_push'`: the deviation of the push-forwards
  is the carried deviation, and `WGrid.devDefined_iff'`: the logarithms are defined together.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The matrix `M^i(𝐔)(c) V₀(c)⁻¹` of the data of `V` and `U` on the support `W`. -/
def devMat (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (U V : SupportedConfig T W N) (c : LBond T) :
    Mat :=
  (layerData T (supportedConfigValue T W V) c : Mat) * ((layerData T (supportedConfigValue T W U) c)⁻¹ : Matˣ)

/-- The deviation `B(c) = (1/i) log(M^i(𝐔)(c) V₀(c)⁻¹)` on the retained layer bonds, `0` on the others. -/
def devRow (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (U V : SupportedConfig T W N) (c : LBond T) :
    Mat :=
  if c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W) then
    (-Complex.I) • Logarithm.principalLog (devMat T W U V c) else 0

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **A function on the layer bonds carried by the grid map.** -/
def rowMap (B : LBond (M) → Mat) : LBond (M') → Mat := fun c' =>
  if h : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W)) then
    B (Classical.choose (G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' h))
  else 0

/-- The value of the carried function at the image of a retained bond. -/
lemma rowMap_apply (B : LBond (M) → Mat) (c : LBond (M))
    (hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = B c := by
  have hR := G.rlb_image hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c hcR hc hend
  unfold rowMap
  rw [dif_pos hR]
  congr 1
  obtain ⟨hc₀, hend₀, he, -⟩ := Classical.choose_spec (G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ hR)
  exact G.minLbMap_inj hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' hc₀ hend₀ hc hend he

/-- The carried function vanishes off the retained bonds. -/
lemma rowMap_off (B : LBond (M) → Mat) (c' : LBond (M'))
    (hc' : c' ∉ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))) :
    G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B c' = 0 := by
  unfold rowMap
  rw [dif_neg hc']

/-- The value of the carried function at a retained bond is the value at its preimage. -/
lemma rowMap_mem (B : LBond (M) → Mat) (P : Mat → Prop) (h0 : P 0) (hB : ∀ c, P (B c)) (c' : LBond (M')) :
    P (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B c') := by
  unfold rowMap
  split_ifs
  · exact hB _
  · exact h0

/-- **`‖rowMap B‖_∞ ≤ ‖B‖_∞`.** -/
lemma norm_rowMap_le (B : LBond (M) → Mat) :
    ‖G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c' =>
    G.rowMap_mem hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B (fun X => ‖X‖ ≤ ‖B‖)
      (by rw [norm_zero]; exact norm_nonneg _) (fun c => norm_le_pi_norm B c) c'

include hW in
/-- **`‖B‖_∞ ≤ ‖rowMap B‖_∞`** if `B` vanishes off the retained bonds. -/
lemma norm_le_rowMap (B : LBond (M) → Mat)
    (hB : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W) → B c = 0) :
    ‖B‖ ≤ ‖G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W)
  · obtain ⟨h1, h2⟩ := rlb_ends (M) (L₀ := G.S.L) rfl hc
    rw [← G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B c hc (hW h1) (hW h2)]
    exact norm_le_pi_norm _ _
  · rw [hB c hc, norm_zero]
    exact norm_nonneg _

/-- **The carried function is holomorphic in `B`.** -/
lemma rowMap_analyticAt (B : LBond (M) → Mat) :
    AnalyticAt ℂ (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm') B := by
  refine analyticAt_pi_iff.2 fun c' => ?_
  unfold rowMap
  by_cases h : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))
  · simp only [dif_pos h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (M) => Mat) _).analyticAt B
  · simp only [dif_neg h]
    exact analyticAt_const

end WGrid

end GridMaps
end CoreLean
