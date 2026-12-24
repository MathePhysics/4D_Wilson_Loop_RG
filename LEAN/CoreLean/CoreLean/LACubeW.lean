module

public import CoreLean.LACubeB
public import CoreLean.LAWpp2

@[expose] public section

/-! # The configurations `Z`, `W` and the gauges `ĝ`, `w` of the charts of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps ("the gauge of a cube is formed from the
configuration on `□₀`, from the base site, and from the minimal sequence of `□₀`"). The objects of a cube chart
(`CubeObjects.lean`) are pointwise formulae in `𝔥`, `w''`, the gauge of contours `u = cubeU`, and the value `ū` of `u`
at the determining point of the block of a site:
* `Z = e^{ia₀𝔥}` (`Z_map_of`), from `𝔥` (`cubeH_map`);
* `W = Z^{w''}` (`W_map_of`), from `Z` and `w''` at the two ends of a bond;
* `ĝ = ūu⁻¹` and `w = w''⁻¹ĝu` (`ghat_map_of`, `w_map_of`), from `u` (`cubeU_map`) and `ū`.
Each is stated from the transports of its ingredients at the sites of `X`, which are the lemmas named.
* `Z_map_of`, `W_map_of`, `ghat_map_of`, `w_map_of`, `w''_map_of`, `blockConst_cubeU_map_of`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) [G.DirFixed] {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] {n : ℕ}
  {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
  {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'} {hn : n + 1 ≤ G.S.k} {hn' : n + 1 ≤ G.S'.k}
  (c : CubeChart Q n hn k) (c' : CubeChart Q' n hn' k')
  (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))

/-- **`Z = e^{ia₀𝔥}` is carried** where `𝔥` is. -/
lemma Z_map_of {x : Site (SequenceAverages.N0 G.T)} (μ : Fin 4)
    (hh : c'.h q' μ (G.τ.map x) = c.h q μ x) :
    c'.Z q' μ (G.τ.map x) = c.Z q μ x := by
  unfold CubeChart.Z
  show expU (Complex.I • (aC G.S' • c'.h q' μ (G.τ.map x))) * 1 = expU (Complex.I • (aC G.S • c.h q μ x)) * 1
  rw [hh, show aC G.S' = aC G.S from G.aC_eq]

/-- **`W = Z^{w''}` is carried** at a bond whose ends lie in `X`, where `Z` and `w''` are. -/
lemma W_map_of {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4)
    (hx' : x + CoreLean.unit _ μ ∈ G.X) (hZ : c'.Z q' μ (G.τ.map x) = c.Z q μ x)
    (hw₀ : c'.w'' q' (G.τ.map x) = c.w'' q x)
    (hw₁ : c'.w'' q' (G.τ.map (x + CoreLean.unit _ μ)) = c.w'' q (x + CoreLean.unit _ μ)) :
    c'.W q' μ (G.τ.map x) = c.W q μ x := by
  unfold CubeChart.W
  show c'.w'' q' (G.τ.map x) * c'.Z q' μ (G.τ.map x) *
      (c'.w'' q' (G.τ.map x + CoreLean.unit (SequenceAverages.N0 G.T') μ))⁻¹ =
    c.w'' q x * c.Z q μ x * (c.w'' q (x + CoreLean.unit (SequenceAverages.N0 G.T) μ))⁻¹
  rw [← G.map_add_unit₁ hx hx', hw₀, hZ, hw₁]
  rfl

/-- **`ĝ = ūu⁻¹` is carried** where the gauge of contours and its value at the determining point are. -/
lemma ghat_map_of (U : SupportedConfig G.S (fineSet G.S (cube0 G.S n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' n k')) N) {x : Site (SequenceAverages.N0 G.T)}
    (hu : cubeU G.S' n k' q' (G.τ.map x) = cubeU G.S n k q x)
    (hū : blockConst (cubeT G.S' Q' n hn' k') (cubeU G.S' n k' q') (G.τ.map x) =
      blockConst (cubeT G.S Q n hn k) (cubeU G.S n k q) x) :
    CubeChart.ghat Q' n hn' k' q' U' (G.τ.map x) = CubeChart.ghat Q n hn k q U x := by
  unfold CubeChart.ghat
  rw [hū, hu]

/-- **`w = w''⁻¹ĝu` is carried** where its three factors are. -/
lemma w_map_of (U : SupportedConfig G.S (fineSet G.S (cube0 G.S n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' n k')) N) {x : Site (SequenceAverages.N0 G.T)}
    (hw : c'.w'' q' (G.τ.map x) = c.w'' q x)
    (hg : CubeChart.ghat Q' n hn' k' q' U' (G.τ.map x) = CubeChart.ghat Q n hn k q U x)
    (hu : cubeU G.S' n k' q' (G.τ.map x) = cubeU G.S n k q x) :
    c'.w q' U' (G.τ.map x) = c.w q U x := by
  unfold CubeChart.w
  rw [hw, hg, hu]

/-- **`w''` is carried** where `Z` is carried on a box about the site (`principalAdmissibleTransformation_map`), the
second chart having the pair setting of the same constants. -/
lemma w''_map_of {Q : PairSetting hG G.S} (hSmM : G.S'.mM = G.S.mM) (hmcS : Q.mc ≤ G.S'.mT)
    (c : CubeChart Q n hn k) (c' : CubeChart (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (hΩ : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i ⊆ G.X)
    (hmM : n + 1 ≤ G.T.mM + G.n + 1) (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs x w ∈ G.X ∧ ∀ ν, c'.Z q' ν (G.τ.map (ofs x w)) = c.Z q ν (ofs x w))
    (hRtop : ∀ j ≤ n + 1, (((2 * hS G.T + 1) ^ j : ℕ) : ℤ) + (fdRad (hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRchain : ∀ j < n + 1, (((2 * hS G.T + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS G.T) j (4 * hS G.T + 1) : ℤ) ≤ (R : ℤ))
    (hRN : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    c'.w'' q' (G.τ.map x) = c.w'' q x :=
  G.principalAdmissibleTransformation_map hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') Q.m₁_le hΩ hΩX hmM
    (c.Z q) (c'.Z q') x R hbox hRtop hRchain hRN hRN'

/-- **The value `ū` of the gauge of contours at the determining point is carried** where the gauge of contours is
carried at the determining point (`determiningBlock_map`). -/
lemma blockConst_cubeU_map_of {Q : PairSetting hG G.S} (hSmM : G.S'.mM = G.S.mM) (hmcS : Q.mc ≤ G.S'.mT)
    (hΩ : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i ⊆ G.X)
    (hmM : n + 1 ≤ G.T.mM + G.n + 1) (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ G.X)
    (hR : (((2 * hS G.T + 1) ^ (n + 1) : ℕ) : ℤ) ≤ (R : ℤ))
    (hu : cubeU G.S' n k' q' (G.τ.map (crd (cubeT G.S Q n hn k) 0
        (determiningBlockOfFine (cubeT G.S Q n hn k) x).val.2)) =
      cubeU G.S n k q (crd (cubeT G.S Q n hn k) 0 (determiningBlockOfFine (cubeT G.S Q n hn k) x).val.2)) :
    blockConst (cubeT G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k') (cubeU G.S' n k' q') (G.τ.map x) =
      blockConst (cubeT G.S Q n hn k) (cubeU G.S n k q) x := by
  have hd := (G.determiningBlock_map hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') Q.m₁_le hΩ hΩX hmM x R
    hbox hR).2
  unfold blockConst
  exact (congrArg (cubeU G.S' n k' q') hd).trans hu

end WGrid
end GridMaps
end CoreLean

end
