module

public import CoreLean.LACubeMoved
public import CoreLean.LACubeB

@[expose] public section

/-! # The forms `𝔥` of the charts of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the form `𝔥(q) = 𝓗(𝔟_{B''(q)})` of a chart of
the cube `□₀` (`CubeChart.h`) is the moved form of the chart at the deviation `B''(q)`. For a chart `c` of `□₀` and a
chart `c'` of the corresponding cube `□₀'` in the second setting (with the pair setting of the same constants,
`PairSetting.transport`), at corresponding pairs: the deviations correspond (`B_map`), the data of the trivial
configurations correspond (`layerData_push'`), the bases are the trivial configuration (`scv_restrict_one`), and so
`𝔥'(q')(τx) = 𝔥(q)(x)` at the sites `x` of `X` (`movedForm_transport`).
* `cubeH_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) [G.DirFixed] {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N]

/-- **The forms `𝔥` of the charts of corresponding cubes correspond** (see the module documentation). -/
theorem cubeH_mapN (hGc : IsClosed Gg.mats) {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)}
    {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Q : PairSetting hG G.S) (hn : n + 1 ≤ G.S.k) (hn' : n + 1 ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (c : CubeChart Q n hn k) (c' : CubeChart (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' cube0 G.S n k ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' cube0 G.S n k) = G.T'.ef ⁻¹' cube0 G.S' n k')
    (hΩ : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i ⊆ G.X)
    (hmM : n + 1 ≤ G.T.mM + G.n + 1) (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (Q.P.m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hmn' : n + 1 ≤ Q.P.m₁ + n' + 1)
    (hsm : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ n + 1, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn
        Q.mc_le)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le)) j 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (cubeT G.S Q n hn k).L ≤ (cubeT G.S Q n hn k).R * (cubeT G.S Q n hn k).L ^ (cubeT G.S Q n hn k).mM)
    (hΩDX : G.T.ef ⁻¹' cubeΩ G.S Q n hn k ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' cubeΩ G.S Q n hn k) =
      G.T'.ef ⁻¹' cubeΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (hΩW : G.T.ef ⁻¹' cubeΩ G.S Q n hn k ⊆ G.T.ef ⁻¹' cube0 G.S n k)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ cubeΩ G.S Q n hn k → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ n + 1, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ n + 1, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ n + 1, (G.S.L : ℤ) ^ (j - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le), ∀ j < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le))
        G.T.mT G.T.k j : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le), ∀ j < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') (n + 1) hn' hmcS))
        G.T'.mT G.T'.k j : ℤ))
    -- the corners and the configurations of the pairs
    (hcX : cubeCorner G.S n k ∈ G.X) (hcorner : G.τ.map (cubeCorner G.S n k) = cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hboxK : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
    (hcube : ∀ x ∈ fineSet G.S (cube0 G.S n k), ∃ m : Fin 4 → ℕ, (∀ ν, m ν + 1 ≤ K) ∧
      x = CoreLean.pt (cubeCorner G.S n k) m)
    -- the deviation lies in the ball of the charts
    (hB : ‖CubeChart.B Q n hn k q‖ < Q.P.C_d * cubeEps G.S Q) (hBl : ∀ d, CubeChart.B Q n hn k q d ∈ Gg.lieC)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    c'.h q' μ (G.τ.map x) = c.h q μ x := by
  -- the deviations, the bases, and the data of the trivial configurations
  have hBmap := G.B_map Q hn hn' hSmM hmcS q q' hW hWW hΩ hΩX hmM hsm hsm' hrad hcX hcorner hLL hboxK hK hK' h6 hU
    hcube
  have hbase : supportedConfigValue (cubeT G.S Q n hn k) (SeqDom.ef (cubeT G.S Q n hn k) ⁻¹' cube0 G.S n k)
      (cubeOne G.S Q n hn k) = (oneC : Config N (SequenceAverages.N0 G.T)) := scv_restrict_one _ _
  have hbase' : supportedConfigValue (cubeT G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
      (SeqDom.ef (cubeT G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k') ⁻¹' cube0 G.S' n k')
      (cubeOne G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k') = (oneC : Config N (SequenceAverages.N0 G.T')) :=
    scv_restrict_one _ _
  have hV₀ := fun d hd hend => G.layerData_push' hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') hW hΩ hΩX
    hmM hsm hsm' hrad (cubeOne G.S Q n hn k) hWW (cubeOne G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (fun μ x _ => G.cubeOne_map Q _ hn hn' (G.τ.σ μ) μ x) d hd hend
  have hInner₁ := c.inner
  have hInner₂ := c'.inner
  have hCov₁ := c.cov
  have hCov₂ := c'.cov
  rw [hbase] at hInner₁ hCov₁
  rw [hbase'] at hInner₂ hCov₂
  have key := G.movedForm_transportN Q.P hn hn' Q.mc_le hmcS (cube0 G.S n k) (cube0 G.S' n k') Q.m₁_le hΩ hΩX hmM
    hsm hsm' hGc n' hvd hmn' hW hWW.symm (cubeΩ G.S Q n hn k) (cubeΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    hRM c.hΩ c'.hΩ hΩDX hΩDD R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' _ _ hV₀ (Or.inl DirFixed.σ_eq) c.D c.F₀ c'.D c'.F₀
    hInner₁ hInner₂ hCov₁ hCov₂ hW hΩW (CubeChart.B Q n hn k q) (lt_min hB hB) hBl
    (by
      funext d
      by_cases h : d ∈ BlockFormDirichlet.retainedLayerBonds
          (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le)
          ((minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le).ef '' (G.T.ef ⁻¹' cube0 G.S n k))
      · exact zeroOff_pos _ _ _ h
      · exact (zeroOff_neg _ _ _ h).trans (by unfold CubeChart.B supportDeviation; exact (if_neg h).symm)) hx μ
  rw [G.σ_fix μ] at key
  unfold CubeChart.h
  rw [hbase, hbase', hBmap, show SeqDom.ef (cubeT G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k') ⁻¹' cube0 G.S' n k' =
    G.τ.map '' (G.T.ef ⁻¹' cube0 G.S n k) from hWW.symm]
  exact key


/-- The statement with `m₁ ≤ m_M + n` in place of the divisibility of the vector of `τ` (`minGrid_hvd`). -/
theorem cubeH_map (hGc : IsClosed Gg.mats) {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)}
    {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Q : PairSetting hG G.S) (hn : n + 1 ≤ G.S.k) (hn' : n + 1 ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (c : CubeChart Q n hn k) (c' : CubeChart (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' cube0 G.S n k ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' cube0 G.S n k) = G.T'.ef ⁻¹' cube0 G.S' n k')
    (hΩ : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S n k) i ⊆ G.X)
    (hmM : n + 1 ≤ G.T.mM + G.n + 1) (hm₁n : Q.P.m₁ ≤ G.T.mM + G.n)
    (hsm : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ (n + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ n + 1, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn
        Q.mc_le)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le)) j 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (cubeT G.S Q n hn k).L ≤ (cubeT G.S Q n hn k).R * (cubeT G.S Q n hn k).L ^ (cubeT G.S Q n hn k).mM)
    (hΩDX : G.T.ef ⁻¹' cubeΩ G.S Q n hn k ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' cubeΩ G.S Q n hn k) =
      G.T'.ef ⁻¹' cubeΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) n hn' k')
    (hΩW : G.T.ef ⁻¹' cubeΩ G.S Q n hn k ⊆ G.T.ef ⁻¹' cube0 G.S n k)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ cubeΩ G.S Q n hn k → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ n + 1, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ n + 1, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ n + 1, (G.S.L : ℤ) ^ (j - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le), ∀ j < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le))
        G.T.mT G.T.k j : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le), ∀ j < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S n k) (n + 1) hn Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (cube0 G.S' n k') (n + 1) hn' hmcS))
        G.T'.mT G.T'.k j : ℤ))
    -- the corners and the configurations of the pairs
    (hcX : cubeCorner G.S n k ∈ G.X) (hcorner : G.τ.map (cubeCorner G.S n k) = cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hboxK : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
    (hcube : ∀ x ∈ fineSet G.S (cube0 G.S n k), ∃ m : Fin 4 → ℕ, (∀ ν, m ν + 1 ≤ K) ∧
      x = CoreLean.pt (cubeCorner G.S n k) m)
    -- the deviation lies in the ball of the charts
    (hB : ‖CubeChart.B Q n hn k q‖ < Q.P.C_d * cubeEps G.S Q) (hBl : ∀ d, CubeChart.B Q n hn k q d ∈ Gg.lieC)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    c'.h q' μ (G.τ.map x) = c.h q μ x :=
  G.cubeH_mapN hGc Q hn hn' hSmM hmcS c c' q q' hW hWW hΩ hΩX hmM _ (G.minGrid_hvd hm₁n) (by omega) hsm hsm'
    hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' hcX hcorner hLL hboxK hK
    hK' h6 hU hcube hB hBl hx μ

end WGrid
end GridMaps
end CoreLean

end
