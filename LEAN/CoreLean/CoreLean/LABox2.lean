module

public import CoreLean.LACubeMoved
public import CoreLean.LABox1

@[expose] public section

/-! # The forms `𝓗` of the charts of corresponding boxes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind: the box
function `𝖥̃^Z` of a term treated by its box is formed with the configuration `e^{ia₀𝓗^Z(B)}` of a chart of the
reblocked minimal sequence of the box `Z` at the trivial pair (`ZoneChart`, `zoneH`, `zoneE`). For a chart `c` of `Z`
and a chart `c'` of the corresponding box `Z'` in the second setting (the pair setting of the same constants,
`PairSetting.transport`), the data of the trivial configurations correspond (`layerData_push'`), the bases are the
trivial configuration (`scv_restrict_one`), and so for data `B` with values in `𝔤^c`, small, and vanishing off the
retained bonds of the support, `𝓗'(B')(τx) = 𝓗(B)(x)` at the sites `x` of `X`, `B'` the carried data
(`zoneH_map`, `movedForm_transport`; the proof is that of `cubeH_map` at the data `B`). The configurations
`e^{ia₀𝓗}` follow in `LABox3` (`zoneE_map`).
* `zoneH_map`. -/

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

/-- **The forms `𝓗` of the charts of corresponding boxes correspond** (see the module documentation). -/
theorem zoneH_map (hGc : IsClosed Gg.mats) {j : ℕ}
    (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (Z') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hm₁n : Q.P.m₁ ≤ G.T.mM + G.n)
    (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj
        Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hΩDX : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q Z j hj) =
      G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (hΩW : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.T.ef ⁻¹' Z)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q Z j hj → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ i ≤ j, 2 * (Blocks.half G.T.L i : ℤ) + (radW (SequenceAverages.hS G.T) i : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ i ≤ j, (radL (SequenceAverages.hS G.T) i 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ i ≤ j, (G.S.L : ℤ) ^ (i - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ i : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le))
        G.T.mT G.T.k i : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (Z') j hj' hmcS))
        G.T'.mT G.T'.k i : ℤ))
    -- the data
    (B : LBond (zoneT G.S Q Z j hj) → Mat) (hB : ‖B‖ < Q.P.C_d * cubeEps G.S Q) (hBl : ∀ d, B d ∈ Gg.lieC)
    (hBz : zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) B = B)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    zoneH c' (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B) μ
      (G.τ.map x) = zoneH c B μ x := by
  -- the bases and the data of the trivial configurations
  have hbase : supportedConfigValue (zoneT G.S Q Z j hj) (SeqDom.ef (zoneT G.S Q Z j hj) ⁻¹' Z)
      (zoneOne G.S Q Z j hj) = (oneC : Config N (SequenceAverages.N0 G.T)) := scv_restrict_one _ _
  have hbase' : supportedConfigValue (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
      (SeqDom.ef (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') ⁻¹' Z')
      (zoneOne G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') = (oneC : Config N (SequenceAverages.N0 G.T')) :=
    scv_restrict_one _ _
  have hV₀ := fun d hd hend => G.layerData_push' hj hj' Q.mc_le hmcS (Z) (Z') hW hΩ hΩX
    hmM hsm hsm' hrad (zoneOne G.S Q Z j hj) hWW (zoneOne G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (fun μ x _ => G.zoneOne_map Q _ hj hj' Z Z' (G.τ.σ μ) μ x) d hd hend
  have hInner₁ := c.inner
  have hInner₂ := c'.inner
  have hCov₁ := c.cov
  have hCov₂ := c'.cov
  rw [hbase] at hInner₁ hCov₁
  rw [hbase'] at hInner₂ hCov₂
  have key := G.movedForm_transport Q.P hj hj' Q.mc_le hmcS (Z) (Z') Q.m₁_le hΩ hΩX hmM
    hsm hsm' hGc hm₁n hW hWW.symm (zoneΩ G.S Q Z j hj) (zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    hRM c.hΩ c'.hΩ hΩDX hΩDD R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' _ _ hV₀ (Or.inl DirFixed.σ_eq) c.D c.F₀ c'.D c'.F₀
    hInner₁ hInner₂ hCov₁ hCov₂ hW hΩW B (lt_min hB hB) hBl
    hBz hx μ
  rw [G.σ_fix μ] at key
  erw [hWW] at key
  unfold zoneH
  rw [hbase, hbase']
  exact key

end WGrid
end GridMaps
end CoreLean

end
