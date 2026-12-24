module

public import CoreLean.BoxData1
public import CoreLean.LACubeB

@[expose] public section

/-! # The box data `B^Z` of corresponding boxes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind: the number
`𝖼^Z_τ` of a term treated by its box is formed with the data `B^Z(𝐀) = (1/i) log M^i(e^{ia₀A(𝐀)})` of the box
(`boxB`, `lem:box-data`), the deviation of the moved trivial configuration `e^{ia₀A(𝐀)}`, `A(𝐀) = (ia₀)⁻¹log(e^{ia₀𝐀}e^{ia₀𝔥})`
(`nearA`), from the trivial configuration on the layers of the minimal sequence of `Z`. For corresponding boxes `Z`,
`Z'` and forms `𝔥, 𝐀` and `𝔥', 𝐀'` which correspond at the bonds of `Z`, the moved configurations correspond at the
bonds of the supports, the trivial configurations do, and the deviations are carried by `devRow_push'`:
`B'^{Z'}(𝔥', 𝐀') = rowMap B^Z(𝔥, 𝐀)` (`boxB_map`), the second pair setting being that of the same constants
(`PairSetting.transport`). This is `B_map` with the moved configuration of the box in place of that of a pair.
* `nearA_map`, `zoneOne_map`, `boxB_map`. -/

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

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N]

/-- **`A(𝐀) = (ia₀)⁻¹log(e^{ia₀𝐀}e^{ia₀𝔥})` is carried bond by bond.** -/
lemma nearA_map {h A : Form1 N (SequenceAverages.N0 G.T)} {h' A' : Form1 N (SequenceAverages.N0 G.T')}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 G.T)} (hh : h' μ (G.τ.map x) = h μ x)
    (hA : A' μ (G.τ.map x) = A μ x) :
    nearA (S := G.S') h' A' μ (G.τ.map x) = nearA (S := G.S) h A μ x := by
  unfold nearA
  rw [hh, hA, show aC G.S' = aC G.S from G.aC_eq]

/-- **The trivial configurations of corresponding boxes correspond.** -/
lemma zoneOne_map {j : ℕ} (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT))) (μ' μ : Fin 4)
    (x : Site (SequenceAverages.N0 G.T)) :
    supportedConfigValue G.T' (G.T'.ef ⁻¹' Z') (zoneOne G.S' Q' Z' j hj') μ' (G.τ.map x) =
      supportedConfigValue G.T (G.T.ef ⁻¹' Z) (zoneOne G.S Q Z j hj) μ x := by
  unfold zoneOne supportedConfigValue restrictSupport
  split_ifs <;> rfl

variable [G.DirFixed]

/-- **The box data of corresponding boxes correspond** (see the module documentation). -/
theorem boxB_map {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (h A : Form1 N (SequenceAverages.N0 G.T)) (h' A' : Form1 N (SequenceAverages.N0 G.T'))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X) (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T')
    (hhA : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → h' μ (G.τ.map x) = h μ x ∧ A' μ (G.τ.map x) = A μ x) :
    boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h' A' =
      G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' (boxB Q Z j hj h A) := by
  -- the moved configurations correspond at the bonds of the supports
  have hV : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' Z')
          (restrictSupport (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
            (SeqDom.ef (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') ⁻¹' Z')
            (AverageHolo.moveC (fun _ _ => 1) (aC G.S' • nearA (S := G.S') h' A'))) μ (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' Z)
          (restrictSupport (zoneT G.S Q Z j hj) (SeqDom.ef (zoneT G.S Q Z j hj) ⁻¹' Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC G.S • nearA (S := G.S) h A))) μ x := by
    intro μ x hx
    have hx' : G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' Z') μ := hWW ▸ G.bondsOf_map₁ hW hx
    obtain ⟨hh, hA⟩ := hhA μ x hx
    unfold supportedConfigValue restrictSupport
    rw [dif_pos (show (μ, G.τ.map x) ∈ supportBondSet G.T' (G.T'.ef ⁻¹' Z') from hx'),
      dif_pos (show (μ, x) ∈ supportBondSet G.T (G.T.ef ⁻¹' Z) from hx)]
    show expU (Complex.I • (aC G.S' • nearA (S := G.S') h' A') μ (G.τ.map x)) * 1 =
      expU (Complex.I • (aC G.S • nearA (S := G.S) h A) μ x) * 1
    show expU (Complex.I • (aC G.S' • nearA (S := G.S') h' A' μ (G.τ.map x))) * 1 =
      expU (Complex.I • (aC G.S • nearA (S := G.S) h A μ x)) * 1
    rw [G.nearA_map hh hA, show aC G.S' = aC G.S from G.aC_eq]
  have hO : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' Z') (zoneOne G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') (G.τ.σ μ)
          (G.τ.map x) = supportedConfigValue G.T (G.T.ef ⁻¹' Z) (zoneOne G.S Q Z j hj) μ x := fun μ x _ =>
    G.zoneOne_map Q _ hj hj' Z Z' (G.τ.σ μ) μ x
  unfold boxB
  exact (supportDeviation_eq (Q := derivedSeq G.S' hG (Q.transport G.S' G.hL hSmM hmcS).P
        (Q.transport G.S' G.hL hSmM hmcS).mc j hj' (Q.transport G.S' G.hL hSmM hmcS).mc_le Z')
      (P := (Q.transport G.S' G.hL hSmM hmcS).P) (hm := (Q.transport G.S' G.hL hSmM hmcS).m₁_le)
      (Y := Z') _ _).trans
    ((G.devRow_push' hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' hrad _ _ hWW _ _ hO (fun μ x hx => by rw [G.σ_fix]; exact hV μ x hx)).trans
      (congrArg (G.rowMap hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm')
        (supportDeviation_eq (Q := derivedSeq G.S hG Q.P Q.mc j hj Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le)
          (Y := Z) _ _).symm))

end WGrid
end GridMaps
end CoreLean

end
