module

public import CoreLean.WilsonLoop.Core.LandauTrivialFieldAd
public import CoreLean.WilsonLoop.Core.LevelLandauConfig
public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The configuration in the Landau gauge of a level under the constant gauge transformations

The configuration `U_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}` in the Landau gauge of the data `e^{iB}` of the level
`j + 1` (`ZeroCouplingSetting.levelLandauConfig`) is covariant under the constant gauge
transformations `w ∈ G`: `U_{j+1}(Ad_w B) = U_{j+1}(B)^w` for `B` near `0` (Core, proof of
`prop:cube-gauge`(iii): "At the trivial pair the functions of Theorem `thm:background-field`
satisfy `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)`"; Supplement `S-prop:current-total`, "The lift").  The rows
of `Ad_w B` are the conjugates by `w` of the rows of `B` (`DomainSeq.layerRows_adField`), and the
chosen trivial Landau family commutes with the constant gauge transformations
(`RetainedVariational.exists_trivialLandauField_AdF1`).

This is the constant case of the covariance of `U_{j+1}` under the gauge transformations of the
level (Core `lem:problem-covariance`), at every `w ∈ G` rather than near the identity, and with the
constant transformation `w` itself on the fine lattice.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.lieRows_adField`, `layerRows_adField`: the rows of `Ad_w B` are
  the conjugates by `w` of the rows of `B`.
* `CoreLean.WilsonLoop.eventually_levelLandauConfig_adField`: **`U_{j+1}(Ad_w B) = U_{j+1}(B)^w`**
  for `B` near `0`, in the regime, on every torus of the chain and at every level.

## References

* Core, `thm:background-field`(ii), `prop:cube-gauge` (the proof of (iii)),
  `lem:problem-covariance`.
* Supplement, `S-prop:current-total` ("The lift"), `S-sec:symbols`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational _root_.CoreLean.GaugeGroup

/-! ### The rows of `Ad_w B` -/

namespace DomainSeq

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput}

/-- **The rows of `Ad_w B` are the conjugates by `w` of the rows of `B`**, for a field `B` of `𝔤`
on the lattices `T^{(j)}` and `w ∈ G`. -/
theorem lieRows_adField (w : G.carrier)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.lieRows hG (fun j ↦ adField hG _ w (B j)) =
      RetainedSmallField.AdRowsCLE (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) (D.lieRows hG B) := by
  funext c
  rfl

/-- **The rows of `Ad_w B` are the conjugates by `w` of the rows of `B`**, for a field `B` of `𝔤`
on one lattice `T^{(j)}` and `w ∈ G` (`lieRows_adField`). -/
theorem layerRows_adField (j : ℕ) (w : G.carrier) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRows hG j (adField hG _ w B) =
      RetainedSmallField.AdRowsCLE (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) (D.layerRows hG j B) := by
  rw [layerRows_apply, layerRows_apply, ← lieRows_adField]
  congr 1
  funext i
  exact (Pi.apply_single (fun i ↦ adField hG (Fin 4 × Site (S.cellNum i)) w)
    (fun _ ↦ map_zero _) j B i).symm

end DomainSeq

/-! ### The configuration in the Landau gauge under `Ad_w` -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The configuration in the Landau gauge is covariant under the constant gauge
transformations** (Core `thm:background-field` at the trivial base, with its uniqueness clause,
and the proof of `prop:cube-gauge`(iii); Supplement `S-prop:current-total`, "The lift"): in the
regime, on every torus of the chain, at every level `j + 1 ≤ n + 1` and for every `w ∈ G`,
`U_{j+1}(Ad_w B) = U_{j+1}(B)^w` for `B` near `0`.

`Ad_w` moves the rows of `B` to the rows of `Ad_w B` (`DomainSeq.layerRows_adField`), and the
chosen trivial Landau family commutes with the constant gauge transformations near `0` on the real
rows (`RetainedVariational.exists_trivialLandauField_AdF1`: the operators of the Landau gauge, the
averages and the remainder of the constraint are covariant at the trivial pair, and the Landau
critical field is unique near `0`). -/
theorem eventually_levelLandauConfig_adField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n) (w : G.carrier),
      ∀ᶠ B in 𝓝 0, P.levelLandauConfig n m j hj (adField G.lieInput_of_compactSpace _ w B) =
        (P.levelLandauConfig n m j hj B).gauge fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨Mc, hAd⟩ := exists_trivialLandauField_AdF1 G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m j hj w
  set D := P.levelTorus n m j hj
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually (hAd D.toSeqDom rfl hMc P.twentySeven_le_R w w.2)] with B hB
  obtain ⟨-, hU⟩ := hB fun c ↦ DomainSeq.lieRows_mem_lie _ c
  change (trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (j + 1) (adField _ _ w B))).cast D.size_eq_N0.symm =
    ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (j + 1) B)).cast D.size_eq_N0.symm).gauge _
  rw [DomainSeq.layerRows_adField, RetainedSmallField.AdRowsCLE_apply, hU, Config.cast_gauge]

end CoreLean.WilsonLoop
