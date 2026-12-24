module

public import CoreLean.WilsonLoop.Core.MeanTransportDilation
public import CoreLean.WilsonLoop.Core.TorusSequenceDilation
public import CoreLean.WilsonLoop.Core.ZeroCoupling

@[expose] public section

/-!
# The minimiser of a level is the same field in the two readings of the torus

The minimiser `U_{j+1}(e^{iB})` of the level `j + 1` on the torus `𝕋_m` of the chain for the step
`n + 1` (`ZeroCouplingSetting.levelMinimiser`) and the last minimiser of the chain for the step
`j + 1` on the same torus, `𝕋_{m+n-j}` (`levelMinimiser j (m + (n - j)) j`), are the same field,
transported along the equality of the sizes of the two readings (`Scales.isDilation_torusChain`).
The torus sequences of the two readings are related (`DomainSeq.isDilation_torus`), the mean rules
are (`TransportRule.isDilation_mean`), the data `e^{iB}` are the transported data
(`Data.expLayer_cast`), and the minimiser of the transported data is the transported minimiser
(`axialMinimiser_cast`).  This is the step "the same minimiser" of the dilation covariance behind
`ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`.

## Main statements

* `CoreLean.WilsonLoop.Data.ofLayer_cast`, `CoreLean.WilsonLoop.Data.expLayer_cast`: the data of
  one layer, and the data `e^{iB}`, of a transported field are the transported data.
* `CoreLean.WilsonLoop.DomainSeq.stepBackground_cast`: the configuration `U_{n+1}` of the torus is
  the same in the two readings.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiser_eq_cast`: the minimiser of the level
  `j + 1` on `𝕋_m` of the step `n + 1` is the transport of the last minimiser on `𝕋_{m+n-j}` of
  the step `j + 1`.

## References

* Core, `def:polarisation`, `eq:moved-minimiser`, `def:step-setting`(iii), `thm:minimiser`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

noncomputable section

open Finset
open _root_.CoreLean.GaugeGroup

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The data of a layer -/

namespace Data

variable {G : GaugeGroup N} {S S' : Scales} (h : S.IsDilation S')

/-- **The data of one layer of a transported field are the transported data.** -/
theorem ofLayer_cast (j : ℕ) (V : GField G (S.cellNum j)) :
    ofLayer (S := S') j (V.cast (h.cellNum_eq j)) = (ofLayer j V).cast h := by
  funext i
  rw [cast_apply]
  rcases eq_or_ne i j with rfl | hi
  · rw [ofLayer_same, ofLayer_same]
  · rw [ofLayer_of_ne _ hi, ofLayer_of_ne _ hi, GField.cast_one]

/-- **The data `e^{iB}` of a transported unit field are the transported data** (Core,
`def:polarisation`, the data of the layer `Γ_j`). -/
theorem expLayer_cast (hG : G.LieInput) (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S') hG j (B ∘ Site.bondCastEquiv (h.cellNum_eq j).symm) =
      (expLayer hG j B).cast h := by
  rw [expLayer_eq_ofLayer, expLayer_eq_ofLayer, ← ofLayer_cast]
  congr 1
  refine GField.ext fun μ y ↦ ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective (h.cellNum_eq j) y
  rw [GField.cast_apply_cast]
  simp

end Data

/-! ### The configuration of a step -/

section Step

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S S' : Scales} {h : S.IsDilation S'} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT} {R R' : ℕ}
  [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}
  {𝔱 : TransportRule G S} {𝔱' : TransportRule G S'}

/-- **The configuration `U_{n+1}` of the torus is the same field in the two readings**
(`stepBackgroundField_cast` on `W = 𝕋`), under the hypotheses of `thm:minimiser` on the torus of
the second reading. -/
theorem DomainSeq.stepBackground_cast (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hG : G.LieInput) {a₀v a₁v B₃ : ℝ} (hRM : 2 * S'.L ≤ R' * S'.L ^ e')
    (H : MinimalOrbit hr D' univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (V : Data G S) :
    D'.stepBackground hr hG 𝔱' a₀v a₁v (V.cast h) =
      (D.stepBackground hr hG 𝔱 a₀v a₁v V).cast h.size_eq := by
  rw [DomainSeq.stepBackground, DomainSeq.stepBackground,
    stepBackgroundField_cast hr hD h𝔱 (Site.map_castEquiv_univ h.size_eq).symm hG hRM
      D'.containsLayerBlocks_univ D'.containsΩOneBonds_univ H ha₁,
    GField.toConfig_cast]

end Step

/-! ### The minimiser of a level -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The minimiser of the level `j + 1` on `𝕋_m` of the step `n + 1` is the last minimiser on
`𝕋_{m+n-j}` of the step `j + 1`**, transported along the equality of the sizes of the two readings
(Core, `def:polarisation`, `eq:moved-minimiser`, `thm:minimiser`; [WL], the proof of
`lem:infinite-volume`, the change of units), on a torus which admits the step `n + 1`: for a unit
field `B` of `T^{(j+1)}`, `U_{j+1}(e^{iB})` is the minimiser for the transported field. -/
theorem levelMinimiser_eq_cast {n m j : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiser n m j hj B =
      (P.levelMinimiser j (m + (n - j)) j le_rfl
        (B ∘ Site.bondCastEquiv ((Scales.isDilation_torusChain hj).symm.cellNum_eq (j + 1)))).cast
        (Scales.isDilation_torusChain hj).symm.size_eq := by
  have hS := (Scales.isDilation_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
    (e := P.e) (m := m) hj).symm
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)) := P.fitsBlock_of_admitsStep h _
  have hB : (B ∘ Site.bondCastEquiv (hS.cellNum_eq (j + 1))) ∘
      Site.bondCastEquiv (hS.cellNum_eq (j + 1)).symm = B := by
    funext b
    simp
  have key := DomainSeq.stepBackground_cast P.isLogRadius
    (DomainSeq.isDilation_torus hS (e := P.e) Scales.le_mT_torusChain _ P.R P.R
      (Nat.succ_le_succ (le_refl j)) (Nat.succ_le_succ hj))
    (TransportRule.isDilation_mean hS P.isLogRadius G.lieInput_of_compactSpace)
    G.lieInput_of_compactSpace hK.two_mul_L_le (P.isMinimalOrbit.minimalOrbit_univ hK)
    P.K.a₁v_pos.le
    (Data.expLayer G.lieInput_of_compactSpace (j + 1)
      (B ∘ Site.bondCastEquiv (hS.cellNum_eq (j + 1))))
  rw [← Data.expLayer_cast hS, hB] at key
  exact key

end ZeroCouplingSetting

end CoreLean.WilsonLoop
