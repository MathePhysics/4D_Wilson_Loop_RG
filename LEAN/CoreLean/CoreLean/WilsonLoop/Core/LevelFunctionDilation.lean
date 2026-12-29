module

public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepFunctionalDilation

/-!
# The functional of a level in the two readings of the torus

The functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level `j + 1` on the torus `𝕋_m`
of the chain for the step `n + 1` (`ZeroCouplingSetting.levelFunction`) is the functional
`F_{m+n-j}` of the last level of the chain for the step `j + 1` (`chainFunction`) on the same
torus, read through the transport of the unit fields along the equality of the sizes of the two
readings: the minimiser is the same field (`levelMinimiser_eq_cast`) and the normalisation
`Z^{(j)}` is the same number (`Scales.IsDilation.gaussianNormalisation_cast`).  The polarisation
coefficient `β` is invariant under that transport, so the moment of the level is the moment of the
step `j + 1` ([WL], the proof of `lem:infinite-volume`: the change of units).

## Main statements

* `CoreLean.WilsonLoop.polarisationBeta_comp_bondCastEquiv`: `β` is invariant under the transport
  of the fields along an equality of the sizes of the torus.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.torusMinimiserHyp` gives the hypotheses for uniqueness
  and covariance on every torus of the chain.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiser_eq_cast`: the minimiser `U_{j+1}(e^{iB})`
  of the level `j + 1` on `𝕋_m` of the step `n + 1` is the transport of the last minimiser on
  `𝕋_{m+n-j}` of the step `j + 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelNormalisation_cast`: `Z^{(j)}` of the level `j + 1`
  on `𝕋_m` of the step `n + 1` at a transported configuration is `Z^{(j)}` of the last level of the
  step `j + 1` on `𝕋_{m+n-j}`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelFunction_eq_comp`: `f_{j+1}` is `F_{m+n-j}` of the
  step `j + 1`, read through the transport of the unit fields.

## References

* [WL] `eq:polarisation-coefficient`, `eq:gaussian-normalisation`, the proof of
  `lem:infinite-volume` (the change of units).
* Core, `def:polarisation`, `eq:moved-minimiser`, `thm:minimiser`.
-/

@[expose] public section

noncomputable section

open _root_.CoreLean.GaugeGroup

namespace CoreLean.WilsonLoop

/-! ### The coefficient under the transport of the torus -/

section Beta

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The coefficient `β` is invariant under the transport of the fields along an equality of
sizes** ([WL] `eq:polarisation-coefficient`): the fields on the positive bonds of the torus
`(ℤ/n')⁴` read as fields of `(ℤ/n)⁴`, `n = n'`, have the coefficient of the fields of `(ℤ/n)⁴`. -/
theorem polarisationBeta_comp_bondCastEquiv {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (F : (Fin 4 × Site n → E) → W) :
    polarisationBeta (d := 2) (fun B : Fin 4 × Site n' → E ↦ F (B ∘ Site.bondCastEquiv e)) =
      polarisationBeta (d := 2) F := by
  subst e
  simp only [Site.bondCastEquiv_rfl, Equiv.coe_refl, Function.comp_id]

end Beta

/-! ### The normalisation and the functional of a level -/

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **Uniqueness and covariance hypotheses on every torus of the chain.** The constants of
`thm:minimiser` give `DomainSeq.MinimiserUniquenessHyp` on the torus sequences
(`fitsBlock_chainScales`). -/
theorem torusMinimiserHyp (n m q : ℕ) :
    (P.chainScales n m).TorusMinimiserHyp P.isLogRadius G.lieInput_of_compactSpace
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v P.K.B₃ q := fun p hp _ _ ↦
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R p hp) :=
    P.fitsBlock_chainScales _
  (P.isMinimalOrbit.minimiserHyp hK
    (DomainSeq.Support.univ _ _ (DomainSeq.FitsBlock.eM₁_le_add hK) _)).toMinimiserUniquenessHyp

/-- **The minimiser of the level `j + 1` on `𝕋_m` of the step `n + 1` is the last minimiser on
`𝕋_{m+n-j}` of the step `j + 1`**, transported along the equality of the sizes of the two readings
(Core, `def:polarisation`, `eq:moved-minimiser`, `thm:minimiser`; [WL], the proof of
`lem:infinite-volume`, the change of units), on every torus of the chain: for a unit
field `B` of `T^{(j+1)}`, `U_{j+1}(e^{iB})` is the minimiser for the transported field.  It is
`Scales.IsDilation.torusBackground_cast` at the data `e^{iB}`; every torus of the chain admits the
step (`admitsStep_chainScales`). -/
theorem levelMinimiser_eq_cast {n m j : ℕ}
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiser n m j hj B =
      (P.levelMinimiser j (m + (n - j)) j le_rfl
        (B ∘ Site.bondCastEquiv ((Scales.isDilation_torusChain hj).symm.cellNum_eq (j + 1)))).cast
        (Scales.isDilation_torusChain hj).symm.size_eq := by
  have hS := (Scales.isDilation_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
    (e := P.e) (m := m) hj).symm
  have key := hS.torusBackground_cast (p := j + 1) P.isLogRadius
    G.lieInput_of_compactSpace Scales.le_mT_torusChain Scales.le_mT_torusChain P.R le_rfl
    (Nat.succ_le_succ hj) le_rfl (P.torusMinimiserHyp n m (j + 1))
    (GField.expChart (B ∘ Site.bondCastEquiv (hS.cellNum_eq (j + 1))))
  rw [GField.cast_expChart_comp_bondCastEquiv] at key
  exact (toConfig_torusBackground_expChart _ _ _ _ _ _ _ _ j (Nat.succ_le_succ hj) B).symm.trans
    ((congrArg GField.toConfig key).trans ((GField.toConfig_cast _ _).trans
      (congrArg _ (toConfig_torusBackground_expChart _ _ _ _ _ _ _ _ j le_rfl _))))

/-- **`Z^{(j)}` of the level `j + 1` on `𝕋_m` of the step `n + 1` is `Z^{(j)}` of the last level of
the step `j + 1` on `𝕋_{m+n-j}`** ([WL] `eq:gaussian-normalisation`, the proof of
`lem:infinite-volume`), at a configuration of the second reading transported to the first
(`Scales.IsDilation.gaussianNormalisation_cast`). -/
theorem levelNormalisation_cast {n m j : ℕ} (hj : j ≤ n)
    (V : Config N (P.chainScales j (m + (n - j))).size) :
    P.levelNormalisation n m j hj (V.cast (Scales.isDilation_torusChain hj).symm.size_eq) =
      P.levelNormalisation j (m + (n - j)) j le_rfl V :=
  (Scales.isDilation_torusChain hj).symm.gaussianNormalisation_cast _ _ _ _ _ _ _ V

/-- **The functional of the level `j + 1` on `𝕋_m` of the step `n + 1` is `F_{m+n-j}` of the step
`j + 1`** ([WL], the proof of `lem:infinite-volume`: the change of units), on every torus of
the chain: `f_{j+1}(B) = F_{m+n-j}(B')`, `B'` the unit field `B` read on the lattice
`T^{(j+1)}` of the second reading.  The minimiser is the same field (`levelMinimiser_eq_cast`) and
the normalisation the same number (`levelNormalisation_cast`). -/
theorem levelFunction_eq_comp {n : ℕ} (m : ℕ)
    (j : Fin (n + 1)) :
    P.levelFunction n m j = fun B ↦ P.chainFunction j (m + (n - j)) (B ∘
      Site.bondCastEquiv ((Scales.isDilation_torusChain j.is_le).symm.cellNum_eq (j + 1))) := by
  funext B
  rw [levelFunction_apply, P.levelMinimiser_eq_cast j.is_le, levelNormalisation_cast]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
