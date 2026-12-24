module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationDilation
public import CoreLean.WilsonLoop.Core.LevelMinimiserDilation

@[expose] public section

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
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelNormalisation_cast`: `Z^{(j)}` of the level `j + 1`
  on `𝕋_m` of the step `n + 1` at a transported configuration is `Z^{(j)}` of the last level of the
  step `j + 1` on `𝕋_{m+n-j}`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelFunction_eq_comp`: `f_{j+1}` is `F_{m+n-j}` of the
  step `j + 1`, read through the transport of the unit fields.

## References

* [WL] `eq:polarisation-coefficient`, `eq:gaussian-normalisation`, the proof of
  `lem:infinite-volume` (the change of units).
* Core, `def:polarisation`, `eq:moved-minimiser`.
-/

noncomputable section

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
`j + 1`** ([WL], the proof of `lem:infinite-volume`: the change of units), on a torus which admits
the step `n + 1`: `f_{j+1}(B) = F_{m+n-j}(B')`, `B'` the unit field `B` read on the lattice
`T^{(j+1)}` of the second reading.  The minimiser is the same field (`levelMinimiser_eq_cast`) and
the normalisation the same number (`levelNormalisation_cast`). -/
theorem levelFunction_eq_comp {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (j : Fin (n + 1)) :
    P.levelFunction n m j = fun B ↦ P.chainFunction j (m + (n - j)) (B ∘
      Site.bondCastEquiv ((Scales.isDilation_torusChain j.is_le).symm.cellNum_eq (j + 1))) := by
  funext B
  rw [levelFunction_apply, P.levelMinimiser_eq_cast h j.is_le, levelNormalisation_cast]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
