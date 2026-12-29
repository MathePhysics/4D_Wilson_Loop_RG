module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The values of the reindexing of `PiLp`

`LinearIsometryEquiv.piLpCongrLeft p 𝕜 E e` reindexes the `L^p` functions along `e : ι ≃ ι'`.
Mathlib states its values through `Equiv.piCongrLeft'`; these are the plain forms
`(e v) i' = v (e⁻¹ i')` and `(e⁻¹ v) i = v (e i)`.

## Main statements

* `LinearIsometryEquiv.ofLp_piLpCongrLeft_apply`,
  `LinearIsometryEquiv.ofLp_piLpCongrLeft_symm_apply`.
-/

@[expose] public section

namespace LinearIsometryEquiv

variable {p : ENNReal} [Fact (1 ≤ p)] {𝕜 : Type*} [NormedField 𝕜] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {ι ι' : Type*} [Fintype ι] [Fintype ι']

@[simp]
theorem ofLp_piLpCongrLeft_apply (e : ι ≃ ι') (v : PiLp p fun _ : ι ↦ E) (i' : ι') :
    (piLpCongrLeft p 𝕜 E e v).ofLp i' = v.ofLp (e.symm i') :=
  rfl

theorem ofLp_piLpCongrLeft_symm_apply (e : ι ≃ ι') (v : PiLp p fun _ : ι' ↦ E) (i : ι) :
    ((piLpCongrLeft p 𝕜 E e).symm v).ofLp i = v.ofLp (e i) := by
  rw [piLpCongrLeft_symm, ofLp_piLpCongrLeft_apply, Equiv.symm_symm]

end LinearIsometryEquiv
