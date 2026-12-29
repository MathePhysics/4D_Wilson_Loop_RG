module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The correlation bound of an operator fixing a unit vector

Let `Ω` be a unit vector of a Hilbert space, `ω(X) = ⟪Ω, X Ω⟫` its vector state and
`P = |Ω⟩⟨Ω|`.  If an operator `X` fixes `Ω`, maps `Ω^⊥` into itself and contracts it by the factor
`q`, then the connected correlations of `X` decay with the rate `q`:

`|ω(A* X B) - conj ω(A) ω(B)| ≤ q ‖(1 - P) A Ω‖ ‖(1 - P) B Ω‖`

for all bounded operators `A`, `B`.  With `X = e^{-tH}` for a Hamiltonian `H ≥ 0` with the simple
vacuum `Ω` and the gap `m`, and `q = e^{-mt}`, this is the decay of correlations of [FV] `thm:main`
(upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:61–64, proved at fv:845–847).

## Main definitions

* `CoreLean.WilsonLoop.CorrelationBound Ω X q`: the inequality above, for all `A`, `B`.

## Main statements

* `CoreLean.WilsonLoop.correlationBound_of_apply_eq_self`: the correlation bound of an operator
  which fixes the unit vector `Ω`, preserves `Ω^⊥` and contracts it by `q`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace CoreLean

namespace WilsonLoop

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **The correlation bound** with the factor `q` of the operator `X` in the vector state of `Ω`:
for all bounded operators `A`, `B`,
`|ω(A* X B) - conj ω(A) ω(B)| ≤ q ‖(1 - P) A Ω‖ ‖(1 - P) B Ω‖`, with `ω(Y) = ⟪Ω, Y Ω⟫` and
`(1 - P) Y Ω = Y Ω - ω(Y) Ω` ([FV] `thm:main`, fv:61–64, with `X = e^{-tH}` and `q = e^{-mt}`). -/
def CorrelationBound (Ω : H) (X : H →L[𝕜] H) (q : ℝ) : Prop :=
  ∀ A B : H →L[𝕜] H,
    ‖⟪Ω, (A.adjoint ∘L X ∘L B) Ω⟫_𝕜 - conj ⟪Ω, A Ω⟫_𝕜 * ⟪Ω, B Ω⟫_𝕜‖ ≤
      q * ‖A Ω - ⟪Ω, A Ω⟫_𝕜 • Ω‖ * ‖B Ω - ⟪Ω, B Ω⟫_𝕜 • Ω‖

/-- **The correlation bound of an operator fixing a unit vector** ([FV] fv:845–847): if `X Ω = Ω`
for the unit vector `Ω`, `X` maps `Ω^⊥` into itself, and `‖X f‖ ≤ q ‖f‖` on `Ω^⊥`, then `X` has
the correlation bound with the factor `q`.  Writing `A Ω = ω(A) Ω + a'` and `B Ω = ω(B) Ω + b'`
with `a', b' ⊥ Ω`, the connected correlation is `⟪a', X b'⟫`. -/
theorem correlationBound_of_apply_eq_self {Ω : H} (hΩ : ‖Ω‖ = 1) {X : H →L[𝕜] H}
    (hX : X Ω = Ω) (hperp : ∀ f, ⟪Ω, f⟫_𝕜 = 0 → ⟪Ω, X f⟫_𝕜 = 0) {q : ℝ}
    (hq : ∀ f, ⟪Ω, f⟫_𝕜 = 0 → ‖X f‖ ≤ q * ‖f‖) : CorrelationBound Ω X q := by
  intro A B
  set a := A Ω
  set b := B Ω
  set a' := a - ⟪Ω, a⟫_𝕜 • Ω
  set b' := b - ⟪Ω, b⟫_𝕜 • Ω
  have hΩΩ : ⟪Ω, Ω⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hΩ]
  have hb' : ⟪Ω, b'⟫_𝕜 = 0 := by rw [inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self]
  have ha : ⟪a', X b'⟫_𝕜 = ⟪a, X b'⟫_𝕜 := by
    rw [inner_sub_left, inner_smul_left, hperp b' hb', mul_zero, sub_zero]
  have hXb : X b = ⟪Ω, b⟫_𝕜 • Ω + X b' := by
    calc X b = X (⟪Ω, b⟫_𝕜 • Ω + b') := by simp [b']
      _ = _ := by rw [map_add, map_smul, hX]
  have hkey : ⟪Ω, (A.adjoint ∘L X ∘L B) Ω⟫_𝕜 - conj ⟪Ω, a⟫_𝕜 * ⟪Ω, b⟫_𝕜 = ⟪a', X b'⟫_𝕜 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply, hXb, inner_add_right, inner_smul_right, ha,
      ← inner_conj_symm Ω a, RCLike.conj_conj]
    simp only [a]
    ring
  rw [hkey, mul_assoc, mul_left_comm]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact hq b' hb'

end WilsonLoop

end CoreLean
