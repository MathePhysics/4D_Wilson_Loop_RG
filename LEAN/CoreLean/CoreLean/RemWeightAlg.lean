module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The algebra of `eq:fluctuation-weight`

`def:fluctuation-remainder`, before `eq:fluctuation-weight`: by `prop:action-fluctuation`,
`A(U_n) − A(U_{n+1}) = ⟨H₁𝔟, 𝐉⟩ + ½⟨H₁𝔟, Δ₁H₁𝔟⟩ + 𝖶(𝔟)` with `𝔟 = Λ(B − hD̃(B))`; by `eq:unit-first-term` at the
background, `⟨B, Δ^{(n)}B⟩ = ⟨H₁ΛB, Δ₁H₁ΛB⟩ − 2⟨H₁ΛhC̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`; and `⟨H₁ΛB, 𝐉⟩ = 0`. With
`hD̃ = hC̃^{(2)} + hD̃₃` the left side of `eq:fluctuation-weight` without the Jacobian is
`−½g⁻²⟨B, Δ^{(n)}B⟩` plus the terms of `𝐏^{(n)}` with the factor `g⁻²`. This is a polynomial identity in the
pairings, for a symmetric `Δ₁`.
* `fluct_weight_algebra`. -/

namespace CoreLean
namespace RemainderLocal

/-- **The algebra of `eq:fluctuation-weight`**: for a bilinear pairing `pr`, linear maps `H` (the lift `H₁`), `Γ`
(`Δ₁`) with `pr (H x) (Γ (H b))` symmetric for `x = c, e`, a current `J` with `pr (H b) J = 0`, and `d = c + e` (`ΛhD̃ = ΛhC̃^{(2)} +
ΛhD̃₃`), with `𝔟 = b − d`:
`−g⁻²[pr(H𝔟)J + ½pr(H𝔟)(ΓH𝔟) + W + 𝒢] = −½g⁻²[pr(Hb)(ΓHb) − 2pr(Hc)J + G₂]
  + g⁻²[pr(He)J + pr(Hb)(ΓHd) − ½pr(Hd)(ΓHd)] − g⁻²[W + (𝒢 − ½G₂)]`. -/
theorem fluct_weight_algebra {M F : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup F] [Module ℂ F]
    (pr : F →ₗ[ℂ] F →ₗ[ℂ] ℂ) (H : M →ₗ[ℂ] F) (Γ : F →ₗ[ℂ] F) (J : F) (b c e : M) (W 𝒢 G₂ : ℂ) (ginv : ℂ)
    (h1 : pr (H c) (Γ (H b)) = pr (H b) (Γ (H c))) (h2 : pr (H e) (Γ (H b)) = pr (H b) (Γ (H e)))
    (hzero : pr (H b) J = 0) :
    -ginv * (pr (H (b - (c + e))) J + 1 / 2 * pr (H (b - (c + e))) (Γ (H (b - (c + e)))) + W + 𝒢) =
      -(1 / 2) * ginv * (pr (H b) (Γ (H b)) - 2 * pr (H c) J + G₂) +
        ginv * (pr (H e) J + pr (H b) (Γ (H (c + e))) - 1 / 2 * pr (H (c + e)) (Γ (H (c + e)))) -
        ginv * (W + (𝒢 - 1 / 2 * G₂)) := by
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [hzero]
  linear_combination (1 / 2 * ginv) * (h1 + h2)
