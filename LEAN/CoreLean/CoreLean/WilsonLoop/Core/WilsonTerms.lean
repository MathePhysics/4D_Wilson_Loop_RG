module

public import CoreLean.WilsonLoop.Core.BoxFluctuationAction
public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.LayerMatRows

/-!
# The Wilson terms of a treated component — the objects of `prop:wilson-terms`

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), in the form of its last
sentence: at a gauge field `V` of `T^{(n)}` with small plaquettes in the component `X` and at real
fields `B'`, `B_j`, `F` with the bounds of `lem:label-data-real`.  The number
`g_n^{-2}A(ζ_X, U^r_0)` of the box is not bounded uniformly in the coupling.  It cancels against the
action of the treated term in the inner region of `X`:

`g_n^{-2}A(ζ_X, U^r_0) - g_n^{-2}A(ζ, c^{(N)}_X) = -(2g_n²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|² + 𝓞_in`,
`|𝓞_in| ≤ η_W`,

where `U₀` is `c^{(N)}_X` at `0` in the place of `B'`, and `K` the part of the first order in `B'`
of the background field at the base `U₀`.  This file has the objects of the statement; the
proposition is `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms`, in
`Core/WilsonTermsExists.lean`.

## Main definitions

* `CoreLean.WilsonLoop.wilsonTermsBound`: the number `η_W`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFieldRows`: `B'` extended by zero to the bonds of the
  layers of the sequence of the last stage.

## Implementation notes

* **The second identity**, `eq:wilson-terms-split`, has the same `𝓞_in`
  (`CoreLean.WilsonLoop.Label.IsSmallOld.wilsonTerms_split`).
* **The fields of the term**, where `c^{(N)}_X` is `U''_{n,X}` and `ε` is `ε_n`, are the case
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms_of_boxFactor_ne_zero`, in
  `Core/WilsonTermsOfTerm.lean`, with both identities.
* **The limit** `η_W → 0` as `γ → 0` is
  `CoreLean.WilsonLoop.AdmissibleConstants.exists_wilsonTermsBound_le`, in
  `Core/WilsonTermsSmall.lean`.
* **The base.**  `U₀` is a configuration on `X`.  The background field is formed at a configuration
  of the lattice, and the statement holds for every continuation of `U₀`.

## References

* Core, `prop:wilson-terms`, `lem:two-minimisers`, `lem:label-data-real`, `def:label-data`,
  `def:box-pair`, `thm:background-field`, `thm:support`, `eq:box-general-smallness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- **The number `η_W`** (Core, `prop:wilson-terms`), for the constants `C₀` and `c`, the coupling
`g` and the bound `ε` of the plaquettes: with `R = R_{h+1}`, `h = n - N` the old order,

`C₀(MR)⁴Nδ'_n³/(g²a_⋆) + C₀(LMR)⁴N M⁷ε(δ'_n + M⁷ε)/(g²L^{2N}) + C₀(MR)⁴N M⁶ε δ'_n²/g²`
`+ C₀(MR)⁴N a_⋆/(g² e^{cMR_n})`. -/
def wilsonTermsBound (C : CubeSystem) (P : ROperationParams) (n : ℕ) (C₀ c g ε : ℝ) : ℝ :=
  C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * P.δ' n ^ 3 / (g ^ 2 * P.aStar) +
  C₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 7 * ε) *
    (P.δ' n + (C.M : ℝ) ^ 7 * ε) / (g ^ 2 * (C.L : ℝ) ^ (2 * P.depth)) +
  C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 6 * ε) * P.δ' n ^ 2 / g ^ 2 +
  C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * P.aStar /
    (g ^ 2 * Real.exp (c * (C.M * C.R n)))

open scoped Classical in
/-- **The field `B'` on `𝐁_0` extended by zero** to the other bonds of the layers of the sequence
`{Ω^X_i}` of the last stage (Core, `prop:wilson-terms`), as upstream's rows. -/
def Label.IsSmallOld.boxFieldRows [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) :
    LBond (hX.stageLocalSeq hL 𝔫 P.depth).toSeqDom → Matrix (Fin N) (Fin N) ℂ :=
  (hX.stageLocalSeq hL 𝔫 P.depth).matRows fun i b ↦
    if ∃ hi, b ∈ hX.boxBonds hL i hi then B' i b else 0

end CoreLean.WilsonLoop
