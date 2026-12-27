module

public import CoreLean.WilsonLoop.Core.BoxFluctuationAction
public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.LayerMatRows
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison

/-!
# The Wilson terms of a treated component — `prop:wilson-terms`

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), in the form of its last
sentence: at a gauge field `V` of `T^{(n)}` with small plaquettes in the component `X` and at real
fields `B'`, `B_j`, `F` with the bounds of `lem:label-data-real`.  The number
`g_n^{-2}A(ζ_X, U^r_0)` of the box is not bounded uniformly in the coupling.  It cancels against the
action of the treated term in the inner region of `X`:

`g_n^{-2}A(ζ_X, U^r_0) - g_n^{-2}A(ζ, c^{(N)}_X) = -(2g_n²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|² + 𝓞_in`,
`|𝓞_in| ≤ η_W`,

where `U₀` is `c^{(N)}_X` at `0` in the place of `B'`, and `K` the part of the first order in `B'`
of the background field at the base `U₀`.

## Main definitions

* `CoreLean.WilsonLoop.wilsonTermsBound`: the number `η_W`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFieldRows`: `B'` extended by zero to the bonds of the
  layers of the sequence of the last stage.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms`: the proposition at a general
  real field, without proof.

## Implementation notes

* **The second identity**, `eq:wilson-terms-split`, has the same `𝓞_in`
  (`CoreLean.WilsonLoop.Label.IsSmallOld.wilsonTerms_split`).
* **The fields of the term**, `V = V_n`, `ε = 5ε_n` and `F = V`, are the special case in which
  `c^{(N)}_X` is `U''_{n,X}`.  That case, and the limit `η_W → 0` as `γ → 0`, are not stated here.
* **The base.**  `U₀` is a configuration on `X`.  The background field is formed at a configuration
  of the lattice, and the statement holds for every continuation of `U₀`.
* **The parts of the proof** which are there: the count of the plaquettes
  (`Label.IsSmallOld.sum_boxShellActionWeight_mul_le`), the old region
  (`CubeTestParams.BoxLandauProperty.re_plaquetteActionOn_mem_Icc`) and the expansion at the base
  (`DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_le`).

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

variable [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The Wilson terms of a treated component** (Core, `prop:wilson-terms`, `eq:wilson-terms`, at a
gauge field `V` and real fields `B'`, `B_j`, `F`).  Let `K` and `Kd` be numbers of `thm:minimiser`
and `lem:support-moved-minimiser`, `c₉`, `B₈`, `c₁₀` numbers of `prop:free-data` and
`prop:box-general`, and `Q` numbers with which `lem:two-minimisers`(ii) holds at `K` and `Kd`.
There are `a₀ > 0` (the `a_∘` of `eq:a-star`), `δ > 0`, `C₀ ≥ 0` and `c > 0`, and for every
`a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0`, none of which depends on `M`, on the lattice, on
the label or on the fields, with the following property.  Let `X` be small and old, let `ε` satisfy
`eq:box-general-smallness` with `c₁₀'`, let the plaquettes of `V`
in `X` be at most `ε`, and let the fields have the bounds of `lem:label-data-real` (`IsRealFields`)
and a size of at most `c_X` (`labelDataSize`).  Then the data of the last stage at `B'` and at `0`
in the place of `B'` have values `W` and `W₀` in `G`, and every continuation `U₀` to the lattice of
the configuration `c^{(N)}_X` for `W₀` is with `W₀` a base of the background field on `X`, with the
radius `2C_da_⋆` and the bound `B₆`.  With the part `K` of the first order at this base for the rows
of `B'` (`DomainSeq.supportBackgroundDeriv`), `ζ = ζ_X(1 - ζ₁)` and `c^{(N)}_X` for `W`,

`|g_n^{-2}A(ζ_X, U^r_0) - g_n^{-2}A(ζ, c^{(N)}_X) + (2g_n²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²| ≤ η_W`.

* The condition `C₂₄M⁷ε ≤ c₁₄` of the Core follows from the bound `c_X` of the size, which contains
  `M⁷ε`, for `c_X` small.
* `lem:two-minimisers`(ii) is the hypothesis `MinimiserConstants.TwoMinimisersComparison`.  The
  theorem `MinimiserConstants.eventually_exists_twoMinimisersComparison` gives it for `K` and the
  block size beyond thresholds and for numbers `Kd` which it chooses, while they are given here.
* `r₁(½, ½ δ₂) ≤ 27 M_c`, with the rate `δ₂` of `Q`, is the condition of `lem:summation` on the
  block size of the sequences of the tests.  The Core meets it by its choice of `M_c` after `δ₂`
  (`eventually_summationR1_le_mul_pow`); the sums over the layers in step (5b) need it.
* `C₀` and `c` are chosen before `a_⋆`.
* For `g_n = 0` both sides are `0` in Lean.

`sorry`: statement only. -/
theorem HasSupportMovedMinimiser.exists_wilsonTerms (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ a₀ δ C₀ c : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W W₀ : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        W₀.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig
          (fun _ _ ↦ 0) F.toComplex ∧
        ∀ U₀ : GField G C.size,
          SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) U₀ =
            hX.realLabelConfig hL 𝔫 W₀ B P.depth →
          (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆ ∧
            |(𝔫.g n)⁻¹ ^ 2 * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxActionWeight X)
                  ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re -
                (𝔫.g n)⁻¹ ^ 2 * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxShellActionWeight P.toOperationParams X)
                  ((hX.realLabelConfig hL 𝔫 W B P.depth).extend 1).toConfig).re +
                (𝔫.g n)⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
                  ℓ.boxShellActionWeight P.toOperationParams X p * (C.spacing 0 ^ 2 *
                    hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig
                      ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
                        ((C.pi n ℓ.ord_le).unionSites X) W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆
                        (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) ^ 2| ≤
              wilsonTermsBound C P n C₀ c (𝔫.g n) ε := by
  sorry

end CoreLean.WilsonLoop
