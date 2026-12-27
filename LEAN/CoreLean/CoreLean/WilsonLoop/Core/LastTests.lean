module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.Core.PreparatoryTests

/-!
# The tests of the box imply the last tests of the cascade — `prop:last-tests`

The operation of the order `n` on a small and old component `X` ends with the data `V^{(N)}`.  The
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves in `prop:last-tests` that, where the tests
`χ_{n,Λ} χ' χ_{h,1/2}` of the box and the test function `χ_n` of the label on the cubes of
`X ∩ Ω_n^{∼4}` do not vanish, the configuration `U^{(N)}_{n,X}` is defined and passes the last test
`χ^{(N)}_X` of the cascade.

## Main definitions

* `ParameterSystem.IsLastTestsSmall`: the conditions (K1)--(K5) and those of `prop:box-background`.
* `MinimiserConstants.IsLastTestsConstants`: `prop:last-tests` holds with given constants.

## Main statements

* `MinimiserConstants.eventually_exists_isLastTestsConstants`: `prop:last-tests`, without proof.

## Implementation notes

* **The fields.**  The proposition is stated for all data `W`, which stand for `V^{(N)}`; the box
  reads its field `V_n = W_n`.  The factor `Label.IsSmallOld.boxFactor` is `χ_{n,Λ} χ' χ_{h,1/2}`,
  and zero where the background `U^r_0` of the box is not defined.  Its tests are formed with the
  reference data `V_0`, the averages of `(U^r_0)^{u₀}` (`Label.boxReferenceData`), as in the Core.
  `Label.IsBoxTested` is the non-vanishing of `χ_{n,Λ}`, which the factor contains, and of `χ_n`.
* **The gauge of `V_0`.**  `χ_{h,1/2}` reads the data in the gauge in which they equal `V_0` on the
  tree `T^r_0`, and so depends on `u₀`.  The proposition needs `u₀`: with it `V_0` is within a
  constant times `M⁷ L^{-N} ε_n` of `1` on the bonds of the scale `h` (`eq:reference-averages`), so
  that the data `D_h`, which are `1` off `W_h^{∼1}`, are near `V^{(N)}`.  The averages of `U^r_0` in
  the axial gauge are within `M⁷ ε_n` only, without the factor `L^{-N}`.
* **The constants.**  The conditions of the Core contain `C_{14}`, `C'_3`, `C_p`, `C_c`, `C_s`,
  `B_3`, `c'_4`, `c_{10}` and the rates `¼ δ₂`, `δ₂`, `2 δ₂`.  Here they have one large constant
  `A`, one small constant `c` and one rate `δ`, which are claimed to exist: each condition of
  `IsLastTestsSmall` implies that of the Core for a large `A` and small `c` and `δ`.
* **The thresholds of neighbouring scales.**  The Core uses `ε_{i+1} ≤ (1 + β₀) ε_i` in the last
  part of its proof, where the corners of a plaquette lie in two regions of the cascade, and does
  not name it among the conditions.  It is `ε_succ_le` here, with the factor `2`, and holds for
  admissible systems (`AdmissibleConstants.exists_isLastTestsSmall`).

## References

* Core, `prop:last-tests`, `eq:last-tests-quantities`, `prop:box-background`, `eq:box-smallness`,
  `lem:last-tests-conditions`, `eq:a-star`, `def:cascade`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The conditions on the numbers -/

/-- **The conditions of `prop:last-tests` on the numbers** (Core) at the order `n`, with the old
order `h`, the depth `N` and the start depth `N₀` of the operation `P`: those of
`prop:box-background`, with the condition of its part (ii), and (K1)--(K5), each with a constant
`A`, a rate `δ` and a bound `c` in the place of the constants of the Core. -/
structure ParameterSystem.IsLastTestsSmall (S : ParameterSystem) (P : ROperationParams)
    (A δ c : ℝ) (n : ℕ) : Prop where
  /-- `R_n ≥ 7` and `eq:box-smallness`. -/
  isBoxSmall : S.IsBoxSmall c n
  /-- The condition of `prop:box-background`(ii): `A a_⋆ e^{-δ M₂ R_n} ≤ ε_n`. -/
  exp_R_le : A * P.aStar * Real.exp (-(δ * S.M₂ * S.R n)) ≤ S.ε n
  /-- (K1). -/
  K1 : A * ((S.M : ℝ) ^ 7 * S.ε n + P.δ' n) ≤ min P.aStar c
  /-- (K2). -/
  K2 : ∀ i, P.oldOrder n ≤ i → i ≤ n →
    A * (P.δ' n + (S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n) ≤ S.ε i
  /-- (K3). -/
  K3 : ∀ i, P.oldOrder n ≤ i → i ≤ n →
    A * P.aStar * Real.exp (-(δ * S.M * S.R (P.oldOrder n))) ≤ S.ε i
  /-- (K4). -/
  K4 : ∀ i, P.oldOrder n ≤ i → i < n → S.ε n ≤ (S.L : ℝ) ^ (n - i) * S.ε i
  /-- (K5), the condition on the block size `M`. -/
  K5_exp : A * (S.M : ℝ) ^ 6 * Real.exp (-(δ * S.M)) ≤ 1
  /-- (K5), the condition on the start depth. -/
  K5_startDepth : A * (S.M : ℝ) ^ 6 ≤ 4 ^ (P.startDepth S.toCubeSystem n - 1)
  /-- `ε_{i+1} ≤ 2 ε_i`. -/
  ε_succ_le : ∀ i, P.oldOrder n ≤ i → i < n → S.ε (i + 1) ≤ 2 * S.ε i

/-! ### The proposition -/

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **`prop:last-tests` holds with the constants `A`, `δ` and `c`** (Core), at the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}`, the number `c₉` of `prop:free-data` and the
constant `a_⋆`.  Let `S` be a system of parameters with `κ_s ≤ ¼` whose numbers satisfy
`IsLastTestsSmall`, let the tests use the mean transports, and let `X` be small and old.  At all
data `W = V^{(N)}` at which `χ_{n,Λ} χ' χ_{h,1/2}` and the test function `χ_n` of the label on the
cubes of `X ∩ Ω_n^{∼4}` do not vanish, `U^{(N)}_{n,X}` is defined and `χ^{(N)}_X = 1`.

The background of the box is formed with the smallness `s = c₉ M^{-10}` of `prop:box-general`, and
`R` is the signed permutation of the coordinates of the box. -/
def MinimiserConstants.IsLastTestsConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (c₉ aStar A δ c : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
  ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
    𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → S.IsLastTestsSmall P A δ c n →
  ∀ (R : SignedPerm (Fin 4)) (W : Data G S.toScales),
    hX.boxFactor hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) W ≠ 0 → ℓ.IsBoxTested P X 𝔫 (W n) →
    hX.IsStageRegular hL 𝔫 P.depth W ∧ hX.cascadeFunction hL 𝔫 P.depth W = 1

/-- **The tests of the box imply the last tests of the cascade** (Core, `prop:last-tests`): for a
compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds have
a rate `δ > 0` such that for every large block size `M_c = L^{eMc}` there is a bound `a₀ > 0` of
`a_⋆` (the Core's `a_∘`), and for all numbers of `prop:free-data` and `prop:box-general` a constant
`A ≥ 1`, and for every `a_⋆ ≤ a₀` a number `c > 0`, with which the proposition holds
(`IsLastTestsConstants`).

`sorry`: statement only.  The Core's proof compares `U^{(N)}_{n,X}` near the old region with the
minimiser `U_{h,1/2}` of the test and elsewhere with the background `U^r_0` of the box, by
`lem:two-minimisers`, on the supports of `lem:last-tests-supports`. -/
theorem MinimiserConstants.eventually_exists_isLastTestsConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ > (0 : ℝ), ∀ᶠ eMc in atTop, ∃ a₀ > (0 : ℝ),
      ∀ c₉ B₈ c₁₀ C₁₄ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
        K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → ∃ A ≥ (1 : ℝ),
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
        K.IsLastTestsConstants hr hG eMc c₉ aStar A δ c := by
  sorry

end CoreLean.WilsonLoop
