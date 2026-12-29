module

public import CoreLean.WilsonLoop.Core.StepWalksLargeResolvent
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The Neumann series of the resolvents of a step for large `x` — `lem:logarithm-walks`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`": with the family `(Γ_ι)` of `Γ^0 = Γ_S(𝐔, 0)` with the
constants `(C_U, 0, δ_U)` and the family `(Γ'_κ)` of `Γ^J = Γ_S(𝐔, 𝐉) - Γ^0` with the constants
`(B_J, 0, δ_I)`, for `x ≥ γ_r ≥ 1`,

* the products of the terms `-x^{-1}Γ_ι` along the chains of linked indices, multiplied by `x^{-1}`,
  form a family `𝒜(x)` with the constants `(2x^{-2}C_U, 0, δ_U/2)`, an expansion of
  `x^{-1}((I + x^{-1}Γ^0)^{-1} - I) = (x + Γ^0)^{-1} - x^{-1}1_S`;
* with the family of the identity multiplied by `x^{-1}` it is a family `ℱ^0(x)` of
  `(x + Γ^0)^{-1}` with the constants `(x^{-1}(1 + 2C_U), 0, δ_U/2)`;
* the products of the terms `-Γ'_κ` with those of `ℱ^0(x)` form a family with the constants
  `(x^{-1}θ_J, 0, δ_I/2)`, `θ_J = c₁(¼, δ_I)N''B_J(1 + 2C_U)`, an expansion of
  `-Γ^J(x + Γ^0)^{-1}`, and their products along the chains a family `𝒲(x)` of
  `(I + Γ^J(x + Γ^0)^{-1})^{-1} - I` with the constants `(2x^{-1}θ_J, 0, δ_I/4)`;
* the products of the terms of `ℱ^0(x)` and `𝒲(x)` form a family `ℬ(x)`, and `𝒜(x) ∪ ℬ(x)` is a
  family of `(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S` with the constants `(x^{-2}C'_{log}, 0, δ_I/8)`,
  `C'_{log} = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ_J`.

## Main definitions

* `shiftedZeroFamily`, `resolventZeroFamily`, `shiftedNeumannFamily`: the families `𝒜(x)`,
  `ℱ^0(x)` and `𝒜(x) ∪ ℬ(x)`, depending on the parameter `x`, with index sets and walks which do
  not depend on `x`.

## Main statements

* `IsDataFamilyOn.comp`, `IsDataFamilyOn.isExpansion_comp`, `IsDataFamilyOn.chains`,
  `IsDataFamilyOn.exists_isExpansion_chains`: the products (`lem:walk-expansion-product`(i)) and
  the products along chains (`lem:walk-expansion-product`(ii)) of families on the data on `S`,
  and their expansions.
* `isDataFamilyOn_shiftedZeroFamily`, `exists_isExpansion_shiftedZeroFamily`: `𝒜(x)`.
* `isDataFamilyOn_resolventZeroFamily`, `exists_isCornerInverse_resolventZeroFamily`: `ℱ^0(x)` is
  a family of `(x + Γ^0)^{-1}`.
* `isShiftedResolventWalksOn_shiftedNeumannFamily`: `𝒜(x) ∪ ℬ(x)` is a family of the resolvents
  less `x^{-1}1_S` on `[γ_r, ∞)` (`IsShiftedResolventWalksOn`).

## References

* Core, `lem:walk-expansion-product`, `lem:unit-form-walks`(i), `lem:unit-second-entry`(ii),
  `lem:square-root-walks`, `lem:logarithm-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw rM : ℝ}

local notation "𝕋" => retainedBaseReblock (oldSeq S n) mw hmw hC

/-- The data on the bonds of the step. -/
local notation "𝔻" => LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ

/-! ### Products and products along chains of families on the data on `S` -/

/-- The condition `4|p'| log L ≤ δ R M` of `lem:walk-expansion-product`(i) for `p' = 0`. -/
theorem four_mul_abs_zero_mul_log_le (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) :
    4 * |((0 : ℤ) : ℝ)| * Real.log L ≤ δ * (M : ℝ) := by
  rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]
  positivity

section Operations

variable {F F' : DataFamily hD RW N}

/-- **`lem:walk-expansion-product`(i) for families on the data on `S`**: the products of the terms
of two families with the constants `(B, 0, δ)`, `(B', 0, δ)` for the linked pairs of indices form
one with the constants `(c₁(¼, δ)N''BB', 0, δ/2)`, if `RM ≥ r₁(¼, δ)` and the walks are
separated. -/
theorem IsDataFamilyOn.comp (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {B B' δ : ℝ}
    (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (h' : IsDataFamilyOn hG Sb 𝔔 B' δ F') (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 4) δ ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ)) :
    IsDataFamilyOn hG Sb 𝔔 (((𝕋).toContSeq).c1 (1 / 4) δ * countN2 (𝕋).L RW * B * B') (δ / 2)
      (F.comp (((𝕋).toContSeq).c1 (1 / 4) δ) F') where
  isFamily := by
    have := h.isFamily.comp hsep h'.isFamily (dataKind_isBlockSeminorm _).toIsBlockNorm
      (dataKind_isBlockSeminorm _).toIsBlockNorm hδ hr1
      (four_mul_abs_zero_mul_log_le _ hδ.le _)
    simpa only [Int.natAbs_zero, pow_zero, mul_one, add_zero] using this
  mapsToOn := h.mapsToOn.comp h'.mapsToOn
  isCompressedBy := h.isCompressedBy.comp h'.isCompressedBy

/-- **`lem:walk-expansion-product`(i), the expansion, for families on the data on `S`**: where two
families as in `IsDataFamilyOn.comp` are expansions of `K` and `K'` at a quadruple admissible on
the torus, their products are an expansion of `KK'` there. -/
theorem IsDataFamilyOn.isExpansion_comp (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R)
    {B B' δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (h' : IsDataFamilyOn hG Sb 𝔔 B' δ F')
    (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 4) δ ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ)) {Φ : Quad (𝕋) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    {K K' : (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ)}
    (e : F.IsExpansion Φ K) (e' : F'.IsExpansion Φ K') (c : ℝ) :
    (F.comp c F').IsExpansion Φ (K * K') :=
  have hκ := (dataKind_isBlockSeminorm (N := N) (𝕋)).toIsBlockNorm
  WalkTermFamily.IsExpansion.comp hsep h.isFamily h'.isFamily hκ hκ hκ hδ hr1
    (four_mul_abs_zero_mul_log_le _ hδ.le _) hΦ e e' c

/-- **`lem:walk-expansion-product`(ii) for families on the data on `S`**: the products of the
terms of a family with the constants `(θ, 0, δ)` along the chains of linked indices form one with
the constants `(2θ, 0, δ/2)`, if `c₁(½, δ/2)N''θ ≤ ½`, `RM ≥ r₁(½, δ/2)` and the walks are
separated. -/
theorem IsDataFamilyOn.chains (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {θ δ : ℝ}
    (h : IsDataFamilyOn hG Sb 𝔔 θ δ F) (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δ / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δ / 2) * countN2 (𝕋).L RW * θ ≤ 1 / 2) :
    IsDataFamilyOn hG Sb 𝔔 (2 * θ) (δ / 2) (F.chains (((𝕋).toContSeq).c1 (1 / 2) (δ / 2))) where
  isFamily := h.isFamily.chains (dataKind_isBlockSeminorm _).toIsBlockNorm hδ hr1 hsep hsmall
  mapsToOn := h.mapsToOn.chains
  isCompressedBy := h.isCompressedBy.chains

/-- **`lem:walk-expansion-product`(ii), the expansion, for families on the data on `S`**: where a
family as in `IsDataFamilyOn.chains` is an expansion of `K` at a quadruple admissible on the torus,
`1 - K` has an inverse `J` and the products along the chains are an expansion of `J - 1` there. -/
theorem IsDataFamilyOn.exists_isExpansion_chains (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R)
    {θ δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔 θ δ F) (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δ / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δ / 2) * countN2 (𝕋).L RW * θ ≤ 1 / 2)
    {Φ : Quad (𝕋) N} (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    {K : (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ)}
    (e : F.IsExpansion Φ K) (c : ℝ) :
    ∃ J, (1 - K) * J = 1 ∧ J * (1 - K) = 1 ∧ (F.chains c).IsExpansion Φ (J - 1) :=
  WalkTermFamily.IsExpansion.chains h.isFamily (dataKind_isBlockSeminorm _).toIsBlockNorm hδ hr1
    hsep hsmall hΦ e c

end Operations

/-! ### The families of the Neumann series -/

section Families

variable (F₀ F₁ : DataFamily hD RW N)

/-- **The family `𝒜(x)`** (Core, the proof of `lem:logarithm-walks`, "Large `x`"): the products
of the terms `-x^{-1}Γ_ι` of a family `F₀` along the chains of linked indices, with the numbers
`c^{n-1}`, multiplied by `x^{-1}`; for the family of `Γ^0` and `c = c₁(½, ½δ_U)`, an expansion of
`x^{-1}((I + x^{-1}Γ^0)^{-1} - I)` (`exists_isExpansion_shiftedZeroFamily`). -/
def shiftedZeroFamily (c : ℝ) : DataParamFamily hD RW N :=
  (((ParamWalkTermFamily.const F₀).smul fun x : ℝ ↦ -(x : ℂ)⁻¹).chains c).smul fun x : ℝ ↦ (x : ℂ)⁻¹

/-- **The family `ℱ^0(x)` of `(x + Γ^0)^{-1}`** (Core, the proof of `lem:square-root-walks`,
"Large `x`"): the union of the family of the identity multiplied by `x^{-1}` and `𝒜(x)`. -/
def resolventZeroFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (c : ℝ) :
    DataParamFamily hD RW N :=
  ((ParamWalkTermFamily.const (unitStepFamily hD RW Sb)).smul fun x : ℝ ↦ (x : ℂ)⁻¹).union
    (shiftedZeroFamily F₀ c)

/-- **The family `𝒜(x) ∪ ℬ(x)` of `(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"): `ℬ(x)` is the family of the products of the terms of `ℱ^0(x)`
and of the products along the chains of the products of the terms `-Γ'_κ` of `F₁` and of
`ℱ^0(x)`, with the numbers `c₀, …, c₃` of the four applications of
`lem:walk-expansion-product`. -/
def shiftedNeumannFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (c₀ c₁ c₂ c₃ : ℝ) :
    DataParamFamily hD RW N :=
  (shiftedZeroFamily F₀ c₀).union ((resolventZeroFamily F₀ Sb c₀).comp c₃
    ((((ParamWalkTermFamily.const F₁).smul fun _ : ℝ ↦ (-1 : ℂ)).comp c₁
      (resolventZeroFamily F₀ Sb c₀)).chains c₂))

omit [NeZero N] in
/-- `𝒜(x)` at `x`. -/
theorem eval_shiftedZeroFamily (c x : ℝ) :
    (shiftedZeroFamily F₀ c).eval x = ((F₀.smul (-(x : ℂ)⁻¹)).chains c).smul (x : ℂ)⁻¹ :=
  rfl

omit [NeZero N] in
/-- `ℱ^0(x)` at `x`. -/
theorem eval_resolventZeroFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (c x : ℝ) :
    (resolventZeroFamily F₀ Sb c).eval x =
      ((unitStepFamily hD RW Sb).smul (x : ℂ)⁻¹).union ((shiftedZeroFamily F₀ c).eval x) :=
  rfl

omit [NeZero N] in
/-- `𝒜(x) ∪ ℬ(x)` at `x`. -/
theorem eval_shiftedNeumannFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (c₀ c₁ c₂ c₃ x : ℝ) :
    (shiftedNeumannFamily F₀ F₁ Sb c₀ c₁ c₂ c₃).eval x =
      ((shiftedZeroFamily F₀ c₀).eval x).union (((resolventZeroFamily F₀ Sb c₀).eval x).comp c₃
        (((F₁.smul (-1)).comp c₁ ((resolventZeroFamily F₀ Sb c₀).eval x)).chains c₂)) :=
  rfl

end Families

/-! ### Continuity and `lem:second-entry`(i) -/

section Continuity

variable {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) (F₀ F₁ : DataFamily hD RW N)
include hs

omit [NeZero N] in
theorem continuousOn_shiftedZeroFamily_term (c : ℝ) :
    ∀ ι Φ, ContinuousOn (fun x ↦ (shiftedZeroFamily F₀ c).term x ι Φ) s :=
  have hinv : ContinuousOn (fun x : ℝ ↦ (x : ℂ)⁻¹) s :=
    Complex.continuous_ofReal.continuousOn.inv₀ fun x hx ↦ Complex.ofReal_ne_zero.2 (hs x hx)
  ParamWalkTermFamily.continuousOn_smul_term (w := fun x : ℝ ↦ (x : ℂ)⁻¹) hinv
    (ParamWalkTermFamily.continuousOn_chains_term (c := c)
      (F := (ParamWalkTermFamily.const F₀).smul fun x : ℝ ↦ -(x : ℂ)⁻¹)
      (ParamWalkTermFamily.continuousOn_smul_term (F := ParamWalkTermFamily.const F₀)
        (w := fun x : ℝ ↦ -(x : ℂ)⁻¹) hinv.neg fun _ _ ↦ continuousOn_const))

omit [NeZero N] in
theorem continuousOn_resolventZeroFamily_term (c : ℝ) :
    ∀ ι Φ, ContinuousOn (fun x ↦ (resolventZeroFamily F₀ Sb c).term x ι Φ) s :=
  ParamWalkTermFamily.continuousOn_union_term
    (F := (ParamWalkTermFamily.const (unitStepFamily hD RW Sb)).smul fun x : ℝ ↦ (x : ℂ)⁻¹)
    (ParamWalkTermFamily.continuousOn_smul_term
      (F := ParamWalkTermFamily.const (unitStepFamily hD RW Sb))
      (Complex.continuous_ofReal.continuousOn.inv₀ fun x hx ↦ Complex.ofReal_ne_zero.2 (hs x hx))
      fun _ _ ↦ continuousOn_const)
    (continuousOn_shiftedZeroFamily_term hs F₀ c)

omit [NeZero N] in
/-- **The terms of `𝒜(x) ∪ ℬ(x)` are continuous in `x`**, away from `0`. -/
theorem continuousOn_shiftedNeumannFamily_term (c₀ c₁ c₂ c₃ : ℝ) :
    ∀ ι Φ, ContinuousOn (fun x ↦ (shiftedNeumannFamily F₀ F₁ Sb c₀ c₁ c₂ c₃).term x ι Φ) s :=
  have hF0 := continuousOn_resolventZeroFamily_term (Sb := Sb) hs F₀ c₀
  ParamWalkTermFamily.continuousOn_union_term (F := shiftedZeroFamily F₀ c₀)
    (continuousOn_shiftedZeroFamily_term hs F₀ c₀)
    (ParamWalkTermFamily.continuousOn_comp_term (c := c₃)
      (F := resolventZeroFamily F₀ Sb c₀) hF0
      (ParamWalkTermFamily.continuousOn_chains_term (c := c₂)
        (ParamWalkTermFamily.continuousOn_comp_term (c := c₁)
          (F := (ParamWalkTermFamily.const F₁).smul fun _ : ℝ ↦ (-1 : ℂ))
          (F' := resolventZeroFamily F₀ Sb c₀)
          (ParamWalkTermFamily.continuousOn_smul_term (F := ParamWalkTermFamily.const F₁)
            (w := fun _ : ℝ ↦ (-1 : ℂ)) continuousOn_const fun _ _ ↦ continuousOn_const) hF0)))

end Continuity

omit [NeZero N] in
/-- **The terms of `𝒜(x) ∪ ℬ(x)` depend on the second entry only** (`lem:second-entry`(i)) if
those of `F₀` and `F₁` do. -/
theorem isPairFunction_shiftedNeumannFamily {F₀ F₁ : DataFamily hD RW N}
    (hF₀p : F₀.IsPairFunction G 𝔔) (hF₁p : F₁.IsPairFunction G 𝔔) (c₀ c₁ c₂ c₃ x : ℝ) :
    ((shiftedNeumannFamily F₀ F₁ Sb c₀ c₁ c₂ c₃).eval x).IsPairFunction G 𝔔 := by
  have hA : ((shiftedZeroFamily F₀ c₀).eval x).IsPairFunction G 𝔔 := (hF₀p.smul _).chains.smul _
  have hF0 : ((resolventZeroFamily F₀ Sb c₀).eval x).IsPairFunction G 𝔔 :=
    ((unitDataFamily_isPairFunction 𝔔).smul _).union hA
  exact hA.union (hF0.comp ((hF₁p.smul _).comp hF0).chains)

/-! ### The families `𝒜(x)` and `ℱ^0(x)` -/

/-- **The family `𝒜(x)`** (Core, the proof of `lem:logarithm-walks`, "Large `x`"): for `x > 0`
with `c₁(½, ½δ_U)N''x^{-1}C_U ≤ ½`, a family on the data on `S` with the constants
`(2x^{-2}C_U, 0, δ_U/2)`. -/
theorem isDataFamilyOn_shiftedZeroFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU x : ℝ}
    {F₀ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀) (hδU : 0 < δU)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * (x⁻¹ * CU) ≤ 1 / 2)
    (hx : 0 < x) :
    IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (2 * (x⁻¹ * CU))) (δU / 2)
      ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x) := by
  have hn : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h₁ := hF₀.smul hG (-(x : ℂ)⁻¹)
  rw [norm_neg, hn] at h₁
  have h₂ := (h₁.chains hG hsep hδU hr1 hsmall).smul hG (x : ℂ)⁻¹
  rwa [hn] at h₂

/-- **`𝒜(x)` is an expansion of `x^{-1}((I + x^{-1}K₀)^{-1} - I)`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"): at every quadruple admissible on the torus at which `F₀` is
an expansion of `K₀`, where `I + x^{-1}K₀` has an inverse `J`. -/
theorem exists_isExpansion_shiftedZeroFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU x : ℝ}
    {F₀ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀) (hδU : 0 < δU)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * (x⁻¹ * CU) ≤ 1 / 2)
    (hx : 0 < x) {Φ : Quad (𝕋) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    {K₀ : (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (𝕋) → Matrix (Fin N) (Fin N) ℂ)}
    (hK₀ : F₀.IsExpansion Φ K₀) :
    ∃ J, (1 + (x : ℂ)⁻¹ • K₀) * J = 1 ∧ J * (1 + (x : ℂ)⁻¹ • K₀) = 1 ∧
      ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
        ((x : ℂ)⁻¹ • (J - 1)) := by
  have hn : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h₁ := hF₀.smul hG (-(x : ℂ)⁻¹)
  rw [norm_neg, hn] at h₁
  obtain ⟨J, hJ, hJ', hexp⟩ :=
    h₁.exists_isExpansion_chains hG hsep hδU hr1 hsmall hΦ (hK₀.smul _) (((𝕋).toContSeq).c1 _ _)
  have hK : 1 - (-(x : ℂ)⁻¹) • K₀ = 1 + (x : ℂ)⁻¹ • K₀ := by rw [neg_smul, sub_neg_eq_add]
  exact ⟨J, hK ▸ hJ, hK ▸ hJ', hexp.smul _⟩

/-- **The family `ℱ^0(x)`** (Core, the proof of `lem:square-root-walks`, "Large `x`"): for
`x ≥ 1` with `c₁(½, ½δ_U)N''x^{-1}C_U ≤ ½`, a family on the data on `S` with the constants
`(x^{-1}(1 + 2C_U), 0, δ_U/2)`. -/
theorem isDataFamilyOn_resolventZeroFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU x : ℝ}
    {F₀ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀) (hδU : 0 < δU)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * (x⁻¹ * CU) ≤ 1 / 2)
    (hx : 1 ≤ x) :
    IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (1 + 2 * CU)) (δU / 2)
      ((resolventZeroFamily F₀ Sb (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x) := by
  have hx0 : 0 < x := by linarith
  have hn : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h := ((isDataFamilyOn_unitStepFamily hG (hD := hD) (RW := RW) (Sb := Sb) (𝔔 := 𝔔)
    (by positivity : (0 : ℝ) ≤ δU / 2)).smul hG (x : ℂ)⁻¹).union hG
    (isDataFamilyOn_shiftedZeroFamily hG hsep hF₀ hδU hr1 hsmall hx0)
  rw [hn, mul_one] at h
  refine h.mono_const hG ?_
  have hCU : 0 ≤ CU := hF₀.isFamily.majorant_nonneg
  have : x⁻¹ * CU ≤ CU := mul_le_of_le_one_left hCU (inv_le_one_of_one_le₀ hx)
  nlinarith [inv_nonneg.2 hx0.le]

/-- **`ℱ^0(x)` is an expansion of `(x + Γ^0)^{-1}`** (Core, the proof of `lem:square-root-walks`,
"Large `x`"): at every quadruple admissible on the torus at which `F₀` is an expansion of `Γ^0`,
`x1_S + Γ^0` has an inverse `Y` in the corner of `1_S` (`IsCornerInverse`), `ℱ^0(x)` is an
expansion of `Y` and `𝒜(x)` one of `Y - x^{-1}1_S`. -/
theorem exists_isCornerInverse_resolventZeroFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU x : ℝ}
    {F₀ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀) (hδU : 0 < δU)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * (x⁻¹ * CU) ≤ 1 / 2)
    (hx : 0 < x) {Φ : Quad (𝕋) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) {Γ0 : 𝔻 →L[ℂ] 𝔻}
    (hΓ0 : F₀.IsExpansion Φ Γ0) :
    ∃ Y : 𝔻 →L[ℂ] 𝔻, IsCornerInverse (restrS S n Sb) ((x : ℂ) • restrS S n Sb + Γ0) Y ∧
      ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
        (Y - (x : ℂ)⁻¹ • restrS S n Sb) ∧
      ((resolventZeroFamily F₀ Sb (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
        Y := by
  set R := restrS (N := N) S n Sb
  have hR : IsIdempotentElem R := restrS_isIdempotentElem S n Sb
  have hΓl : R * Γ0 = Γ0 := (hΓ0.comp_eq_of_isCompressedBy hF₀.isCompressedBy).1
  have hΓr : Γ0 * R = Γ0 := (hΓ0.comp_eq_of_isCompressedBy hF₀.isCompressedBy).2
  obtain ⟨J, hJ, hJ', hAe⟩ : ∃ J : 𝔻 →L[ℂ] 𝔻, (1 + (x : ℂ)⁻¹ • Γ0) * J = 1 ∧
      J * (1 + (x : ℂ)⁻¹ • Γ0) = 1 ∧
      ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
        ((x : ℂ)⁻¹ • (J - 1) : 𝔻 →L[ℂ] 𝔻) :=
    exists_isExpansion_shiftedZeroFamily hG hsep hF₀ hδU hr1 hsmall hx hΦ hΓ0
  -- `(x + Γ^0)^{-1} = x^{-1}1_S + x^{-1}(J - 1)`
  have hΓY : Γ0 * ((x : ℂ)⁻¹ • R) = (x : ℂ)⁻¹ • Γ0 := by
    change Γ0.comp ((x : ℂ)⁻¹ • R) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg _ hΓr
  have hJc : (1 + Γ0 * ((x : ℂ)⁻¹ • R)) * J = 1 := by rw [hΓY]; exact hJ
  have hJc' : J * (1 + Γ0 * ((x : ℂ)⁻¹ • R)) = 1 := by rw [hΓY]; exact hJ'
  have hY := (IsCornerInverse.smul_self hR (Complex.ofReal_ne_zero.2 hx.ne')).add hΓl hΓr hJc hJc'
  rw [smul_mul_assoc, IsCornerInverse.mul_sub_one_eq_sub_one_of_mul_eq hΓl hJc] at hY
  refine ⟨_, hY, ?_, ?_⟩
  · have e : ((x : ℂ)⁻¹ • (J - 1) : 𝔻 →L[ℂ] 𝔻) =
        (x : ℂ)⁻¹ • R + (x : ℂ)⁻¹ • (J - 1) - (x : ℂ)⁻¹ • R :=
      (add_sub_cancel_left _ _).symm
    exact e ▸ hAe
  · exact ((unitStepFamily_isExpansion (hD := hD) (RW := RW) Φ).smul (x : ℂ)⁻¹).union hAe

/-! ### The family of the resolvents less `x^{-1}` -/

/-- **The family of the resolvents less `x^{-1}1_S` for large `x`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"; with the family of the identity multiplied by `x^{-1}`, that
of `lem:square-root-walks`, `IsShiftedResolventWalksOn.unshift`): let `F₀` be a family on the
data on `S` with the constants `(C_U, 0, δ_U)` and `F₁` one with the constants `(B_J, 0, δ_I)`,
`δ_I ≤ δ_U/4`, whose terms depend on the second entry only and which at the quadruples as in
`thm:walks` are expansions of `Γ^0 = Γ_S(𝐔, 0)` and `Γ^J = Γ_S(𝐔, 𝐉) - Γ^0`.  If
`2c₁(½, ½δ_U)N''C_U ≤ γ_r`, `γ_r ≥ 1`, `θ ≥ c₁(¼, δ_I)N''B_J(1 + 2C_U)` with
`c₁(½, ¼δ_I)N''θ ≤ ½`, and `RM ≥ r₁(¼, ¼δ_I)`, then `𝒜(x) ∪ ℬ(x)` is a family of the resolvents
less `x^{-1}1_S` on `[γ_r, ∞)` with the constants `(x^{-2}C'_{log}, 0, δ_I/8)`,
`C'_{log} = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ`. -/
theorem isShiftedResolventWalksOn_shiftedNeumannFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU B₁ δI γr θ : ℝ}
    {F₀ F₁ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀)
    (hF₀p : F₀.IsPairFunction G 𝔔)
    (hexp₀ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      F₀.IsExpansion Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hF₁ : IsDataFamilyOn hG Sb 𝔔 B₁ δI F₁) (hF₁p : F₁.IsPairFunction G 𝔔)
    (hexp₁ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      F₁.IsExpansion Φ
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hδI : 0 < δI) (hδIU : δI ≤ δU / 4) (hγr : 1 ≤ γr)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 4) (δI / 4) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall₀ : 2 * ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * CU ≤ γr)
    (hθ : ((𝕋).toContSeq).c1 (1 / 4) δI * countN2 (𝕋).L RW * B₁ * (1 + 2 * CU) ≤ θ)
    (hsmall₁ : ((𝕋).toContSeq).c1 (1 / 2) (δI / 4) * countN2 (𝕋).L RW * θ ≤ 1 / 2) :
    IsShiftedResolventWalksOn hG Sb 𝔔 aw rM (Ici γr) (fun x ↦ (x : ℂ)⁻¹)
      (fun x ↦ (2 * CU + 2 * (1 + 2 * CU) * ((𝕋).toContSeq).c1 (1 / 4) (δI / 4) *
        countN2 (𝕋).L RW * θ) * (x ^ 2)⁻¹) (δI / 8)
      (shiftedNeumannFamily F₀ F₁ Sb (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))
        (((𝕋).toContSeq).c1 (1 / 4) δI) (((𝕋).toContSeq).c1 (1 / 2) (δI / 4))
        (((𝕋).toContSeq).c1 (1 / 4) (δI / 4))) := by
  set C := (𝕋).toContSeq
  set N'' := countN2 (𝕋).L RW
  set R := restrS (N := N) S n Sb
  have hδU : 0 < δU := by linarith
  have hCU : 0 ≤ CU := hF₀.isFamily.majorant_nonneg
  have hN : 0 ≤ N'' := by unfold N'' countN2; positivity
  have hc1 : ∀ α δ, 0 ≤ C.c1 α δ := summationC1_nonneg _
  have hB₁ : 0 ≤ B₁ := hF₁.isFamily.majorant_nonneg
  have hθ0 : 0 ≤ θ := le_trans (by have := hc1 (1 / 4) δI; positivity) hθ
  have hr : ∀ α δ, (1 / 4) * (δI / 4) ≤ α * δ → C.r1 α δ ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ) :=
    fun α δ h ↦ (C.r1_anti_of_mul_le (by positivity) h).trans hr1
  have hr1U : C.r1 (1 / 2) (δU / 2) ≤ _ := hr _ _ (by linarith)
  have hr1I : C.r1 (1 / 4) δI ≤ _ := hr _ _ (by linarith)
  have hr1W : C.r1 (1 / 2) (δI / 2 / 2) ≤ _ := hr _ _ (by linarith)
  have e4 : δI / 2 / 2 = δI / 4 := by ring
  have e8 : δI / 4 / 2 = δI / 8 := by ring
  -- the smallness of `𝒜(x)`, `ℱ^0(x)` with the rate `δ_I`, the products `-Γ'_κ ℱ^0(x)` and the
  -- smallness of their chains
  have H : ∀ x ∈ Ici γr, C.c1 (1 / 2) (δU / 2) * N'' * (x⁻¹ * CU) ≤ 1 / 2 ∧
      IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (1 + 2 * CU)) δI
        ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x) ∧
      IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * θ) (δI / 2)
        ((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)) ∧
      C.c1 (1 / 2) (δI / 2 / 2) * N'' * (x⁻¹ * θ) ≤ 1 / 2 := by
    intro x hx
    have hx1 : 1 ≤ x := hγr.trans hx
    have hx0 : 0 < x := by linarith
    have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have hxi0 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
    have hsmallx : C.c1 (1 / 2) (δU / 2) * N'' * (x⁻¹ * CU) ≤ 1 / 2 := by
      have h := hc1 (1 / 2) (δU / 2)
      have : C.c1 (1 / 2) (δU / 2) * N'' * CU * x⁻¹ ≤ C.c1 (1 / 2) (δU / 2) * N'' * CU * γr⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hx) (by positivity)
      have hγ : C.c1 (1 / 2) (δU / 2) * N'' * CU * γr⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hF0 := (isDataFamilyOn_resolventZeroFamily hG hsep hF₀ hδU hr1U hsmallx hx1).mono_rate hG
      (by linarith : δI ≤ δU / 2)
    refine ⟨hsmallx, hF0, ((hF₁.smul hG (-1)).comp hG hsep hF0 hδI hr1I).mono_const hG ?_, ?_⟩
    · rw [norm_neg, norm_one, one_mul]
      calc C.c1 (1 / 4) δI * N'' * B₁ * (x⁻¹ * (1 + 2 * CU))
          = x⁻¹ * (C.c1 (1 / 4) δI * N'' * B₁ * (1 + 2 * CU)) := by ring
        _ ≤ x⁻¹ * θ := mul_le_mul_of_nonneg_left hθ hxi0
    · rw [e4]
      have h := hc1 (1 / 2) (δI / 4)
      calc C.c1 (1 / 2) (δI / 4) * N'' * (x⁻¹ * θ) = x⁻¹ * (C.c1 (1 / 2) (δI / 4) * N'' * θ) := by
            ring
        _ ≤ 1 * (1 / 2) := mul_le_mul hxi hsmall₁ (by positivity) zero_le_one
        _ = 1 / 2 := one_mul _
  refine
    { isDataFamilyOn := fun x hx ↦ ?_
      isPairFunction := fun x _ ↦ isPairFunction_shiftedNeumannFamily hF₀p hF₁p _ _ _ _ x
      continuousOn := continuousOn_shiftedNeumannFamily_term
        (fun x hx ↦ (lt_of_lt_of_le (by linarith : (0 : ℝ) < γr) hx).ne') F₀ F₁ _ _ _ _
      isExpansion := fun x hx Φ hΦ σ hσ ↦ ?_ }
  all_goals
    obtain ⟨hsmallx, hF0, hP, hsmallW⟩ := H x hx
    have hx0 : 0 < x := by have : γr ≤ x := hx; linarith
    have hW := hP.chains hG hsep (by positivity) hr1W hsmallW
    rw [e4] at hW
  · -- the constants
    have hB := (hF0.mono_rate hG (by linarith : δI / 4 ≤ δI)).comp hG hsep hW (by positivity) hr1
    rw [e8] at hB
    rw [eval_shiftedNeumannFamily]
    refine (((isDataFamilyOn_shiftedZeroFamily hG hsep hF₀ hδU hr1U hsmallx hx0).mono_rate hG
      (by linarith)).union hG hB).mono_const hG (le_of_eq ?_)
    ring
  · -- the expansion: `(x + Γ^0)^{-1} = Y`
    have hadm := hΦ.admissible
    obtain ⟨Y, hY, hAe, hF0e⟩ := exists_isCornerInverse_resolventZeroFamily hG hsep hF₀ hδU hr1U
      hsmallx hx0 hadm (hexp₀ Φ hΦ σ hσ)
    -- `(I + Γ^J Y)^{-1} = J`
    have e1 := hexp₁ Φ hΦ σ hσ
    set ΓJ := GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb with hΓJ
    have hΓJl : R * ΓJ = ΓJ := (e1.comp_eq_of_isCompressedBy hF₁.isCompressedBy).1
    have hΓJr : ΓJ * R = ΓJ := (e1.comp_eq_of_isCompressedBy hF₁.isCompressedBy).2
    have hPe := (hF₁.smul hG (-1)).isExpansion_comp hG hsep hF0 hδI hr1I hadm (e1.smul (-1)) hF0e
      (C.c1 (1 / 4) δI)
    have hK : (1 - ((-1 : ℂ) • ΓJ) * Y : 𝔻 →L[ℂ] 𝔻) = 1 + ΓJ * Y := by
      rw [smul_mul_assoc, neg_one_smul, sub_neg_eq_add]
    obtain ⟨J, hJ, hJ', hWe⟩ : ∃ J : 𝔻 →L[ℂ] 𝔻, (1 + ΓJ * Y) * J = 1 ∧ J * (1 + ΓJ * Y) = 1 ∧
        ((((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)).chains
            (C.c1 (1 / 2) (δI / 4))).IsExpansion Φ (J - 1 : 𝔻 →L[ℂ] 𝔻)) := by
      obtain ⟨J, h₁, h₂, h₃⟩ := hP.exists_isExpansion_chains hG hsep (by positivity) hr1W
        hsmallW hadm hPe (C.c1 (1 / 2) (δI / 4))
      exact ⟨J, hK ▸ h₁, hK ▸ h₂, h₃⟩
    have hX := hY.add hΓJl hΓJr hJ hJ'
    rw [add_assoc, hΓJ, add_sub_cancel] at hX
    -- `𝒜(x) ∪ ℬ(x)` is an expansion of `Y + Y(J - 1) - x^{-1}1_S`
    have hBe : (((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x).comp
        (C.c1 (1 / 4) (δI / 4)) ((((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)).chains
            (C.c1 (1 / 2) (δI / 4))))).IsExpansion Φ (Y * (J - 1) : 𝔻 →L[ℂ] 𝔻) :=
      (hF0.mono_rate hG (by linarith : δI / 4 ≤ δI)).isExpansion_comp hG hsep hW (by positivity)
        hr1 hadm hF0e hWe _
    have e : Y - (x : ℂ)⁻¹ • R + Y * (J - 1) = Y + Y * (J - 1) - (x : ℂ)⁻¹ • R := by abel
    have hexpX : ((shiftedNeumannFamily F₀ F₁ Sb (C.c1 (1 / 2) (δU / 2)) (C.c1 (1 / 4) δI)
        (C.c1 (1 / 2) (δI / 4)) (C.c1 (1 / 4) (δI / 4))).eval x).IsExpansion Φ
          (Y + Y * (J - 1) - (x : ℂ)⁻¹ • R : 𝔻 →L[ℂ] 𝔻) :=
      e ▸ hAe.union hBe
    -- `Y + Y(J - 1)` maps the data with values in `𝔤^c` to such data
    have hTot := ((hF0.mono_rate hG (by linarith : δI / 4 ≤ δI)).comp hG hsep hW (by positivity)
      hr1)
    have hm1 := hexpX.mapsTo
      ((isDataFamilyOn_shiftedZeroFamily hG hsep hF₀ hδU hr1U hsmallx hx0).mapsToOn.union
        hTot.mapsToOn) hadm (isClosed_lieCData hG _)
    have hm2 := (unitStepFamily_isExpansion (hD := hD) (RW := RW) (Sb := Sb) Φ).mapsTo
      (unitDataFamily_mapsToOn hG 𝔔) hadm (isClosed_lieCData hG _)
    refine ⟨Y + Y * (J - 1), ContinuousLinearMap.IsInverseOn.of_isCornerInverse hX
      fun f hf ↦ ?_, hexpX⟩
    have hXf : (Y + Y * (J - 1)) f = (Y + Y * (J - 1) - (x : ℂ)⁻¹ • R) f + (x : ℂ)⁻¹ • R f := by
      rw [sub_apply, smul_apply, sub_add_cancel]
    rw [hXf]
    exact (lieCData hG _).add_mem (hm1 hf) ((lieCData hG _).smul_mem _ (hm2 hf))

end CoreLean.WilsonLoop
