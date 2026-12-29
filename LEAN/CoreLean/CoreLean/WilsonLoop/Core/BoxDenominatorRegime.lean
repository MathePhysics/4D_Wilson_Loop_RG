module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.BoxHessianBackground
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.MinimiserRegime

/-!
# The regime of `prop:box-denominator`

"Let the constants of the construction be chosen and the system of parameters be admissible, and let
`V_n` be as in `prop:box-background`" (Core, `prop:box-denominator`): the order in which the
constants are chosen, and what `prop:box-background` and `lem:free-hessian` give for these fields.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.HoldsInDenominatorRegime`: a property holds for all
  admissible systems and fields of the proposition.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxDenominatorConstants`: the numbers of
  `prop:box-denominator`.

## Main statements

* `MinimiserConstants.exists_box_hessian`: the bounds of the second derivative at the background
  `V^r_Λ`, `|𝖰(δ)| ≤ C ‖δ‖₂²` and `Re 𝖰(δ) ≥ 3 (16 ℓ⁵)⁻¹ ‖δ‖₂²` with `ℓ = 1600 M`, in the regime of
  the proposition, on a given inner domain.
* `Label.DenominatorHyp.box_background_of_isBoxSmall` is `prop:box-background`(i) at the fields of
  the proposition, `Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall` its part on `V^r_Λ`.
* `CoreLean.WilsonLoop.Label.DenominatorHyp.hasBoxBackground_of_isBoxSmall` and
  `CoreLean.WilsonLoop.Label.DenominatorHyp.boxRemainder_glue_of_isBoxSmall` give the existence
  of `V^r_Λ` and dependence of `I^r_X` on the outer field alone under the size conditions of
  `prop:box-background`. The theorems `CoreLean.WilsonLoop.Label.DenominatorHyp.hasBoxBackground`
  and `CoreLean.WilsonLoop.Label.DenominatorHyp.boxRemainder_glue` give these results for
  sufficiently small reference couplings.

## Implementation notes

* **The constants.**  "The constants of the construction chosen and the system admissible" is
  read as: `M` at least a number which depends on the numbers of `thm:minimiser`, and the reference
  couplings at most a number `γ₀` which depends on `M`, on `M₀` and on the constants of the
  admissible system.  For `p₀ = 0` the proof of the Core asks in addition that `M₀ A₀` is large
  against `M`; `p₀ < 0` is not covered (`MinimiserConstants.HoldsInDenominatorRegime`).

## References

* Core, `prop:box-denominator`, `prop:box-background`, `lem:last-tests-conditions`,
  `lem:free-hessian`, `def:admissible`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DenominatorHyp

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {a : AdmissibleConstants} {γ₀ : ℝ}
  {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
  {V : GField G (S.cellNum n)} {c₉ B₈ c₁₀ C₁₄ : ℝ}
  (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V)
  (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)

include h hb

omit hb in
/-- The hypotheses of `prop:box-denominator` for a larger bound of the reference couplings. -/
theorem mono {γ₁ : ℝ} (hγ : γ₀ ≤ γ₁) : ℓ.DenominatorHyp K hr hG eMc a γ₁ S ĝ 𝔫 P X V :=
  { h with ref_le := h.ref_le.trans hγ }

/-- The size conditions of `prop:box-background` at the order of `prop:box-denominator`,
by Core `lem:last-tests-conditions` with the positive `c₁₀` of `prop:box-general`. -/
theorem isBoxSmall (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀) : S.IsBoxSmall c₁₀ n :=
  h.isAdmissible.box_smallness hb.pos (h.ref_le.trans hγ) ℓ.ord_le

/-- **`prop:box-background`(i) at the fields of `prop:box-denominator`** (Core), for the numbers `𝔫`
and every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in question: the
extension `V^e` of the outer field, with plaquettes at most `5 ε_n`, and the bounds of `V^r_Λ`. -/
theorem box_background_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n) :
    (∃ Ve ∈ GField.extensions (ℓ.treatedBoxBonds P X) V,
      S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (5 * S.ε n) Ve) ∧
    𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) V
      (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n) (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n)
      (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) := by
  have hS := h.minimiserSetting
  have hε := S.ε_pos n ℓ.ord_le
  have h1 := h.boxTestFactorAt_ne_zero
  have h2 := h.testProduct_ne_zero
  rw [boxTestFactorAt, h.κs_eq, h.ε_eq, ENNReal.toReal_ofReal hε.le, hS.cubeTest_eq] at h1
  rw [h.κs_eq, h.ε_eq, hS.cubeTest_eq] at h2
  rw [hS.cubeTest_eq]
  obtain ⟨⟨Ve, he, hVe, -⟩, H⟩ := box_background hr hG K eMc (hS.L_eq ▸ hS.R₂_mul_M₁_le) hb
    S.toCubeSystem hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X h.isSmallOld
    S.κs S.κs_pos h.κs_le hsmall.seven_le_R (S.ε n) hε hsmall.pow_sixteen_mul_ε_le
    hsmall.pow_five_mul_R_mul_ε_le V h1 h2
  exact ⟨⟨Ve, he, hVe⟩, H⟩

/-- **The conclusion of `prop:box-background`(i) at the fields of `prop:box-denominator`** (Core),
for the numbers `𝔫` and every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in
question. -/
theorem boxBackgroundProperty_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n) :
    𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) V
      (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n) (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n)
      (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) :=
  (h.box_background_of_isBoxSmall hb hsmall).2

/-- **`V^r_Λ` exists at the fields of `prop:box-denominator`** (Core, `prop:box-background`(i)), for
every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in question. -/
theorem hasBoxBackground_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n)
    (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      V :=
  (h.boxBackgroundProperty_of_isBoxSmall hb hsmall).hasBoxBackground_of_isFreeDataRegion
    h.isSmallOld.isFreeDataRegion _

/-- **`I^r_X` is a function of the outer field at the fields of `prop:box-denominator`** (Core),
given the size conditions of `prop:box-background` at this order. -/
theorem boxRemainder_glue_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n)
    (R : SignedPerm (Fin 4)) (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG (GField.glue _ v V) =
      ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V :=
  Label.boxRemainder_glue hG (h.hasBoxBackground_of_isBoxSmall hb hsmall R) v

/-- The background of `prop:box-background`(i) exists at the fields of `prop:box-denominator`
for reference couplings below the bound of Core `lem:last-tests-conditions`. -/
theorem hasBoxBackground (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀)
    (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      V :=
  h.hasBoxBackground_of_isBoxSmall hb (h.isBoxSmall hb hγ) R

/-- The remainder of `prop:box-denominator` depends only on the outer field for reference
couplings below the bound of Core `lem:last-tests-conditions`. -/
theorem boxRemainder_glue (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀)
    (R : SignedPerm (Fin 4)) (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG (GField.glue _ v V) =
      ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V :=
  h.boxRemainder_glue_of_isBoxSmall hb (h.isBoxSmall hb hγ) R v

end DenominatorHyp

end Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (eMc : ℕ)

/-- **A property `Φ` holds in the regime of `prop:box-denominator`** (Core: "let the constants of
the construction be chosen and the system of parameters be admissible, and let `V_n` be as in
`prop:box-background`"), at the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}`, a
lower bound `Mmin` of the block sizes `M`, and lower bounds `ρmin M` of `M₀ A₀`, which are read for
`p₀ = 0` only.  For every `M ≥ Mmin`, every `M₀ > 0` and all constants `a` of an admissible system
with `p₀ > 0`, or with `p₀ = 0` and `M₀ A₀ ≥ ρmin M`, there is `γ₀ > 0` such that for every
admissible system with the block size `M` and reference couplings at most `γ₀`, every small and old
`X` and every field `V_n` of the proposition (`Label.DenominatorHyp`), and every isometry `r`, `Φ`
holds.

What the regime leaves out or leaves free:

* `p₀ < 0` is not covered.  The cut-offs of the weight have the radius `M₀ ε_n`, and by
  `def:admissible` `M₀ ε_n/g_n` is of the order `M₀ A₀ (log ĝ_n⁻²)^{p₀}`.  For `p₀ < 0` it tends to
  zero with the coupling, so that the integral is not Gaussian, and `I^r_X`, which compares it with
  the Gaussian one, is not bounded.  The Core takes `p₀ ≥ 0` in
  `lem:last-tests-conditions`, and the proof here for `p₀ > 0` and `p₀ = 0` only.
* The depth and the width of the operation `P` are free: they enter through "`X` is small and old"
  only.  The Core has them from its choice of the constants.
* `L ≥ 28`, a standing assumption of the Core on the scale factor, is not assumed: `L` enters
  through the numbers `K`, at which `thm:minimiser` holds. -/
def HoldsInDenominatorRegime (Mmin : ℕ) (ρmin : ℕ → ℝ)
    (Φ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : GField G (S.cellNum n)) (_ : SignedPerm (Fin 4)), Prop) : Prop :=
  ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
    0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
        (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx)
        (V : GField G (S.cellNum n)), S.M = M → P.M₀ = M₀ →
        ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V → ∀ R : SignedPerm (Fin 4),
          Φ S 𝔫 n ℓ P X V R

variable {K hr hG eMc} in
/-- A property which follows from `Φ` at the fields of `prop:box-denominator` holds in the regime of
the proposition if `Φ` does. -/
theorem HoldsInDenominatorRegime.mono {Mmin : ℕ} {ρmin : ℕ → ℝ}
    {Φ Ψ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : GField G (S.cellNum n)) (_ : SignedPerm (Fin 4)), Prop}
    (h : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin Φ)
    (hΦ : ∀ ⦃a : AdmissibleConstants⦄ ⦃γ₀ : ℝ⦄ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄
      ⦃𝔫 : StageNumbers S.toCubeSystem G⦄ ⦃n : ℕ⦄ ⦃ℓ : Label S.toCubeSystem n⦄
      ⦃P : ROperationParams⦄ ⦃X : Finset (S.pi n ℓ.ord_le).Idx⦄ ⦃V : GField G (S.cellNum n)⦄,
      ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V → ∀ R : SignedPerm (Fin 4),
        Φ S 𝔫 n ℓ P X V R → Ψ S 𝔫 n ℓ P X V R) :
    K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin Ψ := fun M hM M₀ hM₀ a ha ↦
  let ⟨γ₀, hγ₀, h⟩ := h M hM M₀ hM₀ a ha
  ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P X V hSM hP hV R ↦ hΦ hV R (h S ĝ 𝔫 n ℓ P X V hSM hP hV R)⟩

/-- **The numbers of `prop:box-denominator`** (Core) at the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}` and the number `c₉` of `prop:free-data`: a bound `Cd` (the Core's
`C₁₄`), and `Mmin`, `ρmin`, such that in the regime of the proposition
(`MinimiserConstants.HoldsInDenominatorRegime`) `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵`
(`Label.BoxDenominatorProperty`).  `V^r_Λ` is formed with the small extensions of `prop:free-data`,
`s = c₉ M^{-10}`. -/
structure IsBoxDenominatorConstants (c₉ Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ) : Prop where
  /-- `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵` in the regime of the proposition. -/
  property : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
    ℓ.BoxDenominatorProperty P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V (Cd * (S.M : ℝ) ^ 5)

/-- **The Hessian of the box at the background `V^r_Λ`** (Core `prop:box-denominator`, the exponent:
`𝖰(δ) ≥ 𝖰₀(δ) - (16 ℓ⁵)⁻¹ ‖δ‖₂²`, `𝖰₀(δ) ≥ (4 ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`, and the bound above by the
test of Schur), in the regime of the proposition. Here `𝖰` is the bracket of `eq:data-expansion` at
`U^r_0 = U_{n,X}(V^r_Λ)` (`CubeTestParams.freeHessian`), and `δ` a real variation, for the bound
below on the bonds `Λ_X ∖ G_r`, extended by zero. The constant `CQ` of the bound above depends on
`L` and `G` only; the Core's `C_H = C_K + 2` is for `𝖰` with the boundary term.

The inner domain is given, with a block size `L^m` beyond a threshold `M₀` and a setback `R₁` at
which the comparison of `lem:free-hessian` holds with numbers `c`. So `𝖰` can be the bracket of the
expansion `lem:data-action`(iii) at the numbers of `thm:support`.

The plaquettes of `V^r_Λ` in `X` are at most `5 B₈ M⁶ ε_n` (`prop:box-background`(i)), so that
`exists_box_hessian_of_plaqSmallOn` asks for `M^{12} R_n ε_n` small, as the Core does; it is small
for small reference couplings (`lem:last-tests-conditions`). There is no lower bound of `M` or of
`M₀ A₀`. -/
theorem exists_box_hessian [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ (M₀ : ℕ) (CQ : ℝ), 1 ≤ CQ ∧ ∀ m R₁ : ℕ, 1 ≤ m → M₀ ≤ L ^ m →
      ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∀ c : FreeHessianNumbers,
      (∀ᶠ eMc in Filter.atTop, K.IsHessianComparisonNumbers hr hG eMc m R₁ c) →
      ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.HoldsInDenominatorRegime hr hG eMc 0 0 fun S 𝔫 n ℓ P X V R ↦
        (∀ δ : Fin 4 × Site (S.cellNum n) → GaugeGroup.LieSpace hG,
          ‖𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) m R₁
              (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) δ‖ ≤ CQ * ∑ b, ‖δ b‖ ^ 2) ∧
        ∀ δ : Fin 4 × Site (S.cellNum n) → GaugeGroup.LieSpace hG,
          (∀ b, δ b ≠ 0 → b ∈ ℓ.boxFreeBonds P X R) →
          3 * (16 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
            (𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) m R₁
              (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) δ).re := by
  obtain ⟨M₀, CQ, hCQ, H⟩ := exists_box_hessian_of_plaqSmallOn hL hr hG
  refine ⟨M₀, CQ, hCQ, fun m R₁ hm hM K hK c hc ↦ ?_⟩
  obtain ⟨κ, hκ, hH⟩ := H m R₁ hm hM K c hc
  filter_upwards [hH, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hH hMc
  intro c₉ B₈ hc M _ M₀' _ a _
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  refine ⟨min (a.boxCouplingBound L M c₁₀) (a.boxCouplingBound L M (κ / (5 * B₈ * (M : ℝ) ^ 7))),
    lt_min (a.boxCouplingBound_pos L M _) (a.boxCouplingBound_pos L M _), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM _ hV R
  have hS := hV.minimiserSetting
  have hSL : S.L = L := hS.L_eq
  subst hSM hSL
  have hM : 0 < (S.M : ℝ) := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have hs := (hV.isAdmissible.box_smallness (div_pos hκ (by positivity))
    (hV.ref_le.trans (min_le_right _ _)) ℓ.ord_le).pow_five_mul_R_mul_ε_le
  rw [le_div_iff₀ (by positivity)] at hs
  have hp := (hV.boxBackgroundProperty_of_isBoxSmall hb
    (hV.isBoxSmall hb (min_le_left _ _))).plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  rw [hS.cubeTest_eq]
  obtain ⟨hup, hlow⟩ := hH S.toCubeSystem rfl hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P X hV.isSmallOld
    _ _ hp (le_trans (le_of_eq (by ring)) hs)
  exact ⟨hup, fun δ hδ ↦ hlow R δ fun b hb ↦ Label.mem_boxFreeBonds.1 (hδ b hb)⟩

end MinimiserConstants

end CoreLean.WilsonLoop
