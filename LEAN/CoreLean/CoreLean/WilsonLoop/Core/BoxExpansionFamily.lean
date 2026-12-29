module

public import CoreLean.WilsonLoop.Core.BoxExpansionNumbers
public import CoreLean.WilsonLoop.Core.BoxExponentFamily
public import CoreLean.WilsonLoop.Core.BoxHessianBackground
public import CoreLean.WilsonLoop.Core.BoxRemainderExtension
public import CoreLean.WilsonLoop.Core.BoxSecondOrder
public import CoreLean.WilsonLoop.Core.PairRadiusSmallness

/-!
# The expansion of the exponent of the box at outer fields with small plaquettes

"The extension" of Core `prop:box-denominator` applies "The exponent" at outer fields which satisfy
no test: the averages of the pairs of `𝔘^c_n(X; α_{0,n}, α_{1,n})`, with plaquettes of the order
`α_{0,n}`.  This file proves, in the regime of the proposition, that at every outer field `V` with
plaquettes at most `2 α_{0,n}` in `X` the exponent of the box is a holomorphic family in the outer
field `e^{iB'} V`, `‖B'‖_∞ < ε₁` (`Label.IsBoxExponentFamily`), and that its form of the second
order at `B' = 0` has the bounds of the real case.  The radius `ε₁ = D (α_{0,n} + α_{1,n})` may have
any factor `D` which depends on `M` only: for small couplings all conditions of `prop:free-data`
hold (`AdmissibleConstants.exists_pairRadius_bound`).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxExpansionFamily`: the family with the bounds of the form of the
  second order at `B' = 0`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsBoxExponentFamily.mono`: larger sizes and constants.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxBackgroundFamily.isBoxExpansionFamily`: the bounds, from
  those of the bracket of `lem:free-hessian` at `V^r_Λ(V)`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_box_expansionFamily`: the family exists
  in the regime of `prop:box-denominator`.

## Implementation notes

* The numbers `BoxExpansionNumbers` are used with the size `α = A M⁷ ε₁` of the base, where the
  real case has `A M⁶ ε_n`: the exponent of the moved background is at most `1602 B₈ M⁷ ε₁`.
* `B' = 0` is the only real point at which the bound below is needed: at the other `B'` it follows
  from Schwarz's lemma.

## References

* Core, `prop:box-denominator` ("The exponent", "The extension"), `prop:free-data`,
  `lem:free-hessian`, `def:pair-space`, `def:parameters`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational GaugeGroup

/-- The splitting holds with a larger size of the base and a larger constant of the gradient. -/
theorem IsExponentSplitting.mono {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Φ Ψ : (ι → E) → ℂ} {r α α' C_G C_G' C κ : ℝ}
    (h : IsExponentSplitting Φ Ψ r α C_G C κ) (hα : α ≤ α') (hC : C_G ≤ C_G') :
    IsExponentSplitting Φ Ψ r α' C_G' C κ :=
  have := h.size_nonneg
  have := h.left_nonneg.trans hC
  have := h.right_nonneg
  have := h.factor_nonneg
  { h with
    size_nonneg := h.size_nonneg.trans hα
    left_nonneg := h.left_nonneg.trans hC
    norm_fderiv_left_le := fun B hB b w ↦ (h.norm_fderiv_left_le B hB b w).trans (by gcongr)
    norm_fderiv_right_le := fun B hB b w ↦ (h.norm_fderiv_right_le B hB b w).trans (by gcongr) }

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {hG : G.LieInput}
  {V : GField G (C.cellNum n)}

/-- The family of the exponents has the bounds for a larger size and a larger constant. -/
theorem IsBoxExponentFamily.mono {ε₁ r α α' C_G C_G' C₀ κ : ℝ}
    {Φ Ψ : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
        (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ}
    (h : ℓ.IsBoxExponentFamily P X 𝔫 R s hG V ε₁ r α C_G C₀ κ Φ Ψ) (hα : α ≤ α')
    (hC : C_G ≤ C_G') : ℓ.IsBoxExponentFamily P X 𝔫 R s hG V ε₁ r α' C_G' C₀ κ Φ Ψ :=
  { h with isExponentSplitting := fun B' hB' ↦ (h.isExponentSplitting B' hB').mono hα hC }

variable (ℓ P X 𝔫 R s hG V) in
/-- **The expansion of the exponent of the box for complex outer fields** (Core
`prop:box-denominator`, "The extension"): a family of exponents (`Label.IsBoxExponentFamily`) whose
form `H₂ = Re D²(Φ - Ψ)(0)` at `B' = 0`, the outer field `V`, lies between `κ₂ ‖δ‖₂²` and
`C_H ‖δ‖₂²` on real fields, as in the real case (`Label.IsBoxExpansion`). -/
structure IsBoxExpansionFamily (ε₁ r α C_G C₀ κ κ₂ C_H : ℝ)
    (Φ Ψ : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
        (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ) : Prop
    extends ℓ.IsBoxExponentFamily P X 𝔫 R s hG V ε₁ r α C_G C₀ κ Φ Ψ where
  /-- `H₂(δ, δ) ≥ κ₂ ‖δ‖₂²` at `B' = 0`. -/
  le_secondOrderForm : ∀ δ, κ₂ * ∑ b, ‖δ b‖ ^ 2 ≤
    secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) (LieSpace.toLieC hG) δ
  /-- `H₂(δ, δ) ≤ C_H ‖δ‖₂²` at `B' = 0`. -/
  secondOrderForm_le : ∀ δ, secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) (LieSpace.toLieC hG) δ ≤
    C_H * ∑ b, ‖δ b‖ ^ 2

end Label

omit [CompactSpace G.carrier] in
/-- Near `0` the increment about the exponent `0` is the function itself on the free bonds. -/
theorem _root_.CoreLean.GaugeGroup.chartIncrement_base_zero_eventuallyEq {ι : Type*} [Finite ι]
    {hG : G.LieInput} {s : Finset ι} {Φ : (ι → Matrix (Fin N) (Fin N) ℂ) → ℂ} (h₀ : Φ 0 = 0) :
    chartIncrement hG s Φ 0 =ᶠ[nhds 0] fun B ↦ Φ (extendLieC hG s B) := by
  cases nonempty_fintype ι
  have hc : Filter.Tendsto (fun B : ↥s → lieCSubmodule hG ↦ ‖B‖) (nhds 0) (nhds 0) := by
    simpa using (continuous_norm (E := ↥s → lieCSubmodule hG)).tendsto 0
  filter_upwards [hc.eventually_lt_const (show (0 : ℝ) < 1 / 32 by norm_num)] with B hB
  rw [chartIncrement, h₀, sub_zero]
  refine congrArg Φ (funext fun i ↦ psi_zero_right ?_)
  linarith [norm_le_pi_norm (extendLieC hG s B) i, norm_extendLieC_le (s := s) B]

variable [NeZero N] {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {ε₁ β r r' ρ α α' Cg C₀ δ₂ : ℝ}
  {Br : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule 𝔫.cubeTest.hG) →
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule 𝔫.cubeTest.hG}
  {Φ Ψ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}

/-- **The bounds of the form of the second order of the family at `B' = 0`** (Core
`prop:box-denominator`, "The exponent"): there the exponent of the background is zero, so that the
increments are `Φ` and `Ψ` on the free bonds, and the bounds are those of the real case. -/
theorem CubeTestParams.IsBoxBackgroundFamily.isBoxExpansionFamily {m R₁ : ℕ}
    (H : 𝔫.cubeTest.IsBoxBackgroundFamily 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V ε₁ β Br)
    (hΦ : 𝔫.cubeTest.IsFreeDataAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) m R₁ (ℓ.boxBackgroundAt P X 𝔫 R s V) α r Cg Φ)
    (hΨ : 𝔫.cubeTest.IsFreeWeightedAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (1 - ℓ.boxActionWeight X) (ℓ.boxBackgroundAt P X 𝔫 R s V) α' r' C₀ δ₂ Ψ)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hMc : 𝔫.cubeTest.eMc ≤ C.eM₂)
    (hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc) (hε₁ : 0 < ε₁) (hεβ : ε₁ ≤ β) (hβ : β ≤ 1 / 32)
    (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 32) (hr : 9 * ρ + β ≤ r) (hr' : 9 * ρ + β ≤ r')
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hCg : 0 ≤ Cg) (hC₀ : 0 ≤ C₀) (hδ₂ : 0 ≤ δ₂)
    {αm C_G κ₂ C_Q C_H e : ℝ} (hαm : max α α' + β ≤ αm) (hCG : max Cg C₀ ≤ C_G)
    (hup : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace 𝔫.cubeTest.hG,
      ‖𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) m R₁
        (ℓ.boxBackgroundAt P X 𝔫 R s V) δ‖ ≤ C_Q * ∑ b, ‖δ b‖ ^ 2)
    (hlow : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace 𝔫.cubeTest.hG,
      (∀ b, δ b ≠ 0 → b ∈ ℓ.boxFreeBonds P X R) → (κ₂ + e) * ∑ b, ‖δ b‖ ^ 2 ≤
        (𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) m R₁
          (ℓ.boxBackgroundAt P X 𝔫 R s V) δ).re)
    (he : C₀ * (αm + ρ) * Real.exp (-(3 * δ₂ * (C.M * C.R n))) * #(ℓ.boxFreeBonds P X R) / ρ * N ≤
      e) (hH : C_Q + e ≤ C_H) :
    ∃ Φ' Ψ', ℓ.IsBoxExpansionFamily P X 𝔫 R s 𝔫.cubeTest.hG V ε₁ ρ αm (81 * C_G) (81 * C₀)
      (Real.exp (-(3 * δ₂ * (C.M * C.R n)))) κ₂ C_H Φ' Ψ' := by
  have hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V := by
    simpa only [vary_const_zero] using H.hasBoxBackground (fun _ ↦ ⟨0, G.zero_mem_lie⟩)
      fun _ ↦ by simpa using hε₁.le
  have hm := max_le_iff.1 (le_trans (le_add_of_nonneg_right (hε₁.le.trans hεβ)) hαm)
  have hC := max_le_iff.1 hCG
  have hb := (hΨ.isBoxBoundaryAction hX hMc hM₁ hV (by linarith) hα' hC₀ hδ₂).isBoxExpansion hV hΦ
    hρ₀ (by linarith) (by linarith) (hα.trans hm.1) hm.2 hm.1 hC₀ (Real.exp_pos _).le hCg hC.1 hup
    hlow he hH
  have hE : CubeTestParams.boxBackgroundExponent ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) 𝔫.cubeTest.hG Br 0 = 0 := by
    funext b
    rw [CubeTestParams.boxBackgroundExponent, H.apply_zero hε₁.le
      (by linarith [Real.log_two_gt_d9]), ← Prod.zero_eq_mk, map_zero]
    rfl
  have heq : (fun B ↦ chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Φ
        (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br 0) B -
      chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Ψ
        (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br 0) B) =ᶠ[nhds 0]
      fun B ↦ Φ (extendLieC 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) B) -
        Ψ (extendLieC 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) B) := by
    rw [hE]
    exact (chartIncrement_base_zero_eventuallyEq hΦ.zero).sub
      (chartIncrement_base_zero_eventuallyEq hΨ.zero)
  refine ⟨_, _, { (H.isBoxExponentFamily hΦ hΨ hX hMc hM₁ hε₁.le hεβ hβ hρ₀ hρ hr hr' hα hα' hCg hC₀
    hδ₂).mono hαm (mul_le_mul_of_nonneg_left hC.1 (by norm_num)) with
      le_secondOrderForm := fun δ ↦ (hb.le_secondOrderForm δ).trans_eq ?_
      secondOrderForm_le := fun δ ↦ le_of_eq_of_le ?_ (hb.secondOrderForm_le δ) }⟩
  · rw [secondOrderForm_apply, secondOrderForm_apply, heq.fderiv.fderiv_eq]
  · rw [secondOrderForm_apply, secondOrderForm_apply, heq.fderiv.fderiv_eq]

/-- **The conditions on the radius `ε₁` of the outer fields** (Core `prop:box-denominator`, "The
extension": "`B₈ M^{16} ε'`, `M⁵ R_n ε'` being small for small couplings"): those of
`prop:free-data` at `5 ε₁` and of the continuation of the background, the bound `κ` of
`lem:free-hessian`, the bound `ε₂` for the functions of the exponent, and those of the exponent of
the background and of the size of the base, in terms of the radius `q` of the polydisc. -/
structure BoxRadiusConditions (M R ε₁ c₉ B₈ κ ε₂ q A : ℝ) : Prop where
  /-- The first condition of `prop:free-data` at `5 ε₁`. -/
  pow_sixteen_le : B₈ * M ^ 16 * (5 * ε₁) ≤ c₉
  /-- The second condition of `prop:free-data` at `5 ε₁`. -/
  pow_five_le : M ^ 5 * R * (5 * ε₁) ≤ c₉
  /-- The background is continued to the outer fields of size `ε₁`. -/
  pow_seven_le : 512 * 801 * (B₈ * M ^ 7 * ε₁) ≤ 1
  /-- The condition of `lem:free-hessian`. -/
  pow_six_le : M ^ 6 * R * ε₁ ≤ κ
  /-- The functions of the exponent are holomorphic at the outer fields of size `ε₁`. -/
  le_radius : ε₁ ≤ ε₂
  /-- The exponent of the background takes at most half of the radius of the polydisc. -/
  exponent_le : 1602 * (B₈ * M ^ 7 * ε₁) ≤ q / 2
  /-- The size of the base is at most half of the radius of the polydisc. -/
  size_le : A * M ^ 7 * ε₁ ≤ q / 2

/-- One bound gives all conditions on the radius. -/
theorem BoxRadiusConditions.of_mul_le {M R ε₁ c₉ B₈ κ ε₂ q A : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hε₁ : 0 ≤ ε₁) (hB₈ : 1 ≤ B₈) (hA : 0 ≤ A) (hq : q ≤ 1)
    (h : (512 * 801 * B₈ + A) * M ^ 16 * (R * ε₁) ≤ min (min c₉ κ) (min ε₂ (q / 2))) :
    BoxRadiusConditions M R ε₁ c₉ B₈ κ ε₂ q A := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (le_min_iff.1 h).imp le_min_iff.1 le_min_iff.1
  have hsR {c : ℝ} (j : ℕ) (hc₀ : 0 ≤ c) (hc : c ≤ 512 * 801 * B₈ + A) (hj : j ≤ 16) :
      c * M ^ j * (R * ε₁) ≤ (512 * 801 * B₈ + A) * M ^ 16 * (R * ε₁) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hc (pow_le_pow_right₀ hM hj) (by positivity) (by positivity)) (by positivity)
  have hs {c : ℝ} (j : ℕ) (hc₀ : 0 ≤ c) (hc : c ≤ 512 * 801 * B₈ + A) (hj : j ≤ 16) :
      c * M ^ j * ε₁ ≤ (512 * 801 * B₈ + A) * M ^ 16 * (R * ε₁) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₁ hR) (by positivity)).trans
      (hsR j hc₀ hc hj)
  constructor
  · linarith [hs (c := 5 * B₈) 16 (by positivity) (by linarith) le_rfl]
  · linarith [hsR (c := 5) 5 (by norm_num) (by linarith) (by norm_num)]
  · linarith [hs (c := 512 * 801 * B₈) 7 (by positivity) (by linarith) (by norm_num)]
  · linarith [hsR (c := 1) 6 (by norm_num) (by linarith) (by norm_num)]
  · linarith [hs (c := 1) 0 (by norm_num) (by linarith) (by norm_num)]
  · linarith [hs (c := 1602 * B₈) 7 (by positivity) (by linarith) (by norm_num)]
  · linarith [hs (c := A) 7 hA (by linarith) (by norm_num)]

/-- **The expansion of the exponent of the box at outer fields with small plaquettes** (Core
`prop:box-denominator`, "The extension" with "The exponent"), in the regime of the proposition.  Let
`K` be numbers of `thm:minimiser` beyond some thresholds, `M_c` large in terms of `K`, and `c₉`,
`B₈` numbers of `prop:free-data`.  There are numbers `E`, chosen before `M`, `M₀` and the couplings,
such that for every function `D(M) ≥ 2 B₈ M⁶` the following holds for small couplings, with
`ε₁ = D(M) (α_{0,n} + α_{1,n})`.  At every outer field `V` with plaquettes at most `2 α_{0,n}` in
`X`, such as the averages of the real part of a pair of `𝔘^c_n(X; α_{0,n}, α_{1,n})`, the exponent
of the box has a holomorphic expansion for the outer fields `e^{iB'} V`, `‖B'‖_∞ < ε₁`
(`Label.IsBoxExpansionFamily`), with the size `α = E.A M⁷ ε₁` of the base and the numbers `E` in the
place of those of the real case (`eventually_exists_box_expansion`). -/
theorem MinimiserConstants.eventually_exists_box_expansionFamily {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ E : BoxExpansionNumbers, ∀ D : ℕ → ℝ,
        (∀ M : ℕ, 2 * B₈ * (M : ℝ) ^ 6 ≤ D M) →
        K.HoldsInBoxRegime hr hG eMc 0 0 fun S 𝔫 n ℓ P X R ↦
          ∀ V : GField G (S.cellNum n),
            S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (2 * S.α₀ n) V →
            ∃ Φ Ψ, ℓ.IsBoxExpansionFamily P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V
              (D S.M * (S.α₀ n + S.α₁ n)) E.r
              (E.A * (S.M : ℝ) ^ 7 * (D S.M * (S.α₀ n + S.α₁ n))) E.C_G E.C₀
              (Real.exp (-(3 * E.δ₂ * (S.M * S.R n)))) (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ E.C_H
              Φ Ψ := by
  -- The numbers: `M₀`, then the support `s`, then `K` and `c`, then `M_c`.
  obtain ⟨M₀, CQ, hCQ, Hq⟩ := exists_box_hessian_of_plaqSmallOn hL hr hG
  obtain ⟨s, hsM, Hs⟩ := SupportNumbers.exists_forall_isHessianComparisonNumbers hL hr hG M₀
  filter_upwards [eventually_isMinimalOrbit, eventually_holds s.thresholds] with K hK hs
  obtain ⟨c, hc⟩ := Hs K hK hs
  obtain ⟨κq, hκq, Hq⟩ := Hq s.m₁ s.R₁ (one_le_two.trans s.two_le_m₁) hsM K c
    (hc.mono fun _ h ↦ h.1)
  obtain ⟨ε₂, r₁, Cg, ϱ₁, hε₂, hr₁, hCg, HΦ⟩ := s.exists_isFreeDataAction hL hK hs
  have hR₂ : 4 * L ≤ s.R₂ := by
    have := s.collar_le_R₂
    have := Nat.mul_le_mul_left L (show 4 ≤ 20 + 5 * s.R₁ by omega)
    omega
  obtain ⟨ε₃, r₂, δ₂, Cb, ϱ₂, hε₃, hr₂, hδ₂, hCb, HΨ⟩ := hK.exists_isFreeWeightedAction hL
    s.variationalProblem hs.e₀_le hR₂ hs.R₀_le hs.a₀v_le s.aV1_pos s.B₃_pos
  filter_upwards [Hq, K.eventually_le_blockSize (L * K.R₂ * K.M₁),
    K.eventually_le_blockSize ⌈max ϱ₁ ϱ₂⌉₊] with eMc hq hMc hϱ c₉ B₈ hd
  have hϱ' : max ϱ₁ ϱ₂ ≤ ((27 * L ^ eMc : ℕ) : ℝ) :=
    (Nat.ceil_le.1 hϱ).trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by norm_num))
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hd.one_le
  have hB₃ : 0 < max s.B₃ K.B₃ := lt_max_of_lt_left s.B₃_pos
  let q₀ := min (min r₁ r₂) (1 / 32)
  have hq₀ : 0 < q₀ := lt_min (lt_min hr₁ hr₂) (by norm_num)
  let A := max s.B₃ K.B₃ + 1602 * B₈
  have hA : 0 < A := by positivity
  refine ⟨⟨q₀ / 18, A, 81 * max Cg Cb, 81 * Cb, δ₂, CQ + 1, by positivity, ?_, hA.le,
    by positivity, by gcongr; exact le_max_right _ _, hδ₂⟩, ?_⟩
  · linarith [min_le_right (min r₁ r₂) (1 / 32)]
  intro D hD M _ M₀' hM₀' a ha
  obtain rfl | hM := M.eq_zero_or_pos
  · exact ⟨1, one_pos, fun S _ _ _ _ _ _ hSM ↦ absurd hSM (pow_pos S.L_pos _).ne'⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- One bound for all conditions on `ε₁`, and one for the second derivative of the boundary action.
  let T := min (min c₉ κq) (min (min ε₂ ε₃) (q₀ / 2))
  have hT : 0 < T := lt_min (lt_min hd.pos hκq) (lt_min (lt_min hε₂ hε₃) (by positivity))
  have hDM : 0 ≤ D M := le_trans (by positivity) (hD M)
  let q : ℝ := Cb * (5 * (1600 * M) ^ 4) / (q₀ / 18) * N
  obtain ⟨γ₁, hγ₁, H₁⟩ := a.exists_pairRadius_bound L
    (D := (512 * 801 * B₈ + A) * (M : ℝ) ^ 16 * D M) (by positivity) hT
  obtain ⟨γ₂, hγ₂, H₂⟩ := a.exists_box_expansion_bound L hM (c := 0) (q := q) hδ₂ le_rfl
    (by positivity) one_pos (e₂ := (16 * (1600 * (M : ℝ)) ^ 5)⁻¹) (by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ 𝔫 n ℓ P X hSM hP hn hX R V hV
  have hS := hn.minimiserSetting
  have hSL : S.L = L := hS.L_eq
  have hZ := H₁ hn.isAdmissible hSL (hn.ref_le.trans (min_le_left _ _)) n ℓ.ord_le
  have hκe := (H₂ hn.isAdmissible hSL hSM hn.κs_le (hn.ref_le.trans (min_le_right _ _)) n
    ℓ.ord_le).2
  subst hSM hSL
  have hα₀ := S.α₀_pos n ℓ.ord_le
  have hα₁ := S.α₁_pos n ℓ.ord_le
  have hR : (1 : ℝ) ≤ S.R n := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  set ε₁ := D S.M * (S.α₀ n + S.α₁ n) with hε₁
  have hD₀ : 0 < D S.M := (by positivity : 0 < 2 * B₈ * (S.M : ℝ) ^ 6).trans_le (hD _)
  have hε₁₀ : 0 < ε₁ := by positivity
  have hεε₁ : B₈ * (S.M : ℝ) ^ 6 * (2 * S.α₀ n) ≤ ε₁ := by
    calc _ = 2 * B₈ * (S.M : ℝ) ^ 6 * S.α₀ n := by ring
      _ ≤ D S.M * (S.α₀ n + S.α₁ n) := by
        gcongr
        exacts [hD _, le_add_of_nonneg_right hα₁.le]
  have hB₈' := hd.one_le
  have hq32 : q₀ ≤ 1 / 32 := min_le_right _ _
  have hnum : BoxRadiusConditions S.M (S.R n) ε₁ c₉ B₈ κq (min ε₂ ε₃) q₀ A :=
      .of_mul_le hM' hR hε₁₀.le hB₈' hA.le (hq32.trans (by norm_num)) (by
      refine le_of_eq_of_le ?_ hZ
      rw [hε₁]
      ring)
  have hα₀ε : 2 * S.α₀ n ≤ 5 * ε₁ := by
    refine (le_trans ?_ hεε₁).trans (by linarith)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hB₈' (one_le_pow₀ hM'))
  have hself : V ∈ GField.extensions (S.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBox P.toOperationParams X)) V := fun _ _ ↦ rfl
  have hF := hd.property _ rfl hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    hX.isFreeDataRegion V V (2 * S.α₀ n) hself hV
    (le_trans (by gcongr) hnum.pow_sixteen_le) (le_trans (by gcongr) hnum.pow_five_le)
  have hMc₁ : K.R₂ * K.M₁ ≤ S.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  obtain ⟨Br, hBr⟩ := hd.exists_isBoxBackgroundFamily rfl hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 ℓ.ord_le
    hX.one_le hX.isFreeDataRegion hself hV hεε₁
    hnum.pow_sixteen_le hnum.pow_five_le hnum.pow_seven_le (LatticeSymm.ofSignedPerm R)
  have hW : S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) ε₁
      (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) := by
    have hbg := hBr.hasBoxBackground (fun _ ↦ ⟨0, G.zero_mem_lie⟩) fun _ ↦ by simpa using hε₁₀.le
    rw [vary_const_zero] at hbg
    rw [Label.boxBackgroundAt_def, hS.cubeTest_eq]
    exact fun p hp ↦ (hF.plaqSmallOn _ (CubeTestParams.boxBackground_spec hbg).1 p hp).trans hεε₁
  obtain ⟨hup, hlow⟩ := hq S.toCubeSystem rfl hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P X hX _ _ hW
    hnum.pow_six_le
  obtain ⟨Φ, hΦ⟩ := HΦ S.toCubeSystem rfl eMc hS.eMc_le_mT hMc ((le_max_left _ _).trans hϱ')
    hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _ hX.isFreeDataRegion _ _ hW
    (hnum.le_radius.trans (min_le_left _ _))
  obtain ⟨Ψ, hΨ⟩ := HΨ eMc hMc ((le_max_right _ _).trans hϱ') S.toCubeSystem rfl hS.eMc_le_mT
    hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ (CubeGrid.isUnion_unionSites X) _ ε₁ hε₁₀.le
    (hnum.le_radius.trans (min_le_right _ _)) hW (1 - ℓ.boxActionWeight X) fun p ↦ by
      have := Label.boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
      rw [Pi.sub_apply, Pi.one_apply, abs_le]
      constructor <;> linarith [this.1, this.2]
  rw [← hS.cubeTest_eq] at hΦ hΨ hBr
  rw [← hS.cubeTest_eq] at hup hlow
  have hcard : (#(ℓ.boxFreeBonds P X R) : ℝ) ≤ 5 * (1600 * S.M) ^ 4 := by
    exact_mod_cast hX.card_boxFreeBonds_le R
  have hεβ : ε₁ ≤ 1602 * (B₈ * (S.M : ℝ) ^ 7 * ε₁) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hε₁₀.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le hB₈' (one_le_pow₀ hM')))
  have hsize {B : ℝ} (hB : B ≤ max s.B₃ K.B₃) :
      B * ε₁ ≤ max s.B₃ K.B₃ * (S.M : ℝ) ^ 7 * ε₁ :=
    mul_le_mul_of_nonneg_right (hB.trans (le_mul_of_one_le_right hB₃.le (one_le_pow₀ hM'))) hε₁₀.le
  have hq₁ : q₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hq₂ : q₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hMc₂ : 𝔫.cubeTest.eMc ≤ S.eM₂ := by
    rw [hS.cubeTest_eq]
    exact hS.eMc_le_eM₂
  have hβ := hnum.exponent_le
  have hαm := hnum.size_le
  refine hBr.isBoxExpansionFamily hΦ hΨ hX hMc₂ hS.M₁_le hε₁₀ hεβ (by linarith) (by positivity)
    (by linarith) (by linarith) (by linarith) (mul_nonneg s.B₃_pos.le hε₁₀.le)
    (mul_nonneg K.B₃_pos.le hε₁₀.le) (zero_le_one.trans hCg) hCb hδ₂.le (C_Q := CQ)
    (e := (16 * (1600 * (S.M : ℝ)) ^ 5)⁻¹) ?_ le_rfl hup (fun δ hδ ↦ ?_) (le_trans ?_ hκe) ?_
  · refine (add_le_add_left (max_le (hsize (le_max_left _ _)) (hsize (le_max_right _ _))) _).trans
      (le_of_eq ?_)
    simp only [A]
    ring
  · refine le_trans (le_of_eq ?_) (hlow R δ fun b hb ↦ Label.mem_boxFreeBonds.1 (hδ b hb))
    congr 1
    field_simp
    norm_num
  · have h₁ : A * (S.M : ℝ) ^ 7 * ε₁ + q₀ / 18 ≤ 1 := by linarith
    calc _ ≤ Cb * 1 * Real.exp (-(3 * δ₂ * (S.M * S.R n))) * (5 * (1600 * S.M) ^ 4) /
            (q₀ / 18) * N := by gcongr
      _ = _ := by simp only [q]; ring
  · refine add_le_add_right (inv_le_one_of_one_le₀ ?_) _
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))

end CoreLean.WilsonLoop
