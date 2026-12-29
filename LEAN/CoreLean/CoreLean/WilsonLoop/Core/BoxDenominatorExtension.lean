module

public import CoreLean.WilsonLoop.Core.BoxExtensionNumbers
public import CoreLean.WilsonLoop.Core.BoxRemainderChart
public import CoreLean.WilsonLoop.Core.PairExtension

/-!
# `prop:box-denominator` with its last clause

Core `prop:box-denominator`, "The extension": the function `I^r_X` of the outer field extends to a
holomorphic function on the averages of the pairs of `𝔘^c_n(X; α_{0,n}, α_{1,n})`, with the bound
`C₁₄ M⁵` and with `|Im I| ≤ π/3`.  At every average `V` of a gauge field with plaquettes of the
order `α_{0,n}` it extends in the chart `B ↦ e^{iB} V`, to a polydisc of the radius
`r₀ = θ(M) ε₁`, `ε₁ = D(M) (α_{0,n} + α_{1,n})`, and the averages of a pair are the fields
`e^{iB} V` with `‖B‖_∞ ≤ K α_{1,n} < r₀/8`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsBoxExpansionFamily.exists_isChartExtension_remainderOn`: the
  extension in the chart at `V`, with its bounds.
* `CoreLean.WilsonLoop.box_remainder_extension`: the extension to the averages of the pairs.
* `CoreLean.WilsonLoop.box_denominator_extension`: `prop:box-denominator` with its last clause: the
  bound of `box_denominator` and the extension hold with the same numbers.

## Implementation notes

* **The order of the constants.**  `θ(M)` is chosen after the numbers `E` of the expansion, in terms
  of `κ''` and of the number of the free bonds (`exists_formRatio`), and before `D(M)`.  Then `D(M)`
  is large in terms of `θ(M)`, `B₈ M⁶` and the constant `K` of the averages, and `γ₀` is last.

## References

* Core, `prop:box-denominator` ("The extension"), `def:pair-space`, `def:parameters`.
-/

@[expose] public section

open Finset Module Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace Label.IsBoxExpansionFamily

variable {S : ParameterSystem} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
  {R : SignedPerm (Fin 4)} {hG : G.LieInput} {V : GField G (S.cellNum n)}
  {E : BoxExpansionNumbers} {s c₉ B₈ cα Cσ rσ ε₁ θ κ₂ : ℝ}
  {Φ Ψ : (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
      (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ}
  (h : ℓ.IsBoxExpansionFamily P X 𝔫 R s hG V ε₁ E.r (E.A * (S.M : ℝ) ^ 7 * ε₁) E.C_G E.C₀
    (Real.exp (-(3 * E.δ₂ * (S.M * S.R n)))) κ₂ E.C_H Φ Ψ)
  (hnum : E.ExtensionConditions N (finrank ℝ (LieSpace hG)) Cσ rσ P.M₀ c₉ B₈ cα ε₁ S n
    #(ℓ.boxFreeBonds P X R))
include h hnum

/-- **The scales of the integral at the complex outer fields** (Core `prop:box-denominator`, "The
extension"), from the conditions on the numbers. -/
theorem isExponentCutoff {rG : ℝ} {L : ℕ} {K : MinimiserConstants G rG L} {hr : G.IsLogRadius rG}
    {eMc : ℕ} {a : AdmissibleConstants} {γ₀ : ℝ} {ĝ : ℕ → ℝ}
    (hS : Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n)
    (hσ : ∀ {b : ℝ}, b ≤ rσ → ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
      (∀ i, ‖LieSpace.val (B i)‖ ≤ 2 * b) →
        |∑ i, Real.log (haarDensity hG (B i) / haarDensityZero hG)| ≤
          Cσ * Fintype.card ↥(ℓ.boxFreeBonds P X R) * b ^ 2)
    {B' : S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG} (hB' : ‖B'‖ < ε₁) :
    IsExponentCutoff hG (Φ B') (Ψ B') E.r (E.A * (S.M : ℝ) ^ 7 * ε₁) E.C_G E.C₀
      (Real.exp (-(3 * E.δ₂ * (S.M * S.R n)))) 𝔫.κs (S.coupling n) (P.M₀ * S.ε n)
      (Cσ * Fintype.card ↥(ℓ.boxFreeBonds P X R) * (P.M₀ * S.ε n) ^ 2) := by
  have hc₀ : 0 < P.M₀ * S.ε n := mul_pos P.M₀_pos (S.ε_pos n ℓ.ord_le)
  have hc₁ : P.M₀ * S.ε n ≤ (1 + S.κs) * (P.M₀ * S.ε n) :=
    le_mul_of_one_le_left hc₀.le (by linarith [S.κs_pos])
  exact
    { h.isExponentSplitting B' hB' with
      right_le := E.C₀_mul_exp_le _ _
      size_add_radius_le := hnum.size_add_radius_le
      softness_pos := hS.κs_eq ▸ S.κs_pos
      softness_le_one := hS.κs_eq ▸ hS.κs_le.trans (by norm_num)
      coupling_pos := hS.isAdmissible.coupling_pos ℓ.ord_le
      cutoff_pos := hc₀
      cutoff_le_radius := hnum.four_mul_cutoff_le
      cutoff_lt_log_two := hnum.two_mul_cutoff_lt
      abs_sum_log_haarDensity_le := hσ (hc₁.trans hnum.cutoff_le)
      error_le := by rw [Fintype.card_coe]; exact hnum.error_le }

omit [NeZero N] hnum in
/-- At the outer field `V` the exponent is real on the real fields. -/
theorem im_sub_eq_zero (hε₁ : 0 ≤ ε₁) (B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG)
    (hB : ∀ b, ‖LieSpace.toLieC hG (B b)‖ ≤ E.r) :
    (Φ 0 (fun b ↦ LieSpace.toLieC hG (B b)) - Ψ 0 fun b ↦ LieSpace.toLieC hG (B b)).im = 0 :=
  (congrArg Complex.im (h.ofReal_boxWeightAction_sub (fun _ ↦ ⟨0, G.zero_mem_lie⟩)
    (fun _ ↦ by simpa using hε₁) B hB)).symm.trans (Complex.ofReal_im _)

omit [NeZero N] in
/-- **The form `H₂` at the complex outer fields `‖B'‖_∞ < θ ε₁`** (Core `prop:box-denominator`,
"The extension") has a small phase and half of the lower bound.  `θ` is a ratio as in
`exists_formRatio`. -/
theorem isSmallPhaseForm (hε₁ : 0 ≤ ε₁) (hκ₂ : 0 < κ₂) (hκ₂₁ : κ₂ ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθ : 8 * (4 * E.C_G * √N ^ 2 * #(ℓ.boxFreeBonds P X R) / E.r * θ) *
      ((#(ℓ.boxFreeBonds P X R) * finrank ℝ (LieSpace hG) : ℕ) + 1) ≤ κ₂)
    {B' : S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG} (hB' : ‖B'‖ < θ * ε₁) :
    IsSmallPhaseForm (complexSecondOrderForm (fun B ↦ Φ B' B - Ψ B' B) (LieSpace.toLieC hG))
      (κ₂ / 2) (E.C_H + 1)
      (1 / (4 * (finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) + 1))) := by
  have hF : DifferentiableOn ℂ (Function.uncurry fun B' B ↦ Φ B' B - Ψ B' B)
      (ball 0 ε₁ ×ˢ ball 0 E.r) := h.differentiableOn_left.sub h.differentiableOn_right
  have hfin : finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) =
      #(ℓ.boxFreeBonds P X R) * finrank ℝ (LieSpace hG) := by
    simp [finrank_pi_fintype]
  have hj (v : LieSpace hG) : ‖LieSpace.toLieC hG v‖ ≤ √N * ‖v‖ := LieSpace.norm_val_le v
  have hre := h.im_sub_eq_zero hε₁
  have hθ' : 8 * (4 * E.C_G * √N ^ 2 * Fintype.card ↥(ℓ.boxFreeBonds P X R) / E.r * θ) *
      (finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) + 1) ≤ κ₂ := by
    rwa [hfin, Fintype.card_coe]
  have H := isSmallPhaseForm_complexSecondOrderForm (j := LieSpace.toLieC hG) hF
    h.isExponentSplitting (E.C₀_mul_exp_le _ _) hnum.size_add_radius_le hj hre hκ₂
    h.le_secondOrderForm h.secondOrderForm_le hθ₀.le hθ₁ hθ' hB'
  exact H.mono_right (by linarith)

end Label.IsBoxExpansionFamily

/-- **The extension of `I^r_X` in the chart at an outer field `V`** (Core `prop:box-denominator`,
"The extension"), from the expansion of the exponent and the conditions on the scales: for
`‖B‖_∞ < θ ε₁` it is bounded by `M⁵`, with `|Im| ≤ π/3`.  `θ` is a ratio as in
`exists_formRatio`. -/
theorem Label.IsBoxExpansionFamily.exists_isChartExtension_remainderOn {rG : ℝ} {L : ℕ}
    {K : MinimiserConstants G rG L} {hr : G.IsLogRadius rG} {hG : G.LieInput} {eMc : ℕ}
    {a : AdmissibleConstants} {γ₀ : ℝ} {S : ParameterSystem} {ĝ : ℕ → ℝ}
    {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ} {ℓ : Label S.toCubeSystem n}
    {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)}
    {V : GField G (S.cellNum n)} {E : BoxExpansionNumbers} {c₉ B₈ cα Cσ rσ ε₁ θ : ℝ}
    {Φ Ψ : (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
        (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ}
    (h : ℓ.IsBoxExpansionFamily P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V ε₁ E.r
      (E.A * (S.M : ℝ) ^ 7 * ε₁) E.C_G E.C₀ (Real.exp (-(3 * E.δ₂ * (S.M * S.R n))))
      (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ E.C_H Φ Ψ)
    (hS : Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hM : 0 < S.M) (hV : S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) ε₁ V)
    (hnum : E.ExtensionConditions N (finrank ℝ (LieSpace hG)) Cσ rσ P.M₀ c₉ B₈ cα ε₁ S n
      #(ℓ.boxFreeBonds P X R))
    (hcov : CoversLogBall G.lieInput_of_compactSpace rσ)
    (hσ : ∀ {b : ℝ}, b ≤ rσ → ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
      (∀ i, ‖LieSpace.val (B i)‖ ≤ 2 * b) →
        |∑ i, Real.log (haarDensity hG (B i) / haarDensityZero hG)| ≤
          Cσ * Fintype.card ↥(ℓ.boxFreeBonds P X R) * b ^ 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθ : 8 * (4 * E.C_G * √N ^ 2 * #(ℓ.boxFreeBonds P X R) / E.r * θ) *
      ((#(ℓ.boxFreeBonds P X R) * finrank ℝ (LieSpace hG) : ℕ) + 1) ≤
        (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹) :
    ∃ F, IsChartExtension (hG := hG)
        (fun v ↦ (ℓ.remainderOn P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG v : ℂ))
        (GField.restrict _ V) (θ * ε₁) F ∧
      ∀ B, ‖B‖ < θ * ε₁ → ‖F B‖ ≤ (S.M : ℝ) ^ 5 ∧ |(F B).im| ≤ Real.pi / 3 := by
  have hset := hS.minimiserSetting
  have hSL : S.L = L := hset.L_eq
  subst hSL
  have hM₁ : (1 : ℝ) ≤ S.M := by exact_mod_cast hM
  have hε₁ : 0 ≤ ε₁ := hX.isFreeDataRegion.plaqSmallOn_nonneg hV
  have hκ₂ : 0 < (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ := by positivity
  have hκ₂₁ : (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
  have hcut (B') (hB' : ‖B'‖ < ε₁) := h.isExponentCutoff hnum hS hσ hB'
  have hQ (B') (hB' : ‖B'‖ < θ * ε₁) := h.isSmallPhaseForm hnum hε₁ hκ₂ hκ₂₁ hθ₀ hθ₁ hθ hB'
  have hτ : finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) *
      (1 / (4 * ((finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) : ℝ) + 1)) / 2) ≤ 1 / 8 := by
    rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htail := hnum.tail_le
  rw [← Fintype.card_coe] at htail
  have hr₀ : θ * ε₁ ≤ ε₁ := mul_le_of_le_one_left hε₁ hθ₁
  -- the free data at the real outer fields near `V`
  have hfree (B' : S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie)
      (hB' : ∀ b, ‖(B' b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) : ∃ Ve,
      𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (GField.vary _ B' 1 V) Ve (5 * ε₁)
          (c₉ * (S.M : ℝ)⁻¹ ^ 10) B₈ := by
    rw [hset.cubeTest_eq]
    exact ⟨_, hc.freeDataProperty_vary rfl hset.eMc_le_mT hset.eMc_le_eM₂ 𝔫.𝔱 ℓ.ord_le hX.one_le
      hX.isFreeDataRegion (fun _ _ ↦ rfl) hV hnum.pow_sixteen_le hnum.pow_five_le hB'⟩
  refine ⟨_, h.isChartExtension_remainderOn
    (by rw [hS.ε_eq, ENNReal.toReal_ofReal (S.ε_pos n ℓ.ord_le).le]) hS.g_eq.symm hcut hfree
    (by rw [hS.κs_eq]; exact hnum.plaquette_le) hset hX
    (hcov.mono (by rw [hS.κs_eq]; exact hnum.cutoff_le)) hr₀ hQ (half_pos hκ₂) (by positivity) hτ
    htail, fun B hB ↦ ?_⟩
  have hB₀ := (Label.norm_outerPart_le (ℓ := ℓ) (P := P) B).trans_lt hB
  have H := hcut _ (hB₀.trans_le hr₀)
  refine ⟨(H.norm_exponentNegLog_le (hQ _ hB₀) (half_pos hκ₂) (by positivity) hτ htail).trans ?_,
    H.abs_im_exponentNegLog_le (hQ _ hB₀) (half_pos hκ₂) (by positivity) hτ htail⟩
  rw [Fintype.card_coe]
  exact hnum.cost_le

/-- **The holomorphic extension of `I`** (Core, `prop:box-denominator`, the last clause and "The
extension"), for the numbers `K`, `M_c`, `c₉`, `B₈` of `box_denominator`: there are numbers of the
extension (`MinimiserConstants.IsBoxExtensionConstants`). -/
theorem box_remainder_extension {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.IsBoxExtensionConstants hr hG eMc c₉ Cd Mmin ρmin := by
  obtain ⟨cα, hcα, K₂, hK₂, HI⟩ := exists_pairExtension hr hG L
  obtain ⟨Cσ, hCσ, rσ, hrσ, hσ⟩ := exists_abs_sum_log_haarDensity_div_le hG
  obtain ⟨rG, hrG, hcov⟩ := hr.exists_chart_radius G.lieInput_of_compactSpace
  have hL₀ : 0 < L := by omega
  filter_upwards [MinimiserConstants.eventually_exists_box_expansionFamily hr hG hL] with K hE
  filter_upwards [hE] with eMc hE c₉ B₈ hc
  obtain ⟨E, hE⟩ := hE c₉ B₈ hc
  have hB₈ : 0 < B₈ := one_pos.trans_le hc.one_le
  -- the ratio `θ(M)`, then `D(M)`
  have hθ (M : ℕ) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (0 < M → ∀ D : ℕ, D ≤ 5 * (1600 * M) ^ 4 →
      8 * (4 * E.C_G * √N ^ 2 * D / E.r * θ) * ((D * finrank ℝ (LieSpace hG) : ℕ) + 1) ≤
        (8 * (1600 * (M : ℝ)) ^ 5)⁻¹) := by
    obtain rfl | hM := M.eq_zero_or_pos
    · exact ⟨1, one_pos, le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
    obtain ⟨θ, h₀, h₁, h⟩ := exists_formRatio E.C_G √N E.r (5 * (1600 * M) ^ 4)
      (finrank ℝ (LieSpace hG)) (κ₂ := (8 * (1600 * (M : ℝ)) ^ 5)⁻¹) (by positivity)
      (E.C₀_nonneg.trans E.C₀_le) E.r_pos
    exact ⟨θ, h₀, h₁, fun _ ↦ h⟩
  choose θ hθ₀ hθ₁ hθ using hθ
  let D (M : ℕ) : ℝ := max (2 * B₈ * (M : ℝ) ^ 6) (8 * K₂ / θ M + 1)
  have hD (M : ℕ) : 0 ≤ D M := (by positivity : 0 ≤ 2 * B₈ * (M : ℝ) ^ 6).trans (le_max_left _ _)
  obtain ⟨Mmin, ρmin, hMmin, hnum⟩ := E.exists_extensionConditions (NeZero.pos N)
    (finrank ℝ (LieSpace hG)) L hCσ.le (lt_min hrσ hrG) hc.pos hc.one_le
    (lt_min hcα (regAvgSmallConst_pos G hr.pos hL₀))
  refine ⟨1, Mmin, ρmin, ⟨fun M hM M₀ hM₀ a ha ↦ ?_⟩⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := hE D (fun _ ↦ le_max_left _ _) M M.zero_le M₀ hM₀ a
    (ha.imp_right fun h ↦ ⟨h.1, (mul_pos hM₀ a.A₀_pos).le⟩)
  obtain ⟨γ₂, hγ₂, h₂⟩ := hnum D hD M hM M₀ hM₀ a ha
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ 𝔫 n ℓ P X hSM hP hS hX R ↦ ?_⟩
  have hSL : S.L = L := hS.minimiserSetting.L_eq
  have H₁ := h₁ S ĝ 𝔫 n ℓ P X hSM hP { hS with ref_le := hS.ref_le.trans (min_le_left _ _) } hX R
  have H₂ := h₂ hS.isAdmissible hSM hSL hS.κs_le (hS.ref_le.trans (min_le_right _ _)) n ℓ.ord_le _
    (hSM ▸ hX.card_boxFreeBonds_le R)
  subst hSM hSL hP
  have hM' : 0 < S.M := hMmin.trans_le hM
  have hα₀ := S.α₀_pos n ℓ.ord_le
  have hα₁ := S.α₁_pos n ℓ.ord_le
  obtain ⟨hα, hα'⟩ := le_min_iff.1 H₂.radii_le
  have hD₂ : 2 ≤ D S.M := le_trans (by
    have : (1 : ℝ) ≤ S.M := by exact_mod_cast hM'
    have := one_le_mul_of_one_le_of_one_le hc.one_le (one_le_pow₀ this (n := 6))
    linarith) (le_max_left _ _)
  have hr₀ : 8 * (K₂ * S.α₁ n) < θ S.M * (D S.M * (S.α₀ n + S.α₁ n)) := by
    have hθD : 8 * K₂ < θ S.M * D S.M := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (2 * B₈ * (S.M : ℝ) ^ 6)
        (8 * K₂ / θ S.M + 1)) (hθ₀ S.M).le
      rw [mul_add, mul_div_cancel₀ _ (hθ₀ S.M).ne', mul_one] at h
      linarith [hθ₀ S.M]
    calc
      _ = 8 * K₂ * S.α₁ n := by ring
      _ < θ S.M * D S.M * S.α₁ n := by gcongr
      _ ≤ θ S.M * D S.M * (S.α₀ n + S.α₁ n) := by
        have := (hθ₀ S.M).le
        have := hD S.M
        gcongr
        exact le_add_of_nonneg_left hα₀.le
      _ = _ := by ring
  have hXu : (S.cells n ℓ.ord_le).IsUnion ((S.pi n ℓ.ord_le).unionSites X) :=
    hX.isUnion_r.of_dvd (S.cells_side_dvd_r _)
  -- the extensions in the charts at the averages
  have hchart : ∀ v ∈ regularAverages S.toCubeSystem hr ℓ.ord_le
      ((S.pi n ℓ.ord_le).unionSites X)
      (S.bondsWithin n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)) (S.α₀ n),
      ∃ F, IsChartExtension (hG := hG)
        (fun v ↦ (ℓ.remainderOn P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG v : ℂ)) v
          (θ S.M * (D S.M * (S.α₀ n + S.α₁ n))) F ∧
        ∀ B, ‖B‖ < θ S.M * (D S.M * (S.α₀ n + S.α₁ n)) →
          ‖F B‖ ≤ (S.M : ℝ) ^ 5 ∧ |(F B).im| ≤ Real.pi / 3 := by
    rintro _ ⟨U, hU, rfl⟩
    have hV := Scales.plaqSmallOn_fieldAverage hr ℓ.ord_le hXu hα₀.le (by linarith) hU
    obtain ⟨Φ, Ψ, hΦ⟩ := H₁ _ hV
    refine hΦ.exists_isChartExtension_remainderOn hS hc hX hM' (hV.mono ?_) H₂
      (hcov.coversLogBall.mono (min_le_right _ _))
      (fun hb B hB ↦ hσ (hb.trans (min_le_left _ _)) B hB)
      (hθ₀ _) (hθ₁ _) (hθ _ hM' _ (hX.card_boxFreeBonds_le R))
    exact mul_le_mul hD₂ (le_add_of_nonneg_right hα₁.le) hα₀.le (hD _)
  choose! F hF hFb using hchart
  obtain ⟨I, hI⟩ := HI rfl hXu subset_rfl hα₀.le (by linarith) hα₁.le (by linarith) hr₀ hF
  refine ⟨I, fun Q ↦ ?_⟩
  obtain ⟨hhol, heq, hval⟩ := hI (D := pairSpace Q n ((S.pi n ℓ.ord_le).unionSites X) (S.α₀ n)
    (S.α₁ n) (S.α₀ n)) Q.Br_nonneg
    (fun q hq ↦ let ⟨U, A, hq, _⟩ := mem_pairSpace.1 hq; ⟨U, A, hq.toIsPairSpaceConfigRep⟩)
    fun q hq ↦ let ⟨_, _, hq, _⟩ := mem_pairSpace.1 hq; hq.J_mem
  have hbd (q) (hq : q ∈ pairSpace Q n ((S.pi n ℓ.ord_le).unionSites X) (S.α₀ n) (S.α₁ n)
      (S.α₀ n)) : ‖I q.U‖ ≤ (S.M : ℝ) ^ 5 ∧ |(I q.U).im| ≤ Real.pi / 3 := by
    obtain ⟨V, hV, B, hB, hIB⟩ := hval q hq
    rw [hIB]
    exact hFb V hV B (hB.trans_lt (by linarith [mul_nonneg hK₂ hα₁.le]))
  exact ⟨hhol, fun q hq U hU ↦ (heq q hq U hU).trans
    (congrArg _ hX.remainderOn_restrict), fun q hq ↦ (hbd q hq).1.trans_eq (one_mul _).symm,
    fun q hq ↦ (hbd q hq).2⟩

/-- **`prop:box-denominator` with its last clause** (Core): `𝒩^r_X > 0`, the bound
`‖I‖ ≤ C₁₄ M⁵`, and the holomorphic extension of `I` to `𝔘^c_n(X; α_{0,n}, α_{1,n})` with the same
bound and with `|Im I| ≤ π/3`, for the same numbers `C₁₄`, `Mmin`, `ρmin`.  Both parts hold for all
larger numbers, so that the maximum of those of `box_denominator` and of `box_remainder_extension`
serves. -/
theorem box_denominator_extension {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin ∧
        K.IsBoxExtensionConstants hr hG eMc c₉ Cd Mmin ρmin := by
  filter_upwards [box_denominator hr hG hL, box_remainder_extension hr hG hL] with K h₁ h₂
  filter_upwards [h₁, h₂] with eMc h₁ h₂ c₉ B₈ hc
  obtain ⟨C₁, M₁, ρ₁, h₁⟩ := h₁ c₉ B₈ hc
  obtain ⟨C₂, M₂, ρ₂, h₂⟩ := h₂ c₉ B₈ hc
  exact ⟨max C₁ C₂, max M₁ M₂, ρ₁ ⊔ ρ₂,
    h₁.mono (le_max_left _ _) (le_max_left _ _) le_sup_left,
    h₂.mono (le_max_right _ _) (le_max_right _ _) le_sup_right⟩

end CoreLean.WilsonLoop
