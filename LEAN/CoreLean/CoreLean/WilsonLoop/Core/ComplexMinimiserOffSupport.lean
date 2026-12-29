module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The minimiser at complex data off its support — `def:chain-pair`(ii), `def:label`

The minimiser `U^{ax}(V) = 𝒢(𝓗(𝔟); U₀)` of a sequence of domains on a support `W` is defined on the
whole torus: off `W` it is the continuation `U₀` of the base (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:label`: the configurations are continued by the
prescribed data of layer zero, and every plaquette which is not contained in the support has only
bonds of layer zero).

## Main statements

In the namespace `CoreLean.WilsonLoop.DomainSeq`:

* `IsSupportBackgroundBase.complexAxialForm_eq_zero_of_notMem_bondsIn`: the background field
  vanishes at the bonds outside the support.
* `complexAxialMinimiser_apply_of_notMem_Ω_one`: at a bond with no end in `Ω₁` the minimiser is the
  move `e^{ia₀𝓗}U₀`, without a gauge transformation.
* `IsSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn`: outside the support the
  minimiser is the continuation `U₀`.
* `IsSupportBackgroundBase.analyticAt_complexAxialMinimiser_of_notMem_Ω_one`: the minimiser is a
  holomorphic function of the data at the bonds with no end in `Ω₁`, too.
* `IsSupportBackgroundBase.complexAxialMinimiser_apply_eq_datum`: at the bonds of the layer zero the
  minimiser is its datum.

## References

* Core, `def:chain-pair`(ii), `def:label`, `thm:background-field`(ii), `eq:gauged-move`,
  `def:support`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ}
  {V₀ : Data G S} {U₀ : GField G S.size}

/-- **The background field vanishes outside the support** (Core, `thm:background-field`(ii) with
`thm:support`): the form is supported on the bonds of the Dirichlet domain. -/
theorem IsSupportBackgroundBase.complexAxialForm_eq_zero_of_notMem_bondsIn
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {μ : Fin 4}
    {x : Site S.size} (hx : (μ, x) ∉ bondsIn W) :
    D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ x = 0 := by
  have hpi := (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).piF1_eq
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V),
    cast_complexAxialForm]
  refine eq_zero_of_piF1_eq_of_not_bondOf hpi fun ⟨h₁, h₂⟩ ↦ hx (mem_bondsIn.2 ⟨?_, ?_⟩)
  · rw [ef_preimage_toTorus, Site.cast_mem_image_cast] at h₁
    exact h₁
  · rw [← Site.cast_add_unit, ef_preimage_toTorus, Site.cast_mem_image_cast] at h₂
    exact h₂

/-- **At a bond with no end in `Ω₁` the minimiser is the move of the base** (Core,
`eq:gauged-move`): there the gauge transformation of the gauged move is trivial. -/
theorem complexAxialMinimiser_apply_of_notMem_Ω_one
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {μ : Fin 4} {x : Site S.size}
    (hx : x ∉ D.Ω 1) (hx' : x + unit _ μ ∉ D.Ω 1) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V μ x =
      expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ x)) *
        U₀.toConfig μ x := by
  rw [complexAxialMinimiser, gaugedMove_eq_gauge, Config.gauge, moveGauge_eq_one_of_notMem_Ω_one hx,
    moveGauge_eq_one_of_notMem_Ω_one hx', one_mul, inv_one, mul_one]
  rfl

/-- **Outside the support the minimiser is the continuation of the base** (Core, `def:label`: the
configurations are continued by the prescribed data of layer zero). -/
theorem IsSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hW : D.HasCollar W)
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {μ : Fin 4}
    {x : Site S.size} (hx : (μ, x) ∉ bondsIn W) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V μ x = U₀.toConfig μ x := by
  obtain ⟨h₁, h₂⟩ := hW.notMem_Ω_one_of_notMem_bondsIn hx
  rw [complexAxialMinimiser_apply_of_notMem_Ω_one h₁ h₂,
    h.complexAxialForm_eq_zero_of_notMem_bondsIn hB hx, smul_zero, smul_zero, expU_zero, one_mul]

/-- **The minimiser is a holomorphic function of the data at a bond with no end in `Ω₁`** (Core, the
remark after `def:chain-pair`), wherever it is defined: there it is the move of the base by the
background field, which is holomorphic.  At the bonds of the support this is
`IsComplexAxialMinimiserDefined.analyticAt`. -/
theorem IsSupportBackgroundBase.analyticAt_complexAxialMinimiser_of_notMem_Ω_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
      {V : E → LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {e₀ : E} (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (h₁ : ∀ c, ‖((V e₀ c * (V₀.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1)
    (hB : WilsonLoop.layerRows (V e₀) (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    (hV : ∀ c, AnalyticAt ℂ (fun e ↦ (V e c : Matrix (Fin N) (Fin N) ℂ)) e₀)
    {b : Fin 4 × Site S.size} (hb : b.2 ∉ D.Ω 1) (hb' : b.2 + unit _ b.1 ∉ D.Ω 1) :
    AnalyticAt ℂ (fun e ↦ (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V e) b.1 b.2 :
      Matrix (Fin N) (Fin N) ℂ)) e₀ := by
  have hHb := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h.analyticAt_complexAxialForm h₁ hB hV) b.1)
    b.2
  simp only [complexAxialMinimiser_apply_of_notMem_Ω_one hb hb', Units.val_mul]
  exact (analyticAt_expU (hHb.fun_const_smul (c := ((S.spacing 0 : ℝ) : ℂ))) Complex.I).mul
    analyticAt_const

/-- **The minimiser carries its datum on the bonds of the layer zero** (Core,
`def:regular-fields`(ii), `M^0(U) = U`, with the remark after `def:chain-pair`), for complex data
`e^{iB}V₀` with `‖B‖ ≤ s < log 2`, `s ≤ ρ`: at a bond of the support with no end in `Ω₁` the
minimiser is the datum there.  At the real rows it is a minimal configuration, thus has the data,
and both sides are holomorphic in the rows. -/
theorem IsSupportBackgroundBase.complexAxialMinimiser_apply_eq_datum [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) {s : ℝ} (hsρ : s ≤ ρ)
    (hs : s < Real.log 2) {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) s) {μ : Fin 4} {x : Site S.size}
    (hb : (μ, x) ∈ bondsIn W) (hx : x ∉ D.Ω 1) (hx' : x + unit _ μ ∉ D.Ω 1)
    (hl : (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _)) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) B) μ x =
      retainedBackgroundMovedData (V₀.toLayer D) B (D.toLBond (Nat.zero_le _) _ hl) := by
  -- the rows of the moved data are `B`, and their logarithms are defined
  have hlt {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ s) (c) :
      ‖B c‖ < Real.log 2 := ((norm_le_pi_norm B c).trans hB).trans_lt hs
  have hrows {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ s) :
      WilsonLoop.layerRows (retainedBackgroundMovedData (V₀.toLayer D) B) (V₀.toLayer D) = B :=
    funext fun c ↦ layerRows_eq_of_eq_expU_mul (hlt hB c) rfl
  have hnorm {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ s) (c) :
      ‖((retainedBackgroundMovedData (V₀.toLayer D) B c * (V₀.toLayer D c)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    rw [retainedBackgroundMovedData, mul_inv_cancel_right]
    refine (norm_expU_sub_one_le _).1.trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have := Real.exp_lt_exp.2 (hlt hB c)
    rw [Real.exp_log two_pos] at this
    linarith
  have hmoved (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (c) : AnalyticAt ℂ
      (fun B ↦ (retainedBackgroundMovedData (V₀.toLayer D) B c : Matrix (Fin N) (Fin N) ℂ)) B := by
    simp only [retainedBackgroundMovedData, Units.val_mul]
    exact (analyticAt_expU ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LBond D.toSeqDom ↦ Matrix (Fin N) (Fin N) ℂ) c).analyticAt B) Complex.I).mul
        analyticAt_const
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
    (f := fun B ↦ (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
      (retainedBackgroundMovedData (V₀.toLayer D) B) μ x : Matrix (Fin N) (Fin N) ℂ))
    (fun B hB ↦ ?_) (fun B _ ↦ hmoved B _) (fun B hB ↦ ?_) hB)
  · exact h.analyticAt_complexAxialMinimiser_of_notMem_Ω_one (b := (μ, x)) (hnorm hB.2)
      ((hrows hB.2).symm ▸ ⟨hB.1, hB.2.trans hsρ⟩) (hmoved B) hx hx'
  · -- at real rows the minimiser is a configuration with the data
    obtain ⟨β, rfl, -⟩ := exists_lieRows_eq (hG := hG) hB.1
    obtain ⟨U, hU, hUV, -⟩ := h.exists_isMinimal_complexAxialMinimiser hr hRM ha₀ hc hW
      (V := V₀.expMul hG β) (by
        rw [← layerRows_toLayer, toLayer_expMul, hrows hB.2]
        exact ⟨hB.1, hB.2.trans hsρ⟩) (hnorm hB.2)
    have key := extend_background_apply_of_notMem_Ω_one hU.1.2 hx hx'
    rw [SupportField.extend_of_mem _ _ hb] at key
    have hdat : (V₀.expMul hG β).background μ x =
        V₀.expMul hG β 0 μ (x.cast S.cellNum_zero.symm) :=
      GField.cast_apply_eq S.cellNum_zero _ μ x
    exact congrArg Units.val ((hUV (μ, x) hb).symm.trans ((congrArg Subtype.val
      (key.trans hdat)).trans (Data.toLayer_toLBond D (V₀.expMul hG β) (Nat.zero_le _) _ hl).symm))

end CoreLean.WilsonLoop.DomainSeq
