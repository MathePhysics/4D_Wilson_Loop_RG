module

public import CoreLean.RetainedBackgroundConstraintTransport
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BoxActionCritical
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiserReal
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeRow

/-!
# The second centre at a real row

Let `(V₀, U₀)` be a base of the background field on a support, and let `B` be a small real row.
Then the minimiser `c(B)` for the data `e^{iB}V₀` is the minimal configuration for these data in the
axial gauge.  If these data with this field are a base as well, then the minimisers for the data near
`e^{iB}V₀` are the same about both centres, since both are the minimal configuration in the axial
gauge (Core, the remark after `def:chain-pair`, `lem:complex-minimisers`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isSecondCentre`: the field of the data and the second background
  field at a real row.

## References

* Core `def:chain-pair`, `lem:complex-minimisers`, `cor:chain-gauged`, `thm:background-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open SequenceIndex SequenceOperators PairConcrete RetainedVariational RetainedGauge WalkLocal
  Filter BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
  {W : Finset (Site S.size)} {a₀v a₁v B₃ ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The minimiser for the data `e^{iB}V₀` on the lattice of the operators. -/
theorem complexAxialMinimiser_apply_of_movedData {V : Data G S} {B : LBond D.toSeqDom → Mat}
    (hV : V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B) (hB : ‖B‖ < Real.log 2)
    (μ : Fin 4) (x : Site S.size) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) μ x =
      constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
        (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) μ (x.cast D.size_eq_N0) := by
  have h := congrFun (congrFun (cast_complexAxialMinimiser (D := D) (hG := hG) (W := W) (V₀ := V₀)
    (U₀ := U₀) (ρ := ρ) (B₆ := B₆) (V.toLayer D)) μ) (x.cast D.size_eq_N0)
  rwa [Config.cast_apply_cast, hV, layerRows_retainedBackgroundMovedData hB, ← hV] at h

/-- **The second centre at a real row** (Core, the remark after `def:chain-pair`).  Let `(V₀, U₀)`
be a base of the background field with the minimal configuration in the axial gauge, and `B` a real
row with `‖B‖ < r₁`, where the data `e^{iB'}V₀` are regular for all real rows with `‖B'‖ < r₁`.  If
the data `e^{iB}V₀` with each continuation of their minimal configuration are a base, then the
properties of a real row which concern the data and the second background field hold. -/
theorem isSecondCentre {r : ℝ} {hr : G.IsLogRadius r}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    {r₁ : ℝ} (hr₁ : r₁ ≤ 1 / 4) (hr₁ρ : r₁ ≤ ρ)
    (hreg : ∀ B : LBond D.toSeqDom → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ < r₁ → ∀ V : Data G S,
      V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B → IsRegularData hr D W V a₁v)
    {B : LBond D.toSeqDom → Mat} (hB : ∀ c, B c ∈ G.lie) (hBr : ‖B‖ < r₁)
    (hbase : ∀ V : Data G S, V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B →
      ∀ U : GField G S.size, SupportField.restrict W U =
        axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V →
      ∃ ρ' B₆' : ℝ, 0 < ρ' ∧ D.IsSupportBackgroundBase hG W a₀v V U ρ' B₆') :
    (∀ x, gaugedTransform D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
      (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) x ∈ G.carrier) ∧
    restrictSupport D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (gaugedConfig D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B)) ∈
      SupportedDataFibre D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (retainedBackgroundMovedData (V₀.toLayer D) B) ∧
    ∃ (ρ' B₆' : ℝ) (ψ : (LBond D.toSeqDom → Mat) →
        Form1 N (SequenceAverages.N0 D.toSeqDom)), 0 < ρ' ∧
      IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (retainedBackgroundMovedData (V₀.toLayer D) B)
        (gaugedConfig D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B)) ρ' B₆' ψ ∧
      ∀ μ, ∀ x ∈ bondsOf (D.toSeqDom.ef ⁻¹' S.toTorus W) μ, ∀ δ : LBond D.toSeqDom → Mat,
        (∀ c, δ c ∈ G.lie) → ∀ᶠ t : ℝ in 𝓝 0,
          (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
            (D.supportBackgroundField hG W V₀ U₀ ρ B₆ (B + t • δ)) μ x : Mat) =
          constraintChartMove D.toSeqDom (gaugedConfig D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
              (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B))
            (ψ (WilsonLoop.layerRows (retainedBackgroundMovedData (V₀.toLayer D) (B + t • δ))
              (retainedBackgroundMovedData (V₀.toLayer D) B))) μ x := by
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hφ := h.isLandauFamilyOn_supportBackgroundField
  have hBρ : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ := ⟨hB, hBr.le.trans hr₁ρ⟩
  have hw := h.principalAdmissibleTransformation_mem _ hφ B hBρ
  have hmin := (h.supportedMinimalField _ hφ B hBρ).1
  rw [← D.ef_preimage_toTorus W] at hmin
  refine ⟨hw, hmin.1, ?_⟩
  -- data with given values on the bonds of the layers
  have hdata {B' : LBond D.toSeqDom → Mat} (hB' : ∀ c, B' c ∈ G.lie) : ∃ V : Data G S,
      V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B' :=
    Data.exists_toLayer_eq (retainedBackgroundMovedData_mem_carrier (V₀.toLayer_mem D) hB')
  -- a small real row about the first centre
  have hfirst {B' : LBond D.toSeqDom → Mat} (hB' : ∀ c, B' c ∈ G.lie) (hB'r : ‖B'‖ < r₁)
      {V : Data G S} (hV : V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B')
      {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
      constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
        (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B') b.1 (b.2.cast D.size_eq_N0) =
      (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ : GLN) := by
    have hB'l : ‖B'‖ < Real.log 2 := (hB'r.trans_le hr₁).trans hlog
    have hrow : D.dataRows V V₀ = B' := by
      rw [← layerRows_toLayer, hV, layerRows_retainedBackgroundMovedData hB'l]
    rw [← complexAxialMinimiser_apply_of_movedData hV hB'l]
    refine complexAxialMinimiser_toLayer H hW h hV₀ hU₀ (hreg B' hB' hB'r V hV)
      (by rw [hrow]; exact ⟨hB', hB'r.le.trans hr₁ρ⟩) (fun c ↦ ?_) hb
    have hc := (norm_le_pi_norm B' c).trans_lt (hB'r.trans_le hr₁)
    rw [hV, retainedBackgroundMovedData, mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hc.le.trans (by norm_num))).trans_lt
      (by linarith only [hc])
  obtain ⟨V, hV⟩ := hdata hB
  -- the configuration of the real row as a field on the lattice of the scales
  obtain ⟨F, hF⟩ : ∃ F, F = constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
    (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) := ⟨_, rfl⟩
  have hU₀G : LatticeKappa.IsGField G (U₀.toConfig.cast D.size_eq_N0) := by
    rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _
  have hFG : LatticeKappa.IsGField G F := by
    intro μ x
    rw [hF]
    have h₁ : (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) μ x ∈ G.lie :=
      G.smul_mem_lie ((hφ.real B hBρ).mem_lie μ x) (SequenceAverages.a0 D.toSeqDom)
    exact G.carrier.mul_mem (G.carrier.mul_mem (hw x)
      (G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G h₁) (hU₀G μ x)))
      (G.carrier.inv_mem (hw _))
  obtain ⟨c, hc⟩ : ∃ c : GField G S.size, c = fun μ x ↦ ⟨F μ (x.cast D.size_eq_N0), hFG _ _⟩ :=
    ⟨_, rfl⟩
  have hcF : c.toConfig.cast D.size_eq_N0 = F := by
    funext μ x
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Config.cast_apply_cast, hc]
    rfl
  have hcV : SupportField.restrict W c =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V := by
    funext b
    refine Subtype.ext ?_
    rw [← hfirst hB hBr hV b.2, ← hF, hc]
    rfl
  obtain ⟨ρ', B₆', hρ', h'⟩ := hbase V hV c hcV
  have hψ := h'.isLandauFamilyOn_supportBackgroundField
  rw [hcF, hV] at hψ
  have hF' : F = gaugedConfig D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
      (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) := hF
  refine ⟨ρ', B₆', D.supportBackgroundField hG W V c ρ' B₆', hρ', hF' ▸ hψ, ?_⟩
  intro μ x hx δ hδ
  rw [← hF']
  obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  have hb : (μ, y) ∈ bondsIn W := by
    obtain ⟨h₁, h₂⟩ := hx
    refine mem_bondsIn.2 ⟨?_, ?_⟩
    · rw [ef_preimage_toTorus, Site.cast_mem_image_cast] at h₁
      exact h₁
    · rw [← Site.cast_add_unit, ef_preimage_toTorus, Site.cast_mem_image_cast] at h₂
      exact h₂
  have hVreg := hreg B hB hBr V hV
  -- the quotients and the rows of the near data about `e^{iB}V₀`
  obtain ⟨q, hq⟩ : ∃ q : (LBond D.toSeqDom → Mat) → LBond D.toSeqDom → GLN, q = fun B' c ↦
    retainedBackgroundMovedData (V₀.toLayer D) B' c * (V.toLayer D c)⁻¹ := ⟨_, rfl⟩
  have hqB (c : LBond D.toSeqDom) : q B c = 1 := by rw [hq, hV]; exact mul_inv_cancel _
  have hmove (c : LBond D.toSeqDom) : AnalyticAt ℂ (fun B' : LBond D.toSeqDom → Mat ↦
      (retainedBackgroundMovedData (V₀.toLayer D) B' c : Mat)) B :=
    retained_background_moved_data_analyticAt (V₀.toLayer D) B c
  have hquot (c : LBond D.toSeqDom) : ∀ᶠ B' in 𝓝 B, ‖((q B' c : GLN) : Mat) - 1‖ < r := by
    have h₁ : ContinuousAt (fun B' ↦ ‖((q B' c : GLN) : Mat) - 1‖) B := by
      simp only [hq, Units.val_mul]
      exact (((hmove c).continuousAt.mul continuousAt_const).sub continuousAt_const).norm
    refine h₁.eventually_lt_const ?_
    change ‖((q B c : GLN) : Mat) - 1‖ < r
    rw [hqB, Units.val_one, sub_self, norm_zero]
    exact hr.pos
  have hrows : ∀ᶠ B' in 𝓝 B, ‖WilsonLoop.layerRows (retainedBackgroundMovedData (V₀.toLayer D) B')
      (V.toLayer D)‖ < ρ' := by
    have h₁ : ContinuousAt (fun B' ↦ WilsonLoop.layerRows
        (retainedBackgroundMovedData (V₀.toLayer D) B') (V.toLayer D)) B :=
      continuousAt_pi.2 fun c ↦ (analyticAt_layerRows (hmove c) (by
        have h₂ : ((retainedBackgroundMovedData (V₀.toLayer D) B c * (V.toLayer D c)⁻¹ : GLN) : Mat) =
            1 := by rw [hV, mul_inv_cancel, Units.val_one]
        rw [h₂, sub_self, norm_zero]; exact one_pos)).continuousAt
    refine h₁.norm.eventually_lt_const ?_
    change ‖WilsonLoop.layerRows (retainedBackgroundMovedData (V₀.toLayer D) B) (V.toLayer D)‖ < ρ'
    rw [hV, layerRows_self, norm_zero]
    exact hρ'
  have hnorm : ∀ᶠ B' in 𝓝 B, ‖B'‖ < r₁ := continuousAt_id.norm.eventually_lt_const hBr
  have hline : Tendsto (fun t : ℝ ↦ B + t • δ) (𝓝 0) (𝓝 B) := by
    have h₁ : Continuous fun t : ℝ ↦ B + t • δ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h₂ := h₁.tendsto 0
    rwa [zero_smul, add_zero] at h₂
  filter_upwards [hline.eventually (eventually_all.2 hquot), hline.eventually hrows,
    hline.eventually hnorm] with t hquott hrowst hnormt
  obtain ⟨B', hB'⟩ : ∃ B' : LBond D.toSeqDom → Mat, B' = B + t • δ := ⟨_, rfl⟩
  rw [← hB'] at hquott hrowst hnormt ⊢
  have hB'l : ∀ c, B' c ∈ G.lie := fun c ↦ by
    rw [hB']
    have h₁ : t • δ c ∈ G.lie := by
      rw [← Complex.coe_smul]; exact G.smul_mem_lie (hδ c) t
    exact G.add_mem_lie G.isClosed_mats (hB c) h₁
  obtain ⟨V', hV'⟩ := hdata hB'l
  have hquot' (c : LBond D.toSeqDom) :
      ‖((V'.toLayer D c * (V.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < r := by
    have h₁ := hquott c
    rw [hq] at h₁
    rw [hV']
    exact h₁
  have hrowl : D.dataRows V' V ∈ rowPolydisc G (LBond D.toSeqDom) ρ' := by
    refine ⟨fun c ↦ ?_, ?_⟩
    · obtain ⟨A, hA, -, -, hlogA, -⟩ := hr.chart (V'.toLayer D c * (V.toLayer D c)⁻¹)
        (G.carrier.mul_mem (V'.toLayer_mem D c) (G.carrier.inv_mem (V.toLayer_mem D c)))
        (hquot' c).le
      have h₁ : D.dataRows V' V c = A := by
        rw [dataRows, WilsonLoop.layerRows, Average.logU, hlogA, smul_smul, neg_mul, Complex.I_mul_I,
          neg_neg, one_smul]
      rw [h₁]; exact hA
    · rw [← layerRows_toLayer, hV']; exact hrowst.le
  have h₁ := hfirst hB'l hnormt hV' hb
  have h₂ := complexAxialMinimiser_toLayer H hW h' hVreg hcV (hreg B' hB'l hnormt V' hV') hrowl
    (fun c ↦ (hquot' c).trans hr.lt_one) hb
  have h₃ := congrFun (congrFun (cast_complexAxialMinimiser (D := D) (hG := hG) (W := W) (V₀ := V)
    (U₀ := c) (ρ := ρ') (B₆ := B₆') (V'.toLayer D)) μ) (y.cast D.size_eq_N0)
  rw [Config.cast_apply_cast, h₂, ← h₁, hcF, hV', hV] at h₃
  exact congrArg Units.val h₃

end CoreLean.WilsonLoop.DomainSeq
