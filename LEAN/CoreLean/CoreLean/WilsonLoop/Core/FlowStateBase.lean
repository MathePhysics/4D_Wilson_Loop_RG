module

public import CoreLean.WilsonLoop.Core.FlowStateBounds
public import CoreLean.WilsonLoop.Core.FlowSteps
public import CoreLean.WilsonLoop.Core.FlowStepForms
public import CoreLean.WilsonLoop.Core.FlowCurrent
public import CoreLean.WilsonLoop.Core.AveragesNearCentre
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeInputs

/-!
# The configuration of the flow as a base over the reference field

If the bounds of the flow hold at a parameter `s` in `[0, 1]`, and the numbers of the argument are small,
then the configuration `W_s` is a base over the reference field with a small constant, it is near
`e^{isa₀𝒜}W₀`, and the transformation `g_s` is bounded and near `1` at the points of the blocks (Core,
`lem:collar-flow`, the continuity argument).  These are the hypotheses of the step equation and of the
bound of the form `δ_s`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.isFormBoundAt_congr_form`.
* `CoreLean.WilsonLoop.LocalisedSetting.sc_eq_zero_of_notMem`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsFlowState.form_eq_smul_move`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_isBaseRep_of_isFlowState`.

## References

* Core `lem:collar-flow`, `eq:base`, `lem:link-product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks Lattices LatticeKappa LatticePaths SmallFieldBlocks RetainedSmallField Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A site within the spacing `b(x)` of a site `x` of `Y'` is in `Y'`, unless `x` is a site of the layer
`0` of the localised sequence. -/
theorem sc_eq_zero_of_notMem [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hRM : 2 * S.L ≤ R' * S.L ^ e') {x p : Site S.size}
    (hp : d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) (hpY : p ∉ 𝔖.Y) : 𝔖.D'.toDomSeq.sc x = 0 := by
  by_contra h
  have hpx : dinf p x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x :=
    (dinf_comm p x).trans_le ((dinf_le_d1 x p).trans hp)
  have hΩ {z : Site S.size} {j : ℕ} (hz : j ≤ 𝔖.D'.toDomSeq.sc z) : z ∈ 𝔖.D'.Ω j :=
    𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff z j).2 hz)
  have hRM' : (S.L : ℝ) ≤ 𝔖.D'.toDomSeq.RM := by
    rw [𝔖.D'.toDomSeq_RM]
    exact_mod_cast (by omega : S.L ≤ R' * S.L ^ e')
  rcases Nat.lt_or_ge (𝔖.D'.toDomSeq.sc x) 2 with h₁ | h₁
  · have h₂ : 𝔖.D'.toDomSeq.sc x = 1 := by omega
    rw [h₂, pow_one] at hpx
    exact hpY (hcol p x (hΩ h₂.ge) (by omega))
  · have h₂ : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc p + 1 :=
      𝔖.D'.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' hpx
    exact hpY (hcol.Ω_one_subset (hΩ (by omega)))

/-- **The conditions of a base read the form on the bonds of `X`**: for a site `x` of `Y'` they are the same
for two forms which are equal on the bonds of `X`. -/
theorem isFormBoundAt_congr_form [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {βd : ℝ} {U : Config N S.size} {c c' : Form1 N S.size}
    (h : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 = c' b.1 b.2) {x : Site S.size} (hx : x ∈ 𝔖.Y) {τ : ℝ}
    (hc : 𝔖.IsFormBoundAt βd U c x x τ) : 𝔖.IsFormBoundAt βd U c' x x τ := by
  have key {p : Site S.size} (hp : ∀ z, dinf z p ≤ 2 → z ∈ 𝔖.X) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U c i p = gradU (S.spacing 0 : ℂ) U c' i p := by
    have h₀ : dinf (p + unit S.size i.1) p ≤ 1 := dinf_add_unit p i.1
    have h₁ : dinf (p + unit S.size i.2) p ≤ 1 := dinf_add_unit p i.2
    have h₂ : dinf (p + unit S.size i.1 + unit S.size i.2) p ≤ 2 :=
      (dinf_triangle _ (p + unit S.size i.1) p).trans (Nat.add_le_add (dinf_add_unit _ i.2) h₀)
    have e₁ : c i.2 p = c' i.2 p := h (i.2, p) (mem_bondsIn.2
      ⟨hp p ((dinf_self p).trans_le (by norm_num)), hp _ (h₁.trans (by norm_num))⟩)
    have e₂ : c i.2 (p + unit S.size i.1) = c' i.2 (p + unit S.size i.1) :=
      h (i.2, p + unit S.size i.1) (mem_bondsIn.2 ⟨hp _ (h₀.trans (by norm_num)), hp _ h₂⟩)
    simp only [gradU, Dfw, e₁, e₂]
  have hx₂ (z : Site S.size) (hz : dinf z x ≤ 2) : z ∈ 𝔖.X := hX x hx z (hz.trans (by norm_num))
  have hval (μ : Fin 4) : c μ x = c' μ x := h (μ, x) (mem_bondsIn.2
    ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx μ⟩)
  refine ⟨?_, fun z hz γ hγ hd ↦ ?_⟩
  · have e₁ : unitNorm U c' (𝔖.D.spacingAt x) x = unitNorm U c (𝔖.D.spacingAt x) x := by
      simp only [unitNorm, hval, key hx₂]
    rw [e₁]; exact hc.1
  · have hz₂ (w : Site S.size) (hw : dinf w z ≤ 2) : w ∈ 𝔖.X := by
      by_cases hzY : z ∈ 𝔖.Y
      · exact hX z hzY w (hw.trans (by norm_num))
      · have h₁ : d1 x z ≤ 1 := hd.trans_eq (by rw [hsc x hx z hd hzY, pow_zero])
        have h₂ : dinf z x ≤ 1 := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans h₁)
        exact hX x hx w ((dinf_triangle w z x).trans (Nat.add_le_add hw h₂))
    have e₁ : gradIncrement U c' x z γ = gradIncrement U c x z γ := by
      simp only [gradIncrement, key hx₂, key hz₂]
    rw [e₁]; exact hc.2 z hz γ hγ hd

/-- The norm of the sources at a site of `Y'`. -/
theorem unitNorm_le_weightedUnitNorm [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ}
    {U : Config N S.size} {A : Form1 N S.size} {x : Site S.size} (hx : x ∈ 𝔖.Y) :
    unitNorm U A (𝔖.D.spacingAt x) x ≤ 𝔖.weightedUnitNorm δ U A x := by
  have h := le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := U) (c := A) (x := x)
    (𝔖.Y_subset_plusSites hx)
  rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h

variable [NeZero N]

/-- On the bonds of `X` which are not bonds of `Y'` the field `𝔶_s` is `s𝒜`. -/
theorem form_eq_smul_move [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} (hG : G.LieInput)
    {Z : MinimiserCentre G S} {I : FlowArgument N S} {s : ℂ} (hs : ‖s‖ ≤ 1)
    (g : Site S.size → (Mat)ˣ) {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn 𝔖.Y)
    (hm : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ 1 / 2) :
    logForm I.config (𝔖.flowConfig hG Z I s g) b.1 b.2 = s • I.move b.1 b.2 := by
  refine logForm_eq_of_eq_expU_mul (X := s • I.move b.1 b.2) (ite_eq_right hb) ?_
  have h₀ := S.spacing_pos 0
  have h₁ : S.spacing 0 * ‖s • I.move b.1 b.2‖ ≤ S.spacing 0 * ‖I.move b.1 b.2‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs) h₀.le
  linarith only [h₁, hm, Real.log_two_gt_d9]

/-- **The sup bound of `𝔶_s`** on the bonds of `X`, for sources of at most `ϑ'`. -/
theorem IsFlowState.mul_norm_form_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} (hG : G.LieInput)
    {δ βd C c : ℝ} {U : Config N S.size} {Z : MinimiserCentre G S} {I : FlowArgument N S} {s : ℝ}
    {g : Site S.size → (Mat)ˣ} (hst : 𝔖.IsFlowState hG δ βd C c U Z I s g) (hC : 0 ≤ C) {ϑ' : ℝ}
    (hϑ' : 0 ≤ ϑ') (hϑ'₁ : ϑ' ≤ 1 / 2) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hn : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U I.move x + 𝔖.dataNorm δ I.exponent x ≤ ϑ')
    (hmove₀ : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖I.move b.1 b.2‖ ≤ ϑ') :
    ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖logForm I.config (𝔖.flowConfig hG Z I s g) b.1 b.2‖ ≤
      (C + 1) * ϑ' := by
  intro b hb
  have h₀ := S.spacing_pos 0
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs]; exact hs₁
  by_cases hbY : b ∈ bondsIn 𝔖.Y
  · have hx := (mem_bondsIn.1 hbY).1
    have h₁ : S.spacing 0 * ‖logForm I.config (𝔖.flowConfig hG Z I s g) b.1 b.2‖ ≤
        𝔖.D.spacingAt b.2 * ‖logForm I.config (𝔖.flowConfig hG Z I s g) b.1 b.2‖ :=
      mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)
    have h₂ := mul_norm_le_unitNorm (U := U) (c := logForm I.config (𝔖.flowConfig hG Z I s g))
      (x := b.2) (𝔖.D.spacingAt_pos b.2).le b.1
    have h₃ : C * s * (𝔖.weightedUnitNorm δ U I.move b.2 + 𝔖.dataNorm δ I.exponent b.2) ≤ C * ϑ' :=
      mul_le_mul (mul_le_of_le_one_right hC hs₁) (hn b.2 hx)
        (add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg) hC
    linarith only [h₁, h₂, h₃, (hst.isFormBoundAt b.2 hx).1, hϑ']
  · rw [form_eq_smul_move hG hsn g hbY ((hmove₀ b hb).trans hϑ'₁), norm_smul]
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg (I.move b.1 b.2)) hsn)
      h₀.le
    have h₂ := mul_nonneg hC hϑ'
    linarith only [h₁, h₂, hmove₀ b hb]

/-- **The configuration of the flow is a base** (Core, `lem:collar-flow`, the continuity argument): let the
bounds of the flow hold at `s` in `[0, 1]` with the numbers `C` and `c`, for an argument with the bound `ϑ'`,
over a reference field with the constant `t`.  If `t` and `ϑ'` are at most a number `ϑ > 0`, then `W_s` is a
base over the reference field with the constant `C_τ(t + ϑ')`, and its form `𝐒_s` differs from the form of
`e^{isa₀𝒜}W₀` by at most `C_τϑ'/a`.  Moreover `‖Ad_{g_s}^{±1}‖ ≤ 3` on `Y'`, and at the points of the blocks `g_s - 1` is at
most `c(b/a)ϑ'`. -/
theorem exists_isBaseRep_of_isFlowState [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate)
    (hβ₁ : ν.βd < 1) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ ϑ Cτ ϱ : ℝ, 0 < ϑ ∧ 1 ≤ Cτ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' → S.L ≤ R * S.L ^ e →
        (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
        ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
        ∀ {τ₀ ϑ' : ℝ} {I : FlowArgument N S}, 0 ≤ ϑ' → ϑ' ≤ ϑ → 𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I →
        ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {g : Site S.size → (Mat)ˣ},
        𝔖.IsFlowState hG ν.rate ν.βd C c (U.extend 1).toConfig Z I s g →
        IsBaseRep 𝔖 hG ν.βd (Cτ * (t + ϑ')) (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g) ∧
        (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt x *
          ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g) μ x -
            logForm (U.extend 1).toConfig
              (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) μ x‖ ≤ Cτ * ϑ') ∧
        (∀ x ∈ 𝔖.Y, ∀ X : Mat, ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖) ∧
        ∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x = x →
          ‖(g x : Mat) - 1‖ ≤ c * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * ϑ' := by
  obtain ⟨cM, KM, hcM, hKM, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨ϑJ, CJ, ϱ, hϑJ, hCJ, hJ⟩ := hS.exists_current_expMul_le hL hK hν₀ hν₁ hνr hνb
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = nearFactor L ν.rate := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact one_le_nearFactor (by omega) hδ
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = min (1 / 256) (min cM ϑJ) := ⟨_, rfl⟩
  have hq₀p : 0 < q₀ := by rw [hq₀]; exact lt_min (by norm_num) (lt_min hcM hϑJ)
  have hq₁ : q₀ ≤ 1 / 256 := by rw [hq₀]; exact min_le_left _ _
  have hq₂ : q₀ ≤ cM := by rw [hq₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hq₃ : q₀ ≤ ϑJ := by rw [hq₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (C + 1) * F + 3 * (L : ℝ) ^ 2 + KM + 10 * c + 1 := ⟨_, rfl⟩
  have hCF : 0 ≤ (C + 1) * F := by positivity
  have hQ₁ : 1 ≤ Q := by rw [hQ]; linarith only [hCF, hKM, hc, sq_nonneg (L : ℝ)]
  refine ⟨q₀ / Q, 11000 * (F * (C + 1)) + CJ * (2 + C + KM) + 8 * C + 9, ϱ, by positivity,
    by linarith only [mul_nonneg (zero_le_one.trans hF₁) (by linarith only [hC] : 0 ≤ C + 1),
      mul_nonneg hCJ (by linarith only [hC, hKM] : 0 ≤ 2 + C + KM), hC], ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize hϱ hRM₁ hX heM₁ hsupp t ht htϑ U hU Z hZ τ₀ ϑ' I hϑ'
    hϑ'ϑ hI s hs hs₁ g hst
  obtain rfl := hSL
  -- the numbers
  have hQϑ {z : ℝ} (hz : z ≤ q₀ / Q) : Q * z ≤ q₀ := by
    rwa [← le_div_iff₀' (zero_lt_one.trans_le hQ₁)]
  have hQt := hQϑ htϑ
  have hQϑ' := hQϑ hϑ'ϑ
  have hle {a z : ℝ} (ha : a ≤ Q) (hz : 0 ≤ z) (hz' : Q * z ≤ q₀) : a * z ≤ q₀ :=
    (mul_le_mul_of_nonneg_right ha hz).trans hz'
  have hL₂ : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := sq_nonneg _
  have hC₁ : C + 1 ≤ Q := by
    have h₁ := mul_le_mul_of_nonneg_left hF₁ (by linarith only [hC] : 0 ≤ C + 1)
    rw [hQ]; linarith only [h₁, hL₂, hKM, hc]
  have hϑq : ϑ' ≤ q₀ := by have := hle hQ₁ hϑ' hQϑ'; linarith only [this]
  have htq : t ≤ q₀ := by have := hle hQ₁ ht hQt; linarith only [this]
  have hτ₀ : τ₀ ≤ ϑ' := hI.le
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hmT : 2 ≤ S.mT := K.two_le_eM₁.trans (hfit.eM₁_le.trans he')
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hϱ' : ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) := by
    refine hϱ.trans ?_
    have h₁ : S.L ^ e' ≤ R' * S.L ^ e' := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h₁
  have hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y →
      𝔖.D'.toDomSeq.sc x = 0 := fun x _ p hp hpY ↦ sc_eq_zero_of_notMem hcol hRM hp hpY
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have h₀ := S.spacing_pos 0
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs]; exact hs₁
  -- the source
  obtain ⟨W, hW⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Form1 N S.size, y = logForm I.config W := ⟨_, rfl⟩
  have hsrc := hI.isFlowSource
  have hbase := hI.isFlowBase.isBaseRep
  have hn (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x + 𝔖.dataNorm ν.rate I.exponent x ≤
        ϑ' := hsrc.norm_le x hx
  have hn₀ (x : Site S.size) :
      0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x := add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg
  have hform₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.form b.1 b.2‖ ≤ ϑ' :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) h₀.le).trans (hI.norm_le b hb)
  have hmove₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ ϑ' :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) h₀.le).trans (hI.norm_le b hb)
  -- the field `𝔶_s`
  have hyb (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig y x x
      (C * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x)) := by
    rw [hy, hW]
    exact (hst.isFormBoundAt x hx).mono (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC hs₁) (hn₀ x))
  have hyϑ (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ C * ϑ' :=
    (hyb x hx).1.trans (mul_le_mul_of_nonneg_left (hn x hx) hC)
  have hyA (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) (hbY : b ∉ bondsIn 𝔖.Y) :
      y b.1 b.2 = (s : ℂ) • I.move b.1 b.2 := by
    rw [hy, hW]
    exact form_eq_smul_move hG hsn g hbY ((hmove₀ b hb).trans (by linarith only [hϑq, hq₁]))
  have hy₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖y b.1 b.2‖ ≤ (C + 1) * ϑ' := by
    rw [hy, hW]
    exact hst.mul_norm_form_le hG hC hϑ' (hϑq.trans (hq₁.trans (by norm_num))) hs hs₁ hn hmove₀ b hb
  have hyq := hle hC₁ hϑ' hQϑ'
  have hyl (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : y b.1 b.2 ∈ G.lieC := by
    rw [hy, hW]; exact hst.form_mem b hb
  -- the configuration over the reference field
  have hac : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hprod (A₁ A₀ : Form1 N S.size) (V : Config N S.size) (b : Fin 4 × Site S.size)
      (h₁ : S.spacing 0 * ‖A₁ b.1 b.2‖ ≤ 1 / 256) (h₂ : S.spacing 0 * ‖A₀ b.1 b.2‖ ≤ 1 / 256)
      (hV : V b.1 b.2 = expMul (S.spacing 0 : ℂ) A₁ (expMul (S.spacing 0 : ℂ) A₀
        (U.extend 1).toConfig) b.1 b.2) :
      logForm (U.extend 1).toConfig V b.1 b.2 = movedForm (S.spacing 0) A₁ A₀ b.1 b.2 ∧
        V b.1 b.2 = expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) A₁ A₀)
          (U.extend 1).toConfig b.1 b.2 := by
    have h₃ : V b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) •
        movedForm (S.spacing 0) A₁ A₀ b.1 b.2) * (U.extend 1).toConfig b.1 b.2 := by
      rw [expU_movedForm (h₁.trans_lt (by norm_num)) (h₂.trans_lt (by norm_num)), hV, mul_assoc]
      rfl
    refine ⟨logForm_eq_of_eq_expU_mul h₃ ?_, h₃⟩
    have h₄ := mul_norm_movedForm_le (S := S) (x := b.2) (μ := b.1) le_rfl h₁ h₂ le_rfl le_rfl
    linarith only [h₄, Real.log_two_gt_d9]
  have hWb (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      W b.1 b.2 = expMul (S.spacing 0 : ℂ) y I.config b.1 b.2 := by
    rw [hy, hW]; exact hst.eq_expMul b hb
  have hcfg (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : I.config b.1 b.2 =
      expMul (S.spacing 0 : ℂ) I.form (U.extend 1).toConfig b.1 b.2 := hbase.eq b hb
  have hB (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      logForm (U.extend 1).toConfig W b.1 b.2 = movedForm (S.spacing 0) y I.form b.1 b.2 ∧
        W b.1 b.2 = expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y I.form)
          (U.extend 1).toConfig b.1 b.2 :=
    hprod y I.form W b ((hy₀ b hb).trans (hyq.trans hq₁)) ((hform₀ b hb).trans (hϑq.trans hq₁))
      ((hWb b hb).trans (congrArg (expU ((Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2) * ·) (hcfg b hb)))
  -- the bounds of the form
  have hformq (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig I.form x x ϑ' :=
    IsFormBoundAt.mono (𝔖 := 𝔖) ⟨hbase.unitNorm_le x hx, hbase.gradIncrement_le x hx⟩ hτ₀
  have hBx (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig
      (logForm (U.extend 1).toConfig W) x x (11000 * (F * (C + 1)) * ϑ' + ϑ') := by
    have h₁ : F * ((C + 1) * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x)) ≤ F * (C + 1) * ϑ' := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hn x hx) (by positivity)
    have h₂ := isFormBoundAt_movedForm_flow (𝔖 := 𝔖) (δ := ν.rate) (βd := ν.βd) hδ hβ₁ hRM₁
      (by omega) hX hsc hUg (y := y) (Y := I.form) (A := I.move) (E := I.exponent) (s := (s : ℂ))
      (C := C + 1) (hsn.trans (by linarith only [hC])) hyA
      (fun z hz ↦ (hyb z hz).mono (mul_le_mul_of_nonneg_right (by linarith only) (hn₀ z))) hx
      (by
        rw [← hF, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hn x hx) (by positivity)).trans ?_
        refine (hle ?_ hϑ' hQϑ').trans (hq₁.trans (by norm_num))
        rw [hQ]; linarith only [hL₂, hKM, hc])
      ((hformq x hx).mono (hϑq.trans (hq₁.trans (by norm_num))))
      (fun p hp ↦ (unitNorm_near_le_of_values (𝔖 := 𝔖) hRM₁ hX hsc hUg hϑ'
        (fun z hz ↦ (hformq z hz).1) hform₀ hx hp).trans
          ((hle (by rw [hQ]; linarith only [hCF, hKM, hc]) hϑ' hQϑ').trans (hq₁.trans (by norm_num))))
    rw [← hF] at h₂
    have h₃ := h₂.add (hformq x hx)
    rw [sub_add_cancel] at h₃
    exact (isFormBoundAt_congr_form hX hsc (fun b hb ↦ (hB b hb).1.symm) hx h₃).mono
      (by linarith only [h₁])
  -- the transformation
  have hratio (x : Site S.size) : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ 1 :=
    (div_le_one (𝔖.D.spacingAt_pos x)).2 (𝔖.spacingAt_le x)
  have hratio₀ (x : Site S.size) : 0 ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x :=
    div_nonneg (𝔖.D'.spacingAt_pos x).le (𝔖.D.spacingAt_pos x).le
  have hθ (x : Site S.size) (hx : x ∈ 𝔖.Y) : ‖((g x * (I.gauge x)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤
      c * (𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) / 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x)) * ϑ' := by
    refine (hst.norm_gauge_sub_one_le x hx ϑ' fun z hz _ ↦ hn z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc hs₁) (hratio₀ _)) hϑ'
  have hAd (x : Site S.size) (hx : x ∈ 𝔖.Y) (X : Mat) :
      ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖ := by
    obtain ⟨v, hv⟩ : ∃ v : (Mat)ˣ, v = g x * (I.gauge x)⁻¹ := ⟨_, rfl⟩
    have h₁ : ‖(v : Mat) - 1‖ ≤ 1 / 10 := by
      rw [hv]
      refine (hθ x hx).trans ?_
      have h₂ : c * (𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) / 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x)) * ϑ' ≤
          c * ϑ' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc (hratio _)) hϑ'
      have h₃ : 10 * c * ϑ' ≤ q₀ := hle (by rw [hQ]; linarith only [hCF, hL₂, hKM]) hϑ' hQϑ'
      linarith only [h₂, h₃, hq₁]
    have h₂ : ‖(v : Mat)‖ ≤ 1 + 1 / 10 := norm_le_one_add_of_sub h₁
    have h₃ : ‖((v⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 1 + 2 * (1 / 10) :=
      norm_le_one_add_of_sub (v.norm_inv_sub_one_le_two_mul h₁ (by norm_num))
    have hv₁ (Y : Mat) : ‖Ad v Y‖ ≤ 3 / 2 * ‖Y‖ := by
      have h₄ : ‖Ad v Y‖ ≤ (1 + 1 / 10) * ‖Y‖ * (1 + 2 * (1 / 10)) := by
        rw [Ad]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) h₃ (norm_nonneg _) (by positivity))
      linarith only [h₄, norm_nonneg Y]
    have hv₂ (Y : Mat) : ‖Ad v⁻¹ Y‖ ≤ 3 / 2 * ‖Y‖ := by
      have h₄ : ‖Ad v⁻¹ Y‖ ≤ (1 + 2 * (1 / 10)) * ‖Y‖ * (1 + 1 / 10) := by
        rw [Ad, inv_inv]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))) h₂ (norm_nonneg _) (by positivity))
      linarith only [h₄, norm_nonneg Y]
    have hg : g x = v * I.gauge x := by rw [hv, inv_mul_cancel_right]
    have h₅ := hI.isFlowBase.norm_Ad_le x hx
    constructor
    · rw [hg, Ad_mul]
      linarith only [hv₁ (Ad (I.gauge x) X), (h₅ X).1]
    · rw [hg, mul_inv_rev, Ad_mul]
      linarith only [(h₅ (Ad v⁻¹ X)).2, hv₂ X]
  have hWY : EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ) y I.config)
      ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) := fun b hb ↦ by
    have h₁ : b ∈ bondsIn 𝔖.X := mem_bondsIn.2
      ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
    rw [← hWb b h₁, hW]
    exact ite_eq_left hb
  -- the data on the path
  have hdatI := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htq.trans hq₂) hZ (q := ϑ') hϑ'
    (hϑq.trans hq₂) hbase hτ₀ hsrc (s := (s : ℂ)) (mul_le_of_le_one_left hϑ' hsn)
  have hunit (x : Site S.size) (hx : x ∈ 𝔖.Y) (B : Form1 N S.size) {q : ℝ}
      (hB : unitNorm (U.extend 1).toConfig B (𝔖.D.spacingAt x) x ≤ q) (μ : Fin 4) :
      𝔖.D.spacingAt x * ‖B μ x‖ ≤ q :=
    (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans hB
  have hCτ : 0 ≤ 11000 * (F * (C + 1)) := by positivity
  have hCJ' : 0 ≤ CJ * (2 + C + KM) := mul_nonneg hCJ (by linarith only [hC, hKM])
  have hsum : 0 ≤ t + ϑ' := add_nonneg ht hϑ'
  rw [← hW]
  refine ⟨⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx μ ↦ ?_, hAd, fun x hx hbc ↦ ?_⟩
  · rw [(hB b hb).2]
    change _ = expU ((Complex.I * (S.spacing 0 : ℂ)) • logForm (U.extend 1).toConfig W b.1 b.2) *
      (U.extend 1).toConfig b.1 b.2
    rw [(hB b hb).1]
    rfl
  · rw [(hB b hb).1]
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG
      ((G.lieCSubmodule hG).smul_mem _ (hyl b hb))
      ((G.lieCSubmodule hG).smul_mem _ (hbase.form_mem b hb)) ?_ ?_)
    · rw [norm_smul, hac]
      exact ((hy₀ b hb).trans (hyq.trans hq₁)).trans_lt (by norm_num)
    · rw [norm_smul, hac]
      exact ((hform₀ b hb).trans (hϑq.trans hq₁)).trans_lt (by norm_num)
  · refine (hBx x hx).1.trans ?_
    linarith only [mul_nonneg hCτ ht, mul_nonneg hCJ' hsum, mul_nonneg hC hsum, hsum, ht, hϑ',
      mul_nonneg hCτ hϑ']
  · have h₁ := hJ 𝔖 hmT hfit (by have := S.L_pos; omega) hϱ' hsize hR' hsupp ht (htq.trans hq₃)
      hU.mem_regularFields hZ hbase (fun b hb ↦ (hform₀ b hb).trans (hϑq.trans hq₃))
      (σ := (C + 1) * ϑ') (by positivity) (hyq.trans hq₃) (y := y) hyl (fun b hb _ ↦ hy₀ b hb)
      (η := KM * ϑ') (mul_nonneg (zero_le_one.trans hKM) hϑ')
      ((hle (by rw [hQ]; linarith only [hCF, hL₂, hc]) hϑ' hQϑ').trans hq₃) (V := I.dataAt s)
      hdatI.2 (g := g) hst.gauge_mem (fun x hx X ↦ (hAd x hx X).1.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))) hWY x hx
    have h₂ : (fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x) =
        fun μ ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y I.config) μ x :=
      funext fun μ ↦ current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG (D := 𝔖.X) (b := (μ, x)) hWb
        (𝔖.mem_innerBondsIn_X hx μ)
    rw [h₂]
    have h₃ : 0 ≤ KM := zero_le_one.trans hKM
    have h₄ := mul_nonneg (mul_nonneg hCJ hC) ht
    have h₅ := mul_nonneg (mul_nonneg hCJ h₃) ht
    have h₆ := mul_nonneg hCJ hϑ'
    have h₇ := mul_nonneg hCJ ht
    linarith only [h₁, h₄, h₅, h₆, h₇, hτ₀, mul_nonneg hCτ hsum, mul_nonneg hC hsum, ht, hϑ']
  · exact ((hBx x hx).mono (by
      linarith only [mul_nonneg hCτ ht, mul_nonneg hCJ' hsum, mul_nonneg hC hsum, hsum, ht, hϑ'])).2
  · have hb : (μ, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx μ⟩
    have h₁ := unitNorm_smul_le (U := (U.extend 1).toConfig) (c := I.move) (x := x)
      (𝔖.D.spacingAt_pos x).le (s : ℂ)
    have h₂ : unitNorm (U.extend 1).toConfig I.move (𝔖.D.spacingAt x) x ≤ ϑ' :=
      (unitNorm_le_weightedUnitNorm (δ := ν.rate) hx).trans
        ((le_add_of_nonneg_right dataNorm_nonneg).trans (hn x hx))
    have h₃ : unitNorm (U.extend 1).toConfig ((s : ℂ) • I.move) (𝔖.D.spacingAt x) x ≤ ϑ' :=
      h₁.trans ((mul_le_of_le_one_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le) hsn).trans h₂)
    have h₄ := hunit x hx ((s : ℂ) • I.move) h₃ μ
    have h₅ := hunit x hx I.form (hformq x hx).1 μ
    have h₆ := hunit x hx y (hyϑ x hx) μ
    have ha : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
    have hϑ₂ : ϑ' ≤ 1 / 256 := hϑq.trans hq₁
    have hCϑ : C * ϑ' ≤ 1 / 256 := by linarith only [hyq, hq₁, hϑ']
    have h₇ := (hprod ((s : ℂ) • I.move) I.form
      (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) (μ, x)
      ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (h₄.trans hϑ₂))
      ((hform₀ _ hb).trans hϑ₂)
      (congrArg (expU ((Complex.I * (S.spacing 0 : ℂ)) • ((s : ℂ) • I.move) μ x) * ·)
        (hcfg (μ, x) hb))).1
    have h₈ := mul_norm_movedForm_le ha h₄ h₅ hϑ₂ hϑ₂
    have h₉ := mul_norm_movedForm_le ha h₆ h₅ hCϑ hϑ₂
    have e₁ : logForm (U.extend 1).toConfig W μ x = movedForm (S.spacing 0) y I.form μ x :=
      (hB (μ, x) hb).1
    have e₂ : logForm (U.extend 1).toConfig
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) μ x =
          movedForm (S.spacing 0) ((s : ℂ) • I.move) I.form μ x := h₇
    rw [e₁, e₂]
    have h₁₀ := mul_le_mul_of_nonneg_left (norm_sub_le (movedForm (S.spacing 0) y I.form μ x)
      (movedForm (S.spacing 0) ((s : ℂ) • I.move) I.form μ x)) (𝔖.D.spacingAt_pos x).le
    linarith only [h₈, h₉, h₁₀, mul_nonneg hCτ hϑ', mul_nonneg hCJ' hϑ', mul_nonneg hC hϑ', hϑ']
  · have h₁ := hθ x hx
    have h₂ : I.gauge x = 1 := by
      have h₃ := hI.isFlowBase.gauge_bc x hx
      rwa [hbc] at h₃
    rwa [h₂, inv_one, mul_one, hbc] at h₁

end CoreLean.WilsonLoop.LocalisedSetting
