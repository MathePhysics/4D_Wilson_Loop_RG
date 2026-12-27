module

public import CoreLean.WilsonLoop.Core.BoxActionCritical
public import CoreLean.WilsonLoop.Core.ComplexComparisonPair
public import CoreLean.WilsonLoop.Core.OldRegionWeight
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation

/-!
# The action at the critical fields of two data — `prop:comparison`(ii)

Let `U₁`, `U₂` be critical on one support for the regular data `V₁` and for `e^{iB}V₁`.  They are
given up to gauge transformations only, and nothing is known of their distance.  By
`thm:minimiser`(ii) and `eq:comparison` the second is a gauge transform of a move of the first, so
that a weighted action differs at the two by the size of `B`, seen from the plaquettes of the weight
(`lem:weighted-action`).  The decay is that of `eq:comparison`: a field `B` on far bonds contributes
little.

## Main statements

* `CoreLean.WilsonLoop.IsCritical.plaquetteActionOn_eq_of_isMinimal`: the critical fields of regular
  data have one weighted action.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_critical_sub_le`: the
  comparison of the actions.

## References

* Core, `prop:comparison`(ii), `eq:comparison`, `thm:minimiser`(ii), `lem:weighted-action`,
  `lem:action`(ii), `prop:wilson-local-complex` (Step B, (B0)).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The critical fields of regular data have one weighted action** (Core, `thm:minimiser`(ii),
`lem:action`(ii)): with any weight it is that of any configuration which on the bonds of the support
is a minimal field. -/
theorem IsCritical.plaquetteActionOn_eq_of_isMinimal {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (h₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U U' : SupportField G W} (hU : IsCritical hr D W hG a₀v V U)
    (hU' : IsMinimal hr D W hG a₀v V U') {F : Config N S.size}
    (hF : ∀ b (hb : b ∈ bondsIn W), (U' ⟨b, hb⟩ : GLN) = F b.1 b.2) {Y : Finset (Site S.size)}
    (hY : Y ⊆ W) (ζ : Site S.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn Y ζ (U.extend 1).toConfig = plaquetteActionOn Y ζ F := by
  obtain ⟨u, -, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1
    ((H.isCritical_iff_mem_orbit h₁ le_rfl hV hU' U).1 hU)
  refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := fun x ↦ (u x : GLN)) fun b hb ↦ ?_
  have hbW := bondsIn_mono hY hb
  rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hbW, Config.gauge, ← hF b hbW]
  rfl

/-- **The action at the critical fields of two data** (Core, `prop:comparison`(ii), `eq:comparison`,
with `lem:weighted-action`): there are `δ > 0`, `C ≥ 0`, `ϱ` and `c > 0`, depending on the numbers
`K` of `thm:minimiser` and `Kd` of `lem:support-moved-minimiser` only, with the following property.
Let `W` be a support of a sequence of the numbers `K` with `RM ≥ ϱ`.  Let `V₁` be data which are
regular on `W` with the constant `c`, let `V₂ = e^{iB}V₁` on the bonds of the layers in `W` with
`‖B‖_∞ ≤ c`, and let `U₁`, `U₂` be critical on `W` for `V₁` and `V₂`.  Let `|ζ| ≤ ω_x` be a weight
on the plaquettes in `Y ⊆ W` based at `x` which vanishes unless `x` lies in `Q`, and let `B`, seen
from the points `x` of `Q`, have the growth `δ` with the number `κ_x`.  Then

`|A(ζ, U₂) - A(ζ, U₁)| ≤ C ∑_{x ∈ Q} ω_x κ_x (a₀/a_i)⁴`, `i` the layer of `x`. -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_critical_sub_le
    [ConnectedSpace G.carrier] {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C ϱ c : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V₁ V₂ : Data G S⦄,
      IsRegularData hr D W.sites V₁ c →
      ∀ {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}, ‖D.lieRows hG B‖ ≤ c →
      V₂.EqOnLayers D W.sites (Data.expMul hG B V₁) →
      ∀ {U₁ U₂ : SupportField G W.sites}, IsCritical hr D W.sites hG K.a₀v V₁ U₁ →
      IsCritical hr D W.sites hG K.a₀v V₂ U₂ →
      ∀ {Y : Finset (Site S.size)}, Y ⊆ W.sites → ∀ {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
        {w₀ : Site S.size → ℝ}, (∀ x, 0 ≤ w₀ x) → (∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) →
      ∀ {Q : Finset (Site S.size)}, (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) →
      ∀ {κ : Site S.size → ℝ}, (∀ x ∈ Q, 0 ≤ κ x) →
      (∀ x ∈ Q, D.RowGrowthLE (D.lieRows hG B) δ (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) →
      ‖plaquetteActionOn Y ζ (U₂.extend 1).toConfig -
          plaquetteActionOn Y ζ (U₁.extend 1).toConfig‖ ≤
        C * ∑ x ∈ Q, w₀ x * κ x * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 := by
  obtain ⟨δ, C, ϱ, c₀, hδ, hC, hc₀, H₁⟩ := hK.exists_norm_plaquetteActionOn_pair_sub_le Kd
  obtain ⟨c₁, C₁, hc₁, hC₁, H₂⟩ := exists_isRegularData_expMul hr hG L
  have ha₁ := K.a₁v_pos
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 1 ≤ Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 512 * (Real.sqrt N * ((L : ℝ) ^ 2 * |K.B₃|) + 1) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (c₀ / 9) c₁) (min (min (K.a₁v / C₁) (K.a₁v / (9 * Kd.Cd')))
    (min (min (1 / 8) m⁻¹) (1 / (4096 * C + 4097)))) := ⟨_, rfl⟩
  have hcle := hc.le
  simp only [le_min_iff] at hcle
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩, h₇⟩ := hcle
  have hcpos : 0 < c := by rw [hc]; positivity
  rw [le_div_iff₀ (by positivity)] at h₃ h₄ h₇
  rw [le_inv_comm₀ hcpos hm₀, ← one_div, le_div_iff₀ hcpos] at h₆
  have hca : 9 * c ≤ K.a₁v := by nlinarith
  refine ⟨δ, 504 * C, ϱ, c, hδ, by positivity, hcpos, ?_⟩
  intro S e he R _ D hD hMc hR hϱ heM₁ W V₁ V₂ hV₁ B hB hV₂ U₁ U₂ hU₁ hU₂ Y hY ζ w₀ hw₀ hζ Q hQ κ hκ
    hgrow
  have hM := hK.minimiserHyp hD W
  have hL := hD.L_eq
  have hRM := hM.two_mul_L_le
  have hR₂ : 5 < K.R₂ := by
    have := K.twentyOne_mul_le_R₂
    have := S.L_pos
    omega
  have h9 := hV₁.mono (show c ≤ 9 * c by linarith)
  -- the base at `V₁`
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v
    K.a₁v V₁ := ⟨_, rfl⟩
  have hmin₀ : IsMinimal hr D W.sites hG K.a₀v V₁ U₀ :=
    hU₀ ▸ hM.isMinimal_axialMinimiser _ (h9.mono hca)
  have hbase : D.IsSupportBackgroundBase hG W.sites K.a₀v V₁ (U₀.extend 1) (Kd.Cd * (9 * c))
      Kd.B₆ :=
    hS D hD heM₁ W hMc hR V₁ U₀ (9 * c) (by positivity) (by linarith) h9 hmin₀ _
      (SupportField.restrict_extend _ _)
  obtain ⟨Z, hZ⟩ : ∃ Z : MinimiserCentre G S, Z = ⟨V₁, U₀.extend 1, Kd.Cd * (9 * c), Kd.B₆⟩ :=
    ⟨_, rfl⟩
  have hreg : D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z := by
    subst hZ
    exact ⟨h9.mono hca, (SupportField.restrict_extend _ _).trans hU₀, hbase⟩
  -- the data `e^{iB}V₁` and their minimal field about the base
  have hBc (c' : LBond D.toSeqDom) : ‖D.lieRows hG B c'‖ ≤ c := (norm_le_pi_norm _ c').trans hB
  have hregB : IsRegularData hr D W.sites (Data.expMul hG B V₁) K.a₁v :=
    (H₂ hL D (by omega) W (one_le_two.trans K.two_le_eM₁) hR₂ hcpos.le h₂ hV₁ B
      fun j hj b hb _ _ ↦ by rw [← D.lieRows_toLBond B hj b hb]; exact hBc _).mono (by linarith)
  obtain ⟨U', hU', hU'val, -⟩ := hbase.exists_isMinimal_complexAxialMinimiser hr
    (V := Data.expMul hG B V₁) hRM hM.a₀v_nonneg hM.a₀v_le hM.hasCollar
    (by
      rw [← DomainSeq.layerRows_toLayer, DomainSeq.toLayer_expMul,
        DomainSeq.layerRows_retainedBackgroundMovedData (by linarith [Real.log_two_gt_d9])]
      exact ⟨DomainSeq.lieRows_mem_lie _, hB.trans (by nlinarith)⟩)
    fun c' ↦ by
      rw [DomainSeq.toLayer_expMul, retainedBackgroundMovedData, mul_inv_cancel_right]
      linarith [norm_expU_I_smul_sub_one_le_two_mul ((hBc c').trans (by linarith)), hBc c']
  have hact₂ := ((hM.containsLayerBlocks.isCritical_congr hV₂).1
    hU₂).plaquetteActionOn_eq_of_isMinimal hM.minimalOrbit ha₁.le hregB hU' hU'val hY ζ
  have hact₁ := hU₁.plaquetteActionOn_eq_of_isMinimal hM.minimalOrbit ha₁.le (h9.mono hca) hmin₀
    (F := (U₀.extend 1).toConfig)
    (fun b hb ↦ by rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb]) hY ζ
  -- the plaquettes of the base
  have hB₃ : U₀ ∈ regularFields D W.sites hG (|K.B₃| * c) :=
    regularFields_mono (mul_le_mul_of_nonneg_right (le_abs_self _) hcpos.le)
      (hU₀ ▸ hM.axialMinimiser_mem_regularFields _ hcpos.le (by linarith) hV₁)
  have hzero : retainedBackgroundMovedData (V₁.toLayer D) 0 = V₁.toLayer D := by
    funext c'
    simp [retainedBackgroundMovedData]
  have key := H₁ hD hϱ W (a := 9 * c) (a₁ := 9 * c) (t := 0) (s := c) (by linarith) le_rfl le_rfl
    hcpos.le (by linarith) hreg (by rw [hZ]; exact h9) (by rw [hZ]) (by rw [hZ]) h9
    (fun c' ↦ by rw [hZ]; simp) hU₀ hY hw₀ hζ hQ (α := fun _ ↦ (L : ℝ) ^ 2 * (|K.B₃| * c))
    (β := fun _ ↦ c) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by rw [hm] at h₆; nlinarith [Real.sqrt_nonneg N])
    (fun p hp _ ↦ by
      have := D.plaqDev_extend_le_of_mem_regularFields_sc hG (by positivity) hB₃ 1
        (plaquettesIn_mono hY hp)
      rwa [hL] at this)
    (fun _ _ ↦ hcpos.le) (fun _ _ ↦ by nlinarith) hκ (b₁ := 0) (b₂ := D.lieRows hG B)
    (zero_mem_rowPolydiscC hcpos.le)
    ⟨fun c' ↦ GaugeGroup.lie_subset_lieC (DomainSeq.lieRows_mem_lie _ c'), hB⟩
    (fun _ _ c' ↦ by simpa using by positivity)
    (fun x _ c' ↦ (hBc c').trans (le_mul_of_one_le_right hcpos.le
      (Real.one_le_exp (mul_nonneg hδ.le (D.siteDist_nonneg _ _)))))
    (fun x hx ↦ by rw [sub_zero]; exact hgrow x hx)
  rw [hzero, ← DomainSeq.toLayer_expMul, hZ] at key
  rw [hact₂, hact₁]
  rw [DomainSeq.complexAxialMinimiser_base hbase] at key
  refine key.trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have h₈ := hκ x hx
  have h₉ := hw₀ x
  have hsmall : Real.sqrt N * ((L : ℝ) ^ 2 * (|K.B₃| * c)) + 80 * (C * c) ≤ 2 := by
    rw [hm] at h₆
    nlinarith [Real.sqrt_nonneg N]
  have hpos : 0 ≤ w₀ x * κ x * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 := by positivity
  calc _ = 252 * C * (Real.sqrt N * ((L : ℝ) ^ 2 * (|K.B₃| * c)) + 80 * (C * c)) *
        (w₀ x * κ x * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by ring
    _ ≤ 252 * C * 2 * (w₀ x * κ x * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
