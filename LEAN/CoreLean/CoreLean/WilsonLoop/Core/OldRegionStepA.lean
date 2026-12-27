module

public import CoreLean.WilsonLoop.Core.ComplexComparisonAction
public import CoreLean.WilsonLoop.Core.OldRegionRowGrowth

/-!
# The action near the old region at complex data — `prop:wilson-local-complex`, Step A

The configuration `c^{(0)}_X` of a small and old component at complex data `W` is the move of its
value `c_r` at real data `V'`.  If the rows of `W` against `V'` vanish at the bonds with an end in
`W_h^{∼1}` and are small near the old region, then the actions of the two configurations on the
plaquettes in `W_h^{∼3}` differ by the terms of the first and second order in the rows near `W_h`,
with the plaquettes of `c_r` outside `W_h^{∼1}` as the factor of the first one.  No bound of the
plaquettes of `c_r` with a corner in `W_h^{∼1}` is needed besides the regularity of its data.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_sub_le`.

## Implementation notes

This is the general estimate
`MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_one_sub_le` for the region
`I = W_h^{∼1}` in `Y = W_h^{∼3}`, whose collar lies in the layer `h`.  The Core's Step A bounds the
first order by the plaquettes at the bonds where the rows do not vanish; our proof moves the
linearised field instead, so that it is supported outside `W_h^{∼1}`.

## References

* Core, `prop:wilson-local-complex` (Step A), `lem:data-action`, `prop:comparison`(ii),
  `eq:summation`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The configuration of a stage at real data is the axial minimiser for the mean transports. -/
theorem HistoryTests.MinimiserSetting.localMinimiser_eq_axialMinimiser {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (m : ℕ) (V : Data G C.toScales) :
    hX.localMinimiser hL 𝔫 m V = axialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v V := by
  rw [Label.IsSmallOld.localMinimiser,
    (h𝔫.minimiserHyp_stageLocalSeq hX hL m).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq,
    h𝔱.transport_eq]

/-- **The data of the first stage are a complex move of real data near the old region** (Core,
`prop:wilson-local-complex`, Step 1, for `V' = 𝖵^{(0)}_X[V]` and `W = 𝖵^{(0)}_X[e^{i𝔠}V]`), with the
numbers `β` and `β₂`: `V'` are data of `G`, regular with the constant `a` and within `t` of those of
the centre `Z`, `2t + 9(β a_n + β₂) ≤ a`, and `W` is `e^{iY}` times `V'` on the bonds of the layers
of `𝒮^X_0`, with `Y` in `𝔤^c` and

* `‖Y‖ ≤ β a_n + β₂` at every bond;
* `‖Y‖ ≤ β a_i + β₂` at a bond of the layer `i < n₀` with an end in `Λ_X`;
* `Y = 0` at a bond with an end in `W_h^{∼1}`. -/
structure Label.IsSmallOld.IsFirstStageMove {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (a t : ℝ)
    (V' : Data G C.toScales) (W : ComplexData N C.toScales) (β β₂ : ℝ) : Prop where
  nonneg_left : 0 ≤ β
  nonneg_right : 0 ≤ β₂
  /-- The real data are regular. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0)
    ((C.pi n ℓ.ord_le).unionSites X) V' a
  nonneg_deviation : 0 ≤ t
  /-- The real data are near those of the centre. -/
  deviation_le : ∀ c, ‖((V'.toLayer (hX.stageLocalSeq hL 𝔫 0) c *
    ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toLayer (hX.stageLocalSeq hL 𝔫 0) c)⁻¹ : GLN) :
      Mat) - 1‖ ≤ t
  small : 2 * t + 9 * (β * C.spacing n + β₂) ≤ a
  /-- The bound at every bond. -/
  isMoveOn : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
    (V'.toComplex i) (β * C.spacing n + β₂) (W i)
  /-- The bound in the box. -/
  isMoveOn_treatedBox : ∀ i (hi : i ≤ C.k), i < P.baseOrder C n →
    G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi ∩
      C.bondsMeeting i hi (ℓ.treatedBox P X)) (V'.toComplex i) (β * C.spacing i + β₂) (W i)
  /-- Both data are the field of the label near `W_h`. -/
  eq_of_mem_oldNbhd : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi,
    b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V'.toComplex i b.1 b.2

omit [NeZero N] in
/-- **The rows of complex data of the first stage against real ones** (Core,
`prop:wilson-local-complex`, Step 1): the rows of the layers have the bounds of `IsFirstStageMove`,
and `W` is `V'` moved by them. -/
theorem Label.IsSmallOld.IsFirstStageMove.exists_rows {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ}
    {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ}
    (h : hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂) (hs : β * C.spacing n + β₂ ≤ 1 / 9) :
    ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom) (β * C.spacing n + β₂),
      retainedBackgroundMovedData (V'.toLayer (hX.stageLocalSeq hL 𝔫 0)) b =
        W.toLayer (hX.stageLocalSeq hL 𝔫 0) ∧
      (∀ c, (c.1.2.2, (hX.stageLocalSeq hL 𝔫 0).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) → b c = 0) ∧
      (∀ c, c.scale < P.baseOrder C n → (c.1.2.2, (hX.stageLocalSeq hL 𝔫 0).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P X) →
          ‖b c‖ ≤ β * C.spacing c.scale + β₂) := by
  have hsn := C.spacing_pos n
  have hβ := h.nonneg_left
  have hβ₂ := h.nonneg_right
  have hW := h.isMoveOn
  obtain ⟨s, hs'⟩ : ∃ s, s = β * C.spacing n + β₂ := ⟨_, rfl⟩
  rw [← hs'] at hs hW ⊢
  have hs₀ : 0 ≤ s := by rw [hs']; positivity
  have hs₂ : s < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨layerRows (W.toLayer (hX.stageLocalSeq hL 𝔫 0))
    (V'.toComplex.toLayer (hX.stageLocalSeq hL 𝔫 0)),
    ComplexData.layerRows_toLayer_mem_rowPolydiscC hs₀ hs₂ hW, funext fun c ↦ ?_, fun c hc ↦ ?_,
    fun c hc hcΛ ↦ ?_⟩
  · exact expU_I_smul_layerRows_mul (((hW _ c.2.1).norm_mul_inv_sub_one_le (by linarith)
      ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c)).trans_lt (by linarith))
  · refine layerRows_eq_of_eq_expU_mul (by rw [norm_zero]; exact Real.log_pos one_lt_two) ?_
    exact (h.eq_of_mem_oldNbhd _ c.2.1 _
      ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c) hc).trans
      ((one_mul _).symm.trans (by rw [smul_zero, expU_zero]; rfl))
  · obtain ⟨B, -, hBn, hBe⟩ := h.isMoveOn_treatedBox _ c.2.1 hc _
      (mem_inter.2 ⟨(hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c, hcΛ⟩)
    have hlt : β * C.spacing c.scale + β₂ ≤ s := by
      rw [hs']
      have := C.spacing_monotone (hc.le.trans (by
        have := hX.isActive.baseOrder_add_one_lt; omega : P.baseOrder C n ≤ n))
      gcongr
    exact (congrArg norm (layerRows_eq_of_eq_expU_mul
      ((hBn.trans hlt).trans_lt hs₂) hBe)).trans_le hBn

/-- The three terms of the estimate at one stage, with the counts of the sites, of the bonds near
the region and of the far bonds. -/
private theorem oldRegion_sum_le {ε τ s q c e E V Y T F : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (hq : 1 ≤ q) (hc : 0 ≤ c) (he : 0 ≤ e) (hE : 0 ≤ E) (hV : 0 ≤ V) (hY : Y ≤ V)
    (hT : T ≤ 4 * V) (hF : F ≤ 8 * c * e * V * E * s) :
    (ε + q * τ) * (q * τ) * Y + (q * τ) ^ 2 * T + F ≤
      V * ((5 * q ^ 2 + 8 * c * e) * ((ε + τ) * τ + E * s)) := by
  have hq₀ : 0 ≤ q := by linarith
  have h₁ : (ε + q * τ) * (q * τ) ≤ q ^ 2 * ((ε + τ) * τ) := by
    have : 0 ≤ ε * (q * τ) * (q - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h₂ : (q * τ) ^ 2 ≤ q ^ 2 * ((ε + τ) * τ) := by
    have : 0 ≤ q ^ 2 * (ε * τ) := by positivity
    linarith
  have h₃ := mul_le_mul h₁ le_rfl hV (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 4 * V)
  have h₅ := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (ε + q * τ) * (q * τ))
  have h₆ := mul_le_mul_of_nonneg_left hT (sq_nonneg (q * τ))
  have h₇ : 0 ≤ 8 * c * e * V * ((ε + τ) * τ) := by positivity
  have h₈ : 0 ≤ 5 * q ^ 2 * V * (E * s) := by positivity
  linarith

/-- **The action near the old region at complex data** (Core, `prop:wilson-local-complex`, Step A):
there are `δ > 0`, `C₁ ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K` and `Kd` only, with the
following property.  Let `M_c ≥ ϱ`, let the data at the real centre `Z` be regular with the constant
`a ≤ c₀` at the stage `0`, and let `W` be a move of real data `V'` with the numbers `β` and `β₂`
(`IsFirstStageMove`).  Let the plaquettes of `W_h^{∼3}` with no corner in `W_h^{∼1}` of the
minimiser `U'` at `V'` be at most `ε (a₀/a_h)²`, `ε ≤ c₀`, and let `τ = β a_h + β₂ ≤ c₀`.  Then the
actions on the plaquettes in `W_h^{∼3}` satisfy

`|A(U^{ax}_X(W)) - A(U')| ≤ C₁ (L M R_{h+1})⁴ ((ε + τ) τ + e^{-δ L M R_{h+1}} (β a_n + β₂))`. -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₁ ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z →
      ∀ {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ},
      hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂ →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c₀ →
      (∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1),
        (plaqDev ((hX.localMinimiser hL 𝔫 0 V').extend 1) p : ℝ) ≤
          ε * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2) →
      β * C.spacing (P.oldOrder n) + β₂ ≤ c₀ →
      ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1
            (hX.complexLocalMinimiser hL 𝔫 0 (hX.stageCentre hL 𝔫 Z 0) W) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1
            ((hX.localMinimiser hL 𝔫 0 V').extend 1).toConfig‖ ≤
        C₁ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          ((ε + (β * C.spacing (P.oldOrder n) + β₂)) * (β * C.spacing (P.oldOrder n) + β₂) +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (β * C.spacing n + β₂)) := by
  classical
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hK.exists_norm_plaquetteActionOn_one_sub_le Kd
  have ha₁v := K.a₁v_pos
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have hc₂ := summationC1_nonneg L (1 / 2) δ
  refine ⟨δ, C₂ * 100 ^ 4 * (5 * (L ^ 3) ^ 2 + 8 * summationC1 L (1 / 2) δ * Real.exp (4 * δ)),
    max ϱ (max (Real.log L * (2 / δ)) (summationR1 L (1 / 2) δ)),
    min (min c₁ (K.a₁v / Kd.Cd')) (min (c₁ / (L ^ 3 + 1)) 1), hδ, by positivity, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a t ha hac hZ V' W β β₂ h ε hε hεc hP hτc
  have hβ := h.nonneg_left
  have hβ₂ := h.nonneg_right
  have ht := h.nonneg_deviation
  have hts := h.small
  simp only [le_min_iff] at hac hεc hτc
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ := hϱ
  have hac₂ := (le_div_iff₀' hCd').1 hac.1.2
  have hh := hX.oldOrder_lt
  have hL₁ : (1 : ℝ) ≤ L := by
    rw [← h𝔫.L_eq]
    exact_mod_cast C.L_pos
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 h𝔱 ha hac₂ hZ (m := 0) hh.le
  have hreg := hZ.isRegularData 0 hh.le
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL 0 V'
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen hU'
  have hsn := C.spacing_pos n
  have hsh := C.spacing_pos (P.oldOrder n)
  -- the rows of the data
  obtain ⟨s, hs⟩ : ∃ s, s = β * C.spacing n + β₂ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * C.spacing (P.oldOrder n) + β₂ := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  obtain ⟨b, hbmem, hdata, hb₀, hbΛ⟩ := h.exists_rows (by linarith [hac.2.2])
  have hbs (c) : ‖b c‖ ≤ β * C.spacing n + β₂ := (norm_le_pi_norm b c).trans hbmem.2
  rw [← hs] at hts hbmem
  rw [← hτ] at hτc
  rw [← hs, ← hτ]
  -- the numbers
  have hRM : (C.L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (C.L : ℝ) ^ eMc by positivity]
  have hlog : 2 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [mul_div, div_le_iff₀ hδ] at hϱ₂
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := hq ▸ one_le_pow₀ hL₁
  have hqτ : q * τ ≤ c₁ := by
    have := (le_div_iff₀' (by positivity)).1 hτc.2.1
    rw [← hq] at this
    linarith
  have hτq : τ ≤ q * τ := le_mul_of_one_le_left hτ₀ hq₁
  -- the geometry
  obtain ⟨d, hd₀, hd, hdsum⟩ := hX.exists_distance_sum_exp_le hL 𝔫
  have hsub {k k' : ℕ} (hk : k ≤ k') : ℓ.oldNbhd X (P.oldOrder n) k ⊆
      ℓ.oldNbhd X (P.oldOrder n) k' := Label.oldNbhd_mono hk
  have hpow : C.L ^ P.oldOrder n ≤ C.L ^ (P.oldOrder n + 1) :=
    Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)
  have hside := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
  have hnb {k m : ℕ} (hm : m ≤ 28 * C.L ^ (P.oldOrder n + 1)) :
      siteNbhd (ℓ.oldNbhd X (P.oldOrder n) k) m ⊆ ℓ.oldNbhd X (P.oldOrder n) (k + 1) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    refine Label.mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hy ?_
    rw [dinf_comm]
    omega
  have hT (c) (hc : c ∉ hX.oldCollarBonds hL 𝔫) (hbc : b c ≠ 0) :
      (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 7 := fun h ↦
    hc ((hX.mem_oldCollarBonds hL 𝔫).2
      ⟨hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero hL 𝔫
        ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c) h fun h' ↦ hbc (hb₀ c h'), h⟩)
  have key := H₁ (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _) (hϱ₁.trans hRM)
    (h𝔫.stageSupport hX hL 0) hac.1.1 le_rfl ht hs₀ hts hcen hreg hZ.radius_eq hZ.bound_eq
    h.isRegularData h.deviation_le hU' hX.isActive.one_le_oldOrder
    (I := ℓ.oldNbhd X (P.oldOrder n) 1) (Y := ℓ.oldNbhd X (P.oldOrder n) 3)
    (hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num))
    ((hnb (by omega)).trans (hsub (by norm_num)))
    (fun y hy ↦ hX.sc_stageLocalSeq_zero_le hL 𝔫 (hsub (by norm_num) hy))
    (fun y hy ↦ by
      obtain ⟨hy₂, hy₁⟩ := mem_sdiff.1 hy
      have hy₂ := hnb (by omega) hy₂
      exact ⟨hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num) hy₂,
        hX.sc_stageLocalSeq_zero_eq hL 𝔫 (hsub (by norm_num) hy₂) fun h ↦
          hy₁ (hsub (by norm_num) h)⟩)
    (fun y hy ↦ hX.sc_stageLocalSeq_zero_eq hL 𝔫 (hsub (by norm_num) (mem_sdiff.1 hy).1) fun h ↦
      (mem_sdiff.1 hy).2 (hsub (by norm_num) h))
    hε hεc.1.1 hP b hbmem
    (fun c ⟨x, hx, hxc⟩ ↦ hb₀ c (hX.mem_bondsMeeting_oldNbhd_of_mem_bondCells hL 𝔫
      ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c) (by norm_num) hx hxc))
    (β := q * τ) (by positivity) hqτ
    (fun x hx ↦ by
      have h := hX.rowGrowthLE_stageLocalSeq_zero hL 𝔫 hδ.le hlog hβ hβ₂ hb₀ hbΛ hbs
        (mem_sdiff.1 hx).1
      rw [hX.sc_stageLocalSeq_zero_eq hL 𝔫 (hsub (by norm_num) (mem_sdiff.1 hx).1) fun h ↦
        (mem_sdiff.1 hx).2 (hsub (by norm_num) h)] at h
      refine fun c ↦ (h c).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      rw [← hq, hτ]
      have := le_mul_of_one_le_left hβ₂ hq₁
      linarith)
    (T := hX.oldCollarBonds hL 𝔫)
    (fun c hc ↦ by
      obtain ⟨hc₁, hc₂⟩ := (hX.mem_oldCollarBonds hL 𝔫).1 hc
      have h₁ := hX.isActive.oldOrder_lt_baseOrder
      have hΛ := (hX.oldNbhd_subset_oldNbhd le_rfl h₁
        (by have := hX.isActive.baseOrder_add_one_lt; omega) (by norm_num) hc₂)
      have h := hbΛ c (hc₁.trans_lt h₁) (Scales.mem_bondsMeeting.2 (.inl
        (Label.oldNbhd_mono (Nat.zero_le _) hΛ)))
      rw [hc₁, ← hτ] at h
      exact h.trans hτq)
    hd₀
    (fun p hp hpI c hcT hbc ↦ hd _ (by
      have hp' := (mem_plaquettesIn.1 hp).1.ne
      have hcorner : ∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := by
        by_contra! h
        exact hpI (by
          rw [← coe_compl, plaqIn_coe_iff]
          exact fun y hy ↦ mem_compl.2 (h y hy))
      obtain ⟨y, hy, hyI⟩ := hcorner
      exact hX.bc_stageLocalSeq_zero_mem_oldNbhd hL 𝔫 (by norm_num)
        (hnb (by have := pow_pos C.L_pos (P.oldOrder n + 1); omega)
          (plaqCorners_subset_siteNbhd hp' hyI hy (by simp [plaqCorners])))) c (hT c hcT hbc))
  rw [hdata] at key
  refine key.trans ?_
  -- the counts
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  have hY : (#(ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) : ℝ) *
      (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 4 ≤ 100 ^ 4 * κ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card sdiff_subset))
      (by positivity)).trans ((hX.card_oldNbhd_mul_le (by norm_num)).trans_eq ?_)
    rw [hκ, mul_pow]
  have hcard : (#(hX.oldCollarBonds hL 𝔫) : ℝ) ≤ 4 * (100 ^ 4 * κ ^ 4) := by
    refine (hX.card_oldCollarBonds_le hL 𝔫).trans_eq ?_
    rw [hκ, mul_pow]
  have hfar : ∑ c ∈ (hX.oldCollarBonds hL 𝔫)ᶜ, Real.exp (-(δ * d c)) * ‖b c‖ ≤
      8 * summationC1 C.L (1 / 2) δ * Real.exp (4 * δ) * (100 ^ 4 * κ ^ 4) *
        Real.exp (-(δ * κ)) * s := by
    rw [← sum_filter_of_ne (p := fun c ↦ b c ≠ 0) fun c _ h h' ↦
      h (by rw [h', norm_zero, mul_zero])]
    refine (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hs ▸ hbs c)
      (Real.exp_nonneg _)).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((hdsum hδ (hϱ₃.trans hRM) _ fun c hc ↦ ?_).trans ?_) hs₀
    · obtain ⟨hc, hc'⟩ := mem_filter.1 hc
      exact hT c (mem_compl.1 hc) hc'
    · rw [← hκ, mul_pow]
      have : -(δ * (3 * κ) / 2) ≤ -(δ * κ) := by nlinarith [mul_nonneg hδ.le hκ₀]
      gcongr
  rw [← hκ, ← hq]
  exact (mul_le_mul_of_nonneg_left (oldRegion_sum_le hε hτ₀ hs₀ hq₁ hc₂ (by positivity)
    (Real.exp_nonneg _) (by positivity) hY hcard hfar) hC₂).trans_eq (by ring)

end CoreLean.WilsonLoop
