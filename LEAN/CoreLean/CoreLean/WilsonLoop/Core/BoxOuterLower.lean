module

public import CoreLean.WilsonLoop.Core.BoxFormLower
public import CoreLean.WilsonLoop.Core.WilsonTermsExists

/-!
# The action of the last stage at a large field on the outer bonds of the box

A field `B'` on the bonds `𝐁₀` of the box which is large on a bond of the layers above `h + 2` costs action of the last stage (Core, the proof of `lem:box-test-action`, steps (4)-(7)).

* `HasSupportMovedMinimiser.exists_sq_norm_box_le_action`: the bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex RegularAverages GaugeGroup RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **A large field on the outer bonds costs action** (Core, `lem:box-test-action`, Case (II)): in the setting of `HasSupportMovedMinimiser.exists_wilsonTerms` let `B'` vanish on the tree `T^r_0`, and
let the boxes of the layers have at most `K'` points on a side. Then on the bonds of the layers above `h + 2` with no end in the box of the layer `h + 3`, `‖B'(b)‖²` is at most `C₀K'⁴` times the
action of the last stage with the weight `ζ` and errors which are small for small couplings; `E = e^{-cMR_n}`. -/
theorem HasSupportMovedMinimiser.exists_sq_norm_box_le_action (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) :
    ∃ a₀ δ C₀ c : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁ cX : ℝ, 0 < c₁ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a → 107 ≤ C.R n → 0 < 𝔫.g n →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c₁ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁ → Label.labelDataSize C P n δ ε ≤ cX →
      (C.L : ℝ) ^ P.depth * ((C.M : ℝ) ^ 7 * ε + Real.exp (-(c * (C.M * C.R n)))) ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG), hX.IsRealFields hL 𝔫 ε V F B' B →
      ∀ K' : ℕ, 1 ≤ K' →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K' ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi, B' i b = 0) →
      ∃ W : Data G C.toScales, W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, P.oldOrder n + 2 < i →
        (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) →
        ‖B' i b‖ ^ 2 ≤ C₀ * K' ^ 4 * ((plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.realLabelConfig hL 𝔫 W B P.depth).extend 1).toConfig).re +
          (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (P.δ' n ^ 3 / a + (C.M : ℝ) ^ 7 * ε * (P.δ' n + (C.M : ℝ) ^ 7 * ε) * (C.L : ℝ)⁻¹ ^ (2 * P.depth) +
            (C.M : ℝ) ^ 6 * ε * P.δ' n ^ 2 + Real.exp (-(c * (C.M * C.R n)))) +
          K' ^ 4 * ((C.L : ℝ) ^ P.depth * ((C.M : ℝ) ^ 7 * ε + Real.exp (-(c * (C.M * C.R n)))) * P.δ' n) ^ 2) := by
  have hL3 : 3 ≤ L := by omega
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨ar, δr, Cr, har, hδr, hCr, Href⟩ := hS.exists_lastStageReference_realLabelConfig hL28 hK hMc hc hb hs hQ
  obtain ⟨aw, δw, Cw, cw, Cα, haw, hδw, hCw, hcw, hCα, Hw⟩ := hS.exists_wilsonTerms hK hMc hc hb hQ hsum
  obtain ⟨εd, sd, Cd, C₁, hεd, hsd, hCd, hC₁, Hd⟩ := hS.exists_sq_norm_boxField_le_of_gauge hMc hL3
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have ha₁ := K.a₁v_pos
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set Cη := 636 * (Real.sqrt N * (K.B₃ * B₈)) + Cb * cb with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  obtain ⟨a₀, ha₀, k₁, k₂, k₃, k₄, k₅, k₆⟩ : ∃ a₀ > (0 : ℝ), C₁ * a₀ ≤ aw ∧ C₁ * a₀ ≤ ar ∧ C₁ * a₀ ≤ 1 ∧ (2 * C₁) * a₀ ≤ εd ∧ (2 * C₁) * a₀ ≤ K.a₁v ∧ (6 * (Cs * K.B₃)) * a₀ ≤ cb := by
    obtain ⟨x, h₀, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT C₁ haw).and ((eventually_mul_le_nhdsGT C₁ har).and ((eventually_mul_le_nhdsGT C₁ one_pos).and
      ((eventually_mul_le_nhdsGT (2 * C₁) hεd).and ((eventually_mul_le_nhdsGT (2 * C₁) ha₁).and (eventually_mul_le_nhdsGT (6 * (Cs * K.B₃)) hcb))))))).exists
    exact ⟨x, h₀, h⟩
  refine ⟨a₀, min δr δw, Cd * (2 + 2 * Cw + 2 * Cα + 1 + Cη ^ 2), min cw (δb / 4), ha₀, lt_min hδr hδw, by positivity, lt_min hcw (by positivity), fun a ha haa => ?_⟩
  have haC : C₁ * a ≤ C₁ * a₀ := mul_le_mul_of_nonneg_left haa hC₁0.le
  have ha1 : a ≤ C₁ * a := le_mul_of_one_le_left ha.le hC₁
  have ha' : 0 < C₁ * a := by positivity
  obtain ⟨c₂, x₂, hc₂, -, hx₂, Href₀⟩ := Href a ha (ha1.trans (haC.trans k₂))
  obtain ⟨c₃, x₃, hc₃, -, hx₃, Href₁⟩ := Href (C₁ * a) ha' (haC.trans k₂)
  obtain ⟨c₄, x₄, hc₄, -, hx₄, Hw⟩ := Hw (C₁ * a) ha' (haC.trans k₁)
  have hreg0 : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos _ hr.pos (by omega)
  have hεS : 0 < K.εStar Kd eMc := K.εStar_pos Kd eMc
  obtain ⟨cX, hcX, j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, j₉, j₁₀⟩ : ∃ cX > (0 : ℝ), 1 * cX ≤ x₂ ∧ C₁ * cX ≤ x₃ ∧ C₁ * cX ≤ x₄ ∧ 1 * cX ≤ sd ∧ ((L : ℝ) ^ 2 * (K.B₃ * B₈)) * cX ≤ regAvgSmallConst G r L ∧
      (2 * (L : ℝ) ^ 2 * (K.B₃ * B₈)) * cX ≤ K.εStar Kd eMc ∧ (2 * (L : ℝ) ^ 2 * (K.B₃ * B₈)) * cX ≤ cb ∧ Cη * cX ≤ εd ∧ (2 * (Real.sqrt N * Cα)) * cX ≤ 1 / 512 ∧ 1 * cX ≤ 1 := by
    obtain ⟨x, h₀, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT 1 hx₂).and ((eventually_mul_le_nhdsGT C₁ hx₃).and ((eventually_mul_le_nhdsGT C₁ hx₄).and
      ((eventually_mul_le_nhdsGT 1 hsd).and ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * (K.B₃ * B₈)) hreg0).and ((eventually_mul_le_nhdsGT (2 * (L : ℝ) ^ 2 * (K.B₃ * B₈)) hεS).and
      ((eventually_mul_le_nhdsGT (2 * (L : ℝ) ^ 2 * (K.B₃ * B₈)) hcb).and ((eventually_mul_le_nhdsGT Cη hεd).and ((eventually_mul_le_nhdsGT (2 * (Real.sqrt N * Cα)) (by norm_num : (0 : ℝ) < 1 / 512)).and
      (eventually_mul_le_nhdsGT 1 one_pos))))))))))).exists
    exact ⟨x, h₀, h⟩
  refine ⟨min (5 * c₂) (min (5 * c₃) (5 * c₄)), cX, by positivity, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa hR hg ε hε h16 h5 hsize hY R V F B' B hreal K' hK' hsides htree
  obtain ⟨u₂, u₃, u₄⟩ := by simpa only [le_min_iff] using h16
  obtain ⟨v₂, v₃, v₄⟩ := by simpa only [le_min_iff] using h5
  subst hPa
  -- the operation with a larger constant of the regular data
  let P₁ : ROperationParams := { P with aStar := C₁ * P.aStar, aStar_pos := ha' }
  have hX₁ : ℓ.IsSmallOld P₁.toOperationParams X := hX
  have hreal₁ : hX₁.IsRealFields hL 𝔫 ε V F B' B := ⟨hreal.plaqSmallOn, hreal.box, hreal.norm_coord_le, hreal.isRegularData.mono ha1⟩
  have hsize₁ : ∀ δ₁, min δr δw ≤ δ₁ → Label.labelDataSize C P₁ n δ₁ ε ≤ C₁ * cX := fun δ₁ hδ₁ => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Label.labelDataSize_antitone hδ₁).trans hsize) hC₁0.le)
    change (C.M : ℝ) ^ 7 * ε + P.δ' n + C₁ * P.aStar * Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) + ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j ≤
      C₁ * ((C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) + ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j)
    have e₁ : 0 ≤ (C.M : ℝ) ^ 7 * ε + P.δ' n + ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
      add_nonneg (add_nonneg (by positivity) (P.δ'_pos n).le) (sum_nonneg fun j _ => (P.δ'_pos j).le)
    have e₂ := mul_le_mul_of_nonneg_right hC₁ e₁
    linarith only [e₂]
  obtain ⟨hm₇, hδX, -⟩ := Label.le_of_labelDataSize_le hε.le hsize
  -- the data and the base
  obtain ⟨W, W₀, hW, hW₀, Hw⟩ := Hw C hL 𝔫 h𝔫 h𝔱 n ℓ P₁ X hX₁ rfl ε hε u₄ v₄ ((hsize₁ _ (min_le_right _ _)).trans j₃) R V F B' B hreal₁
  obtain ⟨W₁, hW₁, hr₁⟩ := Href₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P₁ X hX₁ rfl ε hε u₃ v₃ ((hsize₁ _ (min_le_left _ _)).trans j₂) R V F B' B hreal₁
  obtain ⟨W₂, hW₂, hr₀⟩ := Href₀ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl ε hε u₂ v₂ ((Label.labelDataSize_antitone (min_le_left _ _)).trans (hsize.trans ((one_mul cX).symm.trans_le j₁))) R V F _ B hreal.box_zero
  obtain rfl : W₁ = W := Data.toComplex_injective (hW₁.trans hW.symm)
  obtain rfl : W₂ = W₀ := Data.toComplex_injective (hW₂.trans hW₀.symm)
  refine ⟨W₁, hW, fun i hi b hbB hih hq₁ hq₂ => ?_⟩
  obtain ⟨hr₁, -⟩ := hr₁ _ (P.δ'_pos n).le le_rfl fun i hi b hb => (hreal.box i hi b hb).2
  obtain ⟨hr₀, hls, hϑ⟩ := hr₀ 0 le_rfl (P.δ'_pos n).le fun _ _ _ _ => norm_zero.le
  have hMS := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  set U₀ : GField G C.size := (hX.localMinimiser hL 𝔫 P.depth W₂).extend 1 with hU₀
  have hres : SupportField.restrict (ℓ.componentSupport X) U₀ = hX.localMinimiser hL 𝔫 P.depth W₂ := SupportField.restrict_extend _ _
  have h2a : 2 * P.aStar ≤ K.a₁v := by linarith only [ha1, haC, k₅]
  have hmin : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W₂ (SupportField.restrict _ U₀) :=
    hres ▸ hMS.minimalOrbit.isMinimal_of_isCritical hMS.two_mul_L_le hMS.containsLayerBlocks hr₀.a_nonneg (h2a.trans h𝔫.a₁v_eq.ge) hr₀.isRegularData
      (Label.IsSmallOld.isCritical_localMinimiser h𝔫 h2a hr₀.isRegularData).1
  obtain ⟨-, hpl, hact⟩ := Hw U₀ (hres.trans (hX.realLabelConfig_depth hL 𝔫 W₂ B).symm)
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hM1 : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  set E := Real.exp (-(min cw (δb / 4) * (C.M * C.R n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set m₇ := (C.M : ℝ) ^ 7 * ε with hm₇'
  set m₆ := (C.M : ℝ) ^ 6 * ε with hm₆'
  have hm₆0 : 0 ≤ m₆ := by positivity
  have hm₇0 : 0 ≤ m₇ := by positivity
  have hm₆₇ : m₆ ≤ m₇ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by norm_num)) hε.le
  set Y := (C.L : ℝ) ^ P.depth * (m₇ + E) with hYdef
  have hLN : (1 : ℝ) ≤ (C.L : ℝ) ^ P.depth := one_le_pow₀ hL1
  have hYm : m₇ + E ≤ Y := le_mul_of_one_le_left (by positivity) hLN
  have hY0 : 0 ≤ Y := by positivity
  have hMR0 : (0 : ℝ) ≤ C.M * C.R n := by positivity
  have hEw : Real.exp (-(cw * (C.M * C.R n))) ≤ E := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hMR0))
  have hhn := hX.oldOrder_add_one_lt
  -- the gauge of the base
  have hαr : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε = K.B₃ * B₈ * m₆ := by rw [hm₆']; ring
  have hαX : K.B₃ * B₈ * m₆ ≤ K.B₃ * B₈ * cX := mul_le_mul_of_nonneg_left (hm₆₇.trans hm₇) (by positivity)
  have hLα : (C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ≤ (C.L : ℝ) ^ 2 * (K.B₃ * B₈) * cX := by
    rw [hαr]; have := mul_le_mul_of_nonneg_left hαX (by positivity : 0 ≤ (C.L : ℝ) ^ 2); linarith only [this]
  have hroom : 2 * (Cs * (K.B₃ * (2 * P.aStar)) + 0 + 2 * (Cr * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε))) ≤ cb := by
    have := mul_le_mul_of_nonneg_left haa (by positivity : 0 ≤ 6 * (Cs * K.B₃))
    linarith only [this, k₆, hϑ]
  obtain ⟨v, hv⟩ := hr₀.exists_gauge_norm_sub_one_le (Kd := Kd) hR h𝔫 h𝔱 hs hls.a_le hls.B₃_mul_le_cs (hLα.trans j₅) (by linarith only [hLα, j₆]) hls.deviation_le hbond (by linarith only [hLα, j₇])
    (by linarith only [hroom]) hres
  have hexp : Real.exp (-(δb / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) ≤ E := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e₁ : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by exact_mod_cast CubeSystem.R_le_R hhn.le ℓ.ord_le
    have e₂ : (C.M : ℝ) * C.R n ≤ C.L * (C.M * C.R (P.oldOrder n + 1)) := (mul_le_mul_of_nonneg_left e₁ (by positivity)).trans (le_mul_of_one_le_left (by positivity) hL1)
    have e₃ := mul_le_mul (min_le_right cw (δb / 4)) e₂ hMR0 (by positivity)
    linarith only [e₃]
  have hgauge : 636 * C.M * (Real.sqrt N * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) +
      Cb * (0 + Real.exp (-(δb / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) * (2 * (Cs * (K.B₃ * (2 * P.aStar)) + 0 + 2 * (Cr * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε))))) *
        (C.L : ℝ) ^ (n - (P.oldOrder n + 1)) ≤ Cη * Y := by
    have e₁ : (C.L : ℝ) ^ (n - (P.oldOrder n + 1)) ≤ (C.L : ℝ) ^ P.depth := pow_le_pow_right₀ hL1 (by have := hX.oldOrder_add_depth; omega)
    have hϑ0 := hr₀.ϑ_nonneg
    have e₂ := mul_le_mul hexp hroom (by positivity) hE0.le
    have e₃ : Cb * (E * cb) * (C.L : ℝ) ^ P.depth ≤ Cb * cb * Y := by
      have : 0 ≤ Cb * cb * ((C.L : ℝ) ^ P.depth * m₇) := by positivity
      rw [hYdef]; linarith only [this]
    have e₄ := (mul_le_mul (mul_le_mul_of_nonneg_left e₂ hCb) e₁ (by positivity) (by positivity)).trans e₃
    have e₅ : 636 * C.M * (Real.sqrt N * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) ≤ 636 * (Real.sqrt N * (K.B₃ * B₈)) * Y := by
      have : 636 * C.M * (Real.sqrt N * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) = 636 * (Real.sqrt N * (K.B₃ * B₈)) * m₇ := by rw [hm₇']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith only [hYm, hE0]) (by positivity)
    rw [hCη, zero_add, add_mul]
    exact add_le_add e₅ e₄
  -- the lower bound of the form
  have hcoll := hMS.hasCollar
  have hmoved : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B') W₂) (2 * (C₁ * P.aStar)) :=
    ((Label.IsSmallOld.eqOnLayers_expMul_boxLieField (hX := hX) (hL := hL) (𝔫 := 𝔫) 𝔫.cubeTest.hG hW hW₀ fun i hi b hb => (hreal.box i hi b hb).1).isRegularData_iff hMS.two_mul_L_le hcoll).1 hr₁.isRegularData
  set α := Cα * (m₆ + C₁ * P.aStar * Real.exp (-(cw * (C.M * C.R n)))) with hα
  have hα0 : 0 ≤ α := by positivity
  have hαE : α ≤ Cα * (m₆ + E) := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCα
    exact (mul_le_mul (haC.trans k₃) hEw (Real.exp_pos _).le zero_le_one).trans_eq (one_mul E)
  have key := Hd C hL 𝔫 h𝔫 n ℓ P X hX (2 * (C₁ * P.aStar)) (2 * P.aStar) (by have := P.aStar_pos; positivity) (by linarith only) (by linarith only [haC, k₄]) W₂ U₀ hr₀.isRegularData hmin B' (P.δ' n) (P.δ'_pos n)
    (by linarith only [hδX, j₄]) hreal.box hmoved α hα0 (by
      have e₁ := mul_le_mul_of_nonneg_left (hαE.trans (mul_le_mul_of_nonneg_left (by linarith only [hm₆₇, hYm, hY] : m₆ + E ≤ cX) hCα)) hsN
      have e₂ : 0 ≤ Real.sqrt N * Cα * cX := by positivity
      linarith only [e₁, e₂, j₉]) hpl v (Cη * Y) (by positivity) ((mul_le_mul_of_nonneg_left hY hCη0).trans j₈)
    (fun μ x hx hx' hxq hxq' => (hv μ x hx hx' hxq hxq').trans (mul_le_mul_of_nonneg_right hgauge (by positivity))) R K' hK' hsides htree i hi b hbB hih hq₁ hq₂
  refine key.trans ?_
  -- the form and the action
  set Qf := hX.boxForm hL 𝔫 𝔫.cubeTest.hG W₂ U₀ (Kd.Cd * (2 * (C₁ * P.aStar))) Kd.B₆ B' with hQf
  set A := (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.realLabelConfig hL 𝔫 W₁ B P.depth).extend 1).toConfig).re with hA
  set Ar := (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxActionWeight X) ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re with hAr
  have hAr0 : 0 ≤ Ar := by
    rw [hAr, re_plaquetteActionOn_eq_sum]
    exact sum_nonneg fun p _ => mul_nonneg (Label.boxActionWeight_mem_Icc p).1 (by positivity)
  have hA0 : 0 ≤ A := by
    rw [hA, re_plaquetteActionOn_eq_sum]
    exact sum_nonneg fun p _ => mul_nonneg Label.boxShellActionWeight_mem_Icc.1 (by positivity)
  have hact' : |(𝔫.g n)⁻¹ ^ 2 * Ar - (𝔫.g n)⁻¹ ^ 2 * A + (𝔫.g n)⁻¹ ^ 2 / 2 * Qf| ≤ wilsonTermsBound C P₁ n Cw cw (𝔫.g n) ε := hact
  have hδ0 := (P.δ'_pos n).le
  have hδ1 : P.δ' n ≤ 1 := by linarith only [hδX, j₁₀]
  have ha0 := P.aStar_pos
  set D := P.δ' n
  set Z : ℝ := (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth with hZ
  set Z' : ℝ := (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth with hZ'
  have hZ0 : 0 ≤ Z := by positivity
  have hZZ' : Z ≤ Z' := by
    rw [hZ, hZ', mul_assoc (C.L : ℝ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hL1) 4) (Nat.cast_nonneg _)
  have hZ'0 : 0 ≤ Z' := hZ0.trans hZZ'
  set t₁ := D ^ 3 / P.aStar with ht₁
  set t₂ := m₇ * (D + m₇) * (C.L : ℝ)⁻¹ ^ (2 * P.depth) with ht₂
  have ht₁0 : 0 ≤ t₁ := by positivity
  have ht₂0 : 0 ≤ t₂ := by positivity
  have ht₃0 : 0 ≤ m₆ * D ^ 2 := by positivity
  set T := t₁ + t₂ + m₆ * D ^ 2 + E with hT
  have hT0 : 0 ≤ T := by positivity
  have hwb : wilsonTermsBound C P₁ n Cw cw (𝔫.g n) ε ≤ (𝔫.g n)⁻¹ ^ 2 * (Cw * (Z' * T)) := by
    rw [wilsonTermsBound_eq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCw) (sq_nonneg _)
    change Z * (D ^ 3 / (C₁ * P.aStar)) + Z' * m₇ * (D + m₇) * (C.L : ℝ)⁻¹ ^ (2 * P.depth) + Z * (m₆ * D ^ 2) + Z * (C₁ * P.aStar * Real.exp (-(cw * (C.M * C.R n)))) ≤ Z' * T
    have f₁ : Z * (D ^ 3 / (C₁ * P.aStar)) ≤ Z' * t₁ := mul_le_mul hZZ' (div_le_div_of_nonneg_left (by positivity) ha0 ha1) (by positivity) hZ'0
    have f₂ : Z * (m₆ * D ^ 2) ≤ Z' * (m₆ * D ^ 2) := mul_le_mul_of_nonneg_right hZZ' ht₃0
    have f₃ : Z * (C₁ * P.aStar * Real.exp (-(cw * (C.M * C.R n)))) ≤ Z' * E :=
      mul_le_mul hZZ' ((mul_le_mul (haC.trans k₃) hEw (Real.exp_pos _).le zero_le_one).trans_eq (one_mul E)) (by positivity) hZ'0
    have f₄ : Z' * m₇ * (D + m₇) * (C.L : ℝ)⁻¹ ^ (2 * P.depth) = Z' * t₂ := by rw [ht₂]; ring
    rw [f₄, hT]
    linarith only [f₁, f₂, f₃]
  have hQA : Qf ≤ 2 * A + 2 * Cw * (Z' * T) := by
    have f₁ := (abs_le.1 (hact'.trans hwb)).2
    have f₂ : 0 < (𝔫.g n)⁻¹ ^ 2 := by positivity
    have f₃ : (𝔫.g n)⁻¹ ^ 2 * (Ar - A + Qf / 2) ≤ (𝔫.g n)⁻¹ ^ 2 * (Cw * (Z' * T)) := by linarith only [f₁]
    have f₄ := le_of_mul_le_mul_left f₃ f₂
    linarith only [f₄, hAr0]
  have hD2 : D ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hcub : Z * (D ^ 3 + α * D ^ 2) ≤ (1 + 2 * Cα) * (Z' * T) := by
    have f₁ : D ^ 3 ≤ t₁ := by
      rw [ht₁, le_div_iff₀ ha0]
      exact mul_le_of_le_one_right (by positivity) (ha1.trans (haC.trans k₃))
    have f₂ : α * D ^ 2 ≤ Cα * (m₆ * D ^ 2 + E) := by
      have g₁ := mul_le_mul_of_nonneg_right hαE (sq_nonneg D)
      have g₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hE0.le hD2) hCα
      linarith only [g₁, g₂]
    have f₃ : D ^ 3 + α * D ^ 2 ≤ (1 + 2 * Cα) * T := by
      have g₁ : Cα * (m₆ * D ^ 2 + E) ≤ Cα * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith only [ht₁0, ht₂0]) hCα
      have g₂ : t₁ ≤ T := by rw [hT]; linarith only [ht₂0, ht₃0, hE0]
      have g₃ : 0 ≤ Cα * T := by positivity
      linarith only [f₁, f₂, g₁, g₂, g₃]
    calc _ ≤ Z' * ((1 + 2 * Cα) * T) := mul_le_mul hZZ' f₃ (by positivity) hZ'0
      _ = _ := by ring
  set S₂ := (K' : ℝ) ^ 4 * (Y * D) ^ 2 with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hZT : 0 ≤ Z' * T := by positivity
  have hlast : Qf + Z * (D ^ 3 + α * D ^ 2) + (K' : ℝ) ^ 4 * (Cη * Y * D) ^ 2 ≤ (2 + 2 * Cw + 2 * Cα + 1 + Cη ^ 2) * (A + Z' * T + S₂) := by
    have f₁ : (K' : ℝ) ^ 4 * (Cη * Y * D) ^ 2 = Cη ^ 2 * S₂ := by rw [hS₂]; ring
    have f₂ : 0 ≤ (2 * Cw + 2 * Cα + 1 + Cη ^ 2) * A := by positivity
    have f₃ : 0 ≤ (2 + Cη ^ 2) * (Z' * T) := by positivity
    have f₄ : 0 ≤ (2 + 2 * Cw + 2 * Cα + 1) * S₂ := by positivity
    rw [f₁]
    linarith only [hQA, hcub, f₂, f₃, f₄]
  calc _ ≤ Cd * K' ^ 4 * ((2 + 2 * Cw + 2 * Cα + 1 + Cη ^ 2) * (A + Z' * T + S₂)) := mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = _ := by ring

end CoreLean.WilsonLoop
