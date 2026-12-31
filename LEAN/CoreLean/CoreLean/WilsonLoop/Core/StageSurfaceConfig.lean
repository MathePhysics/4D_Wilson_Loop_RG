module

public import CoreLean.WilsonLoop.Core.StageOuterBox
public import CoreLean.WilsonLoop.Core.ThirdOuterSurface
public import CoreLean.WilsonLoop.Core.ThirdSurfaceConfig

/-!
# The last stage of a component next to the surface is a small move of `1`

Core, `prop:third-inside`, `def:label-data`(ii), `prop:third-configuration`: next to the surface of `W_h^{∼2}` the configuration `c^{(N)}_X` of the last stage of a component is a small move of the trivial configuration, as the third configuration is.  Both are minimisers whose sequences agree in
`W_h^{∼3}`, and near the old region the data of both are the field `F` of the label.

* `Label.IsSmallOld.hasOldLayers_stageLocalSeq`: the sequence of the last stage has the layers of the label around the old region.
* `DomainSeq.norm_centredRows_le`, `DomainSeq.centredRows_eq_zero`: the rows about a centre.
* `MinimiserConstants.IsMinimalOrbit.exists_isSmallMoveOfOne_stageConfig`: **the last stage next to the surface**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- **The sequence of the last stage has the layers of the label around the old region** (Core, the proof of `prop:third-inside`, `def:successive-sequences`(i)). -/
theorem Label.IsSmallOld.hasOldLayers_stageLocalSeq {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) : ℓ.HasOldLayers P.toOperationParams X (hX.stageLocalSeq hL 𝔫 P.depth) where
  notMem x hx h := by
    have h' : x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω (P.oldOrder n + 1) ∩ ℓ.oldNbhd X (P.oldOrder n) 3 := by
      rw [hX.stageLocalSeq_agreeIn_depth hL 𝔫 0 (P.oldOrder n + 1)]
      exact mem_inter.2 ⟨h, hx⟩
    exact hX.notMem_Ω_of_mem_oldNbhd_three hx (hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ (mem_inter.1 h').1)
  mem x hx hx₀ := by
    have h := hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono (by norm_num) (mem_filter.1 hx).1) hx₀
    obtain ⟨h₁, h₂⟩ := mem_inter.1 h
    exact mem_inter.2 ⟨hX.stageΩ_mono (Nat.zero_le _) _ h₁, h₂⟩

section Rows

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {Z : MinimiserCentre G S} {V : ComplexData N S}

/-- The row of data at a bond of the layers on which they are those of the centre is `0`. -/
theorem DomainSeq.centredRows_eq_zero {c : LBond D.toSeqDom} (h : V c.scale c.1.2.2 (D.lbondSite c) = Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c)) : D.centredRows W Z V c = 0 := by
  have e : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D c = Z.data.toLayer D c := by
    by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W
    · exact (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW).trans h
    · exact ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW
  simp only [centredRows, WilsonLoop.layerRows, e, mul_inv_cancel, Average.logU_one, smul_zero]

/-- The row of data at a bond at which they are a move of those of the centre by at most `t < log 2` is at most `t`. -/
theorem DomainSeq.norm_centredRows_le {t : ℝ} (ht : 0 ≤ t) (ht₂ : t < Real.log 2) (c : LBond D.toSeqDom) (h : G.IsMoveOn {(c.1.2.2, D.lbondSite c)} (Z.data.toComplex c.scale) t (V c.scale)) : ‖D.centredRows W Z V c‖ ≤ t := by
  by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W
  · obtain ⟨B, -, hB, e⟩ := h _ (Finset.mem_singleton_self (c.1.2.2, D.lbondSite c))
    have e' : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D c = expU (Complex.I • B) * Z.data.toLayer D c := (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW).trans e
    exact (congrArg norm (layerRows_eq_of_eq_expU_mul (hB.trans_lt ht₂) e')).trans_le hB
  · have e' : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D c = Z.data.toLayer D c := ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW
    simpa only [centredRows, WilsonLoop.layerRows, e', mul_inv_cancel, Average.logU_one, smul_zero, norm_zero] using ht

end Rows

/-- **The last stage next to the surface is a small move of `1`** (Core, `prop:third-inside`, `def:label-data`(ii), `prop:third-configuration`): for `0 < β < 1` there are `κ > 0`, `A ≥ 0`, `C_e ≥ 0`, `ϱ` and `c₀ > 0`, depending on `β` and on the numbers of `thm:minimiser`, `thm:background-field` and
`prop:comparison` only, with the following property.  Let `Z` be a regular centre of a component `X` with the constant `ε`, whose data are the field `F` of the label on the bonds with an end in `W_h^{∼1}`, let `F` pass the test of the half box, and let the data of the centre be within `ϖ` of `1` on the bonds
of the scale `h` in `W_h^{∼3} ∖ W_h^{∼1}`.  Let the data `W` of the last stage be a move of those of the centre by at most `b₀` on the bonds with the first end in `W_h^{∼3}`, equal to them on the bonds with an end in `W_h^{∼1}`.  Then `c^{(N)}_X = (e^{ia₀T₁})^{κ₁}` on the bonds in `T`, next to the surface of `W_h^{∼2}`, with `T₁` and `κ₁ - 1` of the size
`A(b₀ + ϖ + e^{-κLMR_{h+1}}(C_eε + ϖ + a_⋆))`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isSmallMoveOfOne_stageConfig [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (hK : K.IsMinimalOrbit hr hG) (hM : HasSupportMovedMinimiser K hr hG Kd) {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ κ A Ce ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Ce ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄ (hX : ℓ.IsSmallOld P.toOperationParams X) ⦃Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG⦄ ⦃F : Data G C.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ → hX.IsRegularCentre hL 𝔫 Kd ε Z →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → Z.data i b.1 b.2 = F i b.1 b.2) → P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 F →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ → (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))), C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
        ‖((Z.data (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      ∀ ⦃W : ComplexData N C.toScales⦄ ⦃B : StageForms N C n P.toOperationParams⦄, hX.IsLabelDataDefined hL 𝔫 Z W B → ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → b₀ ≤ c₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 3 → G.IsMoveOn {b} (Z.data.toComplex i) b₀ (W i)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = Z.data.toComplex i b.1 b.2) →
      ∀ ⦃T : Finset (Site C.size)⦄, (∀ x ∈ T, siteNbhd {x} (15 * C.L ^ P.oldOrder n) ⊆ ℓ.thirdSurfaceSites P.toOperationParams X 2) →
      ∃ (T₁ : Form1 N C.size) (κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsSmallMoveOfOne G (P.oldOrder n) β (A * (b₀ + ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) T (hX.pairLabelConfig hL 𝔫 Z W B P.depth) T₁ κ₁ := by
  obtain ⟨κ, A, Ce, ϱ, c₀, hκ, hA, hCe, hc₀, H⟩ := hK.exists_isSmallMoveOfOne_centredMinimiser hM hQ hβ hβ₁
  refine ⟨κ, A, Ce, ϱ, min c₀ (1 / 2), hκ, hA, hCe, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z F ε hε hεc hZ hF haS hbox ϖ hϖ hϖc hdat W B hdef b₀ hb₀ hb₀c hmove hnear T hT
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨hb₁, hb₂⟩ := le_min_iff.1 hb₀c
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hdata : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data := hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hW : hX.pairLabelData hL 𝔫 Z W B P.depth = W := hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)
  -- the centre and its data
  have hreg := hZ.isRegularData P.depth hdep.le
  have hcentre : (hX.stageLocalSeq hL 𝔫 P.depth).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (ℓ.componentSupport X) K.a₀v K.a₁v Kd ε (hX.stageCentre hL 𝔫 Z P.depth).data (hX.stageCentre hL 𝔫 Z P.depth) := by
    rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact ⟨rfl, (hZ.restrict_field P.depth hdep.le).trans (h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL P.depth _), hZ.radius_eq, hZ.bound_eq⟩
  -- the last stage is the minimiser about its centre
  let W₁ := h𝔫.stageSupport hX hL P.depth
  have hwide := W₁.isWide (by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega)
  obtain ⟨hdef', hcfg⟩ := (hdef.config P.depth hdep.le).centredMinimiser_eq (Z := hX.stageCentre hL 𝔫 Z P.depth) (Kd.B₆_nonneg.trans_eq hZ.bound_eq.symm) hwide (by
    change 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := 𝔫.one_le_eMc; omega) _))
  rw [h𝔫.a₀v_eq] at hdef'
  have hmove' (i) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (hb₃ : (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 3) : G.IsMoveOn {b} ((hX.stageCentre hL 𝔫 Z P.depth).data.toComplex i) b₀ (hX.pairLabelData hL 𝔫 Z W B P.depth i) := by
    rw [hW, show (hX.stageCentre hL 𝔫 Z P.depth).data = Z.data from hdata]
    exact hmove i hi b hb hb₃
  have h := H hMc hϱ hL h𝔫 h𝔱 hX W₁ (Label.boxLinkSites_subset_boxHalfSites.trans (inter_subset_inter hX.oldNbhd_oldOrder_three_subset_unionSites subset_rfl)) (fun _ ↦ rfl) (hX.hasOldLayers_stageLocalSeq hL 𝔫) (Z := hX.stageCentre hL 𝔫 Z P.depth) (F := F) hε (hεc.trans (min_le_left _ _)) hreg hcentre
    (fun i hi b hb hbW ↦ (congrArg (fun V : Data G C.toScales ↦ V i b.1 b.2) hdata).trans (hF i hi b hb hbW)) (haS.trans (min_le_left _ _)) hbox hϖ (hϖc.trans (min_le_left _ _))
    (fun hh b hb ↦ by rw [show (hX.stageCentre hL 𝔫 Z P.depth).data = Z.data from hdata]; exact hdat hh b hb) hdef' hb₀ hb₁
    (fun c hc ↦ DomainSeq.centredRows_eq_zero (by
      rw [hW, show (hX.stageCentre hL 𝔫 Z P.depth).data = Z.data from hdata]
      exact hnear _ c.2.1 _ (DomainSeq.mem_layerBonds_lbondSite _ c) (Scales.mem_bondsMeeting.2 (.inl hc))))
    (fun c hc ↦ DomainSeq.norm_centredRows_le hb₀ (by linarith only [hb₂, Real.log_two_gt_d9]) c (hmove' c.scale c.2.1 _ (DomainSeq.mem_layerBonds_lbondSite _ c) (Finset.mem_filter.1 hc).1)) hT
  rw [show hX.pairLabelConfig hL 𝔫 Z W B P.depth = _ from hcfg.symm]
  exact h

end CoreLean.WilsonLoop

end
