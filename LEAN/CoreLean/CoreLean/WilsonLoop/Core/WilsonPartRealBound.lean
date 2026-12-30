module

public import CoreLean.WilsonLoop.Core.LabelFieldOffSupport
public import CoreLean.WilsonLoop.Core.WilsonLocalRealFields
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The Wilson part of a component at a real pair

The real part of the Wilson part `𝖶_X` in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): the bound of the local part (`HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le`) and the tail of `lem:wilson-tail`
(`MinimiserConstants.exists_norm_wilsonPart_sub_labelConfig_le`) at the configurations of a pair with values in `G`.

* `Label.AreSmallOld.IsWilsonTailAt.plaqDev_le_of_wilsonInnerWeight_ne_zero`: the plaquettes of `c^{(0)}_X` in the layers of the label localised to the body.
* `HasSupportMovedMinimiser.exists_re_wilsonPart_le`: the bound of `Re 𝖶_X`.
-/

@[expose] public section

open Finset

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The plaquettes of `c^{(0)}_X` in the units of the body** (Core, `lem:wilson-tail`): on `χ_in` and outside the old region the layers of the label localised to `X` are those of the label, which are not below those of the label localised to the body. -/
theorem Label.AreSmallOld.IsWilsonTailAt.plaqDev_le_of_wilsonInnerWeight_ne_zero {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {a b t : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)} {body full box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free) {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) (hx : p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0) (hw : ℓ.wilsonInnerWeight X p ≠ 0) :
    (plaqDev c₀ p : ℝ) ≤ t * (C.spacing 0 / C.spacing ((ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc p.1)) ^ 2 := by
  have hX := h𝒳 X h.mem
  obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hp
  have hΩ : p.1 ∈ ℓ.Ω 1 := by_contra fun h' ↦ hx (hX.sdiff_Ω_one_subset_oldNbhd 0 (mem_sdiff.2 ⟨hc (mem_plaqCorners_self _ _ _), h'⟩))
  have ht := h.label_plaq p (mem_plaquettesIn.2 ⟨hlt, subset_inter hc fun z hz ↦ by_contra fun hzW ↦ ℓ.hasCollar_supportPlus.notMem_Ω_one_of_mem_plaqCorners hlt.ne hz hzW (mem_plaqCorners_self _ _ _) hΩ⟩) hx
  have hs := C.spacing_pos
  have ht₀ := nonneg_of_mul_nonneg_left ((plaqDev c₀ p).coe_nonneg.trans ht) (pow_pos (div_pos (hs _) (hs _)) _)
  have h₁ : (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 :=
    (ℓ.toDomainSeq.toDomSeq.mem_iff _ _).1 (DomainSeq.localisedSeq_Ω_subset _ (((ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.mem_iff _ _).2 le_rfl))
  have h₂ := sc_le_labelSeqOn_of_wilsonInnerWeight (𝔟 := 𝔟) hL hw (mem_plaqCorners_self p.1 p.2.1 p.2.2)
  exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hs _).le (hs _).le) (div_le_div_of_nonneg_left (hs _).le (hs _) (C.spacing_monotone (h₁.trans h₂))) _) ht₀)

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The Wilson part at a real pair** (Core, the proof of `prop:lumped-real`): let the box and the label of `X` at the gauge field `F` be real (`Label.AreSmallOld.IsRealLabelAt`) for a field `V'` of `T^{(n)}`, where `V'` and the fields of the component satisfy the hypotheses of `lem:label-data-real` with `ε`,
and let the hypotheses of `lem:wilson-tail` hold at `F` (`Label.AreSmallOld.HasWilsonTailAt`).
Then `Re 𝖶_X` is at most `-A(g''⁻² χ_{W_h}, U_{h,1/2}) + ω' + 2 g_n⁻² ω'_1 + η_W(ε) + ω_5 + ω_T + 6 (N + 1) β 𝒩_𝖻 t²`, with the numbers of the local part and the error `ω_T` of the tail. -/
theorem HasSupportMovedMinimiser.exists_re_wilsonPart_le [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cs C₁ Cw cs : ℝ) (eMc₀ : ℕ), 1 ≤ Cs ∧ 0 ≤ C₁ ∧ 1 ≤ Cw ∧ 0 < cs ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.TwoMinimisersComparison hr hG eMc Kd Q → summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
    ∃ a₀ δ C₀ C₂ c A : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 ≤ C₂ ∧ 0 < c ∧ 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : X ∈ 𝒳), P.aStar = a → K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cw cs P.aStar 0 →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' → Label.labelDataSize C P n δ ε ≤ cX →
      ∀ {φ : ℕ → Site C.size → ℝ} {s : StepNumbers} {D : ThresholdData} {β : ℝ}, ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible D C → 𝔫.g = s.g → (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
        (1 + D.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) → D.γ ≤ Real.exp (-(9 * β)) →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G} {F : GField G C.size} {H₁ H₂ H₃ : Form1 N C.size}
        {V' : GField G (C.cellNum n)} {W : Data G C.toScales} {a' t : ℝ},
      (h𝒳 X hX).IsRealFields hL 𝔫 ε V' (f X).old (f X).box (𝒵.label X).coord → W.toComplex = (h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε (R X) V' V'.toConfig (f X).box (f X).old.toComplex →
      h𝒳.IsRealLabelAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f F.toConfig a' V' W → h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0 t →
        let ωo := C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε * Real.exp (-(Q'.δ₂ / 2 * (L * C.M * C.R (P.oldOrder n + 1))))
        let 𝒩 := ℓ.wilsonCount P.toOperationParams X (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc
        (h𝒳.wilsonPart hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X φ 𝒵 F.toConfig f H₁ H₂ H₃).re ≤
          -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq 𝔫.g φ n)) ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend (f X).old.background).toConfig).re +
            360 * (Label.treatedCouplingConst C.L * P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * P.aStar)) + 20 * ωo) +
            2 * ((𝔫.g n ^ 2)⁻¹ * (360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * P.aStar)) + 20 * ωo))) +
            wilsonTermsBound C P n C₂ c (𝔫.g n) ε +
            A * ((𝔫.g n ^ 2)⁻¹ * 𝒩 + P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 + (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4) * P.aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            6 * (P.depth + 1) * β * 𝒩 * t ^ 2 := by
  obtain ⟨Cs, C₁, Cw, cs, eMc₀, hCs, hC₁, hCw, hcs, Hloc⟩ := hS.exists_re_localWilsonPartInner_le hL28 hK hQ'
  obtain ⟨Cw', -, cs', hcs', Htail⟩ := K.exists_norm_wilsonPart_sub_labelConfig_le hr hG
  refine ⟨Cs, C₁, max Cw Cw', min cs cs', eMc₀, hCs, hC₁, hCw.trans (le_max_left _ _), lt_min hcs hcs', fun eMc c₉ B₈ c₁₀ C₁₄ Q heMc hMc hc hb hQ hsum hδL ↦ ?_⟩
  obtain ⟨a₀, δ, C₀, C₂, c, A, ha₀, hδ, hC₀, hC₂, hcp, hA, Hloc⟩ := Hloc heMc hMc hc hb hQ hsum hδL
  obtain ⟨A', hA', Htail⟩ := Htail Q
  refine ⟨a₀, δ, C₀, C₂, c, max A A', ha₀, hδ, hC₀, hC₂, hcp, hA.trans (le_max_left _ _), fun a ha haa ↦ ?_⟩
  obtain ⟨e, x, he, he', hx, Hloc⟩ := Hloc a ha haa
  refine ⟨e, x, he, he', hx, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hnum ε hε h16 h5 hsize φ s D β hsep hφ hs hg hβ hdepth hγ R 𝒵 f F H₁ H₂ H₃ V' W a' t hF hW hlab htail
  have hnum₁ : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cw cs a 0 := hPa ▸ { hnum with Cs_le := (le_max_left _ _).trans hnum.Cs_le, two_mul_B₃_mul_le := hnum.two_mul_B₃_mul_le.trans (min_le_left _ _) }
  have hnum₂ : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cw' cs' P.aStar 0 := { hnum with Cs_le := (le_max_right _ _).trans hnum.Cs_le, two_mul_B₃_mul_le := hnum.two_mul_B₃_mul_le.trans (min_le_right _ _) }
  obtain ⟨W', hW', Hloc⟩ := Hloc C hL 𝔫 h𝔫 h𝔱 n ℓ P X (h𝒳 X hX) hPa hnum₁ ε hε h16 h5 hsize hsep hφ hs hg hβ (R X) V' (f X).old (f X).box (𝒵.label X).coord hF
  obtain rfl := Data.toComplex_injective (hW'.trans hW.symm)
  -- the configuration of the label at the pair
  have hfield := Label.IsSmallOld.extend_realLabelConfig_eqOnBondsIn (hW.trans ((h𝒳 X hX).lastStageDataAt_eq hL 𝔫 c₉ B₈ ε (R X) V' V'.toConfig (f X).box (f X).old.toComplex)) (𝒵.label X).coord 0
  have hc₀ := hlab.labelConfig_eq.trans hfield.symm
  have hT := Htail 𝔫 h𝔫 hQ hnum₂ (by rw [h𝔫.L_eq]; exact hδL) h𝒳 hsep hφ hs hg hβ hdepth hγ hX htail
  rw [Label.localWilsonPartInner_congr hc₀ hlab.box_eq] at hT
  obtain ⟨c₁, c₃, c₀, U₀, Uₙ, V₁, V₀, V, hat, hlc⟩ := htail
  have hdev (p) (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) : plaqDev (((h𝒳 X hX).realLabelConfig hL 𝔫 W' (𝒵.label X).coord 0).extend (f X).old.background) p = plaqDev c₀ p :=
    plaqDev_congr ((hc₀.symm.trans (hlc hX)).mono (mem_plaquettesIn.1 hp).2)
  have hL' := Hloc (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc t fun p hp hx hw ↦ (hdev p hp).symm ▸ hat.plaqDev_le_of_wilsonInnerWeight_ne_zero hp hx hw
  have hre := (Complex.re_le_norm _).trans hT
  rw [Complex.sub_re, add_zero] at hre
  have hA₁ : A * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * P.aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) ≤ max A A' * ((𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4) * P.aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
    rw [mul_assoc A]
    gcongr
    exact le_max_left _ _
  have hA₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A A') (a := (𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc +
    P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) (add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)) (by positivity))) (sq_nonneg P.aStar)) (Real.exp_pos (-(Q.δ₂ * C.M * C.R n / 8))).le
  dsimp only at hL' ⊢
  linarith only [hre, hL', hA₁, hA₂]

end CoreLean.WilsonLoop

end
