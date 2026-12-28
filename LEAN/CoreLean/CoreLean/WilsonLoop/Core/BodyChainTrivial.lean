module

public import CoreLean.WilsonLoop.Core.BodyChainReal
public import CoreLean.WilsonLoop.Core.ChainFieldsTrivial
public import CoreLean.WilsonLoop.Core.NestedMinimisers

/-!
# The links of the body at the trivial pair

The hypotheses of the bound of `ω'_T` over the chain of a body
(`MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal`) can be met: at the trivial
gauge field, with vanishing forms and a centre whose fields are `1`, the centres are regular, the
links are real, the forms are small with every `h ≥ 0`, and the configurations are `1`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isRealMinimiser_one`: the minimiser about a trivial centre at the
  data `1` is real.
* `CoreLean.WilsonLoop.Label.areBodyFormsSmall_zero`: the forms `0` are small.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_areBodyLinksReal_one`: the hypotheses on the centres
  and on the links hold together with those of the Wilson tail.

## References

* Core, `def:chain-pair`, `def:wilson-part`, `lem:support-moved-minimiser`, `prop:lumped-real`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The minimiser about a trivial centre is real at the data `1`** (Core, `def:chain-pair`(ii)):
where the trivial configuration is a base of the background field, it is defined there, and it is
`1`. -/
theorem DomainSeq.isRealMinimiser_one (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {a₀v : ℝ} {Z : MinimiserCentre G S} (hd : Z.data = 1) (hf : Z.field = 1)
    (hρ : 0 ≤ Z.radius) (h : D.IsSupportBackgroundBase hG W a₀v 1 1 Z.radius Z.bound)
    {α : ℝ} (hα : 0 ≤ α) : D.IsRealMinimiser hG W a₀v Z 1 1 α := by
  obtain ⟨c, hc, H⟩ := exists_isComplexAxialMinimiserDefined (N := N) hG S.L
  refine ⟨?_, ?_, fun i _ p _ ↦ ?_⟩
  · have h1 : (1 : ComplexData N S) = (1 : Data G S).toComplex := rfl
    rw [IsCentredMinimiserDefined, hd, hf, h1, ComplexData.piecewise_self]
    refine H rfl D hRM W hW a₀v _ _ 1 1 h 0 le_rfl hc.le (one_mem_regularFields le_rfl) _
      (fun b ↦ ?_) ?_ ?_
    · simp [ComplexData.toLayer_toComplex]
    · rw [ComplexData.toLayer_toComplex, layerRows_self]
      exact RetainedVariational.zero_mem_rowPolydiscC hρ
    · rw [ComplexData.toLayer_toComplex, layerRows_self, norm_zero, mul_zero]
      exact hc.le
  · rw [centredMinimiser_one _ hG _ hd hf, GField.toConfig_one]
  · rw [plaqDev_one, NNReal.coe_zero]
    positivity

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}

section Data

variable (H : 𝒵.IsTrivial h𝒳 hL 𝔫 s) (ha : 0 ≤ 𝔫.cubeTest.a₀v) (hs : 0 ≤ s)
include H ha hs

/-- The data of `c₃` are `1` at the trivial pair (Core, `def:chain-pair`(iii)). -/
theorem bodyFirstData_one : h𝒳.bodyFirstData hL 𝔫 R s 𝒵
    (fun _ ↦ .trivial C n P.toOperationParams G) 1 0 0 0 = 1 := by
  have h : ComplexData.ofLayer n (1 : Config N (C.cellNum n)) = 1 := Pi.mulSingle_one _
  rw [bodyFirstData, pairArguments_one H ha hs, DomainSeq.linkData_zero, pairBoxData,
    Scales.complexAverages_one, h, ComplexData.piecewise_self, ComplexData.piecewise_self]

/-- The data of `c₂` are `1` at the trivial pair (Core, `def:chain-pair`(iv)), where `c₃ = 1`. -/
theorem bodySecondData_one (h₃ : h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
      (ℓ.bodyDomain X 2) (𝒵.chainAt (.trivial C n P.toOperationParams G))
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 1 (fun _ ↦ .trivial C n P.toOperationParams G) 0 0 0) = 1) :
    h𝒳.bodySecondData hL 𝔫 R s X 𝒵 (fun _ ↦ .trivial C n P.toOperationParams G) 1 0 0 0 = 1 := by
  rw [bodySecondData, h₃, pairArguments_one H ha hs, DomainSeq.linkData_zero,
    pairCutData_one, Scales.complexAverages_one, ComplexData.piecewise_self]

/-- The data of `c₁` are `1` at the trivial pair (Core, `def:chain-pair`(v)), where `c₂ = 1`. -/
theorem bodyData_one (h₂ : h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1)
      (ℓ.bodyDomain X 2) (𝒵.chainAt (.trivial C n P.toOperationParams G))
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 1 (fun _ ↦ .trivial C n P.toOperationParams G) 0 0 0) = 1) :
    h𝒳.bodyData hL 𝔫 R s X 𝒵 (fun _ ↦ .trivial C n P.toOperationParams G) 1 0 0 0 = 1 := by
  have h := bodyLabelData_one (R := R) (X := X) H ha hs
  rw [bodyLabelData, PairFrame.pairConfig_ofPair] at h
  rw [bodyData, h₂, h, DomainSeq.linkData_zero, Scales.complexAverages_one,
    ComplexData.piecewise_self]

end Data

end Label.AreSmallOld

omit [NeZero N] in
/-- **The forms `0` are small** (Core, `def:chain-pair`(iii)–(v)), with every bound `h ≥ 0`. -/
theorem Label.areBodyFormsSmall_zero {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) {h : ℝ} (hh : 0 ≤ h) :
    ℓ.AreBodyFormsSmall (N := N) X 0 0 0 h where
  form₃ _ _ := by simpa using hh
  form₂ _ _ := by simpa using hh
  form₁ _ _ := by simpa using hh

/-- **The hypotheses on the links of the body can be met** (Core, `def:chain-pair`,
`def:wilson-part`, `prop:lumped-real`), together with those of the Wilson tail: in the setting of
`thm:minimiser` and `lem:support-moved-minimiser`, at numbers of `prop:free-data`, there is a centre
of the body such that at the trivial pair and vanishing forms the centres are regular, with
polydiscs of the radius `C_dε`, and the links are real, for every `α ≥ 0` and `a_⋆ > 0`.  The forms
`0` are small with every `h ≥ 0` (`Label.areBodyFormsSmall_zero`). -/
theorem Label.AreSmallOld.exists_areBodyLinksReal_one {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} {r : ℝ}
    {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {c₉ B₈ ε₀ ε c : ℝ} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hKd : HasSupportMovedMinimiser K hr hG Kd)
    (h𝔱 : 𝔫.𝔱.TransportsOne) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hε₀ : 0 ≤ ε₀)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * ε₀ ≤ c₉) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε₀ ≤ c₉) (hε : 0 ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hac : K.a₀v ≤ c) (hρc : Kd.Cd * ε ≤ c)
    (hBc : Kd.B₆ * (Kd.Cd * ε) ≤ c) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) :
    ∃ (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
      (f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G),
      h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c ∧
      (∀ {α : ℝ}, 0 ≤ α →
        h𝒳.AreBodyLinksReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 0 0 0 1 1 1 α) ∧
      ∀ {aStar : ℝ}, 0 < aStar →
        h𝒳.IsWilsonTailAt hL 𝔫.toBoundaryParams X aStar 0 0 1 1 1 1 1 1 1 1 1
        (h𝒳.bodyConfig hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 (1 : GField G C.size).toConfig f 0 0 0)
        (h𝒳.fullConfig hL 𝔫 X 𝒵 (1 : GField G C.size).toConfig) 1 1 := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  have hK := hS.isMinimalOrbit
  have ha₀v : 𝔫.cubeTest.a₀v = K.a₀v := h𝔟.a₀v_eq
  have ha₁v : 𝔫.cubeTest.a₁v = K.a₁v := h𝔟.a₁v_eq
  have ha₀ : 0 ≤ 𝔫.cubeTest.a₀v := ha₀v ▸ K.a₀v_pos.le
  have hs : 0 ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10 := by
    have := hc.pos
    positivity
  have hρ : 0 ≤ Kd.Cd * ε := mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε
  obtain ⟨𝒵₀, H₀, -⟩ := exists_isTrivial h𝒳 hL hS h𝔱 hc hε₀ h16 h5
  -- the centre with the polydiscs of `lem:support-moved-minimiser`
  let 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG :=
    { 𝒵₀ with
      chain := ⟨1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1, Kd.Cd * ε, Kd.B₆⟩
      full := ⟨1, 1, Kd.Cd * ε, Kd.B₆⟩ }
  have H : 𝒵.IsTrivial h𝒳 hL 𝔫 (c₉ * (C.M : ℝ)⁻¹ ^ 10) :=
    { H₀ with
      base := rfl
      boxField := rfl
      cutReference := rfl
      field₃ := rfl
      field₂ := rfl }
  let f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G :=
    fun _ ↦ .trivial C n P.toOperationParams G
  -- a trivial centre is regular on every support, and the minimiser about it is real
  have key {D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc
      𝔫.toBoundaryParams.heMc 27} {W : Finset (Site C.size)}
      (hW : ∃ W' : D.Support K.eM₁ h𝔟.eM₁_le K.R₂, W'.sites = W) {Z : MinimiserCentre G C.toScales}
      (hd : Z.data = 1) (hf : Z.field = 1) (hρZ : Z.radius = Kd.Cd * ε) (hb : Z.bound = Kd.B₆) :
      D.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Z ∧
        ∀ {α : ℝ}, 0 ≤ α → D.IsRealMinimiser 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v Z 1 1 α := by
    obtain ⟨W', rfl⟩ := hW
    have hD : D.FitsBlock C.L K.eM₁ K.R₂ :=
      K.fits_of_le rfl 𝔫.toBoundaryParams.heMc h𝔟.R₂_mul_M₁_le (by norm_num) le_rfl D
    have E := (hK.minimiserHyp hD W').toMinimiserUniquenessHyp
    have hZ := hKd.isRegularCentre hK hD hMc le_rfl W' hε hCd' (Z := Z)
      (hd ▸ (isRegularData_one _ D W'.sites).mono hε) (by
        rw [hd, hf, axialMinimiser_one E.two_mul_L_le E.containsLayerBlocks E.containsΩOneBonds
          E.minimalOrbit E.a₀v_nonneg E.a₁v_nonneg (TransportRule.mean_transportsOne _ _)]
        rfl) hρZ hb
    rw [ha₀v, ha₁v]
    exact ⟨hZ, fun hα ↦ DomainSeq.isRealMinimiser_one _ E.two_mul_L_le
      (hK.minimiserHyp hD W').hasCollar hd hf (hρZ ▸ hρ)
        (by simpa only [hd, hf] using hZ.isBase) hα⟩
  obtain ⟨z₃, m₃⟩ := key (h𝔟.exists_support_newSeqOn h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))) (Z := h𝒳.firstLink 𝔫.toBoundaryParams hL
      (𝒵.chainAt (f X))) (firstLink_data_one H) rfl rfl rfl
  obtain ⟨z₂, m₂⟩ := key (h𝔟.exists_support_outerSeqOn h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))) (Z := h𝒳.secondLink 𝔫.toBoundaryParams hL
      (𝒵.chainAt (f X))) (secondLink_data_one H) rfl rfl rfl
  have hz₁ : (bodyCentre 𝒳 𝔫 X 𝒵 f).data = 1 := by
    change ℓ.toDomainSeq.realLinkData _ (ℓ.gluedLabelData P.toOperationParams 𝒳 _ 1 (fun _ ↦ 1)
      (Data.averages _ 1)) 1 = 1
    rw [Data.averages_one, gluedLabelData_one, DomainSeq.realLinkData_one]
  obtain ⟨z₁, m₁⟩ := key (h𝔟.exists_support_labelSeqOn_chainNewSupport h𝒳 hL
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0))))
      (Z := bodyCentre 𝒳 𝔫 X 𝒵 f) hz₁ rfl rfl rfl
  obtain ⟨z₀, m₀⟩ := key (h𝔟.exists_support_newSeqOn h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))) (Z := 𝒵.full) rfl rfl rfl rfl
  -- the configurations and their data are `1`
  have d₃ := bodyFirstData_one (R := R) H ha₀ hs
  have c₃ := (h𝒳.firstConfig_eq_centredMinimiser hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 1 0 0 0).trans
    (d₃ ▸ DomainSeq.centredMinimiser_one _ _ _ (firstLink_data_one H) rfl)
  have d₂ := bodySecondData_one (R := R) (X := X) H ha₀ hs c₃
  have c₂ := (h𝒳.secondConfig_eq_centredMinimiser hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 1 0 0
    0).trans (d₂ ▸ DomainSeq.centredMinimiser_one _ _ _ (secondLink_data_one H) rfl)
  have d₁ := bodyData_one (R := R) (X := X) H ha₀ hs c₂
  have c₁ := (h𝒳.bodyConfig_eq_centredMinimiser hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 1 0 0 0).trans
    (d₁ ▸ DomainSeq.centredMinimiser_one _ _ _ hz₁ rfl)
  have c₀ : h𝒳.fullConfig hL 𝔫 X 𝒵 1 = 1 := by
    rw [fullConfig, Scales.complexAverages_one, DomainSeq.centredMinimiser_one _ _ _ rfl rfl]
  refine ⟨𝒵, f, ⟨z₃, z₂, z₁, z₀, Kd.B₆_nonneg, ⟨ha₀v.trans_le hac, hρc, hBc⟩⟩,
    fun hα ↦ ?_, fun ha ↦ ?_⟩
  · exact {
      plaqDev_le := fun i _ p _ ↦ by
        rw [plaqDev_one, NNReal.coe_zero]
        positivity
      first := by rw [GField.toConfig_one, d₃]; exact m₃ hα
      second := by rw [GField.toConfig_one, d₂]; exact m₂ hα
      third := by rw [IsBodyConfigDefined, GField.toConfig_one, d₁]; exact (m₁ le_rfl).defined
      full := by rw [GField.toConfig_one, Scales.complexAverages_one]; exact (m₀ le_rfl).defined
      form₃_mem := fun _ _ ↦ G.zero_mem_lie
      form₂_mem := fun _ _ ↦ G.zero_mem_lie
      form₁_mem := fun _ _ ↦ G.zero_mem_lie }
  · rw [GField.toConfig_one, c₁, c₀]
    exact h𝒳.isWilsonTailAt_one hL _ X hX ha ha₀ .mean

end CoreLean.WilsonLoop
