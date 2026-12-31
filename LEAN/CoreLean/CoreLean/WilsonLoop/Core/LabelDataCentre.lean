module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserMove
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The real centre of the data of the label, and one stage near it

`lem:label-data-complex` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) follows the data
`𝖵^{(m)}_X[𝐔]` of the label at a complex pair near a real one, at which the data of every stage are
regular (`lem:label-data-real`(i)).  This file has the real centre, and the part of the proof which
is the same at every stage: where the data `𝖵^{(m)}_X[𝐔]` are a move of the data of the centre, the
configuration `c^{(m)}_X[𝐔]` is defined and is a gauged move of that of the centre.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsRegularCentre`: the centre, with regular data at every
  stage.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isRegularCentre`: a centre exists wherever the data
  of the stages are regular.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.realLabelConfig_mem_regularFields`: where the
  data of a stage are regular, its configuration lies in `𝔘_X(B₃a)`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isBackgroundCentre`: it consists of bases of the
  background field.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_pairMinimiser`: the
  configuration of a stage at a move of the data of the centre.

## References

* Core, `lem:label-data-real`(i), `lem:label-data-complex` and its proof, `def:label-data`,
  `thm:background-field`, `thm:support`, `thm:minimiser`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The real centre of the recursion** (Core, `lem:label-data-real` and `lem:label-data-complex`):
the fields of `Z` are the configurations `c^{(m)}_X[U]`, continued by the data of layer zero, its
radius and its bound are those of `thm:background-field` at the constant `a`, and the data
`𝖵^{(m)}_X[U]` of every stage are regular with the constant `a`.

The last clause is the conclusion of `lem:label-data-real`(i), with `a = 2a_⋆`.  It is a hypothesis
here: the proof of that lemma uses `lem:join-plaquettes` and `lem:two-minimisers`(ii). -/
structure IsRegularCentre (Kd : BackgroundFieldNumbers) (a : ℝ)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) : Prop where
  /-- The field is the configuration of the stage, continued by the data of layer zero. -/
  field_eq : ∀ m, P.oldOrder n + m ≤ n → Z.field m = hX.realLabelField hL 𝔫 Z.data Z.coord m
  /-- The radius of the polydisc is `C_d a`. -/
  radius_eq : Z.radius = Kd.Cd * a
  /-- The bound is `B₆`. -/
  bound_eq : Z.bound = Kd.B₆
  /-- `lem:label-data-real`(i): the data of the stages are regular with the constant `a`. -/
  isRegularData : ∀ m, P.oldOrder n + m ≤ n →
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
      (hX.realLabelData hL 𝔫 Z.data Z.coord m) a

omit [NeZero N] in
/-- The field of the centre is a continuation of the configuration of the stage. -/
theorem IsRegularCentre.restrict_field {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {Kd : BackgroundFieldNumbers} {a : ℝ}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (m : ℕ)
    (hm : P.oldOrder n + m ≤ n) : SupportField.restrict (ℓ.componentSupport X) (Z.field m) =
      hX.realLabelConfig hL 𝔫 Z.data Z.coord m := by
  rw [hZ.field_eq m hm, restrict_realLabelField]

omit [NeZero N] in
/-- **A real centre exists** (Core, `lem:label-data-real`(i), `lem:label-data-complex`) for data and
coordinates with values in `G` and `𝔤` at which the data of every stage are regular: the fields are
the configurations, continued by the data of layer zero. -/
theorem exists_isRegularCentre (Kd : BackgroundFieldNumbers) {a : ℝ} {W : Data G C.toScales}
    {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG}
    (h : ∀ m, P.oldOrder n + m ≤ n →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
        (hX.realLabelData hL 𝔫 W B m) a) :
    ∃ Z : ℓ.RealCentre P X 𝔫.cubeTest.hG,
      Z.data = W ∧ Z.coord = B ∧ hX.IsRegularCentre hL 𝔫 Kd a Z :=
  ⟨⟨W, B, fun m ↦ hX.realLabelField hL 𝔫 W B m, Kd.Cd * a, Kd.B₆⟩, rfl, rfl,
    ⟨fun _ _ ↦ rfl, rfl, rfl, h⟩⟩

end Label.IsSmallOld

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

open Label.IsSmallOld

/-- **The configurations of the stages at a real pair are regular** (Core, `lem:label-data-real`(i),
second half, by `thm:minimiser`(i) with `thm:support`): if the data `𝖵^{(m)}_X[U]` are regular with
a constant `0 ≤ a ≤ a^v_1`, then `c^{(m)}_X[U] ∈ 𝔘_X(B₃a)`. -/
theorem HistoryTests.MinimiserSetting.realLabelConfig_mem_regularFields {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : a ≤ K.a₁v) {W : Data G C.toScales}
    {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {m : ℕ}
    (h : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
      (hX.realLabelData hL 𝔫 W B m) a) :
    hX.realLabelConfig hL 𝔫 W B m ∈ regularFields (hX.stageLocalSeq hL 𝔫 m)
      (ℓ.componentSupport X) 𝔫.cubeTest.hG (K.B₃ * a) := by
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hU := H.axialMinimiser_mem_regularFields 𝔫.𝔱 ha (haK.trans h𝔫.a₁v_eq.ge) h
  rwa [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hU

/-- **The real centre consists of bases of the background field** (Core,
`lem:support-moved-minimiser`, `thm:background-field`, for the localised sequences of the stages on
`X`), if the constant of the regular data has `C'_d a ≤ a^v_1`. -/
theorem HasSupportMovedMinimiser.isBackgroundCentre (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a)
    (haK : Kd.Cd' * a ≤ K.a₁v) {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) : hX.IsBackgroundCentre hL 𝔫 Z where
  field_eq := hZ.field_eq
  isBase m hm := by
    have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
    have ha₁ : a ≤ 𝔫.cubeTest.a₁v := by
      rw [h𝔫.a₁v_eq]
      nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
    have hreg := hZ.isRegularData m hm
    have hmin := isMinimal_axialMinimiser (𝔱 := 𝔫.𝔱) H.two_mul_L_le H.containsLayerBlocks
      H.containsΩOneBonds H.minimalOrbit (ha.trans ha₁) (hreg.mono ha₁)
    rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hmin
    have hfits := h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) (hX.stageLocalSeq hL 𝔫 m)
    have he : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq, h𝔫.L_eq]
    obtain rfl := h𝔫.L_eq
    obtain rfl := h𝔫.r_eq
    rw [hZ.radius_eq, hZ.bound_eq, h𝔫.a₀v_eq]
    have hres := hZ.restrict_field m hm
    rw [realLabelConfig, Label.IsSmallOld.localMinimiser, h𝔫.a₀v_eq] at hres
    rw [h𝔫.a₀v_eq] at hmin
    exact hS _ hfits h𝔫.eM₁_le (h𝔫.stageSupport hX hL m) he le_rfl _ _ a ha haK hreg hmin _ hres

/-- **The configuration of a stage at a move of the data of the centre** (Core, the proof of
`lem:label-data-complex`): there are `c > 0` and `C_gm ≥ 1`, depending on `G` and `L` only, with the
following property.  Let `Z` be a real centre whose data are regular with the constant `a`, where
`C'_d a ≤ a^v_1` and `B₃ a ≤ c`, and let `V = e^{iB̂}𝖵^{(m)}_{X,r}` on the bonds of the layers of
`𝒮^X_m`, with `B̂` in `𝔤^c` and `‖B̂‖_∞ ≤ b`, where `b ≤ C_d a`, `b ≤ c` and `B₆ b ≤ c`.  Then the
minimiser of the stage is defined at `V`, and it is `(e^{ia₀ℋ}c^{(m)}_{X,r})^w` with `a_i‖ℋ‖` and
`a_i²‖∇ℋ‖` at most `B₆ b` on the layer `i`, and `w` in `G^c` within `C_gm B₆ b` of `1`. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_pairMinimiser
    (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c Cgm : ℝ, 0 < c ∧ 1 ≤ Cgm ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ}, 0 ≤ a →
      Kd.Cd' * a ≤ K.a₁v → K.B₃ * a ≤ c → ∀ {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, P.oldOrder n + m ≤ n →
      ∀ {V : ComplexData N C.toScales} {b : ℝ}, 0 ≤ b → b ≤ Kd.Cd * a → b ≤ c → Kd.B₆ * b ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) b (V i)) →
      (hX.stageLocalSeq hL 𝔫 m).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
        (ℓ.componentSupport X) 𝔫.cubeTest.a₀v (hX.realLabelData hL 𝔫 Z.data Z.coord m)
        (Z.field m) Z.radius Z.bound (V.toLayer _) ∧
      (hX.stageLocalSeq hL 𝔫 m).IsMovedConfig (Z.field m) (Kd.B₆ * b) (Cgm * (Kd.B₆ * b))
        (hX.pairMinimiser hL 𝔫 Z m V) := by
  obtain ⟨c, Cgm, hc, hCgm, H₁⟩ :=
    DomainSeq.exists_isMovedConfig_complexAxialMinimiser (N := N) hG L
  refine ⟨c, Cgm, hc, hCgm, ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P X hX hL a ha haK hac Z hZ m hm V b hb hbr hbc hBb hV
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have ha₁ : a ≤ K.a₁v := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hreg := h𝔫.realLabelConfig_mem_regularFields ha ha₁ (hZ.isRegularData m hm)
  have hbase := (hS.isBackgroundCentre hMc h𝔫 ha haK hZ).isBase m hm
  have key := H₁ h𝔫.L_eq (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) _ H.two_mul_L_le _
    H.hasCollar _ _ _ _ _ hbase (hZ.bound_eq ▸ Kd.B₆_nonneg) _ (mul_nonneg K.B₃_nonneg ha) hac
    (by rw [hZ.restrict_field m hm]; exact hreg) V b hb (hZ.radius_eq ▸ hbr) hbc
    (hZ.bound_eq ▸ hBb) hV
  rw [hZ.bound_eq] at key
  rw [pairMinimiser, complexLocalMinimiser]
  simp only [stageCentre, hZ.bound_eq]
  exact key

end CoreLean.WilsonLoop
