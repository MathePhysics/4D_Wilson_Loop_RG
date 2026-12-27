module

public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.LabelDataCentre
public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.MeanTransportTests

/-!
# The data of the label at a real pair near the centre

The recursion of `def:label-data` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for
complex data is formed about a real centre `Z`.  At data with values in `G` and coordinates with
values in `𝔤` other than those of `Z`, but near them, it gives the data and the configurations of
the recursion with values in `G`.  This is the remark after `def:chain-pair`: for data with values
in `G` the configuration of (ii) is the minimal configuration in the axial gauge, and it does not
depend on the regular data about which the family is formed.  The case of the data and coordinates
of `Z` is `Label.IsSmallOld.exists_pairLabelData_eq`.

As there, "near" is a condition on the stages of the recursion about `Z`: they are moves of those of
the centre, which is the conclusion of `lem:label-data-complex`.

## Main statements

* `CoreLean.WilsonLoop.Data.deviationOnLayersLe_of_isMoveOn`: a small move of data with values in
  `G`, itself with values in `G`, has a small deviation.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_toLayer_of_isMoveOn`: the minimiser at a
  move with values in `G`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.pairMinimiser_toComplex_eq`: the minimiser of one
  stage at real data near the centre.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_pairLabelData_eq_of_isMoveOn`: the recursion
  about a centre at real data near it.

## References

* Core `def:label-data`, `def:chain-pair`(ii) and the remark after it, `lem:label-data-background`,
  `lem:label-data-complex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Move

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {V V₀ : Data G S}
  {η : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A small move has a small deviation** (Core, `def:regular-data`, `lem:label-data-complex`):
data `V` with values in `G` which are `e^{iB}V₀` with `‖B‖ ≤ η ≤ 1` on the bonds of the layers
deviate from `V₀` there by at most `2η`. -/
theorem Data.deviationOnLayersLe_of_isMoveOn (hη : η ≤ 1)
    (h : ∀ (j : ℕ) (hj : j ≤ S.k),
      G.IsMoveOn (D.layerBonds j hj) (V₀.toComplex j) η (V.toComplex j))
    (W : Finset (Site S.size)) : V.DeviationOnLayersLe D W V₀ (2 * η) := by
  intro j hj b hb _ _
  rw [bondDeviation, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((h j hj).norm_mul_inv_sub_one_le hη hb)

/-- **The minimiser at a move with values in `G`** (Core, the remark after `def:chain-pair`): about
the regular data `V₀` with their minimiser `U₀`, the configuration `U^{ax}(V)` at regular data `V`
with values in `G` which are `e^{iB}V₀`, `‖B‖ ≤ η`, on the bonds of the layers is on `W` the
minimiser in the axial gauge for `V`. -/
theorem DomainSeq.complexAxialMinimiser_toLayer_of_isMoveOn [NeZero R] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v a₁v B₃ ρ B₆ : ℝ}
    {U₀ : GField G S.size} (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    (hV : IsRegularData hr D W V a₁v) (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hηρ : η ≤ ρ)
    (hmove : ∀ (j : ℕ) (hj : j ≤ S.k),
      G.IsMoveOn (D.layerBonds j hj) (V₀.toComplex j) η (V.toComplex j))
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) b.1 b.2 =
      (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ : GLN) := by
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrows := ComplexData.layerRows_toLayer_mem_rowPolydiscC hη₀ (hη.trans hlog) hmove
  have hlt (c) : ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1 :=
    ((hmove _ c.2.1).norm_mul_inv_sub_one_le (by linarith)
      (D.mem_layerBonds_lbondSite c)).trans_lt (by linarith)
  exact complexAxialMinimiser_toLayer H hW h hV₀ hU₀ hV
    (dataRows_mem_rowPolydisc_of_mem_rowPolydiscC hlt ⟨hrows.1, hrows.2.trans hηρ⟩) hlt hb

end Move

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The minimiser of a stage at real data near the centre** (Core, the remark after
`def:chain-pair`): let the data of the centre `Z` be regular with the constant `a`,
`C'_d a ≤ a^v_1`, and let `W` be data with values in `G`, regular with the constant `a^v_1`, which
are a move of those of `Z` in the stage `m` by at most `η ≤ C_d a`, `η < ½`.  Then the minimiser of
the stage about `Z` is at `W`, on the bonds in `X`, the minimal configuration with values in `G`. -/
theorem HasSupportMovedMinimiser.pairMinimiser_toComplex_eq
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (hac : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {W : Data G C.toScales}
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      W K.a₁v) {η : ℝ} (hη : 0 ≤ η) (hη₂ : η < 1 / 2) (hηa : η ≤ Kd.Cd * a)
    (hmove : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) η (W.toComplex i))
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) :
    hX.pairMinimiser hL 𝔫 Z m W.toComplex b.1 b.2 =
      (hX.localMinimiser hL 𝔫 m W ⟨b, hb⟩ : GLN) := by
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have ha₁ : a ≤ 𝔫.cubeTest.a₁v := by
    rw [h𝔫.a₁v_eq]
    nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hres := hZ.restrict_field m hm
  rw [realLabelConfig, Label.IsSmallOld.localMinimiser,
    H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, h𝔱.transport_eq] at hres
  rw [pairMinimiser, complexLocalMinimiser, Label.IsSmallOld.localMinimiser,
    H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, h𝔱.transport_eq,
    ComplexData.toLayer_toComplex]
  exact DomainSeq.complexAxialMinimiser_toLayer_of_isMoveOn H.toMinimiserUniquenessHyp
    H.hasCollar ((hS.isBackgroundCentre hMc h𝔫 ha hac hZ).isBase m hm)
    ((hZ.isRegularData m hm).mono ha₁) hres (hW.mono h𝔫.a₁v_eq.ge) hη hη₂
    (by rwa [hZ.radius_eq]) hmove hb

/-- **The recursion about a centre at real data near it** (Core, `def:label-data`,
`lem:label-data-background`, with the remark after `def:chain-pair`): for the mean transports there
are `c > 0` and `A ≥ 1`, chosen before the lattice, the label and the fields, with the following
property.  Let `Z` be a real centre whose data are regular with the constant `0 ≤ a ≤ c` at every
stage.  Let `V` be data with values in `G` and `B` coordinates with values in `𝔤` of at most `c`,
such that at every stage the data `𝖵^{(m)}_X` of the recursion about `Z` at `V` and `B` are a move
of those of the centre by at most `η`, `2η ≤ a`.  Then these are at every stage the data with values
in `G` of the recursion from `V` and `B`, which are regular with the constant `A a`, and the
configurations `c^{(m)}_X` are on the bonds in `X` the minimal configurations with values in `G`. -/
theorem HasSupportMovedMinimiser.exists_pairLabelData_eq_of_isMoveOn
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ}, 0 ≤ a → a ≤ c →
      ∀ {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd a Z →
      ∀ {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG},
      (∀ m hm, ‖B.toForms m hm‖ ≤ c) → ∀ {η : ℝ}, 0 ≤ η → 2 * η ≤ a →
      (∀ m, P.oldOrder n + m ≤ n → ∀ i (hi : i ≤ C.k),
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
          ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) η
          (hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m i)) →
      ∀ m, hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m =
          (hX.realLabelData hL 𝔫 V B m).toComplex ∧
        (P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 V B m) (A * a) ∧
          ∀ b (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)),
            hX.pairLabelConfig hL 𝔫 Z V.toComplex B.toForms m b.1 b.2 =
              (hX.realLabelConfig hL 𝔫 V B m ⟨b, hb⟩ : GLN)) := by
  obtain ⟨c₁, hc₁, hrec⟩ := exists_pairLabelData_eq_of_pairMinimiser_eq K hr hG
  obtain ⟨c₂, A, hc₂, hA, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  have hA₀ : 0 < A := by linarith
  have hCd : 0 < Kd.Cd' := by linarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  refine ⟨min (min c₁ c₂) (min (min (c₁ / A) (K.a₁v / A)) (min (K.a₁v / Kd.Cd') (1 / 2))), A,
    ?_, hA, ?_⟩
  · have := K.a₁v_pos
    positivity
  intro C 𝔫 h𝔫 h𝔱 n ℓ P X hX hL a ha hac Z hZ V B hB η hη hηa hmove
  simp only [le_min_iff] at hac hB
  obtain ⟨⟨hac₁, hac₂⟩, ⟨hac₃, hac₄⟩, hac₅, hac₆⟩ := hac
  rw [le_div_iff₀' hA₀] at hac₃ hac₄
  rw [le_div_iff₀' hCd] at hac₅
  -- the data of a stage with values in `G` are regular, and the minimiser about `Z` is the real one
  have key (m : ℕ) (hm : P.oldOrder n + m ≤ n)
      (h : hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m =
        (hX.realLabelData hL 𝔫 V B m).toComplex) :
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
          (hX.realLabelData hL 𝔫 V B m) (A * a) ∧
        ∀ b (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)),
          hX.pairMinimiser hL 𝔫 Z m (hX.realLabelData hL 𝔫 V B m).toComplex b.1 b.2 =
            (hX.realLabelConfig hL 𝔫 V B m ⟨b, hb⟩ : GLN) := by
    have hmv := hmove m hm
    rw [h] at hmv
    have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
    have hZr := hZ.isRegularData m hm
    have hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 V B m) (A * a) := by
      have hdev := (Data.deviationOnLayersLe_of_isMoveOn (by linarith) hmv
        ((C.pi n ℓ.ord_le).unionSites X)).mono hηa subset_rfl
      obtain rfl := h𝔫.L_eq
      obtain rfl := h𝔫.r_eq
      exact hpert rfl _ H.two_mul_L_le (h𝔫.stageSupport hX hL m)
        (by have := K.two_le_eM₁; omega)
        (by have := K.twentyOne_mul_le_R₂; have := C.L_pos; omega) ha hac₂ hZr hdev
    exact ⟨hreg, fun b hb ↦ hS.pairMinimiser_toComplex_eq hMc h𝔫 h𝔱 ha hac₅ hZ hm
      (hreg.mono hac₄) hη (by linarith) (by nlinarith [Kd.one_le_Cd]) hmv hb⟩
  have heq := hrec 𝔫 h𝔫 hX hL (Z := Z) (V := V) (B := B)
    (fun m hm h ↦ (key (m + 1) hm h).imp_left fun h ↦ h.mono hac₃) fun m hm ↦ (hB m hm).1.1
  refine fun m ↦ ⟨heq m, fun hm ↦ ?_⟩
  rw [pairLabelConfig, heq m]
  exact key m hm (heq m)

end CoreLean.WilsonLoop
