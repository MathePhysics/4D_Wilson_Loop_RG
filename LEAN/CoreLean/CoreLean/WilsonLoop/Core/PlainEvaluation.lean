module

public import CoreLean.WilsonLoop.Core.AverageRadius
public import CoreLean.WilsonLoop.Core.CentredMinimiserCommon
public import CoreLean.WilsonLoop.Core.PlainOperationChart
public import CoreLean.WilsonLoop.Core.PlainOperationRows
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages

/-!
# Evaluation of the links in the reference charts

Core, `lem:chain-far`, the domain of the third link and the links as
moved minimisers. Restriction uses the averages on the new bonds only.
On the old bonds the averages recover the data at the original centre.
The gauge of the boxes is removed at the centres of the new blocks.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- Evaluation at the logarithmic rows, with membership in the very
polydisc used for comparison in `eq:link-difference`. -/
def DomainSeq.IsPlainEvaluation {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (Z : MinimiserCentre G S) (s : ℝ) (V : ComplexData N S) (M : Config N S.size) : Prop :=
  (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
    (Z.data.toComplex i) s (V i)) ∧
  D.centredRows W Z V ∈ rowPolydiscC G (LBond D.toSeqDom) s ∧
  EqOnBondsIn W M (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
    (retainedBackgroundMovedData (Z.data.toLayer D) (D.centredRows W Z V)))

/-- The chart of the reference data for a separately centred link
(`lem:minimiser-function`(ii), (iv)). For the first two links take
`D' = D`. For the third take the localisation to the cut and `h₀ = 1`.
The number `a^v_0` of the minimisers is below the one of the averages at
complex data (`averageRadius`), which depends on `G`, `r`, and `L` only. -/
theorem HasSupportMovedMinimiser.exists_plainEvaluation [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ _ : K.a₀v ≤ averageRadius hr hG L,
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
      {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R'] {D' : DomainSeq S e' he' R'},
    K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {ε η η' s : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ s → s ≤ ε / 9 →
    ∀ {Z Z' : MinimiserCentre G S} {V : ComplexData N S} {h₀ : Site S.size → G.carrier},
    IsRegularData hr D W.sites Z.data ε →
    D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z →
    IsRegularData hr D' W'.sites Z'.data ε →
    D'.IsCentreAt hr hG W'.sites K.a₀v K.a₁v Kd ε Z'.data Z' →
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
      ((Z'.data.gauge (D'.cellGauge h₀)).toComplex i) η' (S.complexAverages Z.field.toConfig i)) →
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
      (Z.data.toComplex i) η (V i)) →
    let M := D.centredMinimiser hG W.sites Z V
    let u := D'.cellGauge fun x ↦ ((h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹
    ∀ V' : ComplexData N S,
    (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi W'.sites →
      V' i b.1 b.2 = ComplexData.piecewise D.layerBonds V (S.complexAverages M) i b.1 b.2) →
    D'.IsPlainEvaluation hG W'.sites Z' s (V'.gauge u) (M.gauge u) := by
  obtain ⟨c₁, A, ϱ₁, hc₁, hA, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  obtain ⟨c₂, ϱ₂, hc₂, hgauge⟩ := hS.exists_centredMinimiser_gauge_eq hK
  obtain ⟨c₃, _, ϱ₃, hc₃, -, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  obtain ⟨c₄, hc₄'⟩ : ∃ c₄ : ℝ, c₄ = averageRadius hr hG L := ⟨_, rfl⟩
  have hc₄ : 0 < c₄ := hc₄' ▸ averageRadius_pos hr hG L
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hB := Kd.B₆_nonneg
  refine ⟨min (min c₁ c₂) (min (min c₃ c₄) (min 1 (c₄ / ((1 + Kd.B₆) * Kd.Cd)))),
    6 * A, max ϱ₁ (max ϱ₂ ϱ₃), by positivity, by linarith only [hA], ?_⟩
  intro ha S hL hm e R he _ D e' R' he' _ D' hD hϱ hM hR hD' hϱ' hM' hR' heM₁ W W'
    hWW hΩ ε η η' s hε hεc hη hη' hAs hs Z Z' V h₀ hreg hZ hreg' hZ' hnear hV M u V' hV'
  simp only [le_min_iff] at hεc
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, -⟩, h₄, h₅⟩ := hεc
  have ha₄ : K.a₀v ≤ averageRadius hr hG L := ha
  have hq := le_div_iff₀' (by positivity : 0 < (1 + Kd.B₆) * Kd.Cd) |>.mp h₅
  rw [mul_assoc, add_mul, one_mul] at hq
  have hρ₀ := mul_nonneg hCd.le hε
  have hρ : Z.radius ≤ c₄ := hZ.radius_eq.trans_le
    ((le_add_of_nonneg_right (mul_nonneg hB hρ₀)).trans hq)
  have hBρ : Z.bound * Z.radius ≤ c₄ := by
    rw [hZ.radius_eq, hZ.bound_eq]
    exact (le_add_of_nonneg_left hρ₀).trans hq
  have hρ₄ : Z.radius ≤ averageRadius hr hG L := hρ.trans_eq hc₄'
  have hBρ₄ : Z.bound * Z.radius ≤ averageRadius hr hG L := hBρ.trans_eq hc₄'
  have hAη : 6 * (A * (η + η')) ≤ s := by rwa [← mul_assoc]
  have hn : 0 ≤ A * (η + η') := mul_nonneg (zero_le_one.trans hA) (add_nonneg hη hη')
  have hs₀ : 0 ≤ s := (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hn).trans hAη
  have hs₁ : s ≤ 1 / 4 := by linarith only [hs, h₄]
  have hsm : 6 * (A * (η + η')) ≤ ε := hAη.trans (by linarith only [hs, hε])
  have hsm' : A * (η + η') ≤ ε := by linarith only [hsm, hn]
  have hηε : η ≤ ε := (le_add_of_nonneg_right hη').trans
    ((le_mul_of_one_le_left (add_nonneg hη hη') hA).trans hsm')
  simp only [max_le_iff] at hϱ hϱ'
  obtain ⟨hr₁, -, hr₃⟩ := hϱ
  obtain ⟨hr₁', hr₂', -⟩ := hϱ'
  have hdef := (hpoly hm hD hr₃ hM hR W hε h₃ hreg hZ hη
    (hηε.trans (le_mul_of_one_le_left hε Kd.one_le_Cd))).defined hV
  have H := hK.minimiserHyp hD W
  have heq (i) (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi)
      (hw : b ∈ S.bondsWithin i hi W'.sites) :
      V' i b.1 b.2 = S.complexAverages M i b.1 b.2 := by
    rw [hV' i hi b hb hw]
    by_cases h : b ∈ D.layerBonds i hi
    · rw [ComplexData.piecewise_apply_of_mem hi h]
      obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hw
      exact ((DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose_spec.2 hL hm D H.two_mul_L_le _ H.hasCollar _ Z H.a₀v_nonneg ha₄
        (hZ.bound_eq.symm ▸ hB) hρ₄ hBρ₄ V hdef i hi b h
        (H.containsLayerBlocks i hi b h (hWW hx) (hWW hy))).symm
    · exact ComplexData.piecewise_apply_of_notMem hi h
  let F := Z'.data.gauge (D'.cellGauge h₀)
  have hF := (isRegularData_gauge_iff hr D' W'.sites Z'.data (D'.cellGauge h₀) ε).2 hreg'
  obtain ⟨T, hT⟩ := D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites)
    (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) F
  obtain ⟨hmv, -, hres'⟩ := hres hm hD hr₁ hM hR hD' hr₁' hM' hR' W W' hWW hΩ
    hε h₁ hreg hZ hF hT hη hη' hsm' hnear hV
  have hmV (i) (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
      (F.toComplex i) (A * (η + η')) (V' i) := by
    intro b hb
    rw [heq i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2]
    exact hmv i hi b hb
  have hback : F.gauge (D'.cellGauge h₀⁻¹) = Z'.data := by
    unfold F
    rw [Data.gauge_gauge, show D'.cellGauge h₀⁻¹ = (D'.cellGauge h₀)⁻¹ by rfl,
      inv_mul_cancel, Data.gauge_one]
  have hZb : D'.IsCentreAt hr hG W'.sites K.a₀v K.a₁v Kd ε
      (F.gauge (D'.cellGauge h₀⁻¹)) Z' := by rwa [hback]
  obtain ⟨hmv', -, hg⟩ := hgauge hm hD' hr₂' hM' hR' W' hε h₂ hF hT hZb hn hsm hmV
    (g := fun _ ↦ 1) (fun _ ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero],
      by rw [smul_zero, expU_zero]⟩)
  simp only [one_mul] at hmv' hg
  rw [hback] at hmv'
  have hv (i) (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
      (Z'.data.toComplex i) s (V'.gauge u i) := (hmv' i hi).mono Subset.rfl hAη
  refine ⟨hv, DomainSeq.centredRows_mem_rowPolydiscC hG hs₀
    (hs₁.trans_lt (by linarith only [Real.log_two_gt_d9])) hv, ?_⟩
  rw [← DomainSeq.centredMinimiser_eq_rows_of_move hG hs₀ hs₁ hv]
  rw [← DomainSeq.centredMinimiser_congr (Z := T) (hG := hG) heq] at hres'
  intro b hb
  refine Eq.trans ?_ (hg b hb).symm
  change (M.gauge u) b.1 b.2 = ((D'.centredMinimiser hG W'.sites T V').gauge u) b.1 b.2
  rw [Config.gauge, Config.gauge, ← hres' b hb]

open scoped Label

/-- The centre of the chart in `exists_plainOperationCharts`. -/
def DomainSeq.plainChartCentre {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : Finset (Site S.size)) (a₀ a₁ : ℝ) (Kd : BackgroundFieldNumbers)
    (ε : ℝ) (U : GField G S.size) : MinimiserCentre G S :=
  let V := Data.averages hr U
  ⟨V, (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀ a₁ V).extend 1, Kd.Cd * ε, Kd.B₆⟩

/-- The two move bounds of `lem:minimiser-function`(ii), for the original
centre and the real averages on the smaller sequence. -/
structure DomainSeq.IsPlainInput {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D D' : DomainSeq S e he R) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W W' : Finset (Site S.size)) (a₀ a₁ : ℝ) (Kd : BackgroundFieldNumbers)
    (ε η η' : ℝ) (U : GField G S.size) (Z : MinimiserCentre G S)
    (V : ComplexData N S) (h₀ : Site S.size → G.carrier) : Prop where
  regular : IsRegularData hr D W Z.data ε
  centre : D.IsCentreAt hr hG W a₀ a₁ Kd ε Z.data Z
  averages : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W')
    (((Data.averages hr U).gauge (D'.cellGauge h₀)).toComplex i) η' (S.complexAverages Z.field.toConfig i)
  move : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
    (Z.data.toComplex i) η (V i)

/-- On an uncut link the real move of the chart input follows
from the regular data of `lem:chain-link`. Both the restriction
of the reference field and the extension of the box gauge can
be removed on the bonds which the comparison reads. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainInput (hK : K.IsMinimalOrbit hr hG) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, K.Fits 𝔖.D' →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : 𝔖.D'.Support K.eM₁ heM₁ K.R₂),
    W.sites ⊆ 𝔖.Y →
    ∀ {ε η ϑf : ℝ} {ν : FlowNumbers} {U : GField G S.size}
      {Z : MinimiserCentre G S} {V : ComplexData N S} {h₀ : Site S.size → G.carrier},
    0 ≤ ε → ε ≤ K.a₁v → K.B₃ * ε ≤ c → 0 ≤ ϑf → ϑf ≤ 1 / 64 →
    𝔖.IsLinkCentre hr hG ν ϑf (SupportField.restrict 𝔖.X U)
      (fun x ↦ (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) Z →
    IsRegularData hr 𝔖.D' W.sites Z.data ε →
    𝔖.D'.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z →
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
      (Z.data.toComplex i) η (V i)) →
    𝔖.D'.IsPlainInput 𝔖.D' hr hG W.sites W.sites K.a₀v K.a₁v Kd ε η (6 * ϑf) U Z V h₀ := by
  obtain ⟨c, hc, hav⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, ?_⟩
  intro S e e' R R' he he' _ _ 𝔖 hD heM₁ W hW ε η ϑf ν U Z V h₀ hε ha hcε hf hf' hl hreg hZ hV
  have H := hK.minimiserHyp hD W
  have hmin : IsMinimal hr 𝔖.D' W.sites hG K.a₀v Z.data (SupportField.restrict W.sites Z.field) :=
    hZ.restrict_field.symm ▸ H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hreg.mono ha)
  have hreal : SupportField.restrict W.sites Z.field ∈ regularFields 𝔖.D' W.sites hG (K.B₃ * ε) :=
    hZ.restrict_field.symm ▸ H.axialMinimiser_mem_regularFields
      (TransportRule.mean S hr hG) hε ha hreg
  obtain ⟨F, hF, hdata⟩ := hl.exists_data
  refine ⟨hreg, hZ, ?_, hV⟩
  intro i hi
  have hm : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
      ((Data.averages hr U).toComplex i) ϑf (F.toComplex i) := by
    intro b hb
    obtain ⟨hb, hw⟩ := mem_inter.1 hb
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hw
    have hs := (H.containsLayerBlocks i hi b hb hx hy).trans (hW.trans 𝔖.Y_subset_X)
    have h := hF i hi b (mem_inter.2 ⟨hb, Scales.bondsWithin_mono hW hw⟩)
    have heq := Data.averages_apply_congr_of_restrict_eq (hr := hr)
      (SupportField.restrict_extend 1 (SupportField.restrict 𝔖.X U)) hi hs
    simpa only [Data.toComplex_apply, heq] using h
  have hmv := GaugeGroup.IsMoveOn.gauge_data hG hi hf' hm
    (g := fun _ ↦ 1) (h₀ := 𝔖.D'.cellGauge h₀)
    (fun _ ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero],
      by rw [smul_zero, expU_zero]⟩)
  intro b hb
  have h := hmv b hb
  obtain ⟨hb, hw⟩ := mem_inter.1 hb
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hw
  obtain ⟨hΩ, hx', hy'⟩ := 𝔖.D'.mem_layerBonds.1 hb
  have hact := hav hD.L_eq 𝔖.D' H.two_mul_L_le hG (mul_nonneg K.B₃_pos.le hε)
    hcε hreal rfl Z.data.background hi b (Scales.mem_bondsMeeting.2 hΩ)
    (H.containsLayerBlocks i hi b hb hx hy)
  rw [hmin.1.2 i hi b hb hx hy] at hact
  rw [Scales.complexAverages_of_le _ hi, ← hact, ← Data.toComplex_apply,
    hdata i hi b hb (Scales.bondsWithin_mono hW hw)]
  obtain ⟨B, hB, hnorm, heq⟩ := h
  refine ⟨B, hB, hnorm, Eq.trans ?_ heq⟩
  rw [ComplexData.transform, dite_eq_left hi, ComplexData.gauge_apply_of_le _ _ hi,
    Config.gauge, one_mul, one_mul]
  exact congrArg₂ (fun u v : G.carrier ↦ (u : (Matrix (Fin N) (Fin N) ℂ)ˣ) *
    F.toComplex i b.1 b.2 * (v : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹)
    (DomainSeq.cellGauge_centre_of_notMem h₀ hi hx').symm
    (DomainSeq.cellGauge_centre_of_notMem h₀ hi hy').symm

/-- Both chains of `lem:chain-far` in the three charts of the operation.
The first two links have their box gauges removed. The last pair uses
exactly the data of `Label.AreSmallOld.exists_plainCutRows`. The
numbers are chosen before the cube system, hence uniformly in the
lattice. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainOperationEvaluation
    [ConnectedSpace G.carrier] {K₀ : MinimiserConstants G r L}
    (hK : K₀.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K₀ hr hG Kd) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ _ : K₀.a₀v ≤ averageRadius hr hG L,
    ∀ ⦃eMc : ℕ⦄, L * K₀.R₂ * K₀.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
    ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K₀ hr hG eMc → 2 ≤ C.mT →
    letI 𝔟 := 𝔫.toBoundaryParams
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)},
    ∀ {ε η η' s δ B B' : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ s → s ≤ ε / 9 →
    ∀ (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (J : ℓ.ChainDomains)
      {hg : 𝔟.eMc + 1 ≤ C.mT + C.k},
    (C.grid (𝔟.eMc + 1) hg).IsUnion J.Y₁ →
    ∀ (U : GField G C.size) (Zp Za : ℓ.ChainCentre G) (I : ℓ.ChainArguments N)
      (h₃ h₂ : Site C.size → G.carrier),
    let Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
    let Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
    let Y₁ := ℓ.plainCut 𝒳 J.Y₁
    let D₃ := h𝒳.newSeqOn 𝔟 hL Y₃
    let D₂ := h𝒳.outerSeqOn 𝔟 hL Y₂
    let D₁ := ℓ.labelSeqOn 𝔟 Y₁
    let D := ℓ.labelSeqOn 𝔟 J.Y₁
    let W₃ := Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)
    let W₂ := Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
    let W₁ := Y₁ ∩ ℓ.linkSupport
    let W := J.Y₁ ∩ ℓ.linkSupport
    let N₃ := h𝒳.chainNewSeq hL
    let N₂ := outerSeq[h𝒳, hL, 𝔟]
    let N₁ := ℓ.toDomainSeq
    let M₃ := h𝒳.plainFirst hL 𝔟 J Zp I.config
    let M₂ := h𝒳.plainSecond hL 𝔟 J Zp I.config
    let M₁ := h𝒳.plainThird hL 𝔟 J Zp I.config
    let F₃ := h𝒳.firstConfig 𝔟 hL ℓ.linkSupport Y₃ Za I
    let F₂ := h𝒳.secondConfig 𝔟 hL ℓ.linkSupport Y₂ Y₃ Za I
    let F₁ := h𝒳.thirdConfig 𝔟 hL ℓ.linkSupport J.Y₁ Y₂ Y₃ Za I
    let V := C.complexAverages I.config
    let V₃ := N₃.linkData V 0 I.config
    let V₂ := N₂.linkData V 0 M₃
    let V₁ := N₁.linkData V 0 M₂
    let X₃ := N₃.linkData (ℓ.pairBoxData P 𝒳 I.boxField I.config) I.form₃ I.config
    let X₂ := N₂.linkData (ℓ.pairCutData P 𝒳 I.cutReference I.config) I.form₂ F₃
    let X₁ := N₁.linkData (Za.pairLabelData P 𝒳 I J.Y₁) I.form₁ F₂
    let u₃ := D₃.cellGauge fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹
    let u₂ := D₂.cellGauge fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹
    let Z₃ := D₃.plainChartCentre 𝔟.hr 𝔟.hG W₃ K₀.a₀v K₀.a₁v Kd ε U
    let Z₂ := D₂.plainChartCentre 𝔟.hr 𝔟.hG W₂ K₀.a₀v K₀.a₁v Kd ε U
    let Z₁ := D₁.plainChartCentre 𝔟.hr 𝔟.hG W₁ K₀.a₀v K₀.a₁v Kd ε U
    D₃.HasPlainChart 𝔟.hr 𝔟.hG W₃ U K₀.a₀v K₀.a₁v ε (Kd.Cd * ε) Kd.B₆ δ B B' s →
    D₂.HasPlainChart 𝔟.hr 𝔟.hG W₂ U K₀.a₀v K₀.a₁v ε (Kd.Cd * ε) Kd.B₆ δ B B' s →
    D₁.HasPlainChart 𝔟.hr 𝔟.hG W₁ U K₀.a₀v K₀.a₁v ε (Kd.Cd * ε) Kd.B₆ δ B B' s →
    D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K₀.a₀v K₀.a₁v Kd ε η η' U
      (N₃.plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound) V₃ 1 →
    D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K₀.a₀v K₀.a₁v Kd ε η η' U (h𝒳.firstLink 𝔟 hL Za) X₃ h₃ →
    D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K₀.a₀v K₀.a₁v Kd ε η η' U
      (N₂.plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound) V₂ 1 →
    D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K₀.a₀v K₀.a₁v Kd ε η η' U (h𝒳.secondLink 𝔟 hL Za) X₂ h₂ →
    D.IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K₀.a₀v K₀.a₁v Kd ε η η' U
      (N₁.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound) V₁ 1 →
    D.IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K₀.a₀v K₀.a₁v Kd ε η η' U
      (ℓ.thirdLink P 𝒳 𝔟 J.Y₁ Za) X₁ 1 →
    D₃.IsPlainEvaluation 𝔟.hG W₃ Z₃ s V₃ M₃ ∧
    D₃.IsPlainEvaluation 𝔟.hG W₃ Z₃ s (X₃.gauge u₃) (F₃.gauge u₃) ∧
    D₂.IsPlainEvaluation 𝔟.hG W₂ Z₂ s V₂ M₂ ∧
    D₂.IsPlainEvaluation 𝔟.hG W₂ Z₂ s (X₂.gauge u₂) (F₂.gauge u₂) ∧
    D₁.IsPlainEvaluation 𝔟.hG W₁ Z₁ s (ℓ.plainCutDatum 𝔟 J.Y₁ V 0 M₂ M₁) M₁ ∧
    D₁.IsPlainEvaluation 𝔟.hG W₁ Z₁ s
      (ℓ.plainCutDatum 𝔟 J.Y₁ (Za.pairLabelData P 𝒳 I J.Y₁) I.form₁ F₂ F₁) F₁ := by
  obtain ⟨c, A, ϱ, hc, hA, ev⟩ := hS.exists_plainEvaluation hK
  refine ⟨c, A, ϱ, hc, hA, ?_⟩
  intro ha eMc hMc hϱ₀ C 𝔫 h𝔫 hm n ℓ P 𝒳 ε η η' s δ B B' hε hcε hη hη' hAs hs h𝒳 hL J hg hY U Zp Za I h₃ h₂
    Y₃ Y₂ Y₁ D₃ D₂ D₁ D W₃ W₂ W₁ W N₃ N₂ N₁ M₃ M₂ M₁ F₃ F₂ F₁ V V₃ V₂ V₁ X₃ X₂ X₁
    u₃ u₂ Z₃ Z₂ Z₁ hc₃ hc₂ hc₁ hp₃ hx₃ hp₂ hx₂ hp₁ hx₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  let 𝔟 : BoundaryParams C G := 𝔫.toBoundaryParams
  have h : 𝔟.IsOfMinimiser K₀ := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hϱ : ϱ ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ) := hϱ₀.trans
    (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔟.eMc) (by norm_num : 0 < 27))
  have eval {E E' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
      {T T' : Finset (Site C.size)}
      (ht : ∃ w : E.Support K₀.eM₁ h.eM₁_le K₀.R₂, w.sites = T)
      (ht' : ∃ w : E'.Support K₀.eM₁ h.eM₁_le K₀.R₂, w.sites = T')
      (hsub : T' ⊆ T) (hΩ : ∀ i, E'.Ω i ⊆ E.Ω i)
      (hchart : E'.HasPlainChart 𝔟.hr 𝔟.hG T' U K₀.a₀v K₀.a₁v ε (Kd.Cd * ε) Kd.B₆ δ B B' s)
      {Z V₀ f} (hi : E.IsPlainInput E' 𝔟.hr 𝔟.hG T T' K₀.a₀v K₀.a₁v Kd ε η η' U Z V₀ f)
      (V' : ComplexData N C.toScales)
      (hv : ∀ i ij, ∀ b ∈ E'.layerBonds i ij, b ∈ C.bondsWithin i ij T' →
        V' i b.1 b.2 = ComplexData.piecewise E.layerBonds V₀
          (C.complexAverages (E.centredMinimiser 𝔟.hG T Z V₀)) i b.1 b.2) :
      let z := E'.plainChartCentre 𝔟.hr 𝔟.hG T' K₀.a₀v K₀.a₁v Kd ε U
      let u := E'.cellGauge fun x ↦ (f x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹
      E'.IsPlainEvaluation 𝔟.hG T' z s (V'.gauge u) ((E.centredMinimiser 𝔟.hG T Z V₀).gauge u) := by
    obtain ⟨w, rfl⟩ := ht
    obtain ⟨w', rfl⟩ := ht'
    intro z u
    have hfit (D₀ : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) :=
      K₀.fits_of_le rfl 𝔟.heMc h.R₂_mul_M₁_le (by decide) le_rfl D₀
    exact ev ha rfl hm (hfit E) hϱ h.L_mul_R₂_mul_M₁_le le_rfl (hfit E') hϱ
      h.L_mul_R₂_mul_M₁_le le_rfl w w' hsub hΩ hε hcε hη hη' hAs hs (Z' := z) (h₀ := f)
      hi.regular hi.centre hchart.1 ⟨rfl, SupportField.restrict_extend _ _, rfl, rfl⟩
      hi.averages hi.move V' hv
  have one {E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {T Z V' M}
      (he : E.IsPlainEvaluation 𝔟.hG T Z s
        (ComplexData.gauge V' (E.cellGauge fun x ↦
          (((1 : Site C.size → G.carrier) x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹))
        (Config.gauge M (E.cellGauge fun x ↦
          (((1 : Site C.size → G.carrier) x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹))) :
      E.IsPlainEvaluation 𝔟.hG T Z s V' M := by
    have hu : E.cellGauge (fun x ↦ (((1 : Site C.size → G.carrier) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹) = 1 := by
      funext x
      exact inv_one
    have hv : V'.gauge 1 = V' := by
      funext i
      by_cases hij : i ≤ C.k
      · rw [ComplexData.gauge_apply_of_le _ _ hij]
        exact Config.gauge_one _
      · exact dite_eq_right hij
    rwa [hu, hv, Config.gauge_one] at he
  obtain ⟨ht₃, ht₂, ht₁⟩ := h.plainOperationSupports h𝒳 hL J hY
  have ht : ∃ w : D.Support K₀.eM₁ h.eM₁_le K₀.R₂, w.sites = W := by
    obtain ⟨w, hw⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
    exact ⟨w.localisedInter hY (h.eM₁_le_eMc.trans (Nat.le_succ _))
      (h.M₁_eq.symm ▸ K₀.M₁_pos) h.R₂_mul_M₁_le, congrArg (J.Y₁ ∩ ·) hw⟩
  have hsub : W₁ ⊆ W := inter_subset_inter sdiff_subset Subset.rfl
  have hΩ : ∀ i, D₁.Ω i ⊆ D.Ω i :=
    DomainSeq.localisedSeq_Ω_mono (fun _ ↦ Subset.rfl) sdiff_subset
  exact ⟨one (eval ht₃ ht₃ Subset.rfl (fun _ ↦ Subset.rfl) hc₃ hp₃ V₃
      (fun _ ij _ hb _ ↦ (ComplexData.piecewise_apply_of_mem ij hb).symm)),
    eval ht₃ ht₃ Subset.rfl (fun _ ↦ Subset.rfl) hc₃ hx₃ X₃
      (fun _ ij _ hb _ ↦ (ComplexData.piecewise_apply_of_mem ij hb).symm),
    one (eval ht₂ ht₂ Subset.rfl (fun _ ↦ Subset.rfl) hc₂ hp₂ V₂
      (fun _ ij _ hb _ ↦ (ComplexData.piecewise_apply_of_mem ij hb).symm)),
    eval ht₂ ht₂ Subset.rfl (fun _ ↦ Subset.rfl) hc₂ hx₂ X₂
      (fun _ ij _ hb _ ↦ (ComplexData.piecewise_apply_of_mem ij hb).symm),
    one (eval ht ht₁ hsub hΩ hc₁ hp₁ (ℓ.plainCutDatum 𝔟 J.Y₁ V 0 M₂ M₁)
      (fun _ _ _ _ _ ↦ rfl)),
    one (eval ht ht₁ hsub hΩ hc₁ hx₁
      (ℓ.plainCutDatum 𝔟 J.Y₁ (Za.pairLabelData P 𝒳 I J.Y₁) I.form₁ F₂ F₁)
      (fun _ _ _ _ _ ↦ rfl))⟩

end CoreLean.WilsonLoop

end
