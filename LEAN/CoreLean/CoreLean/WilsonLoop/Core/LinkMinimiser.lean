module

public import CoreLean.WilsonLoop.Core.AveragesNearCentre
public import CoreLean.WilsonLoop.Core.FlowStepData
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.LinkEstimates
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular
public import CoreLean.WilsonLoop.Core.RegularCentreGauge

/-!
# The minimiser of a link

The identity `eq:link` of `lem:chain-link`.  The data of a link are `𝖥 = (𝖣^*)^υ`, where `𝖣^*` are the data to which `lem:collar-flow` is applied with the centre of the reference field.  The minimiser of the
link is taken at the data `𝖥^{wh₀}` with another centre, whose data are near `𝖵_U^{h₀}`.  So it is the transform of the minimiser of `𝖣^*` by the continuation of `wh₀υ` which is constant on the blocks.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isChainLink`: all conclusions of `lem:chain-link` at one argument.

## References

* Core `lem:chain-link`, `eq:link`, the proof, "The minimiser".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The conclusions of `lem:chain-link` at one argument** (Core, `lem:chain-link`), for the numbers `K` of `thm:minimiser`, the numbers `ν`, and the number `ϑ_col` of `lem:collar-flow`: there are `ϑ_f`, `ϑ_l`, and `C_l` such that
in every setting with the geometry of the boundary bonds the form `𝒜`, the function `E`, and the function `υ` have all the properties of the lemma. -/
theorem exists_isChainLink (hL : 3 ≤ L) (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate) {ϑcol : ℝ}
    (hϑcol : 0 < ϑcol) :
    ∃ ϑf ϑ Cl : ℝ, 0 < ϑf ∧ 0 < ϑ ∧ 0 ≤ Cl ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e → (2 * S.L + 1) * S.L ≤ R' * S.L ^ e' →
        K.Fits 𝔖.D' → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}, 𝔖.IsLinkGeometry M₁ n Y₀ → 𝔖.IsBoundaryCutoff M₁ n Y₀ χ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ {t τ₀ s : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {J : LinkArgument N S}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ϑ → τ₀ ≤ ϑ → s ≤ ϑ → 𝔖.IsReferenceCentre hr hG ν U Z →
        𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J →
        𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J (linkMove χ J) (𝔖.linkExponent n Y₀ χ J) (𝔖.linkDataFactor n Y₀ J) := by
  obtain ⟨ρ, C, hρ, hC, hest⟩ := exists_isChainLink_of_link (N := N) (G := G) hr hG L
  obtain ⟨c, hc, hgen⟩ := hK.exists_centredMinimiser_gauge_eq_of_isRegularCentre hνb
  obtain ⟨ϑ₂, s₀, hϑ₂, -, -, -, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK (ε₀ := c) (M := 0) (ρm := 1) hc le_rfl one_pos
  obtain ⟨c₃, K₃, hc₃, hK₃, hdat⟩ := exists_isMoveOn_dataAt (N := N) (G := G) hr hG L
  obtain ⟨r₀, hr₀, hnear⟩ := G.exists_lieC_eq_expU_of_near
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := hκ ▸ Real.exp_pos _
  have hK₃₀ : 0 < K₃ := zero_lt_one.trans_le hK₃
  obtain ⟨η, hη₀, hη₁, hη₂, hη₃⟩ : ∃ η : ℝ, 0 < η ∧ 12 * η ≤ c ∧ 12 * η ≤ ν.radius ∧ η ≤ 1 / 16 := by
    refine ⟨min (min (c / 12) (ν.radius / 12)) (1 / 16), by positivity, ?_, ?_, min_le_right _ _⟩
    · have h := (min_le_left (min (c / 12) (ν.radius / 12)) (1 / 16)).trans (min_le_left _ _)
      linarith only [h]
    · have h := (min_le_left (min (c / 12) (ν.radius / 12)) (1 / 16)).trans (min_le_right _ _)
      linarith only [h]
  obtain ⟨Cl, hCl⟩ : ∃ Cl : ℝ, Cl = C * κ := ⟨_, rfl⟩
  have hCl₀ : 0 < Cl := by rw [hCl]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min (min (ρ / κ) (ϑcol / (6 + Cl))) (min ϑ₂ c₃)) (min (min (c₃ / (6 + Cl)) (η / (K₃ * (6 + Cl)))) (min r₀ (η / (2 * (2 + C * κ))))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨⟨t₁, t₂⟩, t₃, t₄⟩, ⟨t₅, t₆⟩, t₇, t₈⟩ := hϑl
  rw [le_div_iff₀' (by positivity)] at t₁ t₂ t₅ t₆ t₈
  clear hϑ
  refine ⟨η, ϑ, Cl, hη₀, hϑ₀, hCl₀.le, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 h11 hmT hRM hRM' hfit heM₁ hsupp M₁ n Y₀ χ hgeo hχ hΩ hX t τ₀ s U Z J hU ht htϑ hτ hs hZ hJ
  have hSL : S.L = L := hfit.L_eq
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hbc (x : Site S.size) (hx : x ∈ 𝔖.Y) : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y := H.hasCollar.bc_mem hx
  refine hest hSL h11 hmT hRM hRM' hgeo hχ hΩ hX hbc hδ (by rw [← hκ]; exact t₁) (by rw [hCl, hκ]) t₂ hU ht htϑ hτ hs hJ ?_
  intro hsrc hdata hυ h₀ w Z' V s₃ hZ' hw hs₃ hV
  obtain ⟨T, hT⟩ : ∃ T : 𝔖.D'.Support K.eM₁ heM₁ K.R₂, T.sites = 𝔖.Y := hsupp
  obtain ⟨hZreg, -, -, -⟩ := hreg 𝔖 hfit ⟨T, hT⟩ (regularFields_mono (htϑ.trans t₃) hU.mem_regularFields) hZ.data_eq
  obtain ⟨F, hF, hFZ⟩ := hZ'.exists_data
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ComplexData N S, D₁ = FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ := ⟨_, rfl⟩
  have h6 : ϑ ≤ (6 + Cl) * ϑ := le_mul_of_one_le_left hϑ₀.le (by linarith only [hCl₀])
  have hs₃ϑ (x : Site S.size) (hx : x ∈ 𝔖.Y) : s₃ ≤ ϑ := by
    obtain ⟨s₁, s₂, hs₁₂, k₁, k₂, -⟩ := hJ.exists_le
    have k₀ := k₁ x hx
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x := weightedUnitNorm_nonneg
    linarith only [hs₃, hs₁₂, k₀, k₂, k₃, k₄, k₅]
  -- the data `𝖣^*` are near those of the centre of the reference field
  have hD₁Z (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) η (D₁ i) := by
    have h := (hdat hSL hmT 𝔖 H.two_mul_L_le H.hasCollar hU ht (htϑ.trans t₄) hZ (q := (6 + Cl) * ϑ) (by positivity) t₅ (I := ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩)
      hJ.isFlowBase.isBaseRep (hτ.trans h6) hsrc (s := 1) (by rw [norm_one, one_mul])).2 i hi
    have h₁ : FlowArgument.dataAt ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ 1 = D₁ := by
      rw [hD₁, FlowArgument.dataAt_one]
    rw [h₁] at h
    exact h.mono subset_rfl (by linarith only [t₆])
  -- the transformation at the points of the determining set, continued by `1`
  classical
  obtain ⟨P, hP⟩ : ∃ P : Site S.size → Prop, P = fun x ↦ x ∈ 𝔖.Y ∧ bc 𝔖.D'.toDomSeq x = x := ⟨_, rfl⟩
  have hPbc (x : Site S.size) (hx : x ∈ 𝔖.Y) : P (bc 𝔖.D'.toDomSeq x) := by rw [hP]; exact ⟨hbc x hx, GridMaps.bc_bc 𝔖.D'.toDomSeq x⟩
  have hh₀ (x : Site S.size) (hx : P x) : h₀ x ∈ G.carrier := by
    rw [hP] at hx
    have h := hZ'.gauge_mem x hx.1
    rwa [hx.2] at h
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : Site S.size → G.carrier, h₁ = fun x ↦ if hx : P x then ⟨h₀ x, hh₀ x hx⟩ else 1 := ⟨_, rfl⟩
  have hh₁P (x : Site S.size) (hx : P x) : ((h₁ x : G.carrier) : GLN) = h₀ x := by rw [hh₁]; simp only [dite_eq_left hx]
  obtain ⟨g, hg⟩ : ∃ g : Site S.size → GLN, g = fun x ↦ if P x then w x * h₀ x * 𝔖.linkDataFactor n Y₀ J x * (h₀ x)⁻¹ else 1 := ⟨_, rfl⟩
  have hgP (x : Site S.size) (hx : P x) : g x * ((h₁ x : G.carrier) : GLN) = w x * h₀ x * 𝔖.linkDataFactor n Y₀ J x := by
    rw [hh₁P x hx, hg]; simp only [ite_eq_left hx]; rw [inv_mul_cancel_right]
  have hgl (x : Site S.size) : ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l) := by
    by_cases hx : P x
    swap
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact hη₀.le, ?_⟩
      rw [hg, smul_zero, expU_zero]; simp only [ite_eq_right hx]
    have hx' := hx
    rw [hP] at hx'
    obtain ⟨hxY, hxb⟩ := hx'
    obtain ⟨k₁, k₂⟩ := hw x hxY
    rw [hxb] at k₁ k₂
    obtain ⟨l₁, hl₁, hn₁, e₁⟩ := hnear hϑ₀.le t₇ ((le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) k₁) (k₂.trans (hs₃ϑ x hxY))
    obtain ⟨l₂, hl₂, hn₂, e₂⟩ := hυ x hxY
    rw [hxb] at e₂
    rw [← hκ, ← mul_assoc] at hn₂
    have hn₂' : ‖Ad (h₀ x) l₂‖ ≤ C * κ * ϑ := (G.opNorm_Ad (hh₀ x hx) l₂).trans_le hn₂
    obtain ⟨l, hl, hn, e₃⟩ := exists_expU_mul_expU_eq hG hl₁ (G.Ad_mem_lieC_of_mem (hh₀ x hx) hl₂) (by linarith only [hn₁, hn₂', t₈, hη₃, hη₀])
    refine ⟨l, hl, by linarith only [hn, hn₁, hn₂', t₈, hη₀], ?_⟩
    rw [← e₃, ← e₁, ← Ad_smul, ← expU_conj, ← e₂, hg]
    simp only [ite_eq_left hx]
    group
  have hends {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) (u : Site S.size → GLN) :
      P ((S.cells i hi).centre b.2) ∧ P ((S.cells i hi).centre (b.2 + unit _ b.1)) ∧ 𝔖.D'.cellGauge u ((S.cells i hi).centre b.2) = u ((S.cells i hi).centre b.2) ∧
        𝔖.D'.cellGauge u ((S.cells i hi).centre (b.2 + unit _ b.1)) = u ((S.cells i hi).centre (b.2 + unit _ b.1)) := by
    have k₁ := 𝔖.D'.mem_layerBonds.1 hb
    have k₂ := Scales.mem_bondsWithin.1 hbY
    rw [hP]
    exact ⟨⟨k₂.1, DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi k₁.2.1⟩, ⟨k₂.2, DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi k₁.2.2⟩,
      DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') u hi k₁.2.1, DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') u hi k₁.2.2⟩
  -- the data of the second centre are near the transformed data of the first
  have hZZ' (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z'.data.toComplex i) η ((Z.data.gauge (𝔖.D'.cellGauge h₁)).toComplex i) := fun b hb ↦ by
    obtain ⟨hb₁, hbY⟩ := Finset.mem_inter.1 hb
    obtain ⟨Y, hY, hYn, hYE⟩ := hF i hi b hb
    obtain ⟨p₁, p₂, q₁, q₂⟩ := hends hb₁ hbY fun x ↦ ((h₁ x : G.carrier) : GLN)
    have k₁ : (Z.data.gauge (𝔖.D'.cellGauge h₁)).toComplex i b.1 b.2 = h₀ ((S.cells i hi).centre b.2) * Z.data.toComplex i b.1 b.2 * (h₀ ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
      rw [Data.toComplex_gauge, ComplexData.gauge_apply_of_le _ _ hi, ← hh₁P _ p₁, ← hh₁P _ p₂, ← q₁, ← q₂]
      rfl
    have k₂ : Z.data.toComplex i b.1 b.2 = (Data.averages hr (U.extend 1)).toComplex i b.1 b.2 := congrArg (fun u : G.carrier ↦ (u : GLN)) (hZ.data_eq i hi b hb₁ hbY)
    have k₃ : Z'.data.toComplex i b.1 b.2 = h₀ ((S.cells i hi).centre b.2) * F.toComplex i b.1 b.2 * (h₀ ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
      rw [hFZ i hi b hb₁ hbY, ComplexData.transform, dite_eq_left hi]
    refine ⟨Ad (h₀ ((S.cells i hi).centre b.2)) (-Y), G.Ad_mem_lieC_of_mem (hh₀ _ p₁) ((G.lieCSubmodule hG).neg_mem hY), (G.opNorm_Ad (hh₀ _ p₁) _).trans_le ((norm_neg Y).trans_le hYn), ?_⟩
    rw [k₁, k₂, k₃, hYE, ← Ad_smul, ← expU_conj, smul_neg, ← CoreLean.expU_inv]
    group
  -- the data of the link are the transformed data `𝖣^*`
  have hVD (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      V i b.1 b.2 = D₁.gauge (𝔖.D'.cellGauge fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) i b.1 b.2 := by
    obtain ⟨p₁, p₂, q₁, q₂⟩ := hends hb hbY fun x ↦ g x * ((h₁ x : G.carrier) : GLN)
    have k₁ := hdata i hi b hb hbY
    rw [linkData_transform_apply hi, ← hD₁] at k₁
    have k₂ : D₁.gauge (𝔖.D'.cellGauge fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) i b.1 b.2 = 𝔖.D'.cellGauge (fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) ((S.cells i hi).centre b.2) * D₁ i b.1 b.2 *
        (𝔖.D'.cellGauge (fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
      rw [ComplexData.gauge_apply_of_le _ _ hi]; rfl
    rw [k₂, q₁, q₂, hgP _ p₁, hgP _ p₂, hV i hi b hb hbY, ComplexData.transform, dite_eq_left hi, ← k₁]
    group
  have hregC {Z₁ : MinimiserCentre G S} (h : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z₁) : 𝔖.D'.IsRegularCentre hr hG T.sites K.a₀v K.a₁v Z₁ := by
    rw [hT, ← hν₀, ← hν₁]; exact h
  obtain ⟨hdef, heq⟩ := hgen hmT hfit T (hregC hZ.toIsRegularCentre) (hregC hZ'.toIsRegularCentre) (by rw [hT]; exact hZreg) (hZ.bound_eq ▸ hνb) hZ.bound_eq.le (hZ'.bound_eq ▸ hνb) hZ'.bound_eq.le hη₀.le hη₁
    (hη₂.trans hZ.radius_le) (hη₂.trans hZ'.radius_le) (h₀ := h₁) (by rw [hT]; exact hZZ') (V := D₁) (g := g) (by rw [hT]; exact hD₁Z) hgl
  rw [hT] at hdef heq
  refine ⟨(DomainSeq.isMinimiserAtDefined_congr hVD).2 (by rw [hν₀]; exact hdef), fun y g' hy b hb ↦ ?_⟩
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have k₁ : 𝔖.D'.minimiserAt hG 𝔖.Y Z' V b.1 b.2 = ((𝔖.D'.minimiserAt hG 𝔖.Y Z D₁).gauge (𝔖.D'.cellGauge fun x ↦ g x * ((h₁ x : G.carrier) : GLN))) b.1 b.2 := by
    rw [DomainSeq.minimiserAt_congr hVD]
    exact heq b hb
  have k₂ := hy b hb
  rw [← hD₁] at k₂
  have k₃ : 𝔖.D'.cellGauge (fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) b.2 = w (bc 𝔖.D'.toDomSeq b.2) * h₀ (bc 𝔖.D'.toDomSeq b.2) * 𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq b.2) := hgP _ (hPbc b.2 hb₁)
  have k₄ : 𝔖.D'.cellGauge (fun x ↦ g x * ((h₁ x : G.carrier) : GLN)) (b.2 + unit _ b.1) =
      w (bc 𝔖.D'.toDomSeq (b.2 + unit _ b.1)) * h₀ (bc 𝔖.D'.toDomSeq (b.2 + unit _ b.1)) * 𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq (b.2 + unit _ b.1)) := hgP _ (hPbc _ hb₂)
  rw [k₁, Config.gauge, Config.gauge, k₃, k₄, ← k₂, Config.gauge]
  group

end CoreLean.WilsonLoop.LocalisedSetting

end

end
