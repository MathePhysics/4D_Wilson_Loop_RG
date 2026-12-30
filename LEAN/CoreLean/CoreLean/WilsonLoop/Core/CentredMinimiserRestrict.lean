module

public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.LabelDataZeroCoordinates
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.MovedConfigAverages
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The restriction of a minimiser at complex data

Core, `lem:minimiser-function`(ii): the minimiser of a sequence of domains at complex data is, on a smaller support and for a sequence with smaller domains, the minimiser at its own averages.  At data with values in `G`
this is the uniqueness of `thm:minimiser`(ii); both sides are holomorphic in the data.

* `GaugeGroup.IsMoveOn.trans`: a move of a move.
* `HasSupportMovedMinimiser.exists_centredMinimiser_restrict_eq`: **the restriction**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A move of a move** (Core, `lem:product`): moves by at most `ε₁` and `ε₂`, `ε₁ + ε₂ ≤ 1/16`, give one by at most `(3/2)(ε₁ + ε₂)`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.trans (hG : G.LieInput) {n : ℕ} {T : Finset (Fin 4 × Site n)} {V W U : Config N n} {ε₁ ε₂ : ℝ} (h₁ : G.IsMoveOn T V ε₁ W) (h₂ : G.IsMoveOn T W ε₂ U)
    (hε : ε₁ + ε₂ ≤ 1 / 16) : G.IsMoveOn T V (3 / 2 * (ε₁ + ε₂)) U := by
  intro b hb
  obtain ⟨X, hX, hXε, e₁⟩ := h₁ b hb
  obtain ⟨Y, hY, hYε, e₂⟩ := h₂ b hb
  have hle : ‖Y‖ + ‖X‖ ≤ ε₁ + ε₂ := by linarith
  have hX₀ := norm_nonneg X
  have hY₀ := norm_nonneg Y
  refine ⟨psi Y X, psi_mem_lieC hG hY hX (by linarith) (by linarith), (norm_psi_le_mul (by linarith)).trans (by linarith), ?_⟩
  rw [e₂, e₁, ← mul_assoc]
  congr 1
  ext1
  rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi (by linarith [Real.log_two_gt_d9])]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The restriction of a minimiser at complex data** (Core, `lem:minimiser-function`(ii)): there are `c > 0`, `A ≥ 1` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the
following property.  Let `D` and `D'` be sequences of domains which fit these numbers, with `Ω'_j ⊆ Ω_j` and supports `W' ⊆ W`.  Let `Z` and `Z'` be the centres at data `V₀` and `V₀'`, regular on `W` and `W'` with the
constant `ε ≤ c`, such that the averages of the field of `Z` are a move of `V₀'` by at most `η'` on the bonds of the layers of `D'` in `W'`.  Let `V` be a move of `V₀` by at most `η`, `A(η + η') ≤ ε`, and `U` the minimiser of `D`
about `Z` at `V`.  Then the averages of `U` are a move of `V₀'` by at most `A(η + η')`, the minimiser of `D'` about `Z'` is defined at them, and it is `U` on the bonds of `W'`. -/
theorem HasSupportMovedMinimiser.exists_centredMinimiser_restrict_eq [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₀ V₀' : Data G S} {Z Z' : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → IsRegularData hr D' W'.sites V₀' ε →
      D'.IsCentreAt hr hG W'.sites K.a₀v K.a₁v Kd ε V₀' Z' → ∀ {η η' : ℝ}, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V₀'.toComplex i) η' (S.complexAverages Z.field.toConfig i)) → ∀ {V : ComplexData N S},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V₀'.toComplex i) (A * (η + η')) (S.complexAverages (D.centredMinimiser hG W.sites Z V) i)) ∧
        D'.IsCentredMinimiserDefined hG W'.sites K.a₀v Z' (S.complexAverages (D.centredMinimiser hG W.sites Z V)) ∧
        EqOnBondsIn W'.sites (D.centredMinimiser hG W.sites Z V) (D'.centredMinimiser hG W'.sites Z' (S.complexAverages (D.centredMinimiser hG W.sites Z V))) := by
  obtain ⟨c₁, C₁, ϱ, hc₁, hC₁, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  obtain ⟨c₂, C₂, hc₂, hC₂, hconf⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨c₃, K₃, hc₃, hK₃, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) hG L
  obtain ⟨c₄, hc₄, hreal⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  have hCd := Kd.one_le_Cd
  have hCd₀ : 0 < Kd.Cd := by linarith
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hB₆ := Kd.B₆_nonneg
  have ha₁ := K.a₁v_pos
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + C₂) * Kd.B₆ := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hqB : Kd.B₆ ≤ q := by rw [hq]; nlinarith only [hB₆, hC₂]
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (1 + K₃ * (1 + q)) := ⟨_, rfl⟩
  have hA₂ : 2 ≤ A := by rw [hA]; nlinarith only [mul_nonneg (zero_le_one.trans hK₃) (by linarith : 0 ≤ 1 + q)]
  have hAq : q ≤ A := by rw [hA]; nlinarith only [mul_nonneg (by linarith : 0 ≤ K₃ - 1) (by linarith : 0 ≤ 1 + q), hq₀]
  refine ⟨min (min c₁ (min c₂ (min c₃ (1 / 32)))) (min (min (K.a₁v / Kd.Cd') (K.a₁v / C₁)) (min (c₂ / K.B₃) (min (c₃ / K.B₃) (min (c₄ / K.B₃) (min (c₃ / (K.B₃ * C₁)) (c₄ / (K.B₃ * C₁))))))), A, ϱ, by positivity, by linarith, ?_⟩
  intro S hmT e he R _ D e' he' R' _ D' hD hϱ hM hR hD' hϱ' hM' hR' heM₁ W W' hWW hΩ ε hε hεc V₀ V₀' Z Z' hV₀ hZ hV₀' hZ' η η' hη hη' hAη hη'V V hV
  simp only [le_min_iff] at hεc
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hεc
  rw [le_div_iff₀' hCd'] at h₅
  rw [le_div_iff₀' (by positivity)] at h₆ h₇ h₈ h₉ h₁₀ h₁₁
  have hεa : ε ≤ K.a₁v := Kd.le_of_Cd'_mul_le hε h₅
  have hsum : 0 ≤ η + η' := by positivity
  have hηε : η ≤ ε := by nlinarith only [hAη, hA₂, hη, hη']
  have hqη : q * η ≤ ε := (mul_le_mul hAq (by linarith : η ≤ η + η') hη (by linarith)).trans hAη
  have hBη : Kd.B₆ * η ≤ ε := (mul_le_mul_of_nonneg_right hqB hη).trans hqη
  have hηr : η ≤ Kd.Cd * ε := hηε.trans (le_mul_of_one_le_left hε hCd)
  have hεr : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε hCd
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' W'
  have P := hpoly hmT hD hϱ hM hR W hε h₁ hV₀ hZ hη hηr
  have P' := hpoly hmT hD' hϱ' hM' hR' W' hε h₁ hV₀' hZ' hε hεr
  obtain rfl := hZ.data_eq
  obtain rfl := hZ'.data_eq
  have hreg : restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) := hZ.restrict_field ▸ H.axialMinimiser_mem_regularFields _ hε hεa hV₀
  -- the bonds of the layers of `D'` in `W'` have their blocks in `W`
  have hblock {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) :
      b ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi b ⊆ W.sites := by
    obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbW
    refine ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hbl).1.imp (fun h ↦ hΩ i h) fun h ↦ hΩ i h), (H'.containsLayerBlocks i hi b hbl hx hy).trans hWW⟩
  -- the averages at data of the polydisc
  have hmove {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i)) :
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, S.IsAverageDefined i hi (D.centredMinimiser hG W.sites Z V) b) ∧
        ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (A * (η + η')) (S.complexAverages (D.centredMinimiser hG W.sites Z V) i) := by
    have hc := (hconf hmT hD hM hR W hε h₅ h₇ hV₀ hZ hη hηr (hηε.trans h₂) (hBη.trans h₂) hV).2
    have key (i) (hi : i ≤ S.k) := havg hD.L_eq hmT D H.two_mul_L_le (by positivity) h₈ hreg (mul_nonneg hB₆ hη) (by positivity)
      ((by rw [← one_add_mul, ← mul_assoc, ← hq] : Kd.B₆ * η + C₂ * (Kd.B₆ * η) = q * η).trans_le (hqη.trans h₃)) hc hi (T := D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) fun b hb ↦ hblock hb
    refine ⟨fun i hi ↦ (key i hi).1, fun i hi ↦ ?_⟩
    have hav := (key i hi).2
    rw [← Scales.complexAverages_of_le _ hi, ← Scales.complexAverages_of_le _ hi, (by rw [hq]; ring : Kd.B₆ * η + C₂ * (Kd.B₆ * η) = q * η)] at hav
    have hle : 3 / 2 * (η' + K₃ * (q * η)) ≤ A * (η + η') := by
      rw [hA]
      have := mul_nonneg (mul_nonneg (zero_le_one.trans hK₃) hq₀) hη
      have := mul_nonneg (mul_nonneg (zero_le_one.trans hK₃) hq₀) hη'
      have := mul_nonneg (zero_le_one.trans hK₃) hsum
      nlinarith only [this, hη, hη', mul_nonneg (mul_nonneg (zero_le_one.trans hK₃) hq₀) hη, mul_nonneg (mul_nonneg (zero_le_one.trans hK₃) hq₀) hη']
    exact ((hη'V i hi).trans hG hav (by linarith)).mono subset_rfl hle
  have hdef' {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i)) :=
    P'.defined fun i hi ↦ ((hmove hV).2 i hi).mono subset_rfl hAη
  refine ⟨(hmove hV).2, hdef' hV, ?_⟩
  -- the family of the moves of the data
  obtain ⟨ι, _, Vf, hVan, hVmove, hVreal, hVall⟩ := Data.exists_moveFamily hG Z.data fun i hi ↦ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites
  obtain ⟨v, hv, hvV⟩ := hVall η hη V hV
  have hcongr : D.centredMinimiser hG W.sites Z V = D.centredMinimiser hG W.sites Z (Vf v) :=
    DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ (hvV i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)).symm
  rw [hcongr]
  have hUan {v} (hv : v ∈ rowPolydiscC G ι η) {b} (hb : b ∈ bondsIn W.sites) : AnalyticAt ℂ (fun v ↦ (D.centredMinimiser hG W.sites Z (Vf v) b.1 b.2 : Mat)) v :=
    DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun v ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (Vf v) Z.data.toComplex).toLayer D)
      (P.defined (hVmove η hη v hv)) P.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ hVan i b.1 b.2 v) hb
  have hUan' {v} (hv : v ∈ rowPolydiscC G ι η) {b} (hb : b ∈ bondsIn W'.sites) :
      AnalyticAt ℂ (fun v ↦ (D'.centredMinimiser hG W'.sites Z' (S.complexAverages (D.centredMinimiser hG W.sites Z (Vf v))) b.1 b.2 : Mat)) v := by
    refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
      (V := fun v ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W'.sites) (S.complexAverages (D.centredMinimiser hG W.sites Z (Vf v))) Z'.data.toComplex).toLayer D')
      (hdef' (hVmove η hη v hv)) P'.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b hb hbW ↦ ?_) hb
    simp only [Scales.complexAverages_of_le _ hi]
    exact Scales.IsAverageDefined.analyticAt (U := fun v ↦ D.centredMinimiser hG W.sites Z (Vf v)) ((hmove (hVmove η hη v hv)).1 i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)) fun d hd ↦ hUan hv (bondsIn_mono (hblock (Finset.mem_inter.2 ⟨hb, hbW⟩)).2 hd)
  intro b hb
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun v hv ↦ hUan hv (bondsIn_mono hWW hb)) (fun v hv ↦ hUan' hv hb) (fun v hv ↦ ?_) hv)
  -- at real rows both are the minimal configuration in the axial gauge
  have hvC := rowPolydisc_subset_rowPolydiscC hv
  obtain ⟨V', hV'⟩ := hVreal η v hv
  have hmv := hVmove η hη v hvC
  have hVreg : IsRegularData hr D W.sites V' (C₁ * ε) := P.regular fun i hi ↦ hV' ▸ hmv i hi
  obtain ⟨F, hF, hFW⟩ := hZ.exists_centredMinimiser_eq hS hK hD hM hR W hε h₅ hV₀ (V := Vf v) (V' := V') (fun i hi b _ _ ↦ by rw [hV']; rfl) (hVreg.mono h₆) (P.defined hmv)
  have hFreg : restrict W.sites F ∈ regularFields D W.sites hG (K.B₃ * (C₁ * ε)) := hFW ▸ H.axialMinimiser_mem_regularFields _ (by positivity) h₆ hVreg
  have hFav (i) (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) : S.complexAverages F.toConfig i b.1 b.2 = (Data.averages hr F i b.1 b.2 : GLN) := by
    have h := hreal hD.L_eq D H.two_mul_L_le hG (by positivity) (by linarith) hFreg rfl F hi b (hblock hb).1 (hblock hb).2
    rw [extend_restrict] at h
    rw [Scales.complexAverages_of_le _ hi, Data.averages_apply_of_le _ _ hi]
    exact h.symm
  have hmF := (hmove hmv).2
  have hdF := hdef' hmv
  rw [hF] at hmF hdF
  have hFreg' : IsRegularData hr D' W'.sites (Data.averages hr F) (C₁ * ε) := P'.regular fun i hi b hb ↦ by
    obtain ⟨B, hB, hBε, e⟩ := hmF i hi b hb
    exact ⟨B, hB, hBε.trans hAη, (hFav i hi b hb).symm.trans e⟩
  obtain ⟨F', hF', hFW'⟩ := hZ'.exists_centredMinimiser_eq hS hK hD' hM' hR' W' hε h₅ hV₀' (V := S.complexAverages F.toConfig) (V' := Data.averages hr F)
    (fun i hi b hb hbW ↦ hFav i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)) (hFreg'.mono h₆) hdF
  have e := H.restrict_eq_axialMinimiser_averages H.hasCollar H'.toMinimiserUniquenessHyp H'.hasCollar hWW hΩ (hVreg.mono h₆) hFW (hFreg'.mono h₆)
  dsimp only
  rw [hF, hF']
  exact congrArg (fun U : G.carrier ↦ ((U : GLN) : Mat)) (congrFun (e.trans hFW'.symm) ⟨b, hb⟩)

end CoreLean.WilsonLoop

end
