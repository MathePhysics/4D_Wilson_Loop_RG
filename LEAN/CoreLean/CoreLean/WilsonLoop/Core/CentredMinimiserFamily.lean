module

public import CoreLean.WilsonLoop.Core.CentredMinimiserCommon
public import CoreLean.WilsonLoop.Core.InterpolatedGaugeMoves
public import CoreLean.WilsonLoop.Core.StageOuterComparison

/-!
# The comparison of two families of minimisers

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`: the second and the third configuration of a chain over the members of a family of pairs are two families of minimisers, holomorphic along the segment from `-i` to `i` and real at the real parameters near zero.  At each member the comparison on a
common sequence gives a gauge transformation, a form, and a transformation; here they are chosen as holomorphic functions of the parameter which are real at the real parameters.

## Main statements

* `DomainSeq.centredRows_mem_rowPolydiscC`, `DomainSeq.analyticAt_centredRows`, `DomainSeq.eventually_centredRows_mem_rowPolydisc`: the rows of a family of data.
* `MinimiserConstants.IsMinimalOrbit.exists_relative_family_of_common`: **the comparison of two families**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Rows

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {Z : MinimiserCentre G S} {t : ℝ}

omit [NeZero N] in
/-- Data with those of the centre outside `W` are a move of those of the centre on all bonds of the layers. -/
theorem DomainSeq.isMoveOn_piecewise_centre (hG : G.LieInput) (ht : 0 ≤ t) {V : ComplexData N S} (h : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) t (V i)) (j : ℕ) (hj : j ≤ S.k) :
    G.IsMoveOn (D.layerBonds j hj) (Z.data.toComplex j) t (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex j) := by
  intro b hb
  by_cases hbW : b ∈ S.bondsWithin j hj W
  · rw [ComplexData.piecewise_apply_of_mem hj hbW]
    exact h j hj b (Finset.mem_inter.2 ⟨hb, hbW⟩)
  · rw [ComplexData.piecewise_apply_of_notMem hj hbW]
    exact GaugeGroup.IsMoveOn.self hG ht b hb

omit [NeZero N] in
/-- The rows of a move of the data of the centre by at most `t` lie in the polydisc of the radius `t`. -/
theorem DomainSeq.centredRows_mem_rowPolydiscC (hG : G.LieInput) (ht : 0 ≤ t) (ht₂ : t < Real.log 2) {V : ComplexData N S} (h : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) t (V i)) :
    D.centredRows W Z V ∈ rowPolydiscC G (LBond D.toSeqDom) t := by
  have hm := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) ht ht₂ (DomainSeq.isMoveOn_piecewise_centre hG ht h)
  rwa [ComplexData.toLayer_toComplex] at hm

omit [NeZero N] in
/-- **The rows of a holomorphic family of data are holomorphic.** -/
theorem DomainSeq.analyticAt_centredRows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hG : G.LieInput) (ht : 0 ≤ t) (ht₂ : t ≤ 1 / 4) {V : E → ComplexData N S} {z₀ : E} (h : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) t (V z₀ i))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W, AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) : AnalyticAt ℂ (fun z ↦ D.centredRows W Z (V z)) z₀ := by
  refine AnalyticAt.pi fun c ↦ analyticAt_layerRows ?_ ?_
  · by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W
    · refine (hV _ c.2.1 _ (Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hW⟩)).congr (.of_forall fun z ↦ ?_)
      exact (congrArg Units.val (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) (W := V z) (W' := Z.data.toComplex) c.2.1 hW)).symm
    · refine (analyticAt_const (v := (Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c) : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ ?_)
      exact (congrArg Units.val (ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) (W := V z) (W' := Z.data.toComplex) c.2.1 hW)).symm
  · have h₁ := (DomainSeq.isMoveOn_piecewise_centre hG ht h _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [ht₂]) (D.mem_layerBonds_lbondSite c)
    exact h₁.trans_lt (by linarith only [ht₂])

omit [NeZero N] in
/-- **The rows of a family of data which is real at the real parameters near zero** are there in the real polydisc. -/
theorem DomainSeq.eventually_centredRows_mem_rowPolydisc (hG : G.LieInput) {r s : ℝ} (hr : G.IsLogRadius r) (ht : 0 ≤ t) (ht₂ : t ≤ 1 / 4) (htr : 2 * t < r) (hts : t < s) {V : ℂ → ComplexData N S}
    (h : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) t (V 0 i)) (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W, AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0)
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W, V x i b.1 b.2 ∈ G.carrier) : ∀ᶠ x : ℝ in 𝓝 0, D.centredRows W Z (V x) ∈ rowPolydisc G (LBond D.toSeqDom) s := by
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have ha := DomainSeq.analyticAt_centredRows hG ht ht₂ h hV
  have h₀ : ‖D.centredRows W Z (V 0)‖ < s := (DomainSeq.centredRows_mem_rowPolydiscC hG ht (by linarith only [ht₂, Real.log_two_gt_d9]) h).2.trans_lt hts
  have h₁ : ∀ᶠ x : ℝ in 𝓝 0, ‖D.centredRows W Z (V x)‖ < s := hx.eventually (ha.continuousAt.norm.eventually_lt continuousAt_const h₀)
  have h₂ : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : LBond D.toSeqDom, D.centredRows W Z (V x) c ∈ G.lie := by
    refine eventually_all.2 fun c ↦ ?_
    by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W
    · have hb := Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hW⟩
      have hc : ContinuousAt (fun z ↦ ‖((V z c.scale c.1.2.2 (D.lbondSite c) * (Z.data.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) 0 := by
        simp only [Units.val_mul]
        exact (((hV _ c.2.1 _ hb).continuousAt.mul continuousAt_const).sub continuousAt_const).norm
      have hn := (h _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [ht₂]) hb
      filter_upwards [hx.eventually (hc.eventually_lt continuousAt_const (hn.trans_lt htr)), hreal] with x hx₁ hx₂
      have e₁ : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) (V x) Z.data.toComplex).toLayer D c = V x c.scale c.1.2.2 (D.lbondSite c) := ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW
      have h₃ := hr.logM_mem_lie _ (mul_mem (hx₂ _ c.2.1 _ hb) (inv_mem (Z.data.toLayer_mem D c))) hx₁.le
      rw [one_div, Complex.inv_I] at h₃
      simp only [DomainSeq.centredRows, WilsonLoop.layerRows, e₁]
      exact h₃
    · refine .of_forall fun x ↦ ?_
      have e₁ : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) (V x) Z.data.toComplex).toLayer D c = Z.data.toLayer D c := ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hW
      simp only [DomainSeq.centredRows, WilsonLoop.layerRows, e₁, mul_inv_cancel, Average.logU_one, smul_zero]
      exact G.zero_mem_lie
  filter_upwards [h₁, h₂] with x h₃ h₄
  exact ⟨h₄, h₃.le⟩

end Rows

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The comparison of two families of minimisers on a common sequence** (Core, `prop:chain-membership`(iii), with `prop:third-configuration`): there are `δ > 0`, `C ≥ 0`, `A ≥ 1`, `c > 0` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.
Let the sequences, the supports, and the regular data be as in `exists_relative_of_common`, with `h₀ = 1` and `ε ≤ c`.  Let `V₁(z)` and `V₂(z)` be families of data which on the segment from `-i` to `i` are moves of the regular data by at most `η`, `A(η + η') ≤ ε`, and let the averages of the minimisers
`U₁(z)` and `U₂(z)` be holomorphic on the segment and real at the real `z` near zero.  At every point of the segment let the averages of `U₁` be `e^{iY}` times those of `U₂^{g ∘ c'}`, for some `g = e^{il}`, `‖l‖ ≤ η`, with `‖Y(b)‖ ≤ κ₀(b) ≤ κ(x)e^{δd'(x,b)}`.  Then there are `g(z)`, `𝔡(z)` and `k(z)`,
holomorphic on the segment and real at the real `z` near zero, such that at every point of the segment `U₁` is a smooth move with the bound of the currents of `U₂^{g ∘ c'}`, of the size `Cκ(x)`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_family_of_common [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C c A ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] {D₁ : DomainSeq S e₁ he₁ R₁} {e₂ : ℕ} {he₂ : e₂ ≤ S.mT} {R₂ : ℕ} [NeZero R₂]
      {D₂ : DomainSeq S e₂ he₂ R₂} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}, K.Fits D₁ → ϱ ≤ ((R₁ * S.L ^ e₁ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₁ → 27 ≤ R₁ →
      K.Fits D₂ → ϱ ≤ ((R₂ * S.L ^ e₂ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₂ → 27 ≤ R₂ → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W₁ : D₁.Support K.eM₁ heM₁ K.R₂) (W₂ : D₂.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W₁.sites → W'.sites ⊆ W₂.sites → (∀ j, D'.Ω j ⊆ D₁.Ω j) → (∀ j, D'.Ω j ⊆ D₂.Ω j) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₁₀ V₂₀ V' : Data G S} {Z₁ Z₂ : MinimiserCentre G S}, IsRegularData hr D₁ W₁.sites V₁₀ ε → D₁.IsCentreAt hr hG W₁.sites K.a₀v K.a₁v Kd ε V₁₀ Z₁ →
      IsRegularData hr D₂ W₂.sites V₂₀ ε → D₂.IsCentreAt hr hG W₂.sites K.a₀v K.a₁v Kd ε V₂₀ Z₂ → IsRegularData hr D' W'.sites V' ε → ∀ {η η' : ℝ}, 0 < η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V'.toComplex i) η' (S.complexAverages Z₁.field.toConfig i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V'.toComplex i) η' (S.complexAverages Z₂.field.toConfig i)) →
      -- the two families
      ∀ {V₁ V₂ : ℂ → ComplexData N S}, letI U₁ := fun z ↦ D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z); letI U₂ := fun z ↦ D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D₁.layerBonds i hi ∩ S.bondsWithin i hi W₁.sites) (V₁₀.toComplex i) η (V₁ (y * Complex.I) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D₂.layerBonds i hi ∩ S.bondsWithin i hi W₂.sites) (V₂₀.toComplex i) η (V₂ (y * Complex.I) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (S.complexAverages (U₁ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (S.complexAverages (U₂ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, S.complexAverages (U₁ x) i b.1 b.2 ∈ G.carrier) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, S.complexAverages (U₂ x) i b.1 b.2 ∈ G.carrier) →
      -- the comparison at each member
      ∀ {κ₀ : ∀ i, Fin 4 × Site (S.cellNum i) → ℝ}, (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, κ₀ i b ≤ 1 / 2 ^ 30) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∃ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites,
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ S.complexAverages (U₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (S.complexAverages (U₂ (y * Complex.I))).gauge (D'.cellGauge g) i b.1 b.2) →
      ∀ {κ : Site S.size → ℝ}, (∀ x, 0 < κ x) →
      (∀ x ∈ W'.sites, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, κ₀ i b ≤ κ x * Real.exp (δ * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells i hi).centre b.2))) →
      ∃ (g : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔡 : ℂ → Form1 N S.size) (k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        ((∀ z x, ∃ l ∈ G.lieC, g z x = expU (Complex.I • l)) ∧ (∀ z x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ ∀ (t : ℝ) x, g t x ∈ G.carrier) ∧
        (∀ᶠ t : ℝ in 𝓝 0, (∀ μ x, 𝔡 t μ x ∈ G.lie) ∧ ∀ x, k t x ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ 64 * η ∧ g (y * Complex.I) x = expU (Complex.I • l)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔡 z μ x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          D'.IsCurrentMove hG W'.sites ((U₂ (y * Complex.I)).gauge (D'.cellGauge (g (y * Complex.I)))) (fun x ↦ C * κ x) (𝔡 (y * Complex.I)) (k (y * Complex.I)) (U₁ (y * Complex.I)) := by
  classical
  obtain ⟨δ, C, C₁, C₂, c₀, A₀, ϱ, hδ, hC, hC₁, hC₂, hc₀, hA₀, hcom⟩ := hK.exists_relative_of_common hS
  obtain ⟨c', A', ϱ', hc', hA', hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  have hs₁ := summationC1_nonneg L (1 / 2) (δ / 2)
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + C₂) * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2))) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hr₀ := hr.pos
  refine ⟨δ / 2, C * 49285, min (min c₀ c') (min (min (1 / 2 ^ 6) r) (1 / (32 * (q + 1)))), 2 ^ 14 * (A₀ + A'), max (max ϱ ϱ') (summationR1 L (1 / 2) (δ / 2)), half_pos hδ, by positivity, by positivity, by linarith only [hA₀, hA'], ?_⟩
  intro S hmT e₁ he₁ R₁ _ D₁ e₂ he₂ R₂ _ D₂ e' he' R' _ D' hD₁ hϱ₁ hM₁ hR₁ hD₂ hϱ₂ hM₂ hR₂ hD' hϱ₃ hM' hR' heM₁ W₁ W₂ W' hW₁ hW₂ hΩ₁ hΩ₂ ε hε hεc V₁₀ V₂₀ V' Z₁ Z₂ hV₁₀ hZ₁ hV₂₀ hZ₂ hV' η η' hη hη' hAη hη₁ hη₂ V₁ V₂ hV₁ hV₂ an₁ an₂ re₁ re₂ κ₀ hκ₀ hex κ hκ hdom
  simp only [le_min_iff, max_le_iff] at hεc hϱ₁ hϱ₂ hϱ₃
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hc₃, hc₄⟩, hc₅⟩ := hεc
  rw [le_div_iff₀' (by positivity)] at hc₅
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℂ → Config N S.size, U₁ = fun z ↦ D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z) := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℂ → Config N S.size, U₂ = fun z ↦ D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z) := ⟨_, rfl⟩
  rw [← hU₁] at an₁ re₁ hex ⊢
  rw [← hU₂] at an₂ re₂ hex ⊢
  -- the numbers
  have hs : 0 < η + η' := by linarith only [hη, hη']
  have h₁ : 2 ^ 14 * (A₀ * (η + η')) + 2 ^ 14 * (A' * (η + η')) ≤ ε := by linarith only [hAη]
  have h₂ : η + η' ≤ A₀ * (η + η') := le_mul_of_one_le_left hs.le hA₀
  have h₃ : η + η' ≤ A' * (η + η') := le_mul_of_one_le_left hs.le hA'
  have hε₀ : 0 < ε := by linarith only [h₁, h₂, h₃, hs]
  obtain ⟨t, ht⟩ : ∃ t, t = 64 * η + A' * (η + η') := ⟨_, rfl⟩
  have ht₀ : 0 < t := by linarith only [ht, h₃, hs, hη]
  have ht₁ : 6 * t ≤ ε / 18 := by linarith only [ht, h₁, h₂, h₃, hη, hη']
  -- the centre of the common sequence
  have hone : ∀ i ≤ S.k, (V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier))).toComplex i = V'.toComplex i := fun i hi ↦ V'.toComplex_gauge_one hi
  obtain ⟨Z', hZ'⟩ := D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) (V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier)))
  obtain ⟨Z'', hZ''⟩ := D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V'
  obtain ⟨H, w, hmap, hmain⟩ := hcom hmT hD₁ hϱ₁.1.1 hM₁ hR₁ hD₂ hϱ₂.1.1 hM₂ hR₂ hD' hϱ₃.1.1 hM' hR' W₁ W₂ W' hW₁ hW₂ hΩ₁ hΩ₂ hε hc₁ (h₀ := fun _ ↦ 1) hV₁₀ hZ₁ hV₂₀ hZ₂ hV' hZ'
  -- the averages of the two families are near data in `G`
  have mv₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) := (hres hmT hD₁ hϱ₁.1.2 hM₁ hR₁ hD' hϱ₃.1.2 hM' hR' W₁ W' hW₁ hΩ₁ hε hc₂ hV₁₀ hZ₁ hV' hZ'' hη.le hη' (by linarith only [h₁, h₂, h₃, hs]) hη₁ (hV₁ y hy)).1
  have mv₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) := (hres hmT hD₂ hϱ₂.1.2 hM₂ hR₂ hD' hϱ₃.1.2 hM' hR' W₂ W' hW₂ hΩ₂ hε hc₂ hV₂₀ hZ₂ hV' hZ'' hη.le hη' (by linarith only [h₁, h₂, h₃, hs]) hη₂ (hV₂ y hy)).1
  have hU₁' (z : ℂ) : D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z) = U₁ z := by rw [hU₁]
  have hU₂' (z : ℂ) : D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z) = U₂ z := by rw [hU₂]
  simp only [hU₁'] at mv₁
  simp only [hU₂'] at mv₂
  -- the holomorphic gauge transformation
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min κ
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (κ x₀) (1 / 64) := ⟨_, rfl⟩
  have hε'₀ : 0 < ε' := by rw [hε']; exact lt_min (hκ x₀) (by norm_num)
  have hε'₁ (x) : ε' ≤ κ x := hε'.trans_le ((min_le_left _ _).trans (hx₀ x))
  have hε'₂ : ε' ≤ 1 / 64 := hε'.trans_le (min_le_right _ _)
  let ι := {b : Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i) // b.2 ∈ D'.layerBonds b.1 (Nat.lt_succ_iff.1 b.1.2) ∩ S.bondsWithin b.1 (Nat.lt_succ_iff.1 b.1.2) W'.sites}
  have hle (b : ι) : (b.1.1 : ℕ) ≤ S.k := Nat.lt_succ_iff.1 b.1.1.2
  have h64 : A' * (η + η') ≤ 1 / 2 ^ 12 := by linarith only [h₁, h₂, h₃, hs, hc₃]
  obtain ⟨l, l_an, l_mem, l_real, hl⟩ := exists_holomorphic_gauge_of_moves (V := Site S.size) (ι := ι) hG (s := fun b ↦ SmallFieldBlocks.bc D'.toDomSeq ((S.cells b.1.1 (hle b)).centre b.1.2.2))
    (t := fun b ↦ SmallFieldBlocks.bc D'.toDomSeq ((S.cells b.1.1 (hle b)).centre (b.1.2.2 + unit _ b.1.2.1))) (M₁ := fun z b ↦ S.complexAverages (U₁ z) b.1.1 b.1.2.1 b.1.2.2) (M₂ := fun z b ↦ S.complexAverages (U₂ z) b.1.1 b.1.2.1 b.1.2.2)
    (U₁ := fun b ↦ V'.toComplex b.1.1 b.1.2.1 b.1.2.2) (U₂ := fun b ↦ V'.toComplex b.1.1 b.1.2.1 b.1.2.2) (κ := fun b ↦ κ₀ b.1.1 b.1.2) (η := fun _ ↦ η) (ε := ε') (fun b ↦ (V' _ _ _).2) (fun b ↦ (V' _ _ _).2)
    (fun y hy b ↦ an₁ y hy _ (hle b) _ b.2) (fun y hy b ↦ an₂ y hy _ (hle b) _ b.2) (re₁.mono fun x h b ↦ h _ (hle b) _ b.2) (re₂.mono fun x h b ↦ h _ (hle b) _ b.2)
    (fun y hy b ↦ by
      obtain ⟨T, hT, hTn, e⟩ := mv₁ hy _ (hle b) _ b.2
      exact ⟨T, hT, hTn.trans h64, e⟩)
    (fun y hy b ↦ by
      obtain ⟨T, hT, hTn, e⟩ := mv₂ hy _ (hle b) _ b.2
      exact ⟨T, hT, hTn.trans h64, e⟩)
    (fun b ↦ hκ₀ _ (hle b) _ b.2) (fun _ ↦ hη) (fun _ ↦ by linarith only [h₁, h₂, h₃, hη', hη, hc₃]) hε'₀ (fun y hy ↦ by
      obtain ⟨g, hg, hrow⟩ := hex y hy
      choose l hl hln hle' using hg
      refine ⟨l, fun x ↦ ⟨hl x, hln x⟩, fun b ↦ ?_⟩
      obtain ⟨Y, hY, hYn, e⟩ := hrow _ (hle b) _ b.2
      refine ⟨Y, hY, hYn, e.trans ?_⟩
      rw [ComplexData.gauge_apply_of_le _ _ (hle b), ← hle', ← hle']
      rfl)
  obtain ⟨g, hg⟩ : ∃ g : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, g z x = expU (Complex.I • l z x) := ⟨_, fun _ _ ↦ rfl⟩
  have g_an (z x) : AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z := by
    simp only [hg, expU_val]
    exact AnalyticAt.comp_of_eq (NormedSpace.exp_analytic (𝕂 := ℂ) (Complex.I • l z x)) (((l_an x).analyticAt z).fun_const_smul (c := Complex.I)) rfl
  have g_real (t : ℝ) (x) : g t x ∈ G.carrier := by rw [hg]; exact GaugeGroup.expU_I_smul_mem (l_real t x)
  have gb {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) : ∃ X ∈ G.lieC, ‖X‖ ≤ 64 * η ∧ g (y * Complex.I) x = expU (Complex.I • X) := ⟨_, l_mem _ x, (hl y hy).1 x, hg _ _⟩
  have hh (z : ℂ) : (fun x ↦ g z x * (((fun _ ↦ 1 : Site S.size → G.carrier) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = g z := funext fun x ↦ by rw [OneMemClass.coe_one, mul_one]
  -- the two families of rows
  obtain ⟨M₁, hM₁'⟩ : ∃ M₁ : ℂ → ComplexData N S, ∀ z, M₁ z = S.complexAverages (U₁ z) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨M₂, hM₂'⟩ : ∃ M₂ : ℂ → ComplexData N S, ∀ z, M₂ z = (S.complexAverages (U₂ z)).gauge (D'.cellGauge (g z)) := ⟨_, fun _ ↦ rfl⟩
  have zdata : Z'.data = V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier)) := hZ'.data_eq
  have mr₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M₁ (y * Complex.I) i) := by
    rw [zdata, hone i hi, hM₁']
    exact (mv₁ hy i hi).mono subset_rfl (by linarith only [ht, hη, h₃, hs])
  have mr₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M₂ (y * Complex.I) i) := by
    have key := ((mv₂ hy i hi).mono subset_rfl (by linarith only [ht, hη] : A' * (η + η') ≤ t)).gauge_data hG hi (h₀ := D'.cellGauge fun _ ↦ (1 : G.carrier)) (g := D'.cellGauge (g (y * Complex.I))) (by linarith only [ht₁, hc₃, hε₀]) fun x ↦ by
      obtain ⟨X, hX, hXn, e⟩ := gb hy (SmallFieldBlocks.bc D'.toDomSeq x)
      exact ⟨X, hX, hXn.trans (by linarith only [ht, h₃, hs]), e⟩
    have e : (fun x ↦ D'.cellGauge (g (y * Complex.I)) x * ((D'.cellGauge (fun _ ↦ (1 : G.carrier)) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = D'.cellGauge (g (y * Complex.I)) := funext fun x ↦ mul_one _
    rw [e] at key
    rw [zdata, hM₂']
    exact key
  have ma₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) : AnalyticAt ℂ (fun z ↦ (M₁ z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [hM₁']
    exact an₁ y hy i hi b hb
  have ma₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) : AnalyticAt ℂ (fun z ↦ (M₂ z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [hM₂', ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, Units.val_mul]
    exact ((g_an _ _).fun_mul (an₂ y hy i hi b hb)).fun_mul (g_an _ _).val_units_inv
  have me₁ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M₁ x i b.1 b.2 ∈ G.carrier := by
    simpa only [hM₁'] using re₁
  have me₂ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M₂ x i b.1 b.2 ∈ G.carrier := by
    filter_upwards [re₂] with x hx i hi b hb
    rw [hM₂', ComplexData.gauge_apply_of_le _ _ hi]
    exact mul_mem (mul_mem (g_real _ _) (hx i hi b hb)) (inv_mem (g_real _ _))
  have h6 : 6 * t ≤ 1 / 4 := by linarith only [ht₁, hc₃, hε₀]
  have hrow {M : ℂ → ComplexData N S} (mr : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M (y * Complex.I) i))
      (ma : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (M z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
      (me : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M x i b.1 b.2 ∈ G.carrier) :
      (∀ y ∈ Icc (-1 : ℝ) 1, D'.centredRows W'.sites Z' (M (y * Complex.I)) ∈ rowPolydiscC G (LBond D'.toSeqDom) (ε / 9) ∧ AnalyticAt ℂ (fun z ↦ D'.centredRows W'.sites Z' (M z)) (y * Complex.I)) ∧
        ∀ᶠ x : ℝ in 𝓝 0, D'.centredRows W'.sites Z' (M x) ∈ rowPolydisc G (LBond D'.toSeqDom) (ε / 9) := by
    refine ⟨fun y hy ↦ ⟨DomainSeq.centredRows_mem_rowPolydiscC hG (by positivity) (by linarith only [hc₃, Real.log_two_gt_d9]) fun i hi ↦ (mr hy i hi).mono subset_rfl (by linarith only [ht₁, hε₀]),
      DomainSeq.analyticAt_centredRows hG (by positivity) h6 (mr hy) (ma hy)⟩, ?_⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
    have m0 := mr h0
    have a0 := ma h0
    rw [e0] at m0 a0
    exact DomainSeq.eventually_centredRows_mem_rowPolydisc hG hr (by positivity) h6 (by linarith only [ht₁, hc₄, hε₀]) (by linarith only [ht₁, hε₀]) m0 a0 me
  obtain ⟨row₁, real₁⟩ := hrow mr₁ ma₁ me₁
  obtain ⟨row₂, real₂⟩ := hrow mr₂ ma₂ me₂
  -- the forms are small
  have hL := hD'.L_eq
  have hsmall {b} (hb : b ∈ rowPolydiscC G (LBond D'.toSeqDom) (ε / 9)) (μ : Fin 4) {x : Site S.size} (hx : x ∈ W'.sites) : S.spacing 0 * ‖H b μ x‖ ≤ 1 / 32 := by
    have hm := hmap.isSmoothLayerMove hδ hC₁ hC₂ (by linarith only [(hK.minimiserHyp hD' W').two_mul_L_le]) (hL ▸ hϱ₃.2) (by positivity) hb
    have h₄ := hm.size_le x hx
    have h₅ : (1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) ≤ 1 / 32 := by
      rw [hL]
      calc _ = q * ε / 9 := by rw [hq]; ring
        _ ≤ _ := by linarith only [hc₅, mul_nonneg hq₀ hε, hε]
    have h₆ : S.spacing 0 * ‖H b μ x‖ ≤ S.spacing (D'.toDomSeq.sc x) * ‖fun μ ↦ H b μ x‖ := mul_le_mul (S.spacing_monotone (Nat.zero_le _)) (norm_le_pi_norm (fun μ ↦ H b μ x) μ) (norm_nonneg _) (S.spacing_pos _).le
    linarith only [h₄, h₅, h₆, norm_nonneg ((w b x : Matrix (Fin N) (Fin N) ℂ) - 1)]
  refine ⟨g, fun z ↦ DomainSeq.relativeForm S W'.sites (H (D'.centredRows W'.sites Z' (M₂ z))) (H (D'.centredRows W'.sites Z' (M₁ z))) (w (D'.centredRows W'.sites Z' (M₂ z))),
    fun z x ↦ w (D'.centredRows W'.sites Z' (M₁ z)) x * (w (D'.centredRows W'.sites Z' (M₂ z)) x)⁻¹, ⟨fun z x ↦ ⟨_, l_mem z x, hg z x⟩, g_an, g_real⟩, ?_, fun y hy ↦ ⟨gb hy, fun μ x ↦ ?_, fun x ↦ ?_, ?_⟩⟩
  · filter_upwards [real₁, real₂] with x h₄ h₅
    exact ⟨DomainSeq.relativeForm_mem_lie hG (hmap.form_mem _ h₅) (hmap.form_mem _ h₄) (hmap.gauge_mem _ h₅) fun μ x hx ↦ by linarith only [hsmall (rowPolydisc_subset_rowPolydiscC h₄) μ hx, hsmall (rowPolydisc_subset_rowPolydiscC h₅) μ hx],
      fun x ↦ mul_mem (hmap.gauge_mem _ h₄ x) (inv_mem (hmap.gauge_mem _ h₅ x))⟩
  · obtain ⟨m₁, a₁⟩ := row₁ y hy
    obtain ⟨m₂, a₂⟩ := row₂ y hy
    have f₁ (μ x) : AnalyticAt ℂ (fun z ↦ H (D'.centredRows W'.sites Z' (M₁ z)) μ x) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ H b μ x) (hmap.analyticAt_form _ m₁ μ x) a₁ rfl
    have f₂ (μ x) : AnalyticAt ℂ (fun z ↦ H (D'.centredRows W'.sites Z' (M₂ z)) μ x) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ H b μ x) (hmap.analyticAt_form _ m₂ μ x) a₂ rfl
    have w₂ (x) : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₂ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₂ x) a₂ rfl
    exact DomainSeq.analyticAt_relativeForm f₂ f₁ w₂ (fun μ x hx ↦ (add_le_add (hsmall m₁ μ hx) (hsmall m₂ μ hx)).trans (by norm_num)) μ x
  · obtain ⟨m₁, a₁⟩ := row₁ y hy
    obtain ⟨m₂, a₂⟩ := row₂ y hy
    have w₁ : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₁ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₁ x) a₁ rfl
    have w₂ : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₂ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₂ x) a₂ rfl
    simp only [Units.val_mul]
    exact w₁.fun_mul w₂.val_units_inv
  · have hY : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 49284 * κ₀ i b + ε' ∧
        S.complexAverages (U₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (S.complexAverages (U₂ (y * Complex.I))).gauge (D'.cellGauge (g (y * Complex.I))) i b.1 b.2 := by
      intro i hi b hb
      obtain ⟨Y, -, hYn, e⟩ := (hl y hy).2 ⟨⟨⟨i, Nat.lt_succ_iff.2 hi⟩, b⟩, hb⟩
      refine ⟨Y, hYn, e.trans ?_⟩
      rw [ComplexData.gauge_apply_of_le _ _ hi, ← hg, ← hg]
      rfl
    choose! Y hYn hYe using hY
    have key := hmain (η := 64 * η) (η' := η') (by positivity) hη' (by linarith only [h₁, h₂, h₃, hs, mul_nonneg (zero_le_one.trans hA₀) hη', mul_nonneg (zero_le_one.trans hA₀) hη.le]) (fun i hi ↦ by rw [hone i hi]; exact hη₁ i hi) hη₂ (V₁ := V₁ (y * Complex.I)) (V₂ := V₂ (y * Complex.I)) (g := g (y * Complex.I))
      (fun i hi ↦ (hV₁ y hy i hi).mono subset_rfl (by linarith only [hη])) (fun i hi ↦ (hV₂ y hy i hi).mono subset_rfl (by linarith only [hη])) (gb hy) (Y := Y)
      (by
        simp only [hh, hU₁', hU₂']
        exact fun i hi b hb ↦ ⟨(hYn i hi b hb).trans (by linarith only [hκ₀ i hi b hb, hε'₂]), hYe i hi b hb⟩)
      (κ := fun x ↦ 49285 * κ x) (fun x _ ↦ by have := hκ x; positivity) (fun x hx i hi b hb ↦ by
        have h₄ := hdom x hx i hi b hb
        have h₅ : κ x ≤ κ x * Real.exp (δ / 2 * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells i hi).centre b.2)) := le_mul_of_one_le_right (hκ x).le (Real.one_le_exp (mul_nonneg (half_pos hδ).le (D'.siteDist_nonneg _ _)))
        linarith only [hYn i hi b hb, h₄, h₅, hε'₁ x])
    simp only [hh, hU₁', hU₂', ← hM₁', ← hM₂', ← mul_assoc] at key
    exact key

end CoreLean.WilsonLoop

end
