module

public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# A minimiser and its averages over a holomorphic family of data

Core, `prop:comparison`(ii), `prop:chain-membership`(iii): for data which are holomorphic along the segment from `-i` to `i`, near the data of a centre, and real at the real parameters near zero, the minimiser about the centre and its averages are holomorphic along the segment, and have values in `G` at the real parameters near zero.

## Main statements

* `eventually_mem_lieC`: a holomorphic function with values in `𝔤^c` on the segment has them near the segment.
* `MinimiserConstants.IsMinimalOrbit.exists_analytic_centredMinimiser`: **the minimiser over a family of data**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

/-- **A holomorphic function with values in `𝔤^c` on the segment** from `-i` to `i` has them near every point of the segment: `𝔤^c` is a complex subspace. -/
theorem eventually_mem_lieC (hG : G.LieInput) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hf : AnalyticAt ℂ f (y * Complex.I)) (h : ∀ t ∈ Icc (-1 : ℝ) 1, f (t * Complex.I) ∈ G.lieC) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), f z ∈ G.lieC := by
  obtain ⟨q, hq⟩ := (GaugeGroup.lieCSubmodule hG).exists_isCompl
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin N) (Fin N) ℂ →L[ℂ] q, ∀ X, p X = 0 ↔ X ∈ G.lieC := by
    refine ⟨LinearMap.toContinuousLinearMap (Submodule.projectionOnto q (GaugeGroup.lieCSubmodule hG) hq.symm), fun X ↦ ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact Iff.rfl
  have ha : AnalyticAt ℂ (fun z ↦ p (f z)) (y * Complex.I) := (p.analyticAt _).comp_of_eq hf rfl
  refine (ha.frequently_zero_iff_eventually_zero.1 ?_).mono fun z hz ↦ (hp _).1 hz
  have hc : Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I) (𝓝[Icc (-1) 1 \ {y}] y) (𝓝[≠] ((y : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((Complex.continuous_ofReal.mul continuous_const).tendsto y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht e ↦ ht.2 ?_⟩
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e)
  have hne : (𝓝[Icc (-1) 1 \ {y}] y).NeBot := by
    have h₁ := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy
    have h₂ := h₁.accPt
    rw [AccPt, ← nhdsWithin_inter', inter_comm] at h₂
    exact h₂
  exact hc.frequently (Eventually.frequently (eventually_nhdsWithin_of_forall fun t ht ↦ (hp _).2 (h t ht.1)))

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The minimiser over a family of data** (Core, `prop:comparison`(ii), `lem:average-domain`): there are `c > 0`, `ϱ`, and `C`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `V₀` be regular on `W` with the constant `0 < ε ≤ c`, `Z` the centre at `V₀`, and `V(z)` a family of data which on
the segment from `-i` to `i` is a move of `V₀` by at most `η ≤ ε/18` and is holomorphic there, and which has values in `G` at the real `z` near zero.  Then the minimiser `U(z)` about `Z` at `V(z)` is holomorphic on the segment on the bonds in `W`, with values in `G` at the real `z` near zero; and so are its averages `M^i(U(z))` at the bonds which meet `Ω_i`
and whose blocks lie in `W`.  Near the segment `U(z) = (e^{ia₀F(z)}U₀)^{w(z)}` with the field `U₀` of the centre and `F`, `w` holomorphic on the segment, real at the real `z` near zero, and at most `Cε` with the first differences of `F`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_analytic_centredMinimiser [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 < ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {η : ℝ}, 0 ≤ η → 18 * η ≤ ε →
      ∀ {V : ℂ → ComplexData N S}, letI U := fun z ↦ D.centredMinimiser hG W.sites Z (V z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V (y * Complex.I) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, V x i b.1 b.2 ∈ G.carrier) →
      ((∀ y ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn W.sites, AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn W.sites, U x b.1 b.2 ∈ G.carrier) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → AnalyticAt ℂ (fun z ↦ (S.complexAverages (U z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → S.complexAverages (U x) i b.1 b.2 ∈ G.carrier) ∧
        ∃ (F : ℂ → Form1 N S.size) (w : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧ ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
          (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), D.IsSmoothLayerMove G W.sites Z.field.toConfig (fun _ ↦ C * ε) (F z) (w z) (U z) := by
  obtain ⟨δ, C₁, C₂, ϱ, c₀, hδ, hC₁, hC₂, hc₀, hmap⟩ := hK.exists_isComparisonMap Kd
  obtain ⟨c₁, C₃, hc₁, hC₃, hconf⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨c₂, K₃, hc₂, hK₃, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) hG L
  obtain ⟨c₃, hc₃, hreal⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith only [hCd, Kd.one_add_four_mul_Cd_le]
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hB₆ := Kd.B₆_nonneg
  have ha₁ := K.a₁v_pos
  have hr₀ := hr.pos
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + C₃) * Kd.B₆ := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = (1 + C₂) * (C₁ * (8 * summationC1 L (1 / 2) δ)) := ⟨_, rfl⟩
  have hC₄₀ : 0 ≤ C₄ := by
    have := summationC1_nonneg L (1 / 2) δ
    rw [hC₄]
    positivity
  refine ⟨min (min (min c₀ c₁) (min (1 / 64) r)) (min (min (K.a₁v / Kd.Cd') (min (c₁ / K.B₃) (c₂ / K.B₃))) (min (c₃ / K.B₃) (min (c₁ / (Kd.B₆ + 1)) (c₂ / (q + 1))))), max ϱ (summationR1 L (1 / 2) δ), C₄, by positivity, hC₄₀, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hεc V₀ Z hV₀ hZ η hη hηε V hV an re
  simp only [le_min_iff] at hεc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆, h₇⟩, h₈, h₉, h₁₀⟩ := hεc
  rw [le_div_iff₀' hCd'] at h₅
  rw [le_div_iff₀' (by positivity)] at h₆ h₇ h₈ h₉ h₁₀
  have hεa : ε ≤ K.a₁v := Kd.le_of_Cd'_mul_le hε.le h₅
  have H := hK.minimiserHyp hD W
  have hZr := hZ.isRegularCentre hS hK hD hM hR hε.le h₅ hV₀
  obtain ⟨F, w, hF⟩ := hmap hD (le_of_max_le_left hϱ) W h₁ le_rfl (by positivity : 0 ≤ ε / 9) (by linarith only) hZr (hZ.data_eq ▸ hV₀) hZ.radius_eq hZ.bound_eq
  have hreg : SupportField.restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) := hZ.restrict_field ▸ H.axialMinimiser_mem_regularFields _ hε.le hεa hV₀
  have hdat := hZ.data_eq
  subst hdat
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  -- the rows
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, ∀ z, ρ z = D.centredRows W.sites Z (V z) := ⟨_, fun _ ↦ rfl⟩
  have ρ_an {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : AnalyticAt ℂ ρ (y * Complex.I) := by
    rw [funext hρ]
    exact DomainSeq.analyticAt_centredRows hG hη (by linarith only [hηε, h₃]) (hV y hy) (an y hy)
  have ρ_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ρ (y * Complex.I) ∈ rowPolydiscC G (LBond D.toSeqDom) η := by
    rw [hρ]
    exact DomainSeq.centredRows_mem_rowPolydiscC hG hη (by linarith only [hηε, h₃, Real.log_two_gt_d9]) (hV y hy)
  have ρ_near {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ρ z ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) := by
    have hl : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ c, ρ z c ∈ G.lieC := eventually_all.2 fun c ↦ eventually_mem_lieC hG hy (analyticAt_pi_iff.1 (ρ_an hy) c) fun t ht ↦ (ρ_mem ht).1 c
    have hn := (ρ_an hy).continuousAt.norm.eventually_lt continuousAt_const ((ρ_mem hy).2.trans_lt (by linarith only [hηε, hε] : η < ε / 9))
    filter_upwards [hl, hn] with z h₁₁ h₁₂
    exact ⟨h₁₁, h₁₂.le⟩
  have ρ_real : ∀ᶠ x : ℝ in 𝓝 0, ρ x ∈ rowPolydisc G (LBond D.toSeqDom) (ε / 9) := by
    have m0 := hV 0 h0
    have a0 := an 0 h0
    rw [e0] at m0 a0
    simp only [hρ]
    exact DomainSeq.eventually_centredRows_mem_rowPolydisc hG hr hη (by linarith only [hηε, h₃]) (by linarith only [hηε, h₄, hε]) (by linarith only [hηε, hε]) m0 a0 re
  -- the data at their rows
  have hdata {z₀ : ℂ} (ha : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀)
      (hm : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V z₀ i)) :
      ∀ᶠ z in 𝓝 z₀, ∀ c : LBond D.toSeqDom, expU (Complex.I • ρ z c) * Z.data.toLayer D c = (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V z) Z.data.toComplex).toLayer D c := by
    refine eventually_all.2 fun c ↦ ?_
    by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W.sites
    · have hb := Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hW⟩
      have hc : ContinuousAt (fun z ↦ ‖((V z c.scale c.1.2.2 (D.lbondSite c) * (Z.data.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) z₀ := by
        simp only [Units.val_mul]
        exact (((ha _ c.2.1 _ hb).continuousAt.mul continuousAt_const).sub continuousAt_const).norm
      have hn := (hm _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [hηε, h₃]) hb
      filter_upwards [hc.eventually_lt continuousAt_const (hn.trans_lt (by linarith only [hηε, h₃] : 2 * η < 1))] with z hz
      have e₁ : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V z) Z.data.toComplex).toLayer D c = V z c.scale c.1.2.2 (D.lbondSite c) := ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W.sites) c.2.1 hW
      rw [hρ]
      exact expU_I_smul_layerRows_mul (by rw [e₁]; exact hz)
    · refine .of_forall fun z ↦ ?_
      have e₁ : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V z) Z.data.toComplex).toLayer D c = Z.data.toLayer D c := ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W.sites) c.2.1 hW
      rw [hρ]
      exact expU_I_smul_layerRows_mul (by rw [e₁, mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos)
  -- the minimiser at rows of the polydisc
  have hU {z : ℂ} (hz : ρ z ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9)) (hd : ∀ c : LBond D.toSeqDom, expU (Complex.I • ρ z c) * Z.data.toLayer D c = (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V z) Z.data.toComplex).toLayer D c)
      (b) (hb : b ∈ bondsIn W.sites) : D.centredMinimiser hG W.sites Z (V z) b.1 b.2 =
        w (ρ z) b.2 * (expU (Complex.I • ((S.spacing 0 : ℂ) • F (ρ z) b.1 b.2)) * ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data).extend 1).toConfig b.1 b.2) * (w (ρ z) (b.2 + unit _ b.1))⁻¹ := by
    have e₁ : D.centredMinimiser hG W.sites Z (V z) = D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) (ρ z)) :=
      congrArg (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound) (funext fun c ↦ (hd c).symm)
    rw [e₁]
    exact (hF.isMove _ hz).isSmoothLayerMove.eq_gauge_moveC b hb
  have U_an : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn W.sites, AnalyticAt ℂ (fun z ↦ (D.centredMinimiser hG W.sites Z (V z) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    intro y hy b hb
    have hm := (ρ_near hy).self_of_nhds
    have f₁ : AnalyticAt ℂ (fun z ↦ F (ρ z) b.1 b.2) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b' ↦ F b' b.1 b.2) (hF.analyticAt_form _ hm b.1 b.2) (ρ_an hy) rfl
    have w₁ (x) : AnalyticAt ℂ (fun z ↦ (w (ρ z) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b' ↦ (w b' x : Matrix (Fin N) (Fin N) ℂ)) (hF.analyticAt_gauge _ hm x) (ρ_an hy) rfl
    have f₂ : AnalyticAt ℂ (fun z ↦ ((expU (Complex.I • ((S.spacing 0 : ℂ) • F (ρ z) b.1 b.2)) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
      simp only [expU_val]
      exact AnalyticAt.comp_of_eq (NormedSpace.exp_analytic (𝕂 := ℂ) _) ((f₁.fun_const_smul (c := (S.spacing 0 : ℂ))).fun_const_smul (c := Complex.I)) rfl
    have key := ((w₁ b.2).fun_mul (f₂.fun_mul (analyticAt_const (v := (((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data).extend 1).toConfig b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))))).fun_mul (w₁ (b.2 + unit _ b.1)).val_units_inv
    refine key.congr ?_
    filter_upwards [ρ_near hy, hdata (an y hy) (hV y hy)] with z h₁₁ h₁₂
    rw [hU h₁₁ h₁₂ b hb]
    simp only [Units.val_mul]
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hd0 : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : LBond D.toSeqDom, expU (Complex.I • ρ x c) * Z.data.toLayer D c = (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V x) Z.data.toComplex).toLayer D c := by
    have m0 := hV 0 h0
    have a0 := an 0 h0
    rw [e0] at m0 a0
    exact hx.eventually (hdata a0 m0)
  have U_real : ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn W.sites, D.centredMinimiser hG W.sites Z (V x) b.1 b.2 ∈ G.carrier := by
    filter_upwards [ρ_real, hd0] with x h₁₁ h₁₂ b hb
    rw [hU (rowPolydisc_subset_rowPolydiscC h₁₁) h₁₂ b hb]
    refine mul_mem (mul_mem (hF.gauge_mem _ h₁₁ _) (mul_mem ?_ (Subtype.property _))) (inv_mem (hF.gauge_mem _ h₁₁ _))
    rw [Complex.coe_smul]
    exact GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (hF.form_mem _ h₁₁ _ _) _)
  -- the averages at data of the polydisc
  have hav {V' : ComplexData N S} (hV' : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) (ε / 9) (V' i)) (i) (hi : i ≤ S.k) (b) (hb : b ∈ S.bondsMeeting i hi (D.Ω i)) (hbW : S.bondCells hi b ⊆ W.sites) :
      S.IsAverageDefined i hi (D.centredMinimiser hG W.sites Z V') b ∧ S.complexAverage i hi (D.centredMinimiser hG W.sites Z V') b.1 b.2 ∈ G.carrier ⊔ G.complexified := by
    have h₁₁ : Kd.B₆ * (ε / 9) ≤ c₁ := by linarith only [h₉, mul_nonneg hB₆ hε.le, hε]
    have h₁₂ : Kd.B₆ * (ε / 9) + C₃ * (Kd.B₆ * (ε / 9)) ≤ c₂ := by
      have : Kd.B₆ * (ε / 9) + C₃ * (Kd.B₆ * (ε / 9)) = q * ε / 9 := by rw [hq]; ring
      linarith only [this, h₁₀, mul_nonneg hq₀ hε.le, hε]
    have hc := (hconf hmT hD hM hR W hε.le h₅ h₆ hV₀ hZ (by positivity : 0 ≤ ε / 9) (by nlinarith only [mul_nonneg (sub_nonneg.2 hCd) hε.le, hε]) (by linarith only [h₂, hε]) h₁₁ hV').2
    obtain ⟨d, m⟩ := havg hD.L_eq hmT D H.two_mul_L_le (by positivity) h₇ hreg (by positivity) (by positivity) h₁₂ hc hi (T := {b}) fun b' hb' ↦ by
      rw [Finset.mem_singleton.1 hb']
      exact ⟨hb, hbW⟩
    obtain ⟨B, hB, -, e⟩ := m b (Finset.mem_singleton_self b)
    have hg := hreal hD.L_eq D H.two_mul_L_le hG (by positivity) h₈ hreg rfl 1 hi b hb hbW
    refine ⟨d b (Finset.mem_singleton_self b), ?_⟩
    rw [e, ← hg]
    exact mul_mem (Subgroup.mem_sup_right (expU_mem_complexified hG hB)) (Subgroup.mem_sup_left (Subtype.property _))
  refine ⟨⟨U_an, U_real⟩, fun y hy i hi b hb hbW ↦ ?_, ?_, fun z ↦ F (ρ z), fun z ↦ w (ρ z), ?_, fun y hy ↦ ⟨fun μ x ↦ ?_, fun x ↦ ?_, ?_⟩⟩
  · have hd := (hav (fun i hi ↦ (hV y hy i hi).mono subset_rfl (by linarith only [hηε, hη])) i hi b hb hbW).1
    simp only [Scales.complexAverages_of_le _ hi]
    exact Scales.IsAverageDefined.analyticAt (U := fun z ↦ D.centredMinimiser hG W.sites Z (V z)) hd fun b' hb' ↦ U_an y hy b' (bondsIn_mono hbW hb')
  · filter_upwards [U_real, ρ_real, hd0] with x h₁₁ h₁₂ h₁₃ i hi b hb hbW
    have hm : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) (ε / 9) (V x i) := by
      intro i hi b hb
      obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
      have e := h₁₃ (D.toLBond hi b hbl)
      rw [ComplexData.toLayer_toLBond, ComplexData.piecewise_apply_of_mem hi hbW, Data.toLayer_toLBond] at e
      exact ⟨_, GaugeGroup.lie_subset_lieC (h₁₂.1 _), (norm_le_pi_norm (ρ x) _).trans h₁₂.2, e.symm⟩
    obtain ⟨hd, hs⟩ := hav hm i hi b hb hbW
    rw [Scales.complexAverages_of_le _ hi]
    exact GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup hs (hd.mem_unitaryGroup fun b' hb' ↦ G.unitary _ (h₁₁ b' (bondsIn_mono hbW hb')))
  · filter_upwards [ρ_real] with x h₁₁
    exact ⟨hF.form_mem _ h₁₁, hF.gauge_mem _ h₁₁⟩
  · exact AnalyticAt.comp_of_eq (g := fun b' ↦ F b' μ x) (hF.analyticAt_form _ (ρ_near hy).self_of_nhds μ x) (ρ_an hy) rfl
  · exact AnalyticAt.comp_of_eq (g := fun b' ↦ (w b' x : Matrix (Fin N) (Fin N) ℂ)) (hF.analyticAt_gauge _ (ρ_near hy).self_of_nhds x) (ρ_an hy) rfl
  · filter_upwards [ρ_near hy, hdata (an y hy) (hV y hy)] with z h₁₁ h₁₂
    have e₁ : D.centredMinimiser hG W.sites Z (V z) = D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) (ρ z)) :=
      congrArg (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound) (funext fun c ↦ (h₁₂ c).symm)
    rw [e₁]
    refine ((hF.isMove _ h₁₁).isSmoothLayerMove.mono subset_rfl fun x _ ↦ ?_).congr (fun c hc ↦ ?_) (.refl _ _)
    · have hL := hD.L_eq
      subst hL
      have h₁₃ := retainedComparisonMoment_le_mul_norm (S := D.toSeqDom) hδ ((le_mul_of_one_le_left (Nat.zero_le _) one_le_two).trans H.two_mul_L_le) (le_of_max_le_right hϱ) (ρ z) (WalkFamilies.blockPoint (x.cast D.size_eq_N0))
      have h₁₄ : 8 * summationC1 S.L (1 / 2) δ * ‖ρ z‖ ≤ 8 * summationC1 S.L (1 / 2) δ * ε :=
        mul_le_mul_of_nonneg_left (h₁₁.2.trans (by linarith only [hε])) (mul_nonneg (by norm_num) (summationC1_nonneg S.L (1 / 2) δ))
      have h₁₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁₃.trans h₁₄) hC₁) (by linarith only [hC₂] : 0 ≤ 1 + C₂)
      refine h₁₅.trans_eq ?_
      rw [hC₄]
      ring
    · have h₁₃ := congrFun hZr.restrict_field ⟨c, hc⟩
      exact congrArg Subtype.val ((SupportField.extend_of_mem 1 _ hc).trans h₁₃.symm)

end CoreLean.WilsonLoop

end
