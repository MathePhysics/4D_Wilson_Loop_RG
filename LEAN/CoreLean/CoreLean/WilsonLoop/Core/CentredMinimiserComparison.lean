module

public import CoreLean.WilsonLoop.Core.BodyConfigRows
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.CurrentMove
public import CoreLean.WilsonLoop.Core.ComplexComparisonPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# Two minimisers about one centre

Core, `lem:two-moves-comparison`, `prop:comparison`(ii), (iii): the minimisers of one sequence of domains on one support at two complex data near regular data are smooth moves of each other.  At a site `x` the move is at most a multiple of
the largest difference of the data at the bonds `c` of the layers, with the weight `e^{-½δ d(x,c)}`.

* `MinimiserConstants.IsMinimalOrbit.exists_relative_centredMinimiser`: **the comparison**, with one pair of holomorphic maps for all data.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **Two minimisers about one centre** (Core, `lem:two-moves-comparison`): there are `δ > 0`, `C`, `C₁`, `C₂ ≥ 0`, `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `Z`
be the centre at data `V₀` regular on `W` with the constant `ε ≤ c`.  There are holomorphic maps `H`, `w` of the rows (`IsComparisonMap`), real at real rows, such that for all data `V₁` and `V₂` which are moves of `V₀` by at most `ε/9`, with
`V₂ = e^{iY}V₁` on the bonds of the layers in `W`, and every `κ ≥ 0` with `‖Y(c)‖ ≤ κ(x) e^{½δ d(x,c)}` for the sites `x` of `W`, the minimiser at `V₂` is a smooth move of the minimiser at `V₁` of the size `Cκ(x)`, with the bound of the currents (`IsCurrentMove`), by the relative form of
`H` and `w` at the rows of the data. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_centredMinimiser [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C C₁ C₂ c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 ≤ S.mT → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      ∃ (H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size) (w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsComparisonMap D W.sites ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀).extend 1) δ C₁ C₂ (ε / 9)
          (fun b ↦ D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) H w ∧
        ∀ {V₁ V₂ : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) (ε / 9) (V₁ i)) →
          (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) (ε / 9) (V₂ i)) → ∀ {Y : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ},
          (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, ‖Y i b‖ ≤ 1 / 16 ∧ V₂ i b.1 b.2 = expU (Complex.I • Y i b) * V₁ i b.1 b.2) → ∀ {κ : Site S.size → ℝ}, (∀ x ∈ W.sites, 0 ≤ κ x) →
          (∀ x ∈ W.sites, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, ‖Y i b‖ ≤ κ x * Real.exp (δ / 2 * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre b.2))) →
          D.IsCurrentMove hG W.sites (D.centredMinimiser hG W.sites Z V₁) (fun x ↦ C * κ x)
            (DomainSeq.relativeForm S W.sites (H (D.centredRows W.sites Z V₁)) (H (D.centredRows W.sites Z V₂)) (w (D.centredRows W.sites Z V₁)))
            (fun x ↦ w (D.centredRows W.sites Z V₂) x * (w (D.centredRows W.sites Z V₁) x)⁻¹) (D.centredMinimiser hG W.sites Z V₂) := by
  obtain ⟨δ, C₁, C₂, ϱ, c₀, hδ, hC₁, hC₂, hc₀, hmap⟩ := hK.exists_isComparisonMap Kd
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  have hs₁ := summationC1_nonneg L (1 / 2) (δ / 2)
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + C₂) * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2))) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast K.L_pos
  have hB₃ := K.B₃_nonneg
  have hN₀ : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  refine ⟨δ, (20 + 2 * (1 + 4096 * N * (L : ℝ) ^ 2)) * (q * 48), C₁, C₂,
    min (min c₀ (1 / 64)) (min (min (K.a₁v / Kd.Cd') (1 / (256 * (q + 1)))) (1 / (512 * (Real.sqrt N * (L : ℝ) ^ 2 * (K.B₃ + q + 1))))), max ϱ (summationR1 L (1 / 2) (δ / 2)), hδ, by positivity, hC₁, hC₂, by positivity, ?_⟩
  intro S e he R _ D hmT hD hϱ hM hR heM₁ W ε hε hεc V₀ Z hV₀ hZ
  simp only [le_min_iff, max_le_iff] at hεc hϱ
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hεc
  rw [le_div_iff₀' hCd'] at h₃
  rw [le_div_iff₀' (by positivity)] at h₄
  rw [le_div_iff₀' (by positivity)] at h₅
  have H := hK.minimiserHyp hD W
  have hZ' := hZ.isRegularCentre hS hK hD hM hR hε h₃ hV₀
  obtain rfl := hZ.data_eq
  obtain ⟨F, w, hF⟩ := hmap hD hϱ.1 W h₁ le_rfl (by positivity : 0 ≤ ε / 9) (by linarith) hZ' hV₀ hZ.radius_eq hZ.bound_eq
  refine ⟨F, w, hF, fun {V₁ V₂} hV₁ hV₂ {Y} hY {κ} hκ hg ↦ ?_⟩
  -- the rows of moves of the data
  have hrows {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) (ε / 9) (V i)) :
      D.centredRows W.sites Z V ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) ∧
        D.centredMinimiser hG W.sites Z V = D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) (D.centredRows W.sites Z V)) := by
    have hmv (j) (hj : j ≤ S.k) : G.IsMoveOn (D.layerBonds j hj) (Z.data.toComplex j) (ε / 9) (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data.toComplex j) := by
      intro b hb
      by_cases hbW : b ∈ S.bondsWithin j hj W.sites
      · rw [ComplexData.piecewise_apply_of_mem hj hbW]
        exact hV j hj b (Finset.mem_inter.2 ⟨hb, hbW⟩)
      · rw [ComplexData.piecewise_apply_of_notMem hj hbW]
        exact GaugeGroup.IsMoveOn.self hG (by positivity) b hb
    have hm := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) (by positivity) (by linarith [Real.log_two_gt_d9]) hmv
    rw [ComplexData.toLayer_toComplex] at hm
    refine ⟨hm, congrArg (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound) (funext fun c ↦ (expU_I_smul_layerRows_mul ?_).symm)⟩
    have h := (hmv _ c.2.1).norm_mul_inv_sub_one_le (by linarith) (D.mem_layerBonds_lbondSite c)
    exact (h.trans_lt (by linarith) : _ < (1 : ℝ))
  obtain ⟨hb₁, e₁⟩ := hrows hV₁
  obtain ⟨hb₂, e₂⟩ := hrows hV₂
  rw [e₁, e₂]
  have hL := hD.L_eq
  have hs : (1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) ≤ 1 / 256 := by
    rw [hL]
    calc _ = q * ε / 9 := by rw [hq]; ring
      _ ≤ _ := by nlinarith only [h₄, mul_nonneg hq₀ hε, hε]
  have hsL : 2 * ((S.L : ℝ) ^ 2 * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9)))) ≤ 1 / (48 * Real.sqrt N) := by
    have h₆ : C₁ * (8 * summationC1 L (1 / 2) (δ / 2)) ≤ q := by
      rw [hq]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have h₇ := mul_le_mul_of_nonneg_left h₆ (by positivity : (0 : ℝ) ≤ Real.sqrt N * (L : ℝ) ^ 2 * ε)
    have h₈ : 0 ≤ Real.sqrt N * (L : ℝ) ^ 2 * ε * (K.B₃ + 1) := by positivity
    rw [hL, le_div_iff₀ (by positivity)]
    linarith only [h₇, h₈, h₅]
  have htL : Real.sqrt N * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ 1 / 512 := by
    have h₈ : 0 ≤ Real.sqrt N * (L : ℝ) ^ 2 * ε * (q + 1) := by positivity
    rw [hL]
    linarith only [h₈, h₅]
  have hreg := H.toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hε (by nlinarith only [h₃, hε, hCd, Kd.one_add_four_mul_Cd_le]) hV₀
  refine have hgrow : ∀ x ∈ W.sites, D.RowGrowthLE (D.centredRows W.sites Z V₂ - D.centredRows W.sites Z V₁) (δ / 2) (48 * κ x) (SmallFieldBlocks.bc D.toDomSeq x) := ?_; ?_
  swap
  · have key := hF.relative hG hδ hC₁ hC₂ (by linarith [H.two_mul_L_le]) (hL ▸ hϱ.2) (by positivity) hs hb₁ hb₂ (κ := fun x ↦ 48 * κ x) (fun x hx ↦ mul_nonneg (by norm_num) (hκ x hx)) hgrow
    have hqκ {k : ℝ} (hk : 0 ≤ k) : 0 ≤ q * 48 * k := by positivity
    refine ⟨key.mono subset_rfl fun x hx ↦ ?_, fun μ x hb k hkx hk ↦ ?_⟩
    · have h₆ : 0 ≤ 2 * (1 + 4096 * N * (L : ℝ) ^ 2) * (q * 48 * κ x) := mul_nonneg (by positivity) (hqκ (hκ x hx))
      have e : 20 * ((1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (48 * κ x)))) = 20 * (q * 48 * κ x) := by rw [hL, hq]; ring
      rw [e]
      linarith only [h₆]
    · -- the currents: the constant is not zero, so that the bound `k` of the size bounds `κ`
      obtain ⟨T, hT⟩ : ∃ T, T = (20 + 2 * (1 + 4096 * N * (L : ℝ) ^ 2)) * (q * 48) := ⟨_, rfl⟩
      rw [← hT] at hkx hk
      have hxW := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn W.sites hb)).1
      have hT₀ : 0 ≤ T := hT ▸ by positivity
      have hk₀ : 0 ≤ k := (mul_nonneg hT₀ (hκ x hxW)).trans hkx
      have hcur {k' : ℝ} (hx' : κ x ≤ k') (hk' : ∀ ν, ν ≠ μ → κ (x - unit _ ν) ≤ k') := hF.norm_current_sub_le hG (fun _ h ↦ G.carrier_le_complexified h) hδ hC₁ hC₂ (by linarith [H.two_mul_L_le]) (hL ▸ hϱ.2) (by positivity) hs hsL (by positivity : 0 ≤ K.B₃ * ε) hreg htL hb₁ hb₂
        (κ := fun x ↦ 48 * κ x) (fun x hx ↦ mul_nonneg (by norm_num) (hκ x hx)) hgrow hb (k := 48 * k') (mul_le_mul_of_nonneg_left hx' (by norm_num)) fun ν hν ↦ mul_le_mul_of_nonneg_left (hk' ν hν) (by norm_num)
      have hC₁q : C₁ * (8 * summationC1 L (1 / 2) (δ / 2)) ≤ q := by
        rw [hq]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      have hstep {k' : ℝ} (hk₀' : 0 ≤ k') : 2 * ((1 + 4096 * N * (S.L : ℝ) ^ 2) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (48 * k')))) ≤ T * k' := by
        rw [hL, hT]
        have h₆ := mul_le_mul_of_nonneg_left hC₁q (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 + 4096 * N * (L : ℝ) ^ 2)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hk₀'))
        have h₇ := hqκ hk₀'
        linarith only [h₆, h₇]
      obtain hT' | hT' := hT₀.eq_or_lt
      · obtain ⟨k', hk'⟩ : ∃ k', k' = κ x + ∑ ν, |κ (x - unit _ ν)| := ⟨_, rfl⟩
        have hsum : 0 ≤ ∑ ν, |κ (x - unit _ ν)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have h := (hcur (k' := k') (by linarith only [hk', hsum]) fun ν _ ↦ (le_abs_self _).trans ((Finset.single_le_sum (f := fun ν ↦ |κ (x - unit _ ν)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
          (by linarith only [hk', hκ x hxW]))).trans (hstep (by linarith only [hk', hsum, hκ x hxW]))
        rw [← hT', zero_mul] at h
        exact h.trans hk₀
      · have h := (hcur (k' := k / T) ((le_div_iff₀' hT').2 hkx) fun ν hν ↦ (le_div_iff₀' hT').2 (hk ν hν)).trans (hstep (by positivity))
        rwa [mul_div_cancel₀ _ hT'.ne'] at h
  intro x hx c
  -- the rows differ by the difference of the data
  have hc := D.mem_layerBonds_lbondSite c
  by_cases hcW : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W.sites
  · have hcT := Finset.mem_inter.2 ⟨hc, hcW⟩
    have hp (V : ComplexData N S) : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data.toComplex).toLayer D c = V c.scale c.1.2.2 (D.lbondSite c) :=
      ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W.sites) (b := (c.1.2.2, D.lbondSite c)) c.2.1 hcW
    have h := norm_layerRows_sub_le (V := Z.data.toLayer D) (W₁ := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V₁ Z.data.toComplex).toLayer D)
      (W₂ := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V₂ Z.data.toComplex).toLayer D) (c := c) (Y := Y _ (c.1.2.2, D.lbondSite c))
      (by rw [hp]; exact ((hV₁ _ c.2.1).norm_mul_inv_sub_one_le (by linarith) hcT).trans (by linarith)) (hY _ c.2.1 _ hcT).1 (by rw [hp, hp]; exact (hY _ c.2.1 _ hcT).2)
    refine h.trans ((mul_le_mul_of_nonneg_left (hg x hx _ c.2.1 _ hcT) (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  · have hp (V : ComplexData N S) : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data.toComplex).toLayer D c = Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c) :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W.sites) (b := (c.1.2.2, D.lbondSite c)) c.2.1 hcW
    have h : D.centredRows W.sites Z V₂ c - D.centredRows W.sites Z V₁ c = 0 := by
      rw [DomainSeq.centredRows, DomainSeq.centredRows, layerRows, layerRows, hp, hp, sub_self]
    rw [Pi.sub_apply, h, norm_zero]
    have := hκ x hx
    positivity

end CoreLean.WilsonLoop

end
