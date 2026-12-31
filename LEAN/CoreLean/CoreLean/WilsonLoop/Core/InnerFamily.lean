module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.StageOuterNear
public import CoreLean.WilsonLoop.Core.ThirdInsideConfig
public import CoreLean.WilsonLoop.Core.ThirdLinkFamily

/-!
# The third configuration over its real centre

Core `prop:third-inside`, `prop:third-configuration`(iv) and `prop:third-pair`(v), (vi).
Both data sets have the same centre and support. We use the comparison on that
sequence before the choice of an interpolating gauge. The maps are independent
of the bound on the rows, so one family serves all the treated components.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational AverageHolo Blocks Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- The comparison of a link with the constant family at its centre
(`prop:third-inside`, first identity), with the current bound of `prop:third-pair`(vi). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_innerMove [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C ρ δ : ℝ, 0 < δ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {e₀ : ℕ} {he₀ : e₀ ≤ S.mT} {R₀ : ℕ} [NeZero R₀] {D₀ : DomainSeq S e₀ he₀ R₀} {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 < ε → ε ≤ c → ∀ {Z : MinimiserCentre G S}, IsRegularData hr D W.sites Z.data ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z → ∀ {η : ℝ}, 0 ≤ η → 18 * η ≤ ε →
      ∀ {V : ℂ → ComplexData N S} {H : ℂ → Form1 N S.size} {W₀ : ℂ → Config N S.size}, letI U := fun z ↦ D₀.linkMinimiser D hG W.sites Z (V z) (H z) (W₀ z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (D₀.linkData (V (y * Complex.I)) (H (y * Complex.I)) (W₀ (y * Complex.I)) i)) →
      -- the inner bonds
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∈ D₀.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∈ D₀.layerBonds i hi → V x i b.1 b.2 ∈ G.carrier) →
      -- the outer bonds
      ∀ {T : Finset (Site S.size)}, D₀.IsBlockUnion T → (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∉ D₀.layerBonds i hi → S.bondCells hi b ⊆ T ∩ D₀.Ω i) →
      ∀ {U₀ : GField G S.size} {A : ℂ → Form1 N S.size} {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, D₀.IsFamilyMoveOn G ρ T U₀ A H k W₀ →
      ∃ (F : ℂ → Form1 N S.size) (w : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
          (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          ∀ {X : Finset (Site S.size)}, X ⊆ W.sites →
          ∀ {κ : Site S.size → ℝ}, (∀ x ∈ X, 0 ≤ κ x) →
          (∀ x ∈ X, D.RowGrowthLE (D.centredRows W.sites Z
            (D₀.linkData (V (y * Complex.I)) (H (y * Complex.I)) (W₀ (y * Complex.I))))
            δ (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) →
          D.IsCurrentMove hG X Z.field.toConfig (fun x ↦ C * κ x)
            (F (y * Complex.I)) (w (y * Complex.I)) (U (y * Complex.I)) := by
  obtain ⟨δ, C, C₁, C₂, c, ϱ, hδ, hC, hC₁, hC₂, hc, hcmp⟩ :=
    hK.exists_relative_centredMinimiser hS
  obtain ⟨ρ₁, hρ₁, hav⟩ := DomainSeq.exists_analyticAt_complexAverage_gaugedMove (N := N) hG L
  obtain ⟨c₂, K₂, hc₂, _, hreal⟩ := DomainSeq.exists_complexAverage_gaugedMove_real hr hG L
  have hs₁ := summationC1_nonneg L (1 / 2) (δ / 2)
  let q := (1 + C₂) * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2)))
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hr₀ := hr.pos
  have hd : 0 < Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have ha := K.a₁v_pos
  refine ⟨min (min c (K.a₁v / Kd.Cd')) (min (min (1 / 64) r) (1 / (32 * (q + 1)))),
    max ϱ (summationR1 L (1 / 2) (δ / 2)), C, min ρ₁ c₂, δ / 2, half_pos hδ,
    by positivity, hC, by positivity, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR e₀ he₀ R₀ _ D₀ heM₁ W ε hε hεc Z hV₀ hZ η hη hηε V H W₀ hmove hin hinr T hT hout U₀ A k h
  simp only [le_min_iff, max_le_iff] at hεc hϱ
  obtain ⟨⟨hc₁, hc₂'⟩, ⟨hc₃, hc₄⟩, hc₅⟩ := hεc
  rw [le_div_iff₀' hd] at hc₂'
  rw [le_div_iff₀' (by positivity)] at hc₅
  have hρ : 0 ≤ min ρ₁ c₂ := by positivity
  let M := fun z ↦ D₀.linkData (V z) (H z) (W₀ z)
  have hdata :
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites,
        AnalyticAt ℂ (fun z ↦ (M z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites,
        M x i b.1 b.2 ∈ G.carrier := by
    unfold M
    refine ⟨fun y hy i hi b hb ↦ ?_, ?_⟩
    · by_cases hb₀ : b ∈ D₀.layerBonds i hi
      · exact (hin y hy i hi b hb hb₀).congr (.of_forall fun z ↦ by beta_reduce; rw [DomainSeq.linkData_of_mem hi hb₀])
      have hbT := hout i hi b hb hb₀
      have hmv := h.isComplexMoveOn y hy
      have hcT (x) (hx : x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)) : x ∈ T := by
        rcases hx with rfl | rfl
        exacts [(Finset.mem_inter.1 (hbT (S.centre_mem_bondCells_left hi b))).1, (Finset.mem_inter.1 (hbT (S.centre_mem_bondCells_right hi b))).1]
      refine (hav hD.L_eq hmT D₀ (b := b) (hmv.mono fun z hz ↦ (hz i hi).mono hbT (min_le_left _ _) (min_le_left _ _)) (fun x hx ↦ hmv.mono fun z hz ↦ (hz _ (D₀.toDomSeq.sc_le x)).mono (Finset.subset_inter (hT x (hcT x hx)) (D₀.isUnion_cells _ x (D₀.toDomSeq.mem_sc x))) (min_le_left _ _) (min_le_left _ _))
        (hbT.trans Finset.inter_subset_left) (fun x hx ↦ hT x (hcT x hx)) (fun d hd ↦ ⟨h.analyticAt_base y hy d hd, h.analyticAt_form y hy d hd⟩) (h.analyticAt_gauge y hy)).congr (.of_forall fun z ↦ ?_)
      beta_reduce
      rw [DomainSeq.linkData_of_notMem hi hb₀]
    · filter_upwards [hinr, h.real, h.form_mem] with x h₁ ⟨U', hU', hp⟩ hH i hi b hb
      by_cases hb₀ : b ∈ D₀.layerBonds i hi
      · rw [DomainSeq.linkData_of_mem hi hb₀]
        exact h₁ i hi b hb hb₀
      have hbT := hout i hi b hb hb₀
      obtain ⟨g, hg, -⟩ := hreal hD.L_eq hmT hT hρ (min_le_right _ _) hp hU' hρ (min_le_right _ _) hH (hj := hi) (hbT.trans Finset.inter_subset_left) (hbT.trans Finset.inter_subset_right)
      rw [DomainSeq.linkData_of_notMem hi hb₀, hg]
      exact g.2
  obtain ⟨F, w, hmap, hmain⟩ := hcmp hmT hD hϱ.1 hM hR W hε.le hc₁ hV₀ hZ
  have hreg := hZ.isRegularCentre hS hK hD hM hR hε.le hc₂' hV₀
  have hbase : D.centredMinimiser hG W.sites Z Z.data.toComplex = Z.field.toConfig :=
    hreg.centredMinimiser_eq fun _ _ _ _ _ ↦ rfl
  let B := fun z ↦ D.centredRows W.sites Z (M z)
  let B₀ := D.centredRows W.sites Z Z.data.toComplex
  have hη₁ : η ≤ 1 / 16 := by linarith only [hηε, hc₃]
  have hη₂ : η < Real.log 2 := by linarith only [hη₁, Real.log_two_gt_d9]
  have hη₃ : η < ε / 9 := by linarith only [hηε, hε]
  have hB₀ : B₀ ∈ rowPolydisc G (LBond D.toSeqDom) (ε / 9) := by
    have heq : B₀ = 0 := funext fun _ ↦ DomainSeq.centredRows_eq_zero rfl
    rw [heq]
    exact ⟨fun _ ↦ G.zero_mem_lie, by rw [norm_zero]; positivity⟩
  have m₀ := rowPolydisc_subset_rowPolydiscC hB₀
  have hB (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      B (y * Complex.I) ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) ∧
        AnalyticAt ℂ B (y * Complex.I) := by
    have hm := DomainSeq.centredRows_mem_rowPolydiscC (Z := Z) hG hη hη₂ (hmove y hy)
    exact ⟨⟨hm.1, hm.2.trans hη₃.le⟩, DomainSeq.analyticAt_centredRows hG hη
      (by linarith only [hη₁]) (hmove y hy) (hdata.1 y hy)⟩
  have hBr : ∀ᶠ x : ℝ in 𝓝 0, B x ∈ rowPolydisc G (LBond D.toSeqDom) (ε / 9) := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have m := hmove 0 h0
    have a := hdata.1 0 h0
    simp only [Complex.ofReal_zero, zero_mul] at m a
    exact DomainSeq.eventually_centredRows_mem_rowPolydisc hG hr hη
      (by linarith only [hη₁]) (by linarith only [hc₄, hηε, hε]) hη₃ m a hdata.2
  -- the forms are small
  have hL := hD.L_eq
  have hsmall {b} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9)) (μ : Fin 4) {x : Site S.size} (hx : x ∈ W.sites) : S.spacing 0 * ‖F b μ x‖ ≤ 1 / 32 := by
    have hm := hmap.isSmoothLayerMove hδ hC₁ hC₂ (by linarith only [(hK.minimiserHyp hD W).two_mul_L_le]) (hL ▸ hϱ.2) (by positivity) hb
    have h₄ := hm.size_le x hx
    have h₅ : (1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) ≤ 1 / 32 := by
      rw [hL]
      calc _ = q * ε / 9 := by unfold q; ring
        _ ≤ _ := by linarith only [hc₅, mul_nonneg hq₀ hε.le, hε]
    have h₆ : S.spacing 0 * ‖F b μ x‖ ≤ S.spacing (D.toDomSeq.sc x) * ‖fun μ ↦ F b μ x‖ := mul_le_mul (S.spacing_monotone (Nat.zero_le _)) (norm_le_pi_norm (fun μ ↦ F b μ x) μ) (norm_nonneg _) (S.spacing_pos _).le
    linarith only [h₄, h₅, h₆, norm_nonneg ((w b x : Matrix (Fin N) (Fin N) ℂ) - 1)]

  refine ⟨fun z ↦ DomainSeq.relativeForm S W.sites (F B₀) (F (B z)) (w B₀),
    fun z x ↦ w (B z) x * (w B₀ x)⁻¹, ?_, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [hBr] with x hx
    exact ⟨DomainSeq.relativeForm_mem_lie hG (hmap.form_mem _ hB₀) (hmap.form_mem _ hx)
      (hmap.gauge_mem _ hB₀) fun μ x hx' ↦ (add_le_add
        (hsmall (rowPolydisc_subset_rowPolydiscC hx) μ hx') (hsmall m₀ μ hx')).trans (by norm_num),
      fun z ↦ mul_mem (hmap.gauge_mem _ hx z) (inv_mem (hmap.gauge_mem _ hB₀ z))⟩
  · obtain ⟨hm, han⟩ := hB y hy
    have hf (μ x) : AnalyticAt ℂ (fun z ↦ F (B z) μ x) (y * Complex.I) :=
      AnalyticAt.comp_of_eq (g := fun b ↦ F b μ x) (hmap.analyticAt_form _ hm μ x) han rfl
    exact DomainSeq.analyticAt_relativeForm (H₁ := fun _ ↦ F B₀) (w₁ := fun _ ↦ w B₀)
      (fun _ _ ↦ analyticAt_const) hf (fun _ ↦ analyticAt_const)
      fun μ x hx ↦ (add_le_add (hsmall hm μ hx) (hsmall m₀ μ hx)).trans (by norm_num)
  · intro x
    obtain ⟨hm, han⟩ := hB y hy
    have hw : AnalyticAt ℂ (fun z ↦ (w (B z) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) :=
      AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ))
        (hmap.analyticAt_gauge _ hm x) han rfl
    simp only [Units.val_mul]
    exact hw.fun_mul analyticAt_const
  · intro X hX κ hκ hg
    let u := fun x ↦ if x ∈ X then κ x else η
    have hu (x) (_ : x ∈ W.sites) : 0 ≤ u x := by
      unfold u
      split_ifs with hx
      exacts [hκ x hx, hη]
    have grow (x) : D.RowGrowthLE (B (y * Complex.I)) (δ / 2) (u x)
        (SmallFieldBlocks.bc D.toDomSeq x) := by
      unfold u
      split_ifs with hx
      · exact hg x hx
      · have hm := DomainSeq.centredRows_mem_rowPolydiscC (Z := Z) hG hη hη₂ (hmove y hy)
        intro c
        exact ((norm_le_pi_norm (B (y * Complex.I)) c).trans hm.2).trans
          (le_mul_of_one_le_right hη (Real.one_le_exp
            (mul_nonneg (half_pos hδ).le (D.siteDist_nonneg _ _))))
    have heq : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites,
        ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 1 / 16 ∧
          M (y * Complex.I) i b.1 b.2 = expU (Complex.I • Y) * Z.data.toComplex i b.1 b.2 ∧
          ∀ x ∈ W.sites, ‖Y‖ ≤ u x * Real.exp
            (δ / 2 * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre b.2)) := by
      intro i hi b hb
      obtain ⟨Y, -, hY, hY'⟩ := hmove y hy i hi b hb
      refine ⟨Y, hY.trans hη₁, hY', fun x hx ↦ ?_⟩
      obtain ⟨hbD, hbW⟩ := Finset.mem_inter.1 hb
      have e : B (y * Complex.I) (D.toLBond hi b hbD) = Y := by
        apply layerRows_eq_of_eq_expU_mul (hY.trans_lt hη₂)
        rw [ComplexData.toLayer_toLBond, ComplexData.piecewise_apply_of_mem hi hbW, Data.toLayer_toLBond]
        exact hY'
      have hrow := grow x (D.toLBond hi b hbD)
      rw [← e]
      rw [D.lbondSite_toLBond] at hrow
      exact hrow
    choose! Y hY hY' hg' using heq
    have key := hmain (V₁ := Z.data.toComplex) (V₂ := M (y * Complex.I))
      (fun _ _ ↦ GaugeGroup.IsMoveOn.self hG (by positivity))
      (fun i hi ↦ (hmove y hy i hi).mono subset_rfl hη₃.le)
      (Y := Y) (fun i hi b hb ↦ ⟨hY i hi b hb, hY' i hi b hb⟩) hu
      (fun x hx i hi b hb ↦ hg' i hi b hb x hx)
    rw [hbase] at key
    exact key.mono hX fun x hx ↦ by simp only [u, ite_eq_left hx, le_refl]

/-- The family on the support of the localised sequence of the label.
The rows in the growth condition are the actual logarithmic distances of the data
of the third link from its centre. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdInside [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C ρ δ : ℝ, 0 < δ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) → ∀ ⦃η : ℝ⦄, 0 ≤ η → 18 * η ≤ ε →
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G ρ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U₀ B (fun z ↦ (A z).form₁) k c₂ →
      ∃ (F : ℂ → Form1 N C'.size) (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
          (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          ∀ {X : Finset (Site C'.size)}, X ⊆ Y₁ ∩ ℓ.linkSupport →
          ∀ {κ : Site C'.size → ℝ}, (∀ x ∈ X, 0 ≤ κ x) →
          (∀ x ∈ X, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).RowGrowthLE ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)
            (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁)
              (A (y * Complex.I)).form₁ (c₂ (y * Complex.I))))
            δ (κ x) (SmallFieldBlocks.bc (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toDomSeq x)) →
          (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCurrentMove hG X Z.field₁.toConfig (fun x ↦ C * κ x)
            (F (y * Complex.I)) (w (y * Complex.I)) (c₁ (y * Complex.I)) := by
  obtain ⟨c, ϱ, C, ρ, δ, hδ, hc, hC, hρ, hlink⟩ := hK.exists_family_innerMove hS
  refine ⟨c, ϱ, C, ρ, δ, hδ, hc, hC, hρ, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hYu hYX Z ε hε hεc hV₁ hZ₁ η hη hηε A hm hin hinr U₀ B k h
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have H₁ := (hK.minimiserHyp (hfit _) W₁).containsLayerBlocks
  rw [hW₁] at H₁
  have hT : ℓ.toDomainSeq.IsBlockUnion (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) :=
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hYu fun x _ ↦ DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1 (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)).inter
      ((h𝒳.isBlockUnion_chainNbhd (by norm_num)).compl.inter (DomainSeq.isBlockUnion_of_Ω_one_subset (ℓ.hasCollar_linkSupport hL).Ω_one_subset))
  have hLe : 2 * C'.L ≤ 27 * C'.L ^ C'.eM := C'.two_mul_L_le_mul_pow_eM
  -- the blocks of the outer bonds
  have hout : ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∉ ℓ.toDomainSeq.layerBonds i hi → C'.bondCells hi b ⊆ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ℓ.toDomainSeq.Ω i := by
    intro i hi b hb hb₀
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    have hcells := H₁ i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2
    have hcY := hcells.trans Finset.inter_subset_left
    refine Finset.subset_inter (Finset.subset_inter hcY (Finset.subset_inter ((h𝒳.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb₁ hb₀ hcY).trans (Finset.compl_subset_compl.2 (chainNbhd_mono (by norm_num)))) (hcells.trans Finset.inter_subset_right))) ?_
    obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb₁ hb₀
    refine DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hLe hi (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
    rcases hy with rfl | rfl
    exacts [.inl hyΩ, .inr hyΩ]
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₁] at hV₁ hm hin hinr hout
  have key := hlink C'.two_le_mT (hfit _) (hϱ.trans hpow) hMc le_rfl (D₀ := ℓ.toDomainSeq) W₁ hε hεc hV₁ hZ₁ hη hηε (V := fun z ↦ Z.pairLabelData P 𝒳 (A z) Y₁) (H := fun z ↦ (A z).form₁) (W₀ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)) hm hin hinr hT hout h
  rw [hW₁] at key
  exact key

omit [NeZero N] in
/-- The growth condition for `exists_family_thirdInside` in the units of the label
(`prop:third-inside`, `prop:third-pair`(v)). The near bound `b₀` is the one of
`exists_move_thirdConfig`. The far bound is the radius of the move of the data. -/
theorem Label.AreSmallOld.rowGrowthLE_thirdInside
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {Y : Finset (Site C.size)} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    (hG : G.LieInput) {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
    {H : Form1 N C.size} {U : Config N C.size}
    {δ b₀ η : ℝ} (hδ : 0 ≤ δ)
    (hlog : 16 * Real.log C.L ≤ δ / 2 * ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ))
    (hb₀ : 0 ≤ b₀) (hη : 0 ≤ η) (hη₂ : η < Real.log 2) :
    let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y
    let Z₁ := ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y Z
    let V := ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y) H U
    let B := D.centredRows (Y ∩ ℓ.linkSupport) Z₁ V
    (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi (Y ∩ ℓ.linkSupport))
      (Z₁.data.toComplex i) η (V i)) →
    (∀ c, D.lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 3 → ‖B c‖ ≤ b₀) →
    ∀ x ∈ ℓ.thirdInsideSites P X 8, D.RowGrowthLE B δ
      (Real.exp (5 * (δ / 2)) *
        (b₀ + Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 16))) * η) *
          oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) (SmallFieldBlocks.bc D.toDomSeq x) := by
  intro D Z₁ V B hm hb x hx
  have hall := DomainSeq.centredRows_mem_rowPolydiscC (Z := Z₁) hG hη hη₂ hm
  have h := ((h𝒳 X hX).hasOldLayers_labelSeqOn hL 𝔫 hXY).rowGrowthLE
    (h𝒳 X hX).oldOrder_lt (by positivity : 0 ≤ δ / 2) hlog (b := B) hb₀ hη
    (fun c hc ↦ h𝒳.centredRows_thirdLink_eq_zero hL hX hXY _ _ _ hc)
    (fun c hc ↦ hb c (Finset.mem_filter.1 hc).1)
    (fun c ↦ (norm_le_pi_norm B c).trans hall.2) hx
  rwa [show 2 * (δ / 2) = δ by ring] at h

omit [NeZero N] [CompactSpace G.carrier] in
/-- The comparison region reaches the outer edge of `K'₂`. Outside the old
neighbourhood the unit there is exactly `a_h` (`prop:third-pair`(iii)). -/
theorem Label.IsSmallOld.thirdInnerSite
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (he : 𝔫.toBoundaryParams.eMc + 2 ≤ C.eM)
    {Y : Finset (Site C.size)} (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    {x : Site C.size} (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) :
    x ∈ ℓ.thirdInsideSites P X 8 ∧
    (x ∉ ℓ.oldNbhd X (P.oldOrder n) 2 →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toDomSeq.sc x = P.oldOrder n) := by
  have hinside : x ∈ ℓ.thirdInsideSites P X 8 := by
    by_cases hx₂ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2
    · exact oldNbhd_two_subset_thirdInsideSites hX.oldOrder_lt (by norm_num) hx₂
    have hs := hX.siteNbhd_subset_thirdSurfaceSites hL he hx₂ hx
      (subset_siteNbhd _ _ (Finset.mem_singleton_self x))
    obtain ⟨ha, hb⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 ha).1, fun t ht ↦
      (hb t (fun h ↦ ht (Finset.mem_sdiff.1 h).1)).trans
        (Nat.mul_le_mul_right _ (by norm_num))⟩
  refine ⟨hinside, fun hx₂ ↦ ?_⟩
  have hD := hX.hasOldLayers_labelSeqOn hL 𝔫 hXY
  exact le_antisymm (DomainSeq.sc_le_of_notMem (hD.notMem x (Finset.mem_filter.1 hinside).1))
    (((ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toDomSeq.mem_iff x _).1
      (hD.mem x hinside (fun h ↦ hx₂ (oldNbhd_mono (by norm_num) h))))

/-- The forward bonds needed for the excess on the inner domain and the transition
zone of `prop:third-pair`(iii) stay within the comparison region. -/
theorem thirdInnerMargin {S : Scales} {W Y : Finset (Site S.size)} {e h : ℕ}
    {x : Site S.size} (hx : x ∈ siteNbhd W (6 * S.L ^ e * S.L ^ h))
    (hy : ∀ μ, (μ, x) ∈ bondsIn Y) (μ : Fin 4) :
    (μ, x) ∈ bondsIn (Y ∩ siteNbhd W (9 * S.L ^ e * S.L ^ h)) := by
  have hle : 6 * S.L ^ e * S.L ^ h + 1 ≤ 9 * S.L ^ e * S.L ^ h := by
    rw [mul_assoc, mul_assoc]
    have : 0 < S.L ^ e * S.L ^ h := Nat.mul_pos (pow_pos S.L_pos _) (pow_pos S.L_pos _)
    omega
  have hsub := siteNbhd_mono (Finset.Subset.refl W) hle
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (hy μ)
  refine mem_bondsIn.2 ⟨Finset.mem_inter.2 ⟨h₁, ?_⟩, Finset.mem_inter.2 ⟨h₂, ?_⟩⟩
  · exact siteNbhd_mono (Finset.Subset.refl W) ((Nat.le_succ _).trans hle) hx
  · exact hsub (siteNbhd_siteNbhd_subset _ _ _
      (mem_siteNbhd.2 ⟨x, hx, dinf_add_unit _ _⟩))

/-- The inner move of `prop:third-pair`(v), (vi) on all treated components together,
up to distance `9 M_c a_h`, including the transition zone. The near bound `b₀` can
include the variation of the data of the term. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdInner [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C ρ δ : ℝ, 0 < δ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) → ∀ ⦃η : ℝ⦄, 0 ≤ η → 18 * η ≤ ε →
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G ρ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U₀ B (fun z ↦ (A z).form₁) k c₂ →
      𝔫.toBoundaryParams.eMc + 2 ≤ C'.eM →
      ∀ {b₀ : ℝ}, 0 ≤ b₀ →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ c,
        (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 3 →
        ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.linkSupport)
          (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁)
            (A (y * Complex.I)).form₁ (c₂ (y * Complex.I))) c‖ ≤ b₀) →
      let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
      let T := (Y₁ ∩ ℓ.linkSupport) ∩ siteNbhd (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 2)
        (9 * C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n)
      let ω := Real.exp (-(δ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * η
      ∃ (F : ℂ → Form1 N C'.size) (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
          (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          D.IsCurrentMove hG T Z.field₁.toConfig
            (fun x ↦ C * (b₀ + ω) * oldLayerDecay C'.L (P.oldOrder n) (D.toDomSeq.sc x))
            (F (y * Complex.I)) (w (y * Complex.I)) (c₁ (y * Complex.I)) := by
  obtain ⟨c, ϱ, C, ρ, δ, hδ, hc, hC, hρ, H⟩ := hK.exists_family_thirdInside hS
  refine ⟨min c 1, max ϱ (32 * Real.log L / δ), C * Real.exp (5 * (δ / 2)), ρ, δ / 32,
    by positivity, by positivity, by positivity, hρ, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hYu hYX Z ε hε hεc hV hZ η hη hηε
    A hm hin hinr U₀ B k h he b₀ hb₀ hb D T ω
  obtain ⟨F, w, hr', hf⟩ := H hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hYu hYX
    hε (hεc.trans (min_le_left _ _)) hV hZ hη hηε hm hin hinr h
  have hη₂ : η < Real.log 2 := by
    linarith only [Real.log_two_gt_d9, hηε, hεc.trans (min_le_right _ _)]
  have hlog : 16 * Real.log C'.L ≤ δ / 2 * ((27 * C'.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := by
    have h₁ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hϱ)
    have h₂ : (L : ℝ) ^ eMc ≤ ((27 * C'.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := by
      rw [← h𝔫.L_eq, ← h𝔫.eMc_eq]
      exact_mod_cast Nat.le_mul_of_pos_left _ (by norm_num : 0 < 27)
    rw [h𝔫.L_eq] at h₂ ⊢
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hδ.le]
  refine ⟨F, w, hr', fun y hy ↦ ⟨(hf y hy).1, (hf y hy).2.1, ?_⟩⟩
  let u := fun x ↦ Real.exp (5 * (δ / 2)) * (b₀ + ω) *
      oldLayerDecay C'.L (P.oldOrder n) (D.toDomSeq.sc x)
  have hu (x) (_ : x ∈ T) : 0 ≤ u x := by
    have hω : 0 ≤ ω := mul_nonneg (Real.exp_pos _).le hη
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg hb₀ hω))
      (oldLayerDecay_nonneg _ _ _)
  refine (DomainSeq.IsCurrentMove.mono ((hf y hy).2.2 Finset.inter_subset_left hu ?_)
    (Finset.Subset.refl T) (fun x _ ↦ le_of_eq ?_))
  · intro x hx
    obtain ⟨z, hz, hd⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 hx).2
    obtain ⟨X, hX, hzX⟩ := mem_chainNbhd.1 hz
    obtain ⟨hX', hXY⟩ := mem_componentsIn.1 hX
    have hxX := ((h𝒳 X hX').thirdInnerSite hL 𝔫 he hXY
      (mem_siteNbhd.2 ⟨z, hzX, hd⟩)).1
    have grow := h𝒳.rowGrowthLE_thirdInside hL 𝔫 hX' hXY hG hδ.le hlog hb₀ hη hη₂
      (hm y hy) (hb y hy X hX) x hxX
    have eq : δ / 2 * (C'.L * C'.M * C'.R (P.oldOrder n + 1) / 16 : ℝ) =
        δ / 32 * (C'.L * C'.M * C'.R (P.oldOrder n + 1)) := by ring
    rw [eq] at grow
    exact grow
  · unfold u
    ring

end CoreLean.WilsonLoop
