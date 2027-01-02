module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.CentredMinimiserComparison
public import CoreLean.WilsonLoop.Core.HolderDecayMap
public import CoreLean.WilsonLoop.Core.PlainAssemblyGauge
public import CoreLean.WilsonLoop.Core.RelativeHolder

/-!
# Keeping the comparison fields of the inner family

Core `prop:third-inside` and `prop:third-pair`. Use the comparison
map at the zero row and at the moving rows for both the current
estimate and the modulus of the first differences.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational AverageHolo Blocks Label WalkLocal LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- Simultaneous inner move and comparison for the third link.
The small gauge of the centre in the cubes of its layers is `exists_plainSmallGauge`, for blocks of at least `M` units.
The input rows use `DomainSeq.analyticAt_centredRows`,
`DomainSeq.eventually_centredRows_mem_rowPolydisc` and
`Label.AreSmallOld.rowGrowthLE_thirdInside`. The relative comparison has the decay of the rows,
which gives the Hölder bounds of the first differences (`DomainSeq.HasRelativeDecay.isLinkBound_decay`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_zoneReadInner
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hL : 28 ≤ L) :
    ∃ c ϱ δ C A Cd : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < δ ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ Cd ∧
    ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
      {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → M ≤ S.L ^ e →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      {ε : ℝ}, 0 < ε → ε ≤ c → Kd.Cd' * ε ≤ K.a₁v →
    ∀ {Z : MinimiserCentre G S}, IsRegularData hr D W.sites Z.data ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z →
    ∀ {V : ℂ → ComplexData N S} {η : ℝ}, 0 ≤ η → η ≤ 1 / 16 → 18 * η ≤ ε →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k),
        G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
          (Z.data.toComplex i) η (V (y * Complex.I) i)) →
      let B := fun z ↦ D.centredRows W.sites Z (V z)
      (∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ B (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, B x ∈ rowPolydisc G (LBond D.toSeqDom) (ε / 9)) →
      ∃ (F : ℂ → Form1 N S.size) (k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, k x z ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
          (∀ μ x, AnalyticAt ℂ (fun t ↦ F t μ x) z) ∧
          (∀ x, AnalyticAt ℂ (fun t ↦ (k t x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
          D.HasRelativeComparison G W.sites Z.field.toConfig (F z) (A * ε) ∧
          ∀ {T : Finset (Site S.size)}, T ⊆ W.sites → ∀ {κ : Site S.size → ℝ},
          (∀ x ∈ T, 0 ≤ κ x) →
          (∀ x ∈ T, D.RowGrowthLE (B z) δ (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) →
          D.IsCurrentMove hG T Z.field.toConfig (fun x ↦ C * κ x)
            (F z) (k z) (D.centredMinimiser hG W.sites Z (V z)) ∧
            ∃ κ' : Site S.size → ℝ, (∀ x ∈ T, κ' x ≤ Cd * κ x) ∧
              D.HasRelativeDecay G W.sites Z.field.toConfig (F z) (A * ε) κ' := by
  let rel := hK.exists_relative_centredMinimiser hS
  let δ : ℝ := rel.choose
  let C : ℝ := rel.choose_spec.choose
  let A : ℝ := rel.choose_spec.choose_spec.choose
  let B : ℝ := rel.choose_spec.choose_spec.choose_spec.choose
  let c : ℝ := rel.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ϱ : ℝ := rel.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let cmp := rel.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hδ : 0 < δ := cmp.1
  have hC : 0 ≤ C := cmp.2.1
  have hA : 0 ≤ A := cmp.2.2.1
  have hB : 0 ≤ B := cmp.2.2.2.1
  have hc : 0 < c := cmp.2.2.2.2.1
  let a := 8 * A * summationC1 L (1 / 2) (δ / 2) / 9
  have hn : 0 ≤ summationC1 L (1 / 2) (δ / 2) := summationC1_nonneg _ _ _
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨m₀, c₀, B₀, hc₀, hB₀, hgauge⟩ := hK.exists_plainSmallGauge (by omega)
  let M := max (L ^ m₀) (6 * L)
  have hM₀ : 0 < M := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have ha₁ := K.a₁v_pos
  have hb₃ := K.B₃_pos
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    unfold retainedVectorSchauderGaugeCutoff
    positivity
  refine ⟨min (min c (1 / (32 * ((1 + B) * a + 1)))) (min K.a₁v (min (c₀ / (M * K.B₃))
      (retainedVectorSchauderGaugeCutoff N / ((L : ℝ) ^ 2 * (B₀ * (M * K.B₃)) + 1)))),
    max ϱ (summationR1 L (1 / 2) (δ / 2)),δ / 2,C,a,
    4 * (A * (8 * summationC1 L (1 / 2) (δ / 2) * Real.exp (δ / 2 * (16 * L + 4)))),M,
    by positivity,half_pos hδ,hC,ha,by positivity,?_⟩
  intro S hmT e R he _ D hD hϱ hM hR hMe heM₁ W ε hε hεc' hCd Z hdata hZ V η hη
    hη₁ hηε hmove rows han hr'
  have hεc : ε ≤ min c (1 / (32 * ((1 + B) * a + 1))) := hεc'.trans (min_le_left _ _)
  obtain ⟨hεa, hε₀, hεcut⟩ := (le_min_iff.1 (hεc'.trans (min_le_right _ _))).imp_right le_min_iff.1
  have hroom (x) : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size := by
    have hl : 8 ≤ S.L := by rw [hD.L_eq]; omega
    have h₀ : 8 ≤ S.L ^ S.mT := hl.trans (Nat.le_self_pow (by omega) _)
    calc
      _ ≤ 2 * S.L ^ S.mT * S.L ^ S.k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.L_pos (D.toDomSeq.sc_le x))
      _ = S.size := by rw [mul_assoc, ← pow_add]; rfl
  have hbox (x : Site S.size) (hj : 2 ≤ D.toDomSeq.sc x) : HasSmallGauge G (S.spacing 0)
      ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
        Z.data).extend 1).toConfig x (S.L ^ D.toDomSeq.sc x) := by
    have hc₁ : M * (K.B₃ * ε) ≤ c₀ := by
      rw [← mul_assoc]
      exact (le_div_iff₀' (by positivity)).1 hε₀
    have hc₂ : (L : ℝ) ^ 2 * (B₀ * (M * (K.B₃ * ε))) ≤ retainedVectorSchauderGaugeCutoff N := by
      have h := (le_div_iff₀' (by positivity)).1 hεcut
      rw [add_mul, one_mul, mul_assoc, mul_assoc B₀, mul_assoc (M : ℝ)] at h
      exact (le_add_of_nonneg_right hε.le).trans h
    exact hgauge hD hR W (M := M) (le_max_left _ _) (le_max_right _ _) hMe hε.le hεa hc₁ hc₂ hdata x (hroom x) (by omega)
  have hSL : S.L = L := hD.L_eq
  have hsum : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ) := by
    rw [hSL]
    rw [hSL] at hϱ
    exact (le_max_right _ _).trans hϱ
  have hnum : (1 + B) * (a * ε) ≤ 1 / 32 := by
    have hd : 0 < 32 * ((1 + B) * a + 1) := by positivity
    have heps : ε * (32 * ((1 + B) * a + 1)) ≤ 1 :=
      (le_div_iff₀ hd).1 (hεc.trans (min_le_right _ _))
    linarith only [heps,hε]
  have hsmall : B * (8 * A * summationC1 L (1 / 2) (δ / 2) * (ε / 9)) ≤ 1 / 4 := by
    rw [show 8 * A * summationC1 L (1 / 2) (δ / 2) * (ε / 9) = a * ε by unfold a; ring]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg ha hε.le)).trans (hnum.trans (by norm_num))
  let maps := cmp.2.2.2.2.2 hmT hD ((le_max_left _ _).trans hϱ)
    hM hR W hε.le (hεc.trans (min_le_left _ _)) hdata hZ
  let F := maps.choose
  let w := maps.choose_spec.choose
  let hmap := maps.choose_spec.choose_spec.1
  have hreg : D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z :=
    hS.isRegularCentre (D := D) (Z := Z) (ε := ε) hK hD hM hR W hε.le hCd hdata
      hZ.restrict_field hZ.radius_eq hZ.bound_eq
  have hbase : D.centredMinimiser hG W.sites Z Z.data.toComplex = Z.field.toConfig :=
    hreg.centredMinimiser_eq (V := Z.data.toComplex) fun _ _ _ _ _ ↦ rfl
  let zero := D.centredRows W.sites Z Z.data.toComplex
  have hz0 : zero = 0 := by
    unfold zero DomainSeq.centredRows
    rw [ComplexData.piecewise_self,ComplexData.toLayer_toComplex,layerRows_self]
  have hzero : zero ∈ rowPolydisc G (LBond D.toSeqDom) (ε / 9) := by
    rw [hz0]
    exact ⟨fun _ ↦ G.zero_mem_lie,by rw [norm_zero]; positivity⟩
  have hz : zero ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) :=
    rowPolydisc_subset_rowPolydiscC hzero
  have hlog : η < Real.log 2 := by linarith only [hη₁, Real.log_two_gt_d9]
  have hη' : η ≤ ε / 9 := by linarith only [hηε,hε]
  have rowBound (y) (hy : y ∈ Icc (-1 : ℝ) 1) :
      rows (y * Complex.I) ∈ rowPolydiscC G (LBond D.toSeqDom) η := by
    let V' := ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites)
      (V (y * Complex.I)) Z.data.toComplex
    have hmv (i) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi) (Z.data.toComplex i) η (V' i) := by
      intro d hd
      unfold V'
      by_cases h : d ∈ S.bondsWithin i hi W.sites
      · rw [ComplexData.piecewise_apply_of_mem hi h]
        exact hmove y hy i hi d (Finset.mem_inter.2 ⟨hd,h⟩)
      rw [ComplexData.piecewise_apply_of_notMem hi h]
      exact GaugeGroup.IsMoveOn.self hG hη d hd
    let h := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) (V := V')
      (V' := Z.data.toComplex) hη hlog hmv
    rw [ComplexData.toLayer_toComplex] at h
    exact h
  have hrows (y) (hy : y ∈ Icc (-1 : ℝ) 1) :
      rows (y * Complex.I) ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) := by
    exact ⟨(rowBound y hy).1,(rowBound y hy).2.trans hη'⟩
  have small {b} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9)) (μ)
      {x : Site S.size} (hx : x ∈ W.sites) : S.spacing 0 * ‖F b μ x‖ ≤ 1 / 32 := by
    have hRM : S.L ≤ R * S.L ^ e := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      hD.four_mul_L_le
    let hm := hmap.isSmoothLayerMove hδ hA hB hRM hsum (by positivity) hb
    refine (mul_le_mul (S.spacing_monotone (Nat.zero_le (D.toDomSeq.sc x)))
      (norm_le_pi_norm (fun μ ↦ F b μ x) μ) (norm_nonneg _) (S.spacing_pos _).le).trans
      ((hm.mul_norm_form_le hx).trans ?_)
    change (1 + B) * (A * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) ≤ 1 / 32
    rw [hSL]
    exact le_trans (le_of_eq (show _ = (1 + B) * (a * ε) by unfold a; ring)) hnum
  refine ⟨fun z ↦ DomainSeq.relativeForm S W.sites (F zero) (F (rows z)) (w zero),
    fun z x ↦ w (rows z) x * (w zero x)⁻¹,?_,?_⟩
  · filter_upwards [hr'] with x hx
    exact ⟨DomainSeq.relativeForm_mem_lie (S := S) (W := W.sites) hG
      (hmap.form_mem zero hzero) (hmap.form_mem (rows x) hx) (hmap.gauge_mem zero hzero)
      fun μ _ hx' ↦ (add_le_add (small (rowPolydisc_subset_rowPolydiscC hx) μ hx')
        (small hz μ hx')).trans (by norm_num),
      fun v ↦ mul_mem (hmap.gauge_mem (rows x) hx v) (inv_mem (hmap.gauge_mem zero hzero v))⟩
  intro y hy z
  refine ⟨?_,?_,?_,?_⟩
  · refine DomainSeq.analyticAt_relativeForm (S := S) (W := W.sites) (p := z)
      (H₁ := fun _ : ℂ ↦ F zero) (H₂ := fun t ↦ F (rows t)) (w₁ := fun _ ↦ w zero)
      (fun _ _ ↦ analyticAt_const) ?_ (fun _ ↦ analyticAt_const)
      (fun μ _ hx ↦ (add_le_add (small (hrows y hy) μ hx) (small hz μ hx)).trans (by norm_num))
    exact fun μ x ↦ AnalyticAt.comp_of_eq (g := fun b ↦ F b μ x) (hmap.analyticAt_form
      (rows z) (hrows y hy) μ x) (han y hy) rfl
  · intro x
    have hw : AnalyticAt ℂ (fun t ↦ (w (rows t) x : Matrix (Fin N) (Fin N) ℂ)) z :=
      AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ))
        (hmap.analyticAt_gauge (rows z) (hrows y hy) x) (han y hy) rfl
    simp only [Units.val_mul]
    exact hw.fun_mul analyticAt_const
  · have hRM : S.L ≤ R * S.L ^ e :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hD.four_mul_L_le
    have grow {v} (hv : v ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9)) (x) :
        D.RowGrowthLE v (δ / 2) (ε / 9) (SmallFieldBlocks.bc D.toDomSeq x) :=
      fun c ↦ ((norm_le_pi_norm v c).trans hv.2).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (half_pos hδ).le
          (D.siteDist_nonneg _ _))))
    let h₁ := hmap.isMove zero hz
    let h₂ := hmap.isMove (rows z) (hrows y hy)
    rw [show a * ε = 8 * A * summationC1 L (1 / 2) (δ / 2) * (ε / 9) by unfold a; ring]
    refine ⟨(axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
      Z.data).extend 1, F zero, F (rows z), w zero, rfl, ?_, fun x _ ↦ ?_, fun x ↦ ?_,
      fun x ↦ ?_, fun x ↦ ⟨hroom x,hbox x⟩⟩
    · have he : retainedBackgroundMovedData (Z.data.toLayer D) zero =
          Z.data.toLayer D := by
        rw [hz0]
        funext c
        simp [retainedBackgroundMovedData]
      have heq : D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer D) zero) = Z.field.toConfig := by
        rw [he,← hbase,DomainSeq.centredMinimiser,ComplexData.piecewise_self,
          ComplexData.toLayer_toComplex]
      intro d hd
      rw [← heq]
      simpa only [Config.gauge,moveC,expMul,Pi.smul_apply,mul_smul] using h₁.eq_gauge_moveC d hd
    · let h := h₁.norm_gauge_sub_one_le_of_rowGrowthLE hδ hA hB hRM hsum
        (by positivity) (grow hz x)
      rw [hSL] at h
      exact h.trans hsmall
    · simpa only [DomainSeq.spacingAt, hSL] using h₁.size_le_of_rowGrowthLE
        hδ hA hRM hsum (by positivity) (grow hz x)
    · simpa only [DomainSeq.spacingAt, hSL] using h₂.size_le_of_rowGrowthLE
        hδ hA hRM hsum (by positivity) (grow (hrows y hy) x)
  · intro T hT κ hκ grow
    let u := fun x ↦ if x ∈ T then κ x else η
    have hu (x) (_ : x ∈ W.sites) : 0 ≤ u x := by
      unfold u
      split_ifs with hx
      · exact hκ x hx
      · exact hη
    have bound (x) : D.RowGrowthLE (rows z) (δ / 2) (u x) (SmallFieldBlocks.bc D.toDomSeq x) := by
      unfold u
      split_ifs with hx
      · exact grow x hx
      let row := rowBound y hy
      intro c
      exact ((norm_le_pi_norm (rows z) c).trans row.2).trans (le_mul_of_one_le_right hη
        (Real.one_le_exp (mul_nonneg (half_pos hδ).le (D.siteDist_nonneg _ _))))
    have step (i) (hi : i ≤ S.k) (d) (hd : d ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) :
        ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 1 / 16 ∧
          V z i d.1 d.2 = expU (Complex.I • Y) * Z.data.toComplex i d.1 d.2 ∧
          ∀ x ∈ W.sites, ‖Y‖ ≤ u x * Real.exp
            (δ / 2 * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre d.2)) := by
      obtain ⟨Y,_,hY,eq⟩ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ η ∧
          V z i d.1 d.2 = expU (Complex.I • Y) * Z.data.toComplex i d.1 d.2 :=
        hmove y hy i hi d hd
      refine ⟨Y,hY.trans hη₁,eq,fun x _ ↦ ?_⟩
      have hD' : d ∈ D.layerBonds i hi := (Finset.mem_inter.1 hd).1
      have hs : d ∈ S.bondsWithin i hi W.sites := (Finset.mem_inter.1 hd).2
      have e : rows z (D.toLBond hi d hD') = Y := by
        apply layerRows_eq_of_eq_expU_mul (hY.trans_lt hlog)
        rw [ComplexData.toLayer_toLBond,ComplexData.piecewise_apply_of_mem hi hs,Data.toLayer_toLBond]
        exact eq
      let hrow := bound x (D.toLBond hi d hD')
      rw [← e]
      rw [D.lbondSite_toLBond] at hrow
      exact hrow
    choose! Y hY heq hbound using step
    let key := maps.choose_spec.choose_spec.2 (V₁ := Z.data.toComplex) (V₂ := V z)
      (fun _ _ ↦ GaugeGroup.IsMoveOn.self hG (by positivity))
      (fun i hi ↦ (hmove y hy i hi).mono Finset.Subset.rfl hη')
      (Y := Y) (fun i hi d hd ↦ ⟨hY i hi d hd,heq i hi d hd⟩) (κ := u) hu
      (fun x hx i hi d hd ↦ hbound i hi d hd x hx)
    rw [hbase] at key
    refine ⟨key.mono (W' := T) (t' := fun x ↦ C * κ x) hT
      fun x hx ↦ by
        simp only [u,ite_eq_left hx]
        exact le_rfl, ?_⟩
    have hfive : 5 * S.L ≤ R * S.L ^ e := by
      have h₁ : 6 * L ≤ S.L ^ e := (le_max_right _ _).trans hMe
      calc 5 * S.L ≤ 1 * S.L ^ e := by rw [hSL]; rw [hSL] at h₁; omega
        _ ≤ R * S.L ^ e := Nat.mul_le_mul_right _ (by omega)
    have hzero' : EqOnBondsIn W.sites Z.field.toConfig
        (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer D) zero)) := by
      have he : retainedBackgroundMovedData (Z.data.toLayer D) zero = Z.data.toLayer D := by
        rw [hz0]
        funext c
        simp [retainedBackgroundMovedData]
      intro d _
      rw [he,← hbase,DomainSeq.centredMinimiser,ComplexData.piecewise_self,
        ComplexData.toLayer_toComplex]
    have hdec := hmap.hasRelativeDecay hδ hA hB hfive hsum (by rw [hSL]; exact hsmall) hz
      (hrows y hy) (κ := u) hu
      (fun x _ ↦ by rw [hz0,sub_zero]; exact bound x) hzero' fun x ↦ ⟨hroom x,hbox x⟩
    rw [hSL,show 8 * A * summationC1 L (1 / 2) (δ / 2) * (ε / 9) = a * ε by unfold a; ring] at hdec
    refine ⟨_,fun x hx ↦ le_of_eq ?_,hdec⟩
    simp only [u,ite_eq_left hx]
    ring

end CoreLean.WilsonLoop
