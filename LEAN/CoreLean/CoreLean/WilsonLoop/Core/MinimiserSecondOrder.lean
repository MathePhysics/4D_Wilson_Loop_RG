module

public import CoreLean.LinearisingCauchy
public import CoreLean.NearTheta
public import CoreLean.WilsonLoop.Core.AverageDefinedGauge
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.FrameCharts
public import CoreLean.WilsonLoop.Core.MinimiserAtReferenceCentre
public import CoreLean.WilsonLoop.Core.MinimiserDataCurve
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeInputs
public import CoreLean.WilsonLoop.Core.MoveGaugeBound
public import CoreLean.WilsonLoop.Core.RealRowReblock
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular

/-!
# The minimiser along a holomorphic curve of data, to the second order

Along a curve `𝖣_σ` of data near those of a reference centre, holomorphic for `|σ| < ϱ`, the
minimiser `U_{Y'}(𝖣_σ)` is holomorphic and bounded by an absolute constant.  By Cauchy's estimate it
differs from its first-order expansion at `σ = 0` by at most `16 (|h|/ϱ)²` for `|h| ≤ ϱ/2`.

## Main statements

* `CoreLean.norm_sub_sub_smul_le_of_ball`: Cauchy's estimate for the remainder of the order two.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_norm_minimiserAt_sub_le`.

## References

* Core `lem:complex-minimisers`, `lem:collar-flow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Metric

/-- **Cauchy's estimate for the remainder of the order two**: a function which is holomorphic and
bounded by `M` on the disc of radius `ϱ` differs at `h`, `2|h| ≤ ϱ`, from its first-order expansion at
`0` by at most `(16/3) M (|h|/ϱ)²`. -/
theorem norm_sub_sub_smul_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {f' : E} {ϱ M : ℝ} (hϱ : 0 < ϱ)
    (hf : DifferentiableOn ℂ f (ball 0 ϱ)) (hM : ∀ z ∈ ball (0 : ℂ) ϱ, ‖f z‖ ≤ M)
    (hf' : HasDerivAt f f' 0) {h : ℂ} (hh : 2 * ‖h‖ ≤ ϱ) :
    ‖f h - f 0 - h • f'‖ ≤ 16 / 3 * M * (‖h‖ / ϱ) ^ 2 := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hϱ))
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hhp : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z * h) (ball 0 (ϱ / ‖h‖)) (ball 0 ϱ) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    exact (lt_div_iff₀ hhp).1 hz
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ f (z * h)) (ball 0 (ϱ / ‖h‖)) :=
    hf.comp (differentiable_id.mul_const h).differentiableOn hmaps
  have hR : 2 ≤ ϱ / ‖h‖ := (le_div_iff₀ hhp).2 hh
  have hd : HasDerivAt (fun z : ℂ ↦ f (z * h)) (h • f') 0 := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ z * h) h 0 := by
      have h₃ := (hasDerivAt_id (0 : ℂ)).mul_const h
      rw [one_mul] at h₃
      exact h₃
    have h₂ : HasDerivAt f f' ((fun z : ℂ ↦ z * h) 0) := by
      simpa only [zero_mul] using hf'
    exact h₂.scomp (0 : ℂ) h₁
  have key := Linearising.norm_taylor_two_le_ball (g := fun z : ℂ ↦ f (z * h)) (R := ϱ / ‖h‖)
    (ρ := 3 / 4 * (ϱ / ‖h‖)) (M := M) hg (by linarith only [hR]) (by linarith only [hR])
    (fun z hz ↦ hM _ (hmaps (mem_ball_zero_iff.2 (by rw [hz]; linarith only [hR]))))
  rw [hd.deriv] at key
  simp only [one_mul, zero_mul] at key
  refine key.trans ?_
  have hinv : (3 / 4 * (ϱ / ‖h‖))⁻¹ = 4 / 3 * (‖h‖ / ϱ) := by
    field_simp
  have hq : ‖h‖ / ϱ ≤ 1 / 2 := (div_le_iff₀ hϱ).2 (by linarith only [hh])
  have h3 : (1 - 4 / 3 * (‖h‖ / ϱ))⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith only [hq]) (by norm_num)]
    linarith only [hq]
  rw [hinv]
  calc M * (4 / 3 * (‖h‖ / ϱ)) ^ 2 * (1 - 4 / 3 * (‖h‖ / ϱ))⁻¹
      ≤ M * (4 / 3 * (‖h‖ / ϱ)) ^ 2 * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 16 / 3 * M * (‖h‖ / ϱ) ^ 2 := by ring

end CoreLean

namespace CoreLean.WilsonLoop.LocalisedSetting

open Lattices SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  RetainedVariational RetainedGauge SmallFieldBlocks LatticePaths Blocks BlockFormDirichlet Filter
  Metric

/-- **The minimiser along a holomorphic curve of data** (Core, `lem:complex-minimisers`, and the path
in the proof of `lem:collar-flow`).  For numbers `K` of the minimiser with a large block size there is a
threshold `ϑ > 0` with the following property.  Let `U` be a reference field with a constant `t ≤ ϑ` and
`Z` its centre, and let the data `𝖣_σ`, `|σ| < ϱ`, be holomorphic in `σ` and within `ϑ` of those of the
centre.  Then on the bonds of `Y'` the minimiser `U_{Y'}(𝖣_σ)` is holomorphic in `σ`, it has its values in
`G^c`, its norm and that of its inverse are at most `3`, and for `2|h| ≤ ϱ` it differs at `h` from its first-order expansion at `0` by at most
`16 (|h|/ϱ)²`. -/
theorem exists_norm_minimiserAt_sub_le {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) :
    ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound →
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        (∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X) →
      ∀ {t : ℝ}, t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {V : ℂ → ComplexData N S} {ϱ : ℝ}, 0 < ϱ →
        (∀ σ ∈ ball (0 : ℂ) ϱ, ∀ i (hi : i ≤ S.k),
          G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ
            (V σ i)) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
          DifferentiableOn ℂ (fun σ ↦ (V σ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (ball 0 ϱ)) →
      ∀ b ∈ bondsIn 𝔖.Y,
        DifferentiableOn ℂ (fun σ ↦ (𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 :
          Matrix (Fin N) (Fin N) ℂ)) (ball 0 ϱ) ∧
        (∀ σ ∈ ball (0 : ℂ) ϱ, 𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 ∈ G.complexified ∧
          ‖(𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3 ∧
          ‖(((𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3) ∧
        ∀ {c' : Matrix (Fin N) (Fin N) ℂ}, HasDerivAt (fun σ ↦ (𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ)
          b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) c' 0 → ∀ {h : ℂ}, 2 * ‖h‖ ≤ ϱ →
          ‖(𝔖.D'.minimiserAt hG 𝔖.Y Z (V h) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) -
            𝔖.D'.minimiserAt hG 𝔖.Y Z (V 0) b.1 b.2 - h • c'‖ ≤ 16 * (‖h‖ / ϱ) ^ 2 := by
  obtain ⟨m₁, n₁, C₁, -, hm₂, hmn, hC₁, hcentre⟩ :=
    exists_isContinuedAt_centre (G := G) hr hG hL hodd 0
  obtain ⟨ρg, Cg, hρg, hCg, hgauge⟩ := exists_norm_principalAdmissibleTransformation_sub_one_le
    G G.isClosed_mats ((L - 1) / 2) (by omega)
  obtain ⟨c₂, hc₂, hc₂', hcurve⟩ := DomainSeq.exists_hasDerivAt_centredRows G hG
  refine ⟨n₁, ?_⟩
  intro K hK Kd hS hKn ν hν₀ hν₁ hνr hνb
  obtain ⟨a, ϑ₁, r', ha, haK, hϑ₁, hr', hr'C, hmain⟩ := hcentre hK hS hKn
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨ϑ₂, s, hϑ₂, hs, hs₄, hsρ, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ρg) (M := max ν.bound Kd.B₆) (ρm := min ν.radius r') hρg (hνb.trans (le_max_left _ _))
    (lt_min hνr hr')
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = min (min ρg (1 / (8 * Cg))) (1 / 4) := ⟨_, rfl⟩
  have ht₁p : 0 < t₁ := by rw [ht₁]; positivity
  have ht₁l := ht₁.le
  simp only [le_min_iff] at ht₁l
  obtain ⟨⟨ht₁ρ, ht₁C⟩, ht₁₄⟩ := ht₁l
  have hCt : Cg * t₁ ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left ht₁C hCg.le
    have e : Cg * (1 / (8 * Cg)) = 1 / 8 := by field_simp
    exact h.trans_eq e
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min (min ϑ₁ ϑ₂) (min c₂ (s / 2))) (t₁ / (Kd.B₆ + 1)) :=
    ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩ := hϑl
  have h₅' : Kd.B₆ * ϑ ≤ t₁ := by
    have h := (le_div_iff₀' (by positivity : 0 < Kd.B₆ + 1)).1 h₅
    linarith only [h, hϑp]
  refine ⟨ϑ, hϑp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize heM₁ hsupp hG2 t htϑ U hU Z hZ V ϱ hϱ hmove hdiff
  obtain rfl := hSL
  -- the sizes
  have hL₁ : 1 < S.L := by omega
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have he₁' : m₁ ≤ e' := (hmn.trans hKn).trans hfit.eM₁_le
  have hcolY : 𝔖.D'.HasCollar 𝔖.Y := (hK.minimiserHyp hfit hsupp.toSupport).hasCollar
  have hsz := (𝔖.D'.reblock m₁ he₁').size_eq_N0
  have hcells : RetainedBaseCells 𝔖.D'.toSeqDom m₁ := retained_base_cells he₁'
  -- the centre, with the continued field
  obtain ⟨F, hF⟩ : ∃ F : GField G S.size, F = 𝔖.continuedField U
    (axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data) := ⟨_, rfl⟩
  have hFY : SupportField.restrict 𝔖.Y F =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [hF]; exact SupportField.restrict_extend _ _
  have hZY : SupportField.restrict 𝔖.Y Z.field =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [← hν₀, ← hν₁]; exact hZ.restrict_field
  have hZbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound := by
    rw [← hν₀]; exact hZ.isBase
  have hUt := hU.mem_regularFields
  obtain ⟨-, hbase, hcont⟩ := hmain 𝔖 rfl hR' hsize he₁' hsupp hG2
    (regularFields_mono (htϑ.trans h₁) hUt) hZ.data_eq hF
  obtain ⟨-, hminreg, -, hmineq⟩ := hreg 𝔖 hfit hsupp
    (regularFields_mono (htϑ.trans h₂) hUt) hZ.data_eq
  have hsr' : s ≤ r' := hsρ.trans (min_le_right _ _)
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- the rows in the disc
  have hrows : ∀ σ₀ ∈ ball (0 : ℂ) ϱ,
      𝔖.D'.centredRows 𝔖.Y Z (V σ₀) ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) ϑ ∧
      (∃ δ : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ, (∀ c, δ c ∈ G.lieC) ∧
        HasDerivAt (fun σ ↦ 𝔖.D'.centredRows 𝔖.Y Z (V (σ₀ + σ))) δ 0) ∧
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (V σ₀)
        Z.data.toComplex).toLayer 𝔖.D' = retainedBackgroundMovedData (Z.data.toLayer 𝔖.D')
          (𝔖.D'.centredRows 𝔖.Y Z (V σ₀)) := by
    intro σ₀ hσ₀
    have hσV : V (σ₀ + 0) = V σ₀ := congrArg V (add_zero σ₀)
    have hball : ∀ᶠ σ in 𝓝 (0 : ℂ), σ₀ + σ ∈ ball (0 : ℂ) ϱ :=
      (continuous_const.add continuous_id).continuousAt.eventually_mem
        (by
          change ball (0 : ℂ) ϱ ∈ 𝓝 (σ₀ + 0)
          rw [add_zero]; exact isOpen_ball.mem_nhds hσ₀)
    obtain ⟨k₁, δ, hδ, hδ', k₂⟩ := hcurve 𝔖.D' 𝔖.Y Z hϑp.le h₃ (fun σ ↦ V (σ₀ + σ))
      (fun i hi ↦ by
        change G.IsMoveOn _ _ ϑ (V (σ₀ + 0) i)
        rw [hσV]; exact hmove σ₀ hσ₀ i hi)
      (fun i hi b hb ↦ by
        have h := (hdiff i hi b hb).differentiableAt (isOpen_ball.mem_nhds hσ₀)
        rw [← add_zero σ₀] at h
        exact DifferentiableAt.comp (𝕜 := ℂ)
          (g := fun σ ↦ (V σ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))
          (f := fun σ : ℂ ↦ σ₀ + σ) (0 : ℂ) h (differentiableAt_id.const_add σ₀))
      (hball.mono fun σ hσ i hi b hb ↦ by
        obtain ⟨B, hB, -, hVB⟩ := hmove _ hσ i hi b hb
        rw [hVB]
        refine G.complexified.mul_mem (Subgroup.subset_closure ⟨B, hB, rfl⟩) ?_
        exact G.carrier_le_complexified (Z.data i b.1 b.2).2)
    have k₂' := k₂.self_of_nhds.2
    rw [hσV] at k₁ k₂'
    exact ⟨k₁, ⟨δ, hδ, hδ'⟩, k₂'⟩
  -- the minimiser on the lattice of the operators
  have hmin : ∀ σ ∈ ball (0 : ℂ) ϱ, ∀ c ∈ bondsIn 𝔖.Y,
      𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) c.1 c.2 =
        gaugedConfig (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
          (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
            𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆
              (𝔖.D'.centredRows 𝔖.Y Z (V σ))) c.1 (c.2.cast hsz) := by
    intro σ hσ c hc
    obtain ⟨k₁, -, k₂⟩ := hrows σ hσ
    have hσs : ‖𝔖.D'.centredRows 𝔖.Y Z (V σ)‖ ≤ s := k₁.2.trans (by linarith only [h₄, hs])
    have hσC : 𝔖.D'.centredRows 𝔖.Y Z (V σ) ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s :=
      ⟨k₁.1, hσs⟩
    have hrow : WilsonLoop.layerRows (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D')
        (𝔖.D'.centredRows 𝔖.Y Z (V σ))) (Z.data.toLayer 𝔖.D') =
          𝔖.D'.centredRows 𝔖.Y Z (V σ) :=
      DomainSeq.layerRows_retainedBackgroundMovedData ((hσs.trans hs₄).trans_lt hlog)
    have e₁ : 𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) =
        𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (𝔖.D'.centredRows 𝔖.Y Z (V σ))) :=
      congrArg (𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound) k₂
    have e₂ := hmineq hZY hFY (hsρ.trans ((min_le_left _ _).trans hZ.radius_le))
      (hsr'.trans hr'C) (hZ.bound_eq ▸ hνb) (hZ.bound_eq ▸ le_max_left _ _) hB₆ (le_max_right _ _)
      hZbase hbase (𝔖.D'.centredRows 𝔖.Y Z (V σ)) hσC c hc
    have e₃ := DomainSeq.complexAxialMinimiser_eq_gaugedConfig hbase
      (V := retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (𝔖.D'.centredRows 𝔖.Y Z (V σ)))
      (hrow.symm ▸ ⟨hσC.1, hσC.2.trans (hsr'.trans hr'C)⟩) c.1 c.2
    rw [hrow] at e₃
    rw [e₁, e₂, e₃]
    exact (congrFun (congrFun (gaugedConfig_reblock (S := 𝔖.D'.toSeqDom) he₁' hcells
      (F.toConfig.cast 𝔖.D'.size_eq_N0) (aC 𝔖.D'.toSeqDom •
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆
          (𝔖.D'.centredRows 𝔖.Y Z (V σ)))) c.1) (c.2.cast 𝔖.D'.size_eq_N0)).symm
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hbN : b.2.cast hsz ∈
      bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) b.1 := by
    rw [DomainSeq.ef_preimage_toTorus]
    exact ⟨⟨b.2, hb₁, rfl⟩, ⟨_, hb₂, Site.cast_add_unit hsz b.2 b.1⟩⟩
  -- the minimiser is holomorphic
  have hholo : DifferentiableOn ℂ (fun σ ↦ (𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 :
      Matrix (Fin N) (Fin N) ℂ)) (ball 0 ϱ) := by
    intro σ₀ hσ₀
    obtain ⟨k₁, ⟨δ, hδ, hδ'⟩, -⟩ := hrows σ₀ hσ₀
    have hσV : V (σ₀ + 0) = V σ₀ := congrArg V (add_zero σ₀)
    have hder := (hcont (𝔖.D'.centredRows 𝔖.Y Z (V σ₀))
      ⟨k₁.1, k₁.2.trans ((by linarith only [h₄, hs] : ϑ ≤ s).trans hsr')⟩).2.2.2.2
      (fun σ ↦ 𝔖.D'.centredRows 𝔖.Y Z (V (σ₀ + σ))) δ
      (congrArg (𝔖.D'.centredRows 𝔖.Y Z) hσV) hδ' hδ b.1 (b.2.cast hsz) hbN
    have h₆ := hder.differentiableAt
    have h₇ : DifferentiableAt ℂ (fun σ : ℂ ↦ σ - σ₀) σ₀ := differentiableAt_id.sub_const σ₀
    have h₈ := DifferentiableAt.comp (𝕜 := ℂ) (f := fun σ : ℂ ↦ σ - σ₀) σ₀
      (by rw [sub_self]; exact h₆) h₇
    refine (h₈.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hσ₀] with σ hσ
    rw [hmin σ hσ b hb]
    simp only [Function.comp_apply, add_sub_cancel]
  -- the minimiser is bounded
  have hbdd : ∀ σ ∈ ball (0 : ℂ) ϱ, ‖(𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 :
      Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3 ∧
      ‖(((𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3 := by
    intro σ hσ
    rw [hmin σ hσ b hb]
    obtain ⟨k₁, -, -⟩ := hrows σ hσ
    obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Form1 N (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom),
      𝒜 = 𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆
        (𝔖.D'.centredRows 𝔖.Y Z (V σ)) := ⟨_, rfl⟩
    rw [← h𝒜]
    have h𝒜l (μ : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom)) :
        𝒜 μ x ∈ G.lieC := by rw [h𝒜]; exact QLieC.piF1_mem hG _ _ μ x
    have h𝒜n : backgroundFieldNorm (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
        (F.toConfig.cast hsz) 𝒜 ≤ t₁ := by
      have h := ((DomainSeq.isLandauFamilyOn_cutBackgroundField hbase).complex
        (𝔖.D'.centredRows 𝔖.Y Z (V σ))
        ⟨k₁.1, k₁.2.trans ((by linarith only [h₄, hs] : ϑ ≤ s).trans
          (hsr'.trans hr'C))⟩).backgroundFieldNorm_le
      rw [h𝒜]
      exact h.trans ((mul_le_mul_of_nonneg_left k₁.2 hB₆).trans h₅')
    have hsp (j : ℕ) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom))
        (hx : x ∈ (𝔖.D'.reblock m₁ he₁').toSeqDom.toDomSeq.Ω j) (μ : Fin 4) :
        Lattices.sp (𝔖.D'.reblock m₁ he₁').toSeqDom.L (𝔖.D'.reblock m₁ he₁').toSeqDom.k j *
          ‖𝒜 μ x‖ ≤ t₁ :=
      (mul_norm_le_backgroundFieldNorm (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
        (V := F.toConfig.cast hsz) (A := 𝒜)
        (WalkFamilies.sp_le_vectorBlockSpacing (𝔖.D'.reblock m₁ he₁').toSeqDom hx) μ).trans h𝒜n
    have hFG : LatticeKappa.IsGField G (F.toConfig.cast hsz) := by
      rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _
    have hF' : SupportField.restrict 𝔖.Y F ∈
        regularFields (𝔖.D'.reblock m₁ he₁') 𝔖.Y hG ρg := hFY ▸ hminreg
    have hh : SequenceAverages.hS (𝔖.D'.reblock m₁ he₁').toSeqDom = (S.L - 1) / 2 := by
      have h : S.L = 2 * SequenceAverages.hS (𝔖.D'.reblock m₁ he₁').toSeqDom + 1 :=
        SequenceAverages.L_eq (𝔖.D'.reblock m₁ he₁').toSeqDom
      omega
    -- the gauge transformation is near `1`
    have hw (y : Site S.size) :
        ‖(gaugedTransform (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
          (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) (y.cast hsz) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 8 := by
      by_cases hy : y ∈ 𝔖.D'.Ω 1
      · obtain ⟨p, hp⟩ : ∃ p : BPt (𝔖.D'.reblock m₁ he₁').toSeqDom,
          p = determiningBlockOfFine (𝔖.D'.reblock m₁ he₁').toSeqDom (y.cast hsz) := ⟨_, rfl⟩
        have hyp : (𝔖.D'.reblock m₁ he₁').toSeqDom.ef (y.cast hsz) ∈
            (𝔖.D'.reblock m₁ he₁').toSeqDom.Δy p.val := by
          rw [hp]; exact mem_determiningBlockOfFine _ _
        have hpy : 𝔖.D'.toDomSeq.sc y = p.val.1 :=
          ((𝔖.D'.reblock m₁ he₁').sc_eq_and_mem_sites_of_ef_mem_Δy p hyp).1
        have hp1 : 1 ≤ p.val.1 := by
          rw [← hpy]; exact (𝔖.D'.toDomSeq.mem_iff y 1).1 (𝔖.D'.mem_toDomSeq_Ω.2 hy)
        have hΔ (z : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom))
            (hz : (𝔖.D'.reblock m₁ he₁').toSeqDom.ef z ∈
              (𝔖.D'.reblock m₁ he₁').toSeqDom.Δy p.val) :
            z ∈ (𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹'
                (𝔖.D'.reblock m₁ he₁').toSeqDom.Ω p.val.1 ∩
              (𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y := by
          obtain ⟨x, rfl⟩ := Site.cast_surjective hsz z
          have hsc : 𝔖.D'.toDomSeq.sc x = p.val.1 :=
            ((𝔖.D'.reblock m₁ he₁').sc_eq_and_mem_sites_of_ef_mem_Δy p hz).1
          have hxΩ (j : ℕ) (hj : j ≤ p.val.1) : x ∈ 𝔖.D'.Ω j :=
            𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff x j).2 (hj.trans_eq hsc.symm))
          refine ⟨(𝔖.D'.reblock m₁ he₁').ef_mem_toSeqDom_Ω.2 ?_, ?_⟩
          · rw [Site.cast_symm_cast]; exact hxΩ _ le_rfl
          · rw [DomainSeq.ef_preimage_toTorus]
            exact ⟨x, hcolY.Ω_one_subset (hxΩ 1 hp1), rfl⟩
        exact (hgauge (𝔖.D'.reblock m₁ he₁').toSeqDom hh p (F.toConfig.cast hsz) 𝒜 ρg t₁ hFG
          hρg.le le_rfl ht₁p.le ht₁ρ
          (fun μ ν' x _ hx ↦ DomainSeq.hs_plaq_cast_le_of_mem_regularFields hρg.le hF' p.val.1 μ ν'
            x ⟨hΔ _ hx.1, hΔ _ hx.2.1, hΔ _ hx.2.2.1, hΔ _ hx.2.2.2⟩)
          (fun μ x hx _ ↦ ⟨h𝒜l μ x, hsp p.val.1 x
            ((𝔖.D'.reblock m₁ he₁').toSeqDom.mem_toDomSeq_Ω.2 (hΔ x hx).1) μ⟩)
          (y.cast hsz) hyp).trans hCt
      · have h : gaugedTransform (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
            (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) (y.cast hsz) = 1 :=
          admissibleTransformationWith_eq_one_of_not_mem _ _ _ _ _
            (by rwa [DomainSeq.ef_mem_toSeqDom_Ω, Site.cast_symm_cast])
        rw [h, Units.val_one, sub_self, norm_zero]
        norm_num
    -- the moved configuration
    have hmv : ‖((expU (Complex.I • (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) b.1 (b.2.cast hsz)) *
        F.toConfig.cast hsz b.1 (b.2.cast hsz) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 ∧
      ‖(((expU (Complex.I • (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) b.1 (b.2.cast hsz)) *
        F.toConfig.cast hsz b.1 (b.2.cast hsz))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
      have hA : ‖Complex.I • (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) b.1 (b.2.cast hsz)‖ ≤
          1 / 4 := by
        have hx : b.2.cast hsz ∈ (𝔖.D'.reblock m₁ he₁').toSeqDom.toDomSeq.Ω 0 :=
          ((𝔖.D'.reblock m₁ he₁').toSeqDom.toDomSeq.mem_iff _ 0).2 (Nat.zero_le _)
        have h := hsp 0 _ hx b.1
        have e₀ : ‖aC (𝔖.D'.reblock m₁ he₁').toSeqDom‖ =
            Lattices.sp (𝔖.D'.reblock m₁ he₁').toSeqDom.L (𝔖.D'.reblock m₁ he₁').toSeqDom.k 0 := by
          rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le]
          simp only [Lattices.sp, SequenceAverages.a0]
          ring
        rw [norm_smul, Complex.norm_I, one_mul, Pi.smul_apply, Pi.smul_apply, norm_smul, e₀]
        exact h.trans ht₁₄
      exact norm_expU_mul_le_two (G := G) hA (hFG b.1 (b.2.cast hsz))
    have hprod {w w' M : (Matrix (Fin N) (Fin N) ℂ)ˣ}
        (h₁ : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 8)
        (h₂ : ‖(w' : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 8)
        (hM : ‖(M : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2) :
        ‖((w * M * w'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3 := by
      have hw₁ := RetainedSmallField.norm_le_one_add_of_sub h₁
      have hw₂ := RetainedSmallField.norm_inv_le_of_sub (by norm_num) h₂
      rw [Units.val_mul, Units.val_mul]
      refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) hw₂ (norm_nonneg _)
        (by positivity)).trans ?_)
      have h := mul_le_mul hw₁ hM (norm_nonneg _) (by norm_num)
      have h' := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ (1 - 1 / 8)⁻¹)
      refine h'.trans ?_
      norm_num
    have hval : gaugedConfig (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
        (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) b.1 (b.2.cast hsz) =
        gaugedTransform (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
          (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) (b.2.cast hsz) *
        (expU (Complex.I • (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) b.1 (b.2.cast hsz)) *
          F.toConfig.cast hsz b.1 (b.2.cast hsz)) *
        (gaugedTransform (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
          (aC (𝔖.D'.reblock m₁ he₁').toSeqDom • 𝒜) ((b.2 + unit _ b.1).cast hsz))⁻¹ := by
      rw [Site.cast_add_unit]
      simp only [gaugedConfig, Config.gauge, AverageHolo.moveC]
    refine ⟨le_of_eq_of_le (congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
      ‖(u : Matrix (Fin N) (Fin N) ℂ)‖) hval) (hprod (hw b.2) (hw (b.2 + unit _ b.1)) hmv.1), ?_⟩
    refine le_of_eq_of_le (congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
      ‖((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖) hval) ?_
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact hprod (hw (b.2 + unit _ b.1)) (hw b.2) hmv.2
  -- the minimiser has its values in the complexified group
  have hmemc : ∀ σ ∈ ball (0 : ℂ) ϱ, 𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 ∈ G.complexified := by
    intro σ hσ
    rw [hmin σ hσ b hb]
    obtain ⟨k₁, -, -⟩ := hrows σ hσ
    have h𝒜l (μ : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom)) :
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆
          (𝔖.D'.centredRows 𝔖.Y Z (V σ)) μ x ∈ G.lieC := QLieC.piF1_mem hG _ _ μ x
    have hFG : LatticeKappa.IsGField G (F.toConfig.cast hsz) := by
      rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _
    have hch := (hcont (𝔖.D'.centredRows 𝔖.Y Z (V σ))
      ⟨k₁.1, k₁.2.trans ((by linarith only [h₄, hs] : ϑ ≤ s).trans hsr')⟩).2.1
    have hw := hch.mem h𝒜l
    have hV₁ := RetainedSmallField.moveC_mem_complexified (G := G) G.carrier_le_complexified
      (F.toConfig.cast hsz) hFG (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (𝔖.D'.centredRows 𝔖.Y Z (V σ)))
      (fun μ x ↦ (GaugeGroup.lieCSubmodule hG).smul_mem _ (h𝒜l μ x)) b.1 (b.2.cast hsz)
    exact G.complexified.mul_mem (G.complexified.mul_mem (hw _) hV₁) (G.complexified.inv_mem (hw _))
  refine ⟨hholo, fun σ hσ ↦ ⟨hmemc σ hσ, hbdd σ hσ⟩, fun {c'} hc' {h} hh ↦ ?_⟩
  have key := norm_sub_sub_smul_le_of_ball (f := fun σ ↦ (𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2 :
    Matrix (Fin N) (Fin N) ℂ)) hϱ hholo (fun σ hσ ↦ (hbdd σ hσ).1) hc' hh
  refine key.trans_eq ?_
  ring

end CoreLean.WilsonLoop.LocalisedSetting
