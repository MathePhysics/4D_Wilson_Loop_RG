module

public import CoreLean.WilsonLoop.Core.RelativeHolder
public import CoreLean.WilsonLoop.Core.PlainAssemblyGauge
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge

/-!
# The comparison data at a member of a family

Core, `prop:third-configuration` and `lem:two-moves-comparison`.
Keep the comparison fields before taking their relative form. The regular
centre supplies the interior gauges above the first layer.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

open Lattices WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- The additional assertion of the common comparison in `prop:third-configuration`.
Here `V₂` is the second configuration before the cell transformation,
`V` its averages and `b₂` the rows of the third configuration. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_hasRelativeComparison
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hL : 28 ≤ L) :
    ∃ (c ϱ : ℝ) (M : ℕ), 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT →
    ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R},
    K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e →
    27 ≤ R → M ≤ S.L ^ e →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z Z' : MinimiserCentre G S},
    IsRegularData hr D W.sites V₀ ε →
    D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
    D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε
      (V₀.gauge (D.cellGauge fun _ ↦ (1 : G.carrier))) Z' →
    ∀ {δ C C' : ℝ}, 0 < δ → 0 ≤ C → 0 ≤ C' →
    summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ) →
    C' * (8 * C * summationC1 L (1 / 2) (δ / 2) * (ε / 9)) ≤ 1 / 4 →
    ∀ {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
      {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    IsComparisonMap D W.sites
      ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
        (V₀.gauge (D.cellGauge fun _ ↦ (1 : G.carrier)))).extend 1)
      δ C C' (ε / 9) (fun b ↦ D.complexAxialMinimiser hG W.sites Z'.data Z'.field
        Z'.radius Z'.bound (retainedBackgroundMovedData (Z'.data.toLayer D) b)) H w →
    ∀ {V₂ : Config N S.size} {V : ComplexData N S} {t : ℝ}
      {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    EqOnBondsIn W.sites V₂ (D.centredMinimiser hG W.sites Z V) →
    0 ≤ t → 6 * t ≤ ε →
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
      (V₀.toComplex i) t (V i)) →
    (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ t ∧ g x = expU (Complex.I • l)) →
    let b₁ := D.centredRows W.sites Z' (V.gauge (D.cellGauge g))
    b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9) →
    ∀ b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9),
    D.HasRelativeComparison G W.sites (V₂.gauge (D.cellGauge g))
      (DomainSeq.relativeForm S W.sites (H b₁) (H b₂) (w b₁))
      (8 * C * summationC1 L (1 / 2) (δ / 2) * (ε / 9)) := by
  obtain ⟨m₀, c₀, B, hc₀, hB, hbox⟩ := hK.exists_plainSmallGauge (by omega)
  obtain ⟨c₁, ϱ, hc₁, hcov⟩ := hS.exists_centredMinimiser_gauge_eq hK
  let M := max (L ^ m₀) (6 * L)
  have hM : 0 < M := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have ha := K.a₁v_pos
  have hb := K.B₃_pos
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    unfold retainedVectorSchauderGaugeCutoff
    positivity
  refine ⟨min (min c₁ K.a₁v) (min (1 / 4) (min (c₀ / (M * K.B₃))
    (retainedVectorSchauderGaugeCutoff N / ((L : ℝ) ^ 2 * (B * (M * K.B₃)) + 1)))),
    ϱ, M, by positivity, ?_⟩
  intro S hmT e R he _ D hD hϱ hMc hR hMe heM₁ W ε hε hεc V₀ Z Z' hV₀ hZ hZ'
    δ C C' hδ hC hC' hr₁ hsmall H w hmap V₂ V t g hV ht htε hmv hg b₁ hb₁ b₂ hb₂
  simp only [le_min_iff] at hεc
  obtain ⟨⟨hε₁, hεa⟩, hε₄, hε₀, hεcut⟩ := hεc
  have hRM : S.L ≤ R * S.L ^ e := by have := hD.four_mul_L_le; omega
  have hgrow {b} (h : b ∈ rowPolydiscC G (LBond D.toSeqDom) (ε / 9)) (x) :
      D.RowGrowthLE b (δ / 2) (ε / 9) (SmallFieldBlocks.bc D.toDomSeq x) := fun c ↦
    ((norm_le_pi_norm b c).trans h.2).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))
  have h₁ := hmap.isMove _ hb₁
  have h₂ := hmap.isMove _ hb₂
  refine ⟨(axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
    (V₀.gauge (D.cellGauge fun _ ↦ (1 : G.carrier)))).extend 1, H b₁, H b₂, w b₁, rfl, ?_, fun y _ ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hm, -, heq⟩ := hcov hmT hD hϱ hMc hR W hε hε₁ hV₀ hZ hZ' ht htε hmv hg
    have eg : (fun x ↦ g x * ((1 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = g :=
      funext fun x ↦ mul_one _
    rw [eg] at hm heq
    have hpiece (i) (hi : i ≤ S.k) :
        G.IsMoveOn (D.layerBonds i hi) (Z'.data.toComplex i) (6 * t)
          (ComplexData.piecewise (fun j hj ↦ S.bondsWithin j hj W.sites)
            (V.gauge (D.cellGauge g)) Z'.data.toComplex i) := by
      intro b hb
      by_cases h : b ∈ S.bondsWithin i hi W.sites
      · rw [ComplexData.piecewise_apply_of_mem hi h, hZ'.data_eq]
        exact hm i hi b (mem_inter.2 ⟨hb, h⟩)
      · rw [ComplexData.piecewise_apply_of_notMem hi h]
        exact GaugeGroup.IsMoveOn.self hG (by positivity) b hb
    have er : D.centredMinimiser hG W.sites Z' (V.gauge (D.cellGauge g)) =
        D.complexAxialMinimiser hG W.sites Z'.data Z'.field Z'.radius Z'.bound
          (retainedBackgroundMovedData (Z'.data.toLayer D) b₁) := by
      refine congrArg (D.complexAxialMinimiser hG W.sites Z'.data Z'.field Z'.radius Z'.bound)
        (funext fun c ↦ (expU_I_smul_layerRows_mul ?_).symm)
      have hh := (hpiece _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [htε, hε₄])
        (D.mem_layerBonds_lbondSite c)
      exact hh.trans_lt (by linarith only [htε, hε₄])
    rw [er] at heq
    refine ((hV.gauge (u := D.cellGauge g) (v := D.cellGauge g) (fun _ _ ↦ rfl)).trans heq.symm).trans ?_
    intro b hb
    simpa only [Config.gauge, moveC, expMul, Pi.smul_apply, mul_smul] using h₁.eq_gauge_moveC b hb
  · have h := h₁.norm_gauge_sub_one_le_of_rowGrowthLE hδ hC hC' hRM hr₁
      (by positivity) (hgrow hb₁ y)
    rw [hD.L_eq] at h
    exact h.trans hsmall
  · simpa only [DomainSeq.spacingAt, hD.L_eq] using
      h₁.size_le_of_rowGrowthLE hδ hC hRM hr₁ (by positivity) (hgrow hb₁ y)
  · simpa only [DomainSeq.spacingAt, hD.L_eq] using
      h₂.size_le_of_rowGrowthLE hδ hC hRM hr₁ (by positivity) (hgrow hb₂ y)
  · have hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size := by
      have hl : 8 ≤ S.L := by rw [hD.L_eq]; omega
      have h₀ : 8 ≤ S.L ^ S.mT := hl.trans (Nat.le_self_pow (by omega) _)
      calc
        _ ≤ 2 * S.L ^ S.mT * S.L ^ S.k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.L_pos (D.toDomSeq.sc_le x))
        _ = S.size := by rw [mul_assoc, ← pow_add]; rfl
    refine ⟨hroom, fun hj ↦ ?_⟩
    have hc : M * (K.B₃ * ε) ≤ c₀ := by
      rw [← mul_assoc]
      exact (le_div_iff₀' (by positivity)).1 hε₀
    have hc' : (L : ℝ) ^ 2 * (B * (M * (K.B₃ * ε))) ≤ retainedVectorSchauderGaugeCutoff N := by
      have h := (le_div_iff₀' (by positivity)).1 hεcut
      rw [add_mul, one_mul, mul_assoc, mul_assoc B, mul_assoc (M : ℝ)] at h
      exact (le_add_of_nonneg_right hε).trans h
    exact hbox hD hR W (le_max_left _ _) (le_max_right _ _) hMe hε hεa hc hc'
      ((isRegularData_gauge_iff hr D W.sites V₀ _ ε).2 hV₀) x hroom (by omega)

end CoreLean.WilsonLoop

end
