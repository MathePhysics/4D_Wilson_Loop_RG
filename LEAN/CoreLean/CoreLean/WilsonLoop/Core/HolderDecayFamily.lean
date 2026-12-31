module

public import CoreLean.WilsonLoop.Core.HolderDecayMap
public import CoreLean.WilsonLoop.Core.CentredMinimiserComparison
public import CoreLean.WilsonLoop.Core.PlainAssemblyGauge
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge

/-!
# Decay for a member of the comparison family

Core, `prop:third-configuration` and `lem:two-moves-comparison`.
Move the origin of the row estimate from the determining point of the
initial site to that of each site read by the interior estimate.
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

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The difference of centred rows in `lem:two-moves-comparison` at the
data used for the common comparison. -/
theorem DomainSeq.holderRowGrowth {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {T : Finset (Site S.size)} {Z : MinimiserCentre G S}
    {V₁ V₂ : ComplexData N S} {δ t : ℝ} {κ : Site S.size → ℝ}
    {Y : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (ht : t ≤ 1 / 8)
    (hV₁ : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T)
      (Z.data.toComplex i) t (V₁ i))
    (hY : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi T,
      ‖Y i b‖ ≤ 1 / 16 ∧ V₂ i b.1 b.2 = expU (Complex.I • Y i b) * V₁ i b.1 b.2)
    (hκ : ∀ x ∈ T, 0 ≤ κ x)
    (hg : ∀ x ∈ T, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi T,
      ‖Y i b‖ ≤ κ x * Real.exp (δ / 2 * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
        ((S.cells i hi).centre b.2))) :
    ∀ x ∈ T, D.RowGrowthLE (D.centredRows T Z V₂ - D.centredRows T Z V₁) (δ / 2)
      (48 * κ x) (SmallFieldBlocks.bc D.toDomSeq x) := by
  intro x hx c
  -- the rows differ by the difference of the data
  have hc := D.mem_layerBonds_lbondSite c
  by_cases hcW : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 T
  · have hcT := Finset.mem_inter.2 ⟨hc, hcW⟩
    have hp (V : ComplexData N S) :
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi T) V Z.data.toComplex).toLayer D c =
          V c.scale c.1.2.2 (D.lbondSite c) :=
      ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi T)
        (b := (c.1.2.2, D.lbondSite c)) c.2.1 hcW
    have h := norm_layerRows_sub_le (V := Z.data.toLayer D)
      (W₁ := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi T) V₁ Z.data.toComplex).toLayer D)
      (W₂ := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi T) V₂ Z.data.toComplex).toLayer D)
      (c := c) (Y := Y _ (c.1.2.2, D.lbondSite c))
      (by
        rw [hp]
        exact ((hV₁ _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [ht]) hcT).trans
          (by linarith only [ht]))
      (hY _ c.2.1 _ hcT).1 (by rw [hp, hp]; exact (hY _ c.2.1 _ hcT).2)
    refine h.trans ((mul_le_mul_of_nonneg_left (hg x hx _ c.2.1 _ hcT) (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  · have hp (V : ComplexData N S) :
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi T) V Z.data.toComplex).toLayer D c =
          Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c) :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi T)
        (b := (c.1.2.2, D.lbondSite c)) c.2.1 hcW
    have h : D.centredRows T Z V₂ c - D.centredRows T Z V₁ c = 0 := by
      rw [DomainSeq.centredRows, DomainSeq.centredRows, WilsonLoop.layerRows,
        WilsonLoop.layerRows, hp, hp, sub_self]
    rw [Pi.sub_apply, h, norm_zero]
    have := hκ x hx
    positivity

/-- The additional assertion of the common comparison in `prop:third-configuration`.
Here `V₂` is the second configuration before the cell transformation,
`V` its averages and `b₂` the rows of the third configuration. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_hasRelativeDecay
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
    5 * S.L ≤ R * S.L ^ e →
    ∀ κ : Site S.size → ℝ, (∀ x ∈ W.sites, 0 ≤ κ x) →
    (∀ x ∈ W.sites, D.RowGrowthLE (b₂ - b₁) (δ / 2) (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) →
    D.HasRelativeDecay G W.sites (V₂.gauge (D.cellGauge g))
      (DomainSeq.relativeForm S W.sites (H b₁) (H b₂) (w b₁))
      (8 * C * summationC1 L (1 / 2) (δ / 2) * (ε / 9))
      (fun x ↦ 4 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
        (κ x * Real.exp (δ / 2 * (16 * S.L + 4)))))) := by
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
    δ C C' hδ hC hC' hr₁ hsmall H w hmap V₂ V t g hV ht htε hmv hg b₁ hb₁ b₂ hb₂ hfive κ hκ hrows
  simp only [le_min_iff] at hεc
  obtain ⟨⟨hε₁, hεa⟩, hε₄, hε₀, hεcut⟩ := hεc
  rw [← hD.L_eq] at hsmall
  rw [show summationC1 L (1 / 2) (δ / 2) = summationC1 S.L (1 / 2) (δ / 2) by rw [hD.L_eq]]
  refine hmap.hasRelativeDecay hδ hC hC' hfive hr₁ hsmall hb₁ hb₂ hκ hrows ?_ ?_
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
    refine EqOnBondsIn.trans ?_ heq.symm
    intro b hb
    rw [Config.gauge, Config.gauge, hV b hb]
  · intro x
    have hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size := by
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

