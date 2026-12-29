module

public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ComparisonRegionAction
public import CoreLean.WilsonLoop.Core.ComplexComparisonExistence
public import CoreLean.WilsonLoop.Core.MinimiserFamilyOnBonds

/-!
# The action near a region where the complex rows vanish

Let `U'` be the minimiser of real regular data `V'` on a support, and `U^{ax}(e^{ib}V')` the
minimiser at complex data near `V'`.  Let `I` be a region with a collar in one layer, on whose
blocks the rows vanish.  This file bounds the difference of the actions of the two configurations
over the plaquettes with a corner in `I`, by the plaquettes of `U'` near `I` with *no* corner in
`I`, by the second order of the rows near `I`, and by the rows far away.

This is Step A of `prop:wilson-local-complex` at one stage: on the plaquettes with a corner in the
first neighbourhood of the old region the test function of the box gives nothing, and the
stationarity of `U'` replaces it.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_norm_plaquetteActionOn_expMul_sub_le`: the bound for a
  critical field on a set of sites and the moves of `prop:comparison`.
* `MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_meetWeight_sub_le` in the
  namespace `CoreLean.WilsonLoop`: the bound for the minimisers.

## References

* Core, `prop:wilson-local-complex` (Step A), `prop:comparison`, `lem:critical`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Lattices WalkFamilies LatticePaths BlockHolonomies
  _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The action of the plaquettes which meet a region, along a move, on two copies of the lattice. -/
theorem plaquetteActionOn_meetWeight_expMul_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (W : Finset (Site n)) (I : Set (Site n)) (a : ℂ) (X : Form1 N n') (U : Config N n) :
    plaquetteActionOn (W.map (Site.castEquiv h).toEmbedding) (meetWeight (Site.cast h '' I))
        (expMul a X (U.cast h)) =
      plaquetteActionOn W (meetWeight I) (expMul a (Form1.cast h.symm X) U) := by
  subst h
  rw [show (Site.castEquiv (rfl : n = n)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl, show Site.cast (rfl : n = n) = id from rfl, Set.image_id]
  rfl

/-- The action of the plaquettes which meet a region on two copies of the lattice. -/
theorem plaquetteActionOn_meetWeight_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (W : Finset (Site n)) (I : Set (Site n)) (U : Config N n) :
    plaquetteActionOn (W.map (Site.castEquiv h).toEmbedding) (meetWeight (Site.cast h '' I))
        (U.cast h) = plaquetteActionOn W (meetWeight I) U := by
  subst h
  rw [show (Site.castEquiv (rfl : n = n)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl, show Site.cast (rfl : n = n) = id from rfl, Set.image_id]
  rfl

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The action near a region where the rows vanish** (Core, `prop:wilson-local-complex`, Step A)
for the sequences of domains of the text.  Let `U` be a critical field of `𝔘_W(ε₀) ∩ 𝔙_W(V)`,
`ε₀ ≤ δ`, continued by `1`, and `(φ, w)` the family of moves of `prop:comparison`(ii), (iii) over
it.  Let `I ⊆ W` be a set of sites of the layers `i ≤ j`, `j ≥ 1`, such that the sites outside `I`
within `5 L^{j+1}` lattice steps of `I` lie in `W` and in the layer `j`, and let the plaquettes of
`U` within `10 L^j` lattice steps of `I` with no corner in `I` be at most `ε (a₀/a_j)²`.  Let `b'`
be rows of `𝔤^c` with `‖b'‖_∞ ≤ r/2` which vanish at the bonds of the layers with a site of `I` in
their blocks, and `b` rows with `‖b‖_∞ ≤ r/2` such that every bond `c` with `b(c) ≠ b'(c)` has the
distance of at least `ϱ(c)` from the plaquettes with a corner in `I`.  Then the action `A_I` of
the plaquettes with a corner in `I` satisfies

`|A_I(e^{ia₀φ(b)}U) - A_I(U)| ≤ C (ε ‖b'‖_∞ (a₀/a_j)⁴ |{x ∉ I : dist(x, I) ≤ 10 L^j}|
  + ‖b'‖_∞ ∑_c ‖b'(c)‖ + ∑_c e^{-δ₂ϱ(c)/2} ‖b(c) - b'(c)‖)`.

The numbers `δ, r > 0` and `C` depend on `L`, `G` and the numbers `Q` of `prop:comparison` only. -/
theorem DomainSeq.exists_norm_plaquetteActionOn_expMul_sub_le (hG : G.LieInput)
    {L : ℕ} (hL : 3 ≤ L) (Q : ComparisonConstants) :
    ∃ δ > 0, ∃ r > 0, r ≤ Q.ρ ∧ ∃ C ≥ 0, ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 2 ≤ e → 4 * S.L ≤ R * S.L ^ e →
      summationR1 S.L (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ W : Finset (Site S.size), D.toSeqDom.IsWide (S.toTorus W) →
      ∀ {r₀ : ℝ} (hr : G.IsLogRadius r₀) {ε₀ : ℝ} {V : Data G S} {U : SupportField G W},
      IsCritical hr D W hG ε₀ V U → 0 ≤ ε₀ → ε₀ ≤ δ →
      ∀ {Ω : Set (Tor (ellT S.L S.mT))} {V₀ : LBond D.toSeqDom → GLN}
        {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
        {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN},
      IsSupportedComparisonOn D.toSeqDom hG
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω V₀
        ((U.extend 1).toConfig.cast D.size_eq_N0) Q φ w →
      ∀ {j : ℕ}, 1 ≤ j → ∀ I : Finset (Site S.size),
      I ⊆ W → (∀ y ∈ I, D.toDomSeq.sc y ≤ j) →
      (∀ y ∈ siteNbhd I (5 * S.L ^ (j + 1)) \ I, y ∈ W ∧ D.toDomSeq.sc y = j) →
      ∀ {ε : ℝ}, 0 ≤ ε →
      PlaqBoundHS (U.extend 1).toConfig
        ((siteNbhd I (10 * S.L ^ j) \ I : Finset (Site S.size)) : Set (Site S.size))
        (ε * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) (r / 2),
      ∀ b' ∈ rowPolydiscC G (LBond D.toSeqDom) (r / 2),
      (∀ c : LBond D.toSeqDom, (∃ x ∈ I, x ∈ S.bondCells c.2.1 (c.1.2.2, D.lbondSite c)) →
        b' c = 0) →
      ∀ {ϱ : LBond D.toSeqDom → ℝ},
      (∀ p ∈ plaquettesIn W, ¬PlaqIn (I : Set (Site S.size))ᶜ p.2.1 p.2.2 p.1 →
        ∀ c, b c ≠ b' c →
          ϱ c ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq p.1) (D.lbondCentre c)) →
      ‖plaquetteActionOn W (meetWeight (I : Set (Site S.size)))
            (expMul (S.spacing 0 : ℂ) (Form1.cast D.size_eq_N0.symm (φ b)) (U.extend 1).toConfig) -
          plaquetteActionOn W (meetWeight (I : Set (Site S.size))) (U.extend 1).toConfig‖ ≤
        C * (ε * ‖b'‖ * (#(siteNbhd I (10 * S.L ^ j) \ I) * (S.spacing 0 / S.spacing j) ^ 4) +
          ‖b'‖ * ∑ c, ‖b' c‖ + ∑ c, Real.exp (-(Q.δ₂ * ϱ c / 2)) * ‖b c - b' c‖) := by
  classical
  obtain ⟨δ, hδ, r, hr, hrQ, C, hC, h⟩ :=
    RetainedVariational.exists_norm_plaquetteActionOn_meetWeight_sub_le hG
      G.isClosed_mats hL Q
  refine ⟨δ, hδ, r, hr, hrQ, C, hC, ?_⟩
  intro S e he R _ D hSL hm hRM hR W hWide r₀ hr₀ ε₀ V U hU hε₀ hεδ Ω V₀ φ w hφ j
    hj I hIW hIsc hI ε hε hPε
    b hb b' hb' hbI ϱ hϱ
  set hd := D.size_eq_N0 with hdd
  set W' := W.map (Site.castEquiv hd).toEmbedding with hW'
  have hW'c : (W' : Set (Site (SequenceAverages.N0 D.toSeqDom))) =
      Site.cast hd '' (W : Set (Site S.size)) := by
    rw [hW', coe_map]
    rfl
  have hinj : Function.Injective (Site.cast hd) := (Site.castEquiv hd).injective
  have ha0 := D.a0_toSeqDom
  have hsp := D.sp_toSeqDom
  -- the sites near the region
  have hnear : (collarSites D.toSeqDom j (Site.cast hd '' (I : Set (Site S.size))) 10 : Set _) =
      Site.cast hd '' ((siteNbhd I (10 * S.L ^ j) \ I : Finset (Site S.size)) : Set _) := by
    ext y
    obtain ⟨x, rfl⟩ := (Site.castEquiv hd).surjective y
    have h1 : x.cast hd ∈ nearSites D.toSeqDom j (Site.cast hd '' (I : Set _)) (10 : ℕ) ↔
        x ∈ siteNbhd I (10 * S.L ^ j) := by
      rw [mem_nearSites_natCast_iff, mem_siteNbhd, Set.exists_mem_image]
      exact exists_congr fun x ↦ and_congr Iff.rfl (by
        rw [Blocks.dinf_cast, Blocks.dinf_comm]
        rfl)
    rw [Site.castEquiv_apply, Site.cast_mem_image_cast, mem_coe, mem_collarSites, mem_coe,
      mem_sdiff, Site.cast_mem_image_cast, mem_coe]
    exact and_congr (by exact_mod_cast h1) Iff.rfl
  have hcard : #(collarSites D.toSeqDom j (Site.cast hd '' (I : Set (Site S.size))) 10) =
      #(siteNbhd I (10 * S.L ^ j) \ I) := by
    rw [← Set.ncard_coe_finset, hnear, Set.ncard_image_of_injective _ hinj,
      Set.ncard_coe_finset]
  have hcompl : (Site.cast hd '' (I : Set (Site S.size)))ᶜ =
      Site.cast hd '' (I : Set (Site S.size))ᶜ :=
    (Set.image_compl_eq (Site.castEquiv hd).bijective).symm
  have hval := SupportField.supportedConfigValue_toSupported D.toSeqDom hd U
  have key := h D.toSeqDom hSL hm hRM hR _ hWide W' ((D.ef_preimage_toTorus W).trans hW'c.symm)
  rw [hW'c] at key
  have key := key (U.toSupported D.toSeqDom hd) hU.supportedCriticalField
    (U.toSupported_mem D.toSeqDom hd) ε₀ hε₀ hεδ
    ((supportedRegularField_toSupported_iff hG ε₀ U hε₀).2
      hU.mem_constraintSet.1).supportedChartPlaquettes Ω V₀ φ w (hval.symm ▸ hφ) j
    (Site.cast hd '' (I : Set (Site S.size))) ?_ ε hε ?_ b hb b' hb' ?_ ϱ ?_
  · rw [hval, hcard, PairConcrete.aC, ha0, hsp, hW', plaquetteActionOn_meetWeight_expMul_cast,
      plaquetteActionOn_meetWeight_cast] at key
    exact key
  · refine hasLayerCollar_iff.2 ⟨hj, Set.image_mono (coe_subset.2 hIW), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (D.sc_toSeqDom_cast x).trans_le (hIsc x hx)
    · rintro _ ⟨x, hx, rfl⟩ y hyI hy
      obtain ⟨y, rfl⟩ := (Site.castEquiv hd).surjective y
      rw [Site.castEquiv_apply] at hy hyI ⊢
      rw [Blocks.dinf_cast, Blocks.dinf_comm] at hy
      have := hI y (mem_sdiff.2 ⟨mem_siteNbhd.2 ⟨x, hx, hy⟩,
        fun h ↦ hyI (Set.mem_image_of_mem _ h)⟩)
      exact ⟨(Site.cast_mem_image_cast ..).2 this.1, (D.sc_toSeqDom_cast y).trans this.2⟩
  · rw [hval, hnear, ← GField.toConfig_cast, plaqBoundHS_cast_iff, Set.preimage_image_eq _ (Site.cast_injective hd), ha0, hsp]
    exact hPε
  · rintro c ⟨_, ⟨x, hx, rfl⟩, hxc⟩
    refine hbI c ⟨x, hx, ?_⟩
    simpa only [Site.cast_symm_cast] using DomainSeq.mem_bondCells_of_mem_blocks hxc
  · rintro ⟨y, μν⟩ hp hpI c hc
    obtain ⟨x, rfl⟩ := (Site.castEquiv hd).surjective y
    rw [Site.castEquiv_apply] at hp hpI ⊢
    obtain ⟨hμν, hp⟩ := mem_plaquettesIn.1 hp
    rw [← plaqIn_coe_iff, hW'c, plaqIn_image_cast, plaqIn_coe_iff] at hp
    rw [hcompl, plaqIn_image_cast] at hpI
    rw [D.bc_toSeqDom_cast, D.initialFine_eq_cast_levelEmbedding]
    exact hϱ (x, μν) (mem_plaquettesIn.2 ⟨hμν, hp⟩) hpI c hc

/-- **Step A at one stage** (Core, `prop:wilson-local-complex`, Step A, with `prop:comparison`(ii),
(iii) and `lem:critical`(ii)): there are numbers `δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`, depending on
the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only, with the following
property.  Let `D`, `W`, `a₁ ≤ a ≤ c₀`, `2t + 9s ≤ a₁`, the regular centre `Z`, the data `V'` and
its minimiser `U'` be as in `exists_comparisonFamily`.  Let `I ⊆ W` be a set of sites of the layers
`i ≤ j`, `j ≥ 1`, such that the sites outside `I` within `5 L^{j+1}` lattice steps of `I` lie in `W`
and in the layer `j`, and let the plaquettes of `U'` within `10 L^j` lattice steps of `I` with no
corner in `I` be at most `ε (a₀/a_j)²`.  Let `b'` be rows of `𝔤^c` with `‖b'‖_∞ ≤ s` which vanish at
the bonds of the layers with a site of `I` in their blocks, and `b` rows with `‖b‖_∞ ≤ s` such that
every bond `c` with `b(c) ≠ b'(c)` has the distance of at least `d(c)` from the plaquettes with a
corner in `I`.  Then the action `A_I` of the plaquettes with a corner in `I` satisfies

`|A_I(U^{ax}(e^{ib}V')) - A_I(U')| ≤ C (ε ‖b'‖_∞ (a₀/a_j)⁴ |{x ∉ I : dist(x, I) ≤ 10 L^j}|
  + ‖b'‖_∞ ∑_c ‖b'(c)‖ + ∑_c e^{-δd(c)} ‖b(c) - b'(c)‖)`.

The plaquettes of `U'` with a corner in `I` enter through the constant `a` only. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_meetWeight_sub_le
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ δ C ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ t s : ℝ⦄, a ≤ c₀ →
      a₁ ≤ a → 0 ≤ t → 0 ≤ s → 2 * t + 9 * s ≤ a₁ → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∀ ⦃V' : Data G S⦄, IsRegularData hr D W.sites V' a →
      (∀ c, ‖((V'.toLayer D c * (Z.data.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ t) →
      ∀ {U' : SupportField G W.sites},
      U' = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' →
      ∀ {j : ℕ}, 1 ≤ j → ∀ I : Finset (Site S.size),
      I ⊆ W.sites → (∀ y ∈ I, D.toDomSeq.sc y ≤ j) →
      (∀ y ∈ siteNbhd I (5 * S.L ^ (j + 1)) \ I, y ∈ W.sites ∧ D.toDomSeq.sc y = j) →
      ∀ {ε : ℝ}, 0 ≤ ε → PlaqBoundHS (U'.extend 1).toConfig
        ((siteNbhd I (10 * S.L ^ j) \ I : Finset (Site S.size)) : Set (Site S.size))
        (ε * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ b' ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      (∀ c : LBond D.toSeqDom, (∃ x ∈ I, x ∈ S.bondCells c.2.1 (c.1.2.2, D.lbondSite c)) →
        b' c = 0) →
      ∀ {d : LBond D.toSeqDom → ℝ}, (∀ p ∈ plaquettesIn W.sites,
        ¬PlaqIn (I : Set (Site S.size))ᶜ p.2.1 p.2.2 p.1 → ∀ c, b c ≠ b' c →
          d c ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq p.1) (D.lbondCentre c)) →
      ‖plaquetteActionOn W.sites (meetWeight (I : Set (Site S.size)))
            (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (V'.toLayer D) b)) -
          plaquetteActionOn W.sites (meetWeight (I : Set (Site S.size))) (U'.extend 1).toConfig‖ ≤
        C * (ε * ‖b'‖ * (#(siteNbhd I (10 * S.L ^ j) \ I) * (S.spacing 0 / S.spacing j) ^ 4) +
          ‖b'‖ * ∑ c, ‖b' c‖ + ∑ c, Real.exp (-(δ * d c)) * ‖b c - b' c‖) := by
  obtain ⟨Q, ϱ, c₀, hc₀, -, hfam⟩ := hK.exists_comparisonFamily Kd
  have hB₃ := K.B₃_pos
  by_cases hL : 3 ≤ L
  swap
  · exact ⟨1, 0, 0, 1, one_pos, le_rfl, one_pos, fun S _ _ _ _ _ hD ↦
      absurd (hD.L_eq ▸ S.three_le_L) hL⟩
  obtain ⟨δ, hδ, ρ, hρ, -, C, hC, h⟩ :=
    DomainSeq.exists_norm_plaquetteActionOn_expMul_sub_le hG hL Q
  refine ⟨Q.δ₂ / 2, C, max ϱ (summationR1 L (1 / 2) Q.δ₂),
    min (min c₀ K.a₁v) (min (ρ / 2) (δ / K.B₃)), half_pos Q.δ₂_pos, hC,
    lt_min (lt_min hc₀ K.a₁v_pos) (by positivity), ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ t s hac ha₁a ht hs hts Z hZ hZa hrad hbd V' hV' hdev U' hU' j
    hj I hIW hIsc hI ε hε hPε b hb b' hb' hbI d hbd'
  obtain rfl := hD.L_eq
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ : (a ≤ c₀ ∧ a ≤ K.a₁v) ∧ a ≤ ρ / 2 ∧ a ≤ δ / K.B₃ := by
    simpa only [le_min_iff] using hac
  have ha : 0 ≤ a := by linarith
  have hM := hK.minimiserHyp hD W
  have hcrit := hM.isCritical_axialMinimiser_of_le (TransportRule.mean S hr hG) ha h₂ hV' le_rfl
  obtain ⟨Ω, φ, w, hφ, hmove⟩ := hfam hD ((le_max_left _ _).trans hϱ) W h₁ ha₁a ht hs hts hZ hZa
    hrad hbd hV' hdev
  rw [← hU'] at hcrit hφ hmove
  have hsr : s ≤ ρ / 2 := by linarith
  have key := h D rfl (K.two_le_eM₁.trans hD.eM₁_le) hM.four_mul_L_le
    ((le_max_right _ _).trans hϱ) W.sites
    (W.isWide (by have := K.twentyOne_mul_le_R₂; have := S.L_pos; omega)) hr hcrit
    (by positivity) ((le_div_iff₀' hB₃).1 h₄) hφ hj I hIW hIsc hI hε hPε b
    (rowPolydiscC_mono hsr hb) b' (rowPolydiscC_mono hsr hb') hbI hbd'
  rw [RetainedSmallField.SignedPerm.expMul_eq_moveC,
    ← plaquetteActionOn_eq_of_eqOnBondsIn_gauge (hmove b hb).eq_gauge_moveC] at key
  exact key.trans_eq (by simp only [mul_div_right_comm])

end CoreLean.WilsonLoop
