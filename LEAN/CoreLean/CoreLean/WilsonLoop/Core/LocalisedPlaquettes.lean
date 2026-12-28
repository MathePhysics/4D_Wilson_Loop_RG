module

public import CoreLean.WilsonLoop.Core.ComparisonPlaquettes
public import CoreLean.WilsonLoop.Core.LayerDistance
public import CoreLean.WilsonLoop.Core.LocalisedComparison

/-!
# The plaquettes of two critical fields of nested sequences

Core, `lem:step-plaquettes`, for the comparison of the background of a label with that of its step: two critical fields in the axial gauge, of a sequence and of a sequence with smaller domains on a smaller
support, whose averages differ by at most `β` on the layers, at bonds in the last domain `Ω_n` only. The plaquettes of the two fields with the lowest layer `l` differ in size by at most
`C L^{-16 max(n-l-1,0)} β (a₀/a_l)²`: every layer between contributes its separation to the weighted distance. It is `exists_comparison_plaquettes` in the setting of `exists_comparison_fieldAverage`.

## Main statements

* `DomainSeq.exists_comparison_plaqDev`, `DomainSeq.exists_comparison_plaqDev_of_dinf`; both from `DomainSeq.exists_comparison_plaqDev_of_dF`.

## References

* Core `lem:step-plaquettes`, `lem:two-minimisers`, `prop:comparison`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SeqDom SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational Blocks

/-- The holonomy of a plaquette on a transported lattice. -/
theorem hs_plaq_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    hs (((CoreLean.plaq (U.cast e) μ ν (x.cast e) : GLN) : Mat) - 1) = hs (((CoreLean.plaq U μ ν x : GLN) : Mat) - 1) := by
  subst e
  rfl

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The plaquettes of two critical fields in the axial gauge**, with the weighted distance `d + 2` of the bonds at which the averages differ from the plaquette (Core, `lem:two-minimisers`(ii)). -/
theorem exists_comparison_plaqDev_of_dF [ConnectedSpace G.carrier] (hG : G.LieInput) (hr : G.IsLogRadius r) (L mMin : ℕ) :
    ∃ (m₁ R₂ Q : ℕ) (a₀ β₀ δ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 2 * L ≤ R₂ ∧ 0 < a₀ ∧ 0 < β₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {S : Scales}, S.L = L → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] (D' : DomainSeq S e' he' R'),
      ∀ hme : m₁ ≤ e', Q ≤ e' → R₂ ≤ R' * S.L ^ (e' - m₁) → 2 * S.L ≤ R * S.L ^ e → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {W : Finset (Site S.size)}, SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
    ∀ {hm₁ : m₁ ≤ S.mT + S.k} (W' : D'.Support m₁ hm₁ (R₂ + 1)), W'.sites ⊆ W →
    ∀ {ε₀ : ℝ} {V V' : Data G S} {U : SupportField G W} {U' : SupportField G W'.sites},
      IsCritical hr D W hG ε₀ V U → U ∈ regularFields D W hG a₀ → D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V U →
      IsCritical hr D' W'.sites hG ε₀ V' U' → U' ∈ regularFields D' W'.sites hG a₀ → D'.IsAxialGaugeOn W'.sites (TransportRule.mean S hr hG) hr V' U' →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) →
    ∀ (μ ν : Fin 4) (x : Site S.size) (l : ℕ), l ≤ S.k → plaqCorners x μ ν ⊆ W'.sites ∩ D'.Ω l → ∀ d : ℝ, 0 ≤ d →
      (0 < d → ∀ w ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        fieldAverage S hr i hi (U.extend V.background) b.1 b.2 ≠ V' i b.1 b.2 →
          d + 2 ≤ (D'.reblock m₁ hme).toSeqDom.dF (w.cast (D'.reblock m₁ hme).size_eq_N0) (((S.cells i hi).centre b.2).cast (D'.reblock m₁ hme).size_eq_N0)) →
      |hs (((CoreLean.plaq (U'.extend V'.background).toConfig μ ν x : GLN) : Mat) - 1) - hs (((CoreLean.plaq (U.extend V.background).toConfig μ ν x : GLN) : Mat) - 1)| ≤
        C * (Real.exp (-(δ / 2) * d) * β) * (S.spacing 0 / S.spacing l) ^ 2 := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨max mMin 2, 2 * L, 0, 1, 1, 1, 1, le_max_left _ _, le_max_right _ _, le_rfl, one_pos, one_pos, one_pos, one_pos,
      fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  have hconn : IsConnected (G.carrier : Set GLN) := G.isConnected_carrier
  obtain ⟨m₁, R₁, R₂, a₀, εMax, -, rB, δ, ϱ, C, hm₁, hm₂, hR₁, hR₂, ha₀, hεMax, -, hrB, hδ, hC, H⟩ :=
    exists_comparison_plaquettes (SeqDom.torus L hLo hL3) hG G.isClosed_mats hconn mMin
  obtain ⟨c, hc, hReg⟩ := RetainedVariational.supported_regular_data_of_plaq G G.isClosed_mats ((L - 1) / 2) (by omega)
  have hLp : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast hLo.pos
                                         positivity
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  refine ⟨m₁, R₂, ⌈ϱ⌉₊, min (min a₀ (regAvgSmallConst G r L)) (min (c / L ^ 2) (εMax / (2 * L ^ 2))), min (r / 1) (rB / 2), δ, 2 * C, hm₁, hm₂, ?_,
    lt_min (lt_min ha₀ hrg) (by positivity), lt_min (by have := hr.pos; positivity) (by positivity), hδ, by positivity, ?_⟩
  · have h1 : L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    have h2 : L * 2 ≤ L * (20 + 5 * R₁) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro S hSL hLarge e he R _ D e' he' R' _ D' hme hQe hRR hRM hΩ W hW hm₁k W' hW'W ε₀ V V' U U' hcU hUr hUax hcU' hUr' hUax' β hβ hββ hdiff
    μ ν x l hl hx d hd hdist
  subst hSL
  set a : ℝ := min (min a₀ (regAvgSmallConst G r S.L)) (min (c / S.L ^ 2) (εMax / (2 * S.L ^ 2))) with ha
  have ha0 : 0 < a := lt_min (lt_min ha₀ hrg) (by positivity)
  have haA : a ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hac : a ≤ regAvgSmallConst G r S.L := (min_le_left _ _).trans (min_le_right _ _)
  have haL : (S.L : ℝ) ^ 2 * a ≤ c := by
    have := (le_div_iff₀ hLp).1 ((min_le_right _ _).trans (min_le_left _ _) : a ≤ c / S.L ^ 2)
    rwa [mul_comm]
  have haε : 2 * ((S.L : ℝ) ^ 2 * a) ≤ εMax := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * S.L ^ 2)).1 ((min_le_right _ _).trans (min_le_right _ _) : a ≤ εMax / (2 * S.L ^ 2))
    linarith only [this]
  -- the reblocked sequence
  set D'' := D'.reblock m₁ hme with hD''
  have hR2 : 2 * S.L ≤ R₂ := by
    have h1 : S.L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    have h2 : S.L * 2 ≤ S.L * (20 + 5 * R₁) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hRM'' : 2 * S.L ≤ R' * S.L ^ (e' - m₁) * S.L ^ m₁ := (hR2.trans hRR).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hRM' : 2 * S.L ≤ R' * S.L ^ e' := hRM''.trans_eq (DomainSeq.reblock_mul_pow S hme R')
  have hcol' : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (W'.sites : Set (Site S.size))) :=
    W'.supportCollar (by
      have h1 : 1 ≤ S.L ^ m₁ := pow_pos S.L_pos _
      have h2 : 2 ≤ R₂ + 1 := by have := S.L_pos; omega
      exact h2.trans (Nat.le_mul_of_pos_right _ h1))
  have hcol'' : SupportCollar D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) := hcol'
  have hbl : ∀ {i} (hi : i ≤ S.k) (b' : Fin 4 × Site (S.cellNum i)), b' ∈ D'.layerBonds i hi → (S.cells i hi).centre b'.2 ∈ W'.sites →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'.sites → S.bondCells hi b' ⊆ W'.sites := fun hi b' h1 h2 h3 =>
    containsLayerBlocks_of_supportCollar hRM' hcol' _ hi b' h1 h2 h3
  -- the averages of the first field at the layers of the second sequence
  set U₁ : Config N (SequenceAverages.N0 D''.toSeqDom) := (U.extend 1).toConfig.cast D''.size_eq_N0 with hU₁
  obtain ⟨B, hBlie, hBnorm, hBd, hB0⟩ := exists_layerData_exponent hr hG (D := D) (D' := D'') hRM'' hcol'' hΩ hW'W ha0.le hac hUr.1 V.background V' hβ
    (hββ.trans ((min_le_left _ _).trans_eq (div_one r))) hdiff
  have hBr : ‖B‖ ≤ rB := hBnorm.trans (by have := hββ.trans (min_le_right _ _); linarith only [this])
  -- the comparison on the torus
  have hWW : D''.toSeqDom.ef ⁻¹' S.toTorus W'.sites = Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)) := D''.ef_preimage_toTorus W'.sites
  have hϱ : ϱ ≤ ((D''.toSeqDom.R * D''.toSeqDom.L ^ D''.toSeqDom.mM : ℕ) : ℝ) := by
    refine (Nat.le_ceil ϱ).trans (Nat.cast_le.2 ?_)
    show ⌈ϱ⌉₊ ≤ R' * S.L ^ (e' - m₁) * S.L ^ m₁
    rw [DomainSeq.reblock_mul_pow S hme R']
    exact (hQe.trans (Nat.lt_pow_self S.one_lt_L).le).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R')))
  have hsM : sp S.L S.k m₁ = WalkLocal.sM D''.toSeqDom 0 := by
    have h1 := natCast_pow_mul_sp S.L S.k m₁ 0
    rw [add_zero] at h1
    exact h1.symm
  have H₁ := H D.toSeqDom D''.toSeqDom rfl rfl rfl rfl rfl hRR hLarge hϱ (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (S.toTorus W'.sites)
    ((W'.reblock hme).retainedSupportWideCollar (Nat.lt_succ_self R₂)) hW hRM (hsM ▸ Scales.exists_toTorus_eq_biUnion_cell _ W'.isUnion) (U.toSupported D.toSeqDom D.size_eq_N0)
    (retained_supported_regularField_mono hG _ _ _ haA ((supportedRegularField_toSupported_iff hG a U ha0.le).2 hUr)) hcU.2
  dsimp only at H₁
  rw [hWW] at H₁
  have hscv : supportedConfigValue D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.toSupported D.toSeqDom D.size_eq_N0) = U₁ :=
    SupportField.supportedConfigValue_toSupported D.toSeqDom D.size_eq_N0 U
  have hU₁G : LatticeKappa.IsGField G U₁ := by
    rw [hU₁, ← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hef : ∀ w : Site S.size, D''.toSeqDom.ef (w.cast D''.size_eq_N0) = S.emb w := fun w => by rw [D''.ef_eq_emb, Site.cast_symm_cast]
  have hdataReg : SupportedRegularData D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) (layerData D''.toSeqDom U₁) (2 * ((S.L : ℝ) ^ 2 * a)) := by
    exact hReg D''.toSeqDom rfl _ hcol'' hRM'' U₁ hU₁G a ha0.le haL (hs_plaq_extend_cast_le hG (D := D) (D' := D'') hΩ hW'W ha0.le hUr.1)
  have hX : supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) (U'.toSupported D''.toSeqDom D''.size_eq_N0) =
      (U'.extend 1).toConfig.cast D''.size_eq_N0 := SupportField.supportedConfigValue_toSupported D''.toSeqDom D''.size_eq_N0 U'
  have hfib := (toSupported_mem_supported_iff (D := D'') hr hRM'' hcol'' hG ha0.le hac U').2 ⟨hUr', hcU'.1.2⟩
  -- the axial gauge
  have hΩ1 : D.Ω 1 ⊆ W := fun y hy => supportCollar_iff.1 hW y y hy (by rw [dinf_self]; exact Nat.zero_le _)
  have hΩ1' : D'.Ω 1 ⊆ W'.sites := W'.Ω_one_subset
  have hax₁ : D''.IsAxialGauge (TransportRule.mean S hr hG) hr (U.extend 1) := by
    have h1 : D.IsAxialGauge (TransportRule.mean S hr hG) hr (U.extend 1) :=
      (isAxialGauge_congr hΩ1 fun _ hb => SupportField.extend_congr _ _ U hb).1 hUax
    intro x l hl
    refine h1 x l (hl.trans_le ?_)
    exact (D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2 (hΩ _ (Finset.mem_sdiff.1 (D''.mem_sdiff_sc x)).1))
  have hax₂ : D''.IsAxialGauge (TransportRule.mean S hr hG) hr (U'.extend 1) :=
    (isAxialGauge_congr (D := D'') hΩ1' fun _ hb => SupportField.extend_congr _ _ U' hb).1 hUax'
  have hch₁ : D''.MeanChains hr (U.extend 1) := meanChains_of_hasSmallPlaquettes ha0.le hac fun i h1 hik =>
    (HasSmallPlaquettes.of_mem_regularFields hG ha0.le hUr 1 hik ((D.Ω_anti h1).trans hΩ1)).of_Ω_subset (hΩ i)
  have hch₂ : D''.MeanChains hr (U'.extend 1) := meanChains_of_hasSmallPlaquettes ha0.le hac fun i h1 hik =>
    HasSmallPlaquettes.of_mem_regularFields (D := D'') hG ha0.le hUr' 1 hik ((D''.Ω_anti h1).trans hΩ1')
  have haxial : InAxialGauge D''.toSeqDom .mean U₁ (supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)))
      (U'.toSupported D''.toSeqDom D''.size_eq_N0)) := by
    rw [hX]
    exact inAxialGauge_of_axialOnBlock _ _ _ (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₁ hch₁)
      (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₂ hch₂)
  have H₂ := H₁ (fun j x hx => by
      obtain ⟨w, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      have h1 : S.emb w ∈ D''.toSeqDom.Ω j := (hef w) ▸ hx
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact D.emb_mem_toSeqDom_Ω.2 (hΩ j (D''.emb_mem_toSeqDom_Ω.1 h1)))
    (fun x hx => Set.image_mono (Finset.coe_subset.2 hW'W) hx) (2 * ((S.L : ℝ) ^ 2 * a)) (by positivity) haε (by exact hscv ▸ hdataReg) B hBlie hBr
    (U'.toSupported D''.toSeqDom D''.size_eq_N0) (fun c hc => (hfib.1 c hc).trans (by
      refine (hBd c hc).symm.trans ?_
      rw [← hU₁, ← hscv]
      rfl)) (retained_supported_regularField_mono hG _ _ _ haA hfib.2) hcU'.2 (by exact hscv ▸ haxial)
  -- the plaquette
  have hxW : plaqCorners x μ ν ⊆ W'.sites := hx.trans Finset.inter_subset_left
  have h3 : SequenceAverages.a0 D''.toSeqDom / sp D''.toSeqDom.L D''.toSeqDom.k l = S.spacing 0 / S.spacing l := by
    show eta S.L S.k / sp S.L S.k l = _
    rw [S.eta_eq_spacing_zero, S.sp_eq_spacing]
  have hmem : ∀ z ∈ plaqCorners x μ ν, z.cast D''.size_eq_N0 ∈ Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)) ∩ D''.toSeqDom.toDomSeq.Ω l := fun z hz =>
    ⟨Site.cast_mem_image_cast.2 (hxW hz), by
      show D''.toSeqDom.ef (z.cast D''.size_eq_N0) ∈ D''.toSeqDom.Ω l
      rw [hef]
      exact D''.emb_mem_toSeqDom_Ω.2 (Finset.mem_inter.1 (hx hz)).2⟩
  obtain ⟨c1, c2, c3, c4⟩ := plaqCorners_subset_iff.1 (Finset.Subset.refl (plaqCorners x μ ν))
  have hP : LatticePaths.PlaqIn (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)) ∩ D''.toSeqDom.toDomSeq.Ω l) μ ν (x.cast D''.size_eq_N0) := by
    refine ⟨hmem _ c1, ?_, ?_, ?_⟩
    · rw [← Site.cast_add_unit]; exact hmem _ c2
    · rw [← Site.cast_add_unit]; exact hmem _ c3
    · rw [← Site.cast_add_unit, ← Site.cast_add_unit]; exact hmem _ c4
  have H₃ := H₂ μ ν (x.cast D''.size_eq_N0) l hl hP d hd (fun z hz c hc => by
      obtain ⟨w, hw, rfl⟩ : ∃ w ∈ plaqCorners x μ ν, z = w.cast D''.size_eq_N0 := by
        rcases hz with h | h | h
        · exact ⟨_, c1, h⟩
        · exact ⟨_, c2, h.trans (Site.cast_add_unit _ _ _).symm⟩
        · exact ⟨_, c3, h.trans (Site.cast_add_unit _ _ _).symm⟩
      obtain rfl | hd0 := hd.eq_or_lt
      · exact D''.toSeqDom.dF_nonneg _ _
      obtain ⟨i, hi, b', hb', h1, h2, h3, h4⟩ := hB0 c hc
      have h6 : BlockFormDirichlet.LayerBump.initialFine D''.toSeqDom c = ((S.cells i hi).centre b'.2).cast D''.size_eq_N0 :=
        emb_injective D''.toSeqDom.Lpos (SequenceAverages.N0_eq D''.toSeqDom) ((BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (h4.symm.trans (hef _).symm))
      have h5 := hdist hd0 w hw i hi b' hb' h1 h2 h3
      have h10 := D''.toSeqDom.dF_triangle (w.cast D''.size_eq_N0) (SmallFieldBlocks.bc D''.toSeqDom.toDomSeq (w.cast D''.size_eq_N0))
        (((S.cells i hi).centre b'.2).cast D''.size_eq_N0)
      have h11 := SFBounds.dF_bc_le D''.toSeqDom (w.cast D''.size_eq_N0)
      rw [h6]
      linarith only [h5, h10, h11])
  rw [h3, hX] at H₃
  have e1 : hs (((CoreLean.plaq (U'.extend V'.background).toConfig μ ν x : GLN) : Mat) - 1) = hs (((CoreLean.plaq ((U'.extend 1).toConfig.cast D''.size_eq_N0) μ ν (x.cast D''.size_eq_N0) : GLN) : Mat) - 1) := by
    rw [hs_plaq_cast, plaq_congr_of_bondsIn (SupportField.eqOnBondsIn_extend V'.background 1 U') hxW]
  have e2 : hs (((CoreLean.plaq (U.extend V.background).toConfig μ ν x : GLN) : Mat) - 1) = hs (((CoreLean.plaq ((U.extend 1).toConfig.cast D''.size_eq_N0) μ ν (x.cast D''.size_eq_N0) : GLN) : Mat) - 1) := by
    rw [hs_plaq_cast, plaq_congr_of_bondsIn (SupportField.eqOnBondsIn_extend V.background 1 U) (hxW.trans hW'W)]
  rw [e1, e2, ← hU₁, ← hscv]
  have h1 : C * (Real.exp (-(δ / 2) * d) * ‖B‖) ≤ C * (Real.exp (-(δ / 2) * d) * (2 * β)) := by gcongr
  have h5 : C * (Real.exp (-(δ / 2) * d) * ‖B‖) * (S.spacing 0 / S.spacing l) ^ 2 ≤ 2 * C * (Real.exp (-(δ / 2) * d) * β) * (S.spacing 0 / S.spacing l) ^ 2 :=
    mul_le_mul_of_nonneg_right (h1.trans (le_of_eq (by ring))) (sq_nonneg _)
  exact abs_sub_le_iff.2 ⟨by linarith only [H₃.1, h5], by linarith only [H₃.2, h5]⟩

/-- **The plaquettes of two critical fields in the axial gauge** (Core, `lem:step-plaquettes`): see the head of the file. -/
theorem exists_comparison_plaqDev [ConnectedSpace G.carrier] (hG : G.LieInput) (hr : G.IsLogRadius r) (L mMin : ℕ) :
    ∃ (m₁ R₂ Q : ℕ) (a₀ β₀ δ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 2 * L ≤ R₂ ∧ 0 < a₀ ∧ 0 < β₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {S : Scales}, S.L = L → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] (D' : DomainSeq S e' he' R'),
      m₁ ≤ e' → Q ≤ e' → R₂ ≤ R' * S.L ^ (e' - m₁) → 2 * S.L ≤ R * S.L ^ e → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {W : Finset (Site S.size)}, SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
    ∀ {hm₁ : m₁ ≤ S.mT + S.k} (W' : D'.Support m₁ hm₁ (R₂ + 1)), W'.sites ⊆ W →
    ∀ {ε₀ : ℝ} {V V' : Data G S} {U : SupportField G W} {U' : SupportField G W'.sites},
      IsCritical hr D W hG ε₀ V U → U ∈ regularFields D W hG a₀ → D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V U →
      IsCritical hr D' W'.sites hG ε₀ V' U' → U' ∈ regularFields D' W'.sites hG a₀ → D'.IsAxialGaugeOn W'.sites (TransportRule.mean S hr hG) hr V' U' →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) →
    ∀ {n : ℕ}, n ≤ S.k → D'.Ω (n + 1) = ∅ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        fieldAverage S hr i hi (U.extend V.background) b.1 b.2 ≠ V' i b.1 b.2 → (S.cells i hi).centre b.2 ∈ D'.Ω n) →
    ∀ (μ ν : Fin 4) (x : Site S.size) (l : ℕ), l ≤ n → plaqCorners x μ ν ⊆ W'.sites ∩ D'.Ω l → ¬ plaqCorners x μ ν ⊆ D'.Ω (l + 1) →
      |hs (((CoreLean.plaq (U'.extend V'.background).toConfig μ ν x : GLN) : Mat) - 1) - hs (((CoreLean.plaq (U.extend V.background).toConfig μ ν x : GLN) : Mat) - 1)| ≤
        C * ((((S.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * β) * (S.spacing 0 / S.spacing l) ^ 2 := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, hm₂, hR₂, ha₀, hβ₀, hδ, hC, H⟩ := exists_comparison_plaqDev_of_dF (N := N) hG hr L mMin
  refine ⟨m₁, R₂, max Q ⌈32 / δ * Real.log L + 18⌉₊, a₀, β₀, δ, C, hm₁, hm₂, hR₂, ha₀, hβ₀, hδ, hC, ?_⟩
  intro S hSL hLarge e he R _ D e' he' R' _ D' hme hQe hRR hRM hΩ W hW hm₁k W' hW'W ε₀ V V' U U' hcU hUr hUax hcU' hUr' hUax' β hβ hββ hdiff
    n hn hJ hdist μ ν x l hl hx hxl
  subst hSL
  set D'' := D'.reblock m₁ hme with hD''
  have hef : ∀ w : Site S.size, D''.toSeqDom.ef (w.cast D''.size_eq_N0) = S.emb w := fun w => by rw [D''.ef_eq_emb, Site.cast_symm_cast]
  -- the distance through the layers
  have hL1 : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  have hlog : 0 < Real.log S.L := Real.log_pos hL1
  set m := n - l - 1 with hm
  set d : ℝ := 32 / δ * Real.log S.L * m with hdef
  have hd : 0 ≤ d := by positivity
  have hRMe : D''.toSeqDom.R * D''.toSeqDom.L ^ D''.toSeqDom.mM = R' * S.L ^ e' := DomainSeq.reblock_mul_pow S hme R'
  have hRMd : 32 / δ * Real.log S.L + 18 ≤ ((D''.toSeqDom.R * D''.toSeqDom.L ^ D''.toSeqDom.mM : ℕ) : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    rw [hRMe]
    exact (((le_max_right _ _).trans hQe).trans (Nat.lt_pow_self S.one_lt_L).le).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R')))
  have hRM5 : (5 : ℝ) * D''.toSeqDom.L ≤ ((D''.toSeqDom.R * D''.toSeqDom.L ^ D''.toSeqDom.mM : ℕ) : ℝ) := by
    have h1 : 5 * S.L ≤ R' * S.L ^ (e' - m₁) * S.L ^ m₁ := by
      have h2 : 3 ^ 2 ≤ S.L ^ m₁ := (Nat.pow_le_pow_left S.three_le_L 2).trans (Nat.pow_le_pow_right S.L_pos hm₂)
      calc 5 * S.L ≤ 2 * S.L * 3 ^ 2 := by omega
        _ ≤ _ := Nat.mul_le_mul (hR₂.trans hRR) h2
    exact_mod_cast h1
  obtain ⟨z₀, hz₀, hz₀l⟩ := Finset.not_subset.1 hxl
  have hsc : D''.toSeqDom.toDomSeq.sc (z₀.cast D''.size_eq_N0) ≤ l := by
    by_contra hlt
    have h1 : D''.toSeqDom.ef (z₀.cast D''.size_eq_N0) ∈ D''.toSeqDom.Ω (l + 1) := (D''.toSeqDom.toDomSeq.mem_iff _ (l + 1)).2 (by omega)
    rw [hef] at h1
    exact hz₀l (D''.emb_mem_toSeqDom_Ω.1 h1)
  have hcor : ∀ z ∈ plaqCorners x μ ν, dinf x z ≤ 2 := fun z hz => by
    simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [dinf_self]; exact Nat.zero_le _
    · rw [dinf_comm]; exact (dinf_add_unit x μ).trans (by norm_num)
    · rw [dinf_comm]; exact (dinf_add_unit x ν).trans (by norm_num)
    · rw [dinf_comm]; exact (dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (dinf_add_unit _ ν) (dinf_add_unit _ μ))
  have hnear : ∀ z ∈ plaqCorners x μ ν, D''.toSeqDom.dF (z₀.cast D''.size_eq_N0) (z.cast D''.size_eq_N0) ≤ 16 := fun z hz => by
    have h1 : dinf (z₀.cast D''.size_eq_N0) (z.cast D''.size_eq_N0) ≤ 4 := by
      rw [dinf_cast]
      refine (dinf_triangle z₀ x z).trans (Nat.add_le_add ?_ (hcor z hz))
      rw [dinf_comm]; exact hcor z₀ hz₀
    have h2 : (1 : ℝ) ≤ (D''.toSeqDom.L : ℝ) := hL1.le
    have h3 := D''.toSeqDom.dF_le_near (c := 5) hRM5 (z₀.cast D''.size_eq_N0) (z.cast D''.size_eq_N0) (by
      have h4 : (dinf (z₀.cast D''.size_eq_N0) (z.cast D''.size_eq_N0) : ℝ) ≤ 4 := by exact_mod_cast h1
      have h5 := one_le_pow₀ (n := D''.toSeqDom.toDomSeq.sc (z₀.cast D''.size_eq_N0)) h2
      linarith only [h4, h5])
    refine h3.trans ((div_le_self (Nat.cast_nonneg _) (one_le_pow₀ h2)).trans ?_)
    have h6 : d1 (z₀.cast D''.size_eq_N0) (z.cast D''.size_eq_N0) ≤ 16 := by
      refine (Finset.sum_le_card_nsmul _ _ 4 fun ν _ => (cd_le_dinf _ _ ν).trans h1).trans ?_
      simp
    exact_mod_cast h6
  have hJ' : D''.toSeqDom.Ω (n + 1) = ∅ := (congrArg S.toTorus hJ).trans S.toTorus_empty
  have H₃ := H rfl hLarge D D' hme ((le_max_left _ _).trans hQe) hRR hRM hΩ hW W' hW'W hcU hUr hUax hcU' hUr' hUax' hβ hββ hdiff μ ν x l (hl.trans hn) hx d hd (fun hd0 w hw i hi b' hb' h1 h2 h3 => by
      have h0 : 0 < m := by
        by_contra h
        rw [hdef, Nat.eq_zero_of_not_pos h, Nat.cast_zero, mul_zero] at hd0
        exact lt_irrefl _ hd0
      have h5 := D''.toSeqDom.dF_ge_ball_add_layers hJ' hn (y := z₀.cast D''.size_eq_N0) (z := ((S.cells i hi).centre b'.2).cast D''.size_eq_N0) (r := 0)
        (fun w hw => absurd hw (by rw [Nat.cast_zero, zero_mul]; exact dist_nonneg.not_gt))
        (by rw [hef]; exact D''.emb_mem_toSeqDom_Ω.2 (hdist i hi b' hb' h1 h2 h3)) (Nat.zero_le _)
      rw [Nat.cast_zero, zero_div, zero_add] at h5
      have h7 : (m : ℝ) ≤ ((n - D''.toSeqDom.toDomSeq.sc (z₀.cast D''.size_eq_N0) - 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      have h8 : (32 / δ * Real.log S.L + 18) * m ≤ D''.toSeqDom.dF (z₀.cast D''.size_eq_N0) (((S.cells i hi).centre b'.2).cast D''.size_eq_N0) :=
        (mul_le_mul hRMd h7 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h5
      have h9 := D''.toSeqDom.dF_triangle (z₀.cast D''.size_eq_N0) (w.cast D''.size_eq_N0) (((S.cells i hi).centre b'.2).cast D''.size_eq_N0)
      have h12 := hnear w hw
      have h13 : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have h14 : (32 / δ * Real.log S.L + 18) * m = d + 18 * m := by rw [hdef]; ring
      linarith only [h8, h9, h12, h13, h14])
  have h2 : Real.exp (-(δ / 2) * d) = (((S.L : ℝ) ^ 16) ^ m)⁻¹ := by
    have h4 : -(δ / 2) * d = -((m : ℝ) * ((16 : ℕ) * Real.log S.L)) := by rw [hdef]; push_cast; field_simp; ring
    rw [h4, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (one_pos.trans hL1)]
  rwa [h2] at H₃

/-- **The plaquettes of two critical fields in the axial gauge**, at the distance `(d + 2) a_J` from the bonds at which the averages differ, for a sequence with `Ω_{J+1} = ∅` (Core, `lem:two-minimisers`(ii),
as the proof of `lem:old-tests` uses it). -/
theorem exists_comparison_plaqDev_of_dinf [ConnectedSpace G.carrier] (hG : G.LieInput) (hr : G.IsLogRadius r) (L mMin : ℕ) :
    ∃ (m₁ R₂ Q : ℕ) (a₀ β₀ δ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 2 * L ≤ R₂ ∧ 0 < a₀ ∧ 0 < β₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {S : Scales}, S.L = L → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] (D' : DomainSeq S e' he' R'),
      m₁ ≤ e' → Q ≤ e' → R₂ ≤ R' * S.L ^ (e' - m₁) → 2 * S.L ≤ R * S.L ^ e → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {W : Finset (Site S.size)}, SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
    ∀ {hm₁ : m₁ ≤ S.mT + S.k} (W' : D'.Support m₁ hm₁ (R₂ + 1)), W'.sites ⊆ W →
    ∀ {ε₀ : ℝ} {V V' : Data G S} {U : SupportField G W} {U' : SupportField G W'.sites},
      IsCritical hr D W hG ε₀ V U → U ∈ regularFields D W hG a₀ → D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V U →
      IsCritical hr D' W'.sites hG ε₀ V' U' → U' ∈ regularFields D' W'.sites hG a₀ → D'.IsAxialGaugeOn W'.sites (TransportRule.mean S hr hG) hr V' U' →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) →
    ∀ {J : ℕ}, D'.Ω (J + 1) = ∅ → ∀ (μ ν : Fin 4) (x : Site S.size) (l : ℕ), l ≤ S.k → plaqCorners x μ ν ⊆ W'.sites ∩ D'.Ω l → ∀ d : ℝ, 0 ≤ d →
      (0 < d → ∀ w ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        fieldAverage S hr i hi (U.extend V.background) b.1 b.2 ≠ V' i b.1 b.2 → (d + 2) * (S.L : ℝ) ^ J ≤ dinf w ((S.cells i hi).centre b.2)) →
      |hs (((CoreLean.plaq (U'.extend V'.background).toConfig μ ν x : GLN) : Mat) - 1) - hs (((CoreLean.plaq (U.extend V.background).toConfig μ ν x : GLN) : Mat) - 1)| ≤
        C * (Real.exp (-(δ / 2) * d) * β) * (S.spacing 0 / S.spacing l) ^ 2 := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, hm₂, hR₂, ha₀, hβ₀, hδ, hC, H⟩ := exists_comparison_plaqDev_of_dF (N := N) hG hr L mMin
  refine ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, hm₂, hR₂, ha₀, hβ₀, hδ, hC, ?_⟩
  intro S hSL hLarge e he R _ D e' he' R' _ D' hme hQe hRR hRM hΩ W hW hm₁k W' hW'W ε₀ V V' U U' hcU hUr hUax hcU' hUr' hUax' β hβ hββ hdiff
    J hJ μ ν x l hl hx d hd hdist
  refine H hSL hLarge D D' hme hQe hRR hRM hΩ hW W' hW'W hcU hUr hUax hcU' hUr' hUax' hβ hββ hdiff μ ν x l hl hx d hd fun hd0 w hw i hi b' hb' h1 h2 h3 => ?_
  have h5 := (hdist hd0 w hw i hi b' hb' h1 h2 h3).trans ((D'.reblock m₁ hme).dinf_le_mul_dF hJ w _)
  rw [mul_comm] at h5
  exact le_of_mul_le_mul_left h5 (pow_pos (by exact_mod_cast S.L_pos) J)

end DomainSeq

end WilsonLoop

end CoreLean

end
