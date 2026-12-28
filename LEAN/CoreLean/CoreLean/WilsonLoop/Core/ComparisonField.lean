module

public import CoreLean.WilsonLoop.Core.ComparisonForm
public import CoreLean.WilsonLoop.Core.LocalisedComparison

@[expose] public section

/-!
# The form and the transformation between two critical fields, on the lattice of the densities

Core (`BALABAN_CORE.tex`), `prop:comparison` with `lem:localised-background`(i)–(iii): the theorem `exists_comparison_form` for the sequences of domains, the averages, and the supports of the densities.

* `DomainSeq.exists_comparison_field`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SeqDom SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational Blocks WalkLocal

namespace DomainSeq

section Comparison

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The form and the transformation between two critical fields in the axial gauge** (Core, `prop:comparison`, with `lem:localised-background`(i)–(iii)), in the setting of `exists_comparison_fieldAverage`: the
critical field `U'` of the sequence `D'` with smaller domains, whose data differ from the averages of `U` by at most `β`, is `(e^{ia₀A}U)^w` on the bonds of its support. At a site at a weighted distance of at
least `d` from the bonds at which the data differ, `A` with its covariant differences and `D^*_U D_U A`, in the units of the layer, and `w - 1` are at most `C e^{-½δ d} β`; so is the difference of the averages at a
bond whose blocks lie at this distance. -/
theorem exists_comparison_field [ConnectedSpace G.carrier] (hG : G.LieInput) (hr : G.IsLogRadius r) (L mMin : ℕ) :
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
    let U₁ : Config N (SequenceAverages.N0 D'.toSeqDom) := (U.extend 1).toConfig.cast D'.size_eq_N0
    let far := fun (x : Site S.size) (d : ℝ) => ∀ i (hi : i ≤ S.k), ∀ b' ∈ D'.layerBonds i hi, (S.cells i hi).centre b'.2 ∈ W'.sites →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'.sites → fieldAverage S hr i hi (U.extend V.background) b'.1 b'.2 ≠ V' i b'.1 b'.2 →
      d ≤ D'.toSeqDom.dF (SmallFieldBlocks.bc D'.toSeqDom.toDomSeq (x.cast D'.size_eq_N0)) (((S.cells i hi).centre b'.2).cast D'.size_eq_N0)
    ∃ (A : Form1 N (SequenceAverages.N0 D'.toSeqDom)) (w : Site (SequenceAverages.N0 D'.toSeqDom) → GLN), (∀ μ x, A μ x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧
      (∀ μ (x : Site S.size), x ∈ W'.sites → x + unit _ μ ∈ W'.sites →
        (U'.extend 1).toConfig.cast D'.size_eq_N0 μ (x.cast D'.size_eq_N0) = (AverageHolo.moveC U₁ (PairConcrete.aC D'.toSeqDom • A)).gauge w μ (x.cast D'.size_eq_N0)) ∧
      (∀ (x : Site S.size) (d : ℝ), 0 ≤ d → far x d →
        (∀ μ, vectorBlockSpacing D'.toSeqDom (x.cast D'.size_eq_N0) * ‖A μ (x.cast D'.size_eq_N0)‖ ≤ C * (Real.exp (-(δ / 2) * d) * β)) ∧
        (∀ i, vectorBlockSpacing D'.toSeqDom (x.cast D'.size_eq_N0) ^ 2 * ‖retainedBackgroundGradient U₁ A i (x.cast D'.size_eq_N0)‖ ≤ C * (Real.exp (-(δ / 2) * d) * β)) ∧
        (∀ μ, vectorBlockSpacing D'.toSeqDom (x.cast D'.size_eq_N0) ^ 3 *
          ‖Ds2 (PairConcrete.aC D'.toSeqDom) U₁ (D1 (PairConcrete.aC D'.toSeqDom) U₁ A) μ (x.cast D'.size_eq_N0)‖ ≤ C * (Real.exp (-(δ / 2) * d) * β)) ∧
        ‖((w (x.cast D'.size_eq_N0) : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-(δ / 2) * d) * β)) ∧
      ∀ {n : ℕ} (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)),
        (∀ x ∈ S.bondCells hn b, n ≤ D'.toDomSeq.sc x) →
        (∀ x ∈ S.bondCells hn b, (S.cells _ (D'.toDomSeq.sc_le x)).sites ((S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x) ⊆ W'.sites) →
        ∀ d : ℝ, 0 ≤ d → (∀ x ∈ S.bondCells hn b, far x d) →
        ‖(((fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 * (fieldAverage S hr n hn (U.extend V.background) b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
          C * (Real.exp (-(δ / 2) * d) * β) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨max mMin 2, 2 * L, 0, 1, 1, 1, 1, le_max_left _ _, le_max_right _ _, le_rfl, one_pos, one_pos, one_pos, one_pos,
      fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  have hconn : IsConnected (G.carrier : Set GLN) := G.isConnected_carrier
  obtain ⟨m₁, R₁, R₂, a₀, εMax, -, rB, δ, ϱ, C, hm₁, hm₂, hR₁, hR₂, ha₀, hεMax, -, hrB, hδ, hC, H⟩ :=
    exists_comparison_form (SeqDom.torus L hLo hL3) hG G.isClosed_mats hconn mMin
  obtain ⟨c, hc, hReg⟩ := RetainedVariational.supported_regular_data_of_plaq G G.isClosed_mats ((L - 1) / 2) (by omega)
  have hLp : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast hLo.pos
                                         positivity
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  refine ⟨m₁, R₂, ⌈ϱ⌉₊, min (min a₀ (regAvgSmallConst G r L)) (min (c / L ^ 2) (εMax / (2 * L ^ 2))), min (r / 1) (rB / 2), δ, 2 * C, hm₁, hm₂, ?_,
    lt_min (lt_min ha₀ hrg) (by positivity), lt_min (by have := hr.pos; positivity) (by positivity), hδ, by positivity, ?_⟩
  · have h1 : L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    have h2 : L * 2 ≤ L * (20 + 5 * R₁) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro S hSL hLarge e he R _ D e' he' R' _ D' hme hQe hRR hRM hΩ W hW hm₁k W' hW'W ε₀ V V' U U' hcU hUr hUax hcU' hUr' hUax' β hβ hββ hdiff U₁ far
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
  have hU₁ : U₁ = (U.extend 1).toConfig.cast D''.size_eq_N0 := rfl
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
  rw [hX] at H₂
  obtain ⟨A, w, hA, hw, hXm, hbd, hav⟩ := H₂
  -- the distances from the bonds at which the data differ
  have hfar : ∀ (x : Site S.size) (d : ℝ), far x d → ∀ c, B c ≠ 0 →
      d ≤ D''.toSeqDom.dF (SmallFieldBlocks.bc D''.toSeqDom.toDomSeq (x.cast D''.size_eq_N0)) (BlockFormDirichlet.LayerBump.initialFine D''.toSeqDom c) := fun x d hx c hc => by
    obtain ⟨i, hi, b', hb', h1, h2, h3, h4⟩ := hB0 c hc
    have h6 : BlockFormDirichlet.LayerBump.initialFine D''.toSeqDom c = ((S.cells i hi).centre b'.2).cast D''.size_eq_N0 :=
      emb_injective D''.toSeqDom.Lpos (SequenceAverages.N0_eq D''.toSeqDom) ((BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (h4.symm.trans (hef _).symm))
    rw [h6]
    exact hx i hi b' hb' h1 h2 h3
  have hCβ : ∀ d : ℝ, C * (Real.exp (-(δ / 2) * d) * ‖B‖) ≤ 2 * C * (Real.exp (-(δ / 2) * d) * β) := fun d => by
    have h1 : C * (Real.exp (-(δ / 2) * d) * ‖B‖) ≤ C * (Real.exp (-(δ / 2) * d) * (2 * β)) := by gcongr
    linarith only [h1]
  refine ⟨A, w, hA, hw, fun μ x h1 h2 => ?_, fun x d hd hx => ?_, ?_⟩
  · have h3 := hXm μ (x.cast D''.size_eq_N0) (Site.cast_mem_image_cast.2 h1) (by
      rw [← Site.cast_add_unit]; exact Site.cast_mem_image_cast.2 h2)
    rw [hscv] at h3
    exact h3
  · obtain ⟨h1, h2, h3, h4⟩ := hbd (x.cast D''.size_eq_N0) d hd (hfar x d hx)
    rw [hscv] at h2 h3
    exact ⟨fun μ => (h1 μ).trans (hCβ d), fun i => (h2 i).trans (hCβ d), fun μ => (h3 μ).trans (hCβ d), h4.trans (hCβ d)⟩
  intro n hn b hsc hblk d hd hdist
  -- the averages of the two fields at the bond
  have hbW : S.bondCells hn b ⊆ W'.sites := fun x hx => hblk x hx (CubeGrid.mem_sites.2 rfl)
  have hbΩ : S.bondCells hn b ⊆ D'.Ω (n - 1) := fun x hx =>
    D'.Ω_anti ((Nat.sub_le n 1).trans (hsc x hx)) (Finset.mem_sdiff.1 (D'.mem_sdiff_sc x)).1
  have havU : averaged D''.toSeqDom U₁ n b.1 (b.2.cast (D''.cellNum_eq_nn hn)) = fieldAverage S hr n hn (U.extend V.background) b.1 b.2 := by
    rw [fieldAverage_extend_congr hr U V.background 1 hn b (hbW.trans hW'W), fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hn b
      (extend_mem_fineAvgDomainOn_bondCells hr hG ha0.le hac hUr.1 1 hn b (hbW.trans hW'W) (hbΩ.trans (hΩ _))), hU₁, ← GField.toConfig_cast]
    rfl
  have havU' : averaged D''.toSeqDom ((U'.extend 1).toConfig.cast D''.size_eq_N0) n b.1 (b.2.cast (D''.cellNum_eq_nn hn)) =
      fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 := by
    rw [fieldAverage_extend_congr hr U' V'.background 1 hn b hbW, fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hn b
      (extend_mem_fineAvgDomainOn_bondCells hr hG ha0.le hac hUr'.1 1 hn b hbW hbΩ), ← GField.toConfig_cast]
    rfl
  -- the determining blocks of the ends
  have hpt : ∀ x ∈ S.bondCells hn b, ∀ w : Site S.size, (S.cells n hn).cubeOf w = (S.cells n hn).cubeOf x →
      D''.toSeqDom.ef (w.cast D''.size_eq_N0) ∈ D''.toSeqDom.Δy (determiningBlockOfFine D''.toSeqDom (x.cast D''.size_eq_N0)).val := fun x hx w hw => by
    refine (D''.ef_mem_Δy_determiningBlockOfFine_iff w x).2 ?_
    have hdvd := S.cells_side_dvd_cells hn (D''.toDomSeq.sc_le x) (hsc x hx)
    rw [← CubeGrid.parent_cubeOf hdvd, hw, CubeGrid.parent_cubeOf hdvd]
  have hbN : ∀ (y : Site (S.cellNum n)), (S.cells n hn).centre y ∈ S.bondCells hn b → ∀ x ∈ RetainedUnit.blockN D''.toSeqDom n (y.cast (D''.cellNum_eq_nn hn)),
      D''.toSeqDom.ef x ∈ D''.toSeqDom.Δy (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre y).cast D''.size_eq_N0)).val := fun y hy x hx => by
    obtain ⟨w, rfl⟩ := Site.cast_surjective D''.size_eq_N0 x
    refine hpt _ hy w (Eq.trans ?_ (CubeGrid.cubeOf_centre (g := S.cells n hn) y).symm)
    have h1 : dist (S.emb w) (S.emb ((S.cells n hn).centre y)) ≤ sp S.L S.k n / 2 := by
      rw [← D''.levelPoint_cast hn y, ← hef w]
      exact hx
    exact CubeGrid.mem_sites.1 ((S.emb_mem_cell_centre_iff (he := by omega)).1 (Metric.mem_closedBall.2 h1))
  have hxl := S.centre_mem_bondCells_left hn b
  have hxr := S.centre_mem_bondCells_right hn b
  have htwo : ∀ x ∈ twoBlocks D''.toSeqDom (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre b.2).cast D''.size_eq_N0))
      (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre (b.2 + unit _ b.1)).cast D''.size_eq_N0)),
      ∃ x₁ ∈ S.bondCells hn b, ∃ w : Site S.size, x = w.cast D''.size_eq_N0 ∧
        (S.cells _ (D'.toDomSeq.sc_le x₁)).cubeOf w = (S.cells _ (D'.toDomSeq.sc_le x₁)).cubeOf x₁ := fun x hx => by
    obtain ⟨w, rfl⟩ := Site.cast_surjective D''.size_eq_N0 x
    rcases hx with hx | hx
    · exact ⟨_, hxl, w, rfl, (D''.ef_mem_Δy_determiningBlockOfFine_iff w _).1 hx⟩
    · exact ⟨_, hxr, w, rfl, (D''.ef_mem_Δy_determiningBlockOfFine_iff w _).1 hx⟩
  have H₃ := hav n _ _ b.1 (b.2.cast (D''.cellNum_eq_nn hn)) ((hsc _ hxl).trans_eq (D''.determiningBlockOfFine_scale _).symm)
    ((hsc _ hxr).trans_eq (D''.determiningBlockOfFine_scale _).symm)
    (fun x hx => by
      obtain ⟨x₁, hx₁, w, rfl, hw⟩ := htwo x hx
      exact Site.cast_mem_image_cast.2 (hblk x₁ hx₁ (CubeGrid.mem_sites.2 hw)))
    (hbN b.2 hxl) (fun x hx => hbN _ hxr x ((congrArg (fun t => x ∈ RetainedUnit.blockN D''.toSeqDom n t) (Site.cast_add_unit (D''.cellNum_eq_nn hn) b.2 b.1)).mpr hx)) d hd
    (fun x hx c hc => by
      obtain ⟨x₁, hx₁, w, rfl, hw⟩ := htwo x hx
      obtain ⟨y, -, -, hy⟩ := determiningBlock_fine_centre D''.toSeqDom (determiningBlockOfFine D''.toSeqDom (x₁.cast D''.size_eq_N0))
      rw [hy _ ((D''.ef_mem_Δy_determiningBlockOfFine_iff w x₁).2 hw), ← hy _ (mem_determiningBlockOfFine D''.toSeqDom _)]
      exact hfar x₁ d (hdist x₁ hx₁) c hc)
  rw [havU'] at H₃
  have H₄ : ‖(((fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 * (fieldAverage S hr n hn (U.extend V.background) b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
      C * (Real.exp (-(δ / 2) * d) * ‖B‖) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← havU, ← hscv]
    exact H₃
  exact H₄.trans (hCβ d)

end Comparison

end DomainSeq

end WilsonLoop

end CoreLean
