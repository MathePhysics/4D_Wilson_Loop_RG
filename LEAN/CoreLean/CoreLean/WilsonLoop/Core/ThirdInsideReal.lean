module

public import CoreLean.WilsonLoop.Core.AxialMinimiserPlaquettes
public import CoreLean.WilsonLoop.Core.CutTrivialField
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.StepWorldThresholds
public import CoreLean.WilsonLoop.Core.ThirdInsideRows

/-!
# Two real minimisers inside a treated component

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the second identity of `eq:third-inside` with the second
line of `eq:third-inside-bounds`, for any sequence `D` with the layers of the label around the old
region (`Label.HasOldLayers`).  Let `U₀` be the minimal configuration in the axial gauge for regular
data `V₀`, and let `U` be critical in the same class and in the axial gauge, with the averages
`e^{iB}V₀`.  Let `B` vanish at the bonds with the first end in `W_h^{∼1}`, let it be at most `b₀` in
`Y_h` at the distance `σ/16` from the complement, and at most `β` elsewhere.  Then
`U = (e^{ia₀H}U₀)^w`, with `H` with values in `𝔤` and `w` with values in `G`, and at the sites of
`Y_h^-` in the layer `j` the field and `w - 1` are at most a constant times
`(b₀ + e^{-κLMR_{h+1}}β) λ_j`.

There is one such configuration `U`: the critical fields of the data are one orbit, and the axial gauge
fixes the element of the orbit.  So `w` is the transformation of the move itself, with its bound.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_eq_spacingMove_axialMinimiser`: a critical configuration in
  the axial gauge is the move of the minimal one, for any sequence.
* `MinimiserConstants.IsMinimalOrbit.exists_spacingMove_thirdInside`: the identity and its bounds.

## References

* Core `prop:third-inside`, `prop:comparison`(ii), (iii), `lem:axial-representative`,
  `lem:gauged-bound`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **A critical configuration in the axial gauge is the move of the minimal one** (Core,
`prop:comparison`(ii), (iii), with `lem:axial-representative`): there are `ϱ`, `C ≥ 0` and `c₀ > 0`,
depending on the numbers `K` of `thm:minimiser` and `Q` of `prop:comparison` only, with the following
property.  Let `U₀` be the minimal configuration in the axial gauge for data `V₀` which are regular
with a constant `ε ≤ c₀` on a support `W`, and let `U` be critical on `W` and in the axial gauge, with
the averages `e^{iB}V₀`, `‖B‖ ≤ c₀`.  Then `U = (e^{ia₀H}U₀)^w` for the move `(H, w)` of the
proposition, with the two lines of `eq:comparison` and the bound of `w - id`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_eq_spacingMove_axialMinimiser
    [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ ϱ C₁ c₀ : ℝ, 0 ≤ C₁ ∧ 0 < c₀ ∧ c₀ ≤ K.a₁v ∧ ∀ ⦃S : Scales⦄, S.L = L →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      ∀ ⦃V₀ : Data G S⦄, IsRegularData hr D W.sites V₀ ε →
      ∀ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄,
      (∀ j b, ‖LieSpace.val (B j b)‖ ≤ c₀) →
      ∀ ⦃V V' : Data G S⦄ ⦃U : SupportField G W.sites⦄, IsCritical hr D W.sites hG Q.a₀ V U →
      V.EqOnLayers D W.sites (Data.expMul hG B V₀) →
      D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V' U →
      ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
        U = SupportField.restrict W.sites (((axialMinimiser hr D W.sites hG
          (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀).extend 1).spacingMove hH w) ∧
        IsComparisonMove hr hG D W.sites ((axialMinimiser hr D W.sites hG
          (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀).extend 1) Q.a₀ Q.δ₂ C₁ Q.Ctm B H hH w ∧
        HasComparisonBounds D ((axialMinimiser hr D W.sites hG
          (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀).extend 1) Q.δ₂ (2 * Q.B₆) Q.Ctm
            (D.lieRows hG B) H fun x ↦ ((w x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hL := K.one_lt_L
  obtain ⟨ϱ, C₁, hC₁, hcomp⟩ := hQ.exists_isComparisonMove_and_hasComparisonBounds
    (by have := K.twentyOne_mul_le_R₂; omega : 2 * L ≤ K.R₂)
  obtain ⟨c₀, ⟨h₁, h₂, h₃, h₄, h₅⟩, hc₀⟩ : ∃ c : ℝ, (K.B₃ * c ≤ Q.a₀ ∧
      (L : ℝ) ^ 2 * K.B₃ * c ≤ regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * K.B₃) * c ≤ Q.εMax ∧
      1 * c ≤ K.a₁v ∧ 1 * c ≤ Q.ρ) ∧ c ∈ Set.Ioi 0 :=
    (((eventually_mul_le_nhdsGT K.B₃ Q.a₀_pos).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃)
        (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and
      ((eventually_mul_le_nhdsGT (2 * ((L : ℝ) ^ 2 * K.B₃)) Q.εMax_pos).and
      ((eventually_mul_le_nhdsGT 1 K.a₁v_pos).and (eventually_mul_le_nhdsGT 1 Q.ρ_pos))))).and
        self_mem_nhdsWithin).exists
  rw [one_mul] at h₄ h₅
  replace hc₀ : 0 < c₀ := hc₀
  have hB₃ := K.B₃_nonneg
  refine ⟨ϱ, C₁, c₀, hC₁, hc₀, h₄, ?_⟩
  rintro S rfl e he R _ D hfit hϱ heM₁ W ε hε hεc V₀ hV₀ B hB V V' U hU hV hax
  have hmin := hK.minimiserHyp hfit W
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
    K.a₀v K.a₁v V₀ := ⟨_, rfl⟩
  have hset : IsComparisonSetting hG hr D W.sites D W.sites V₀ U₀ Q
      (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) := by
    rw [hU₀]
    refine hK.isComparisonSetting_axialMinimiser hfit hfit W W (fun _ ↦ Subset.rfl) Subset.rfl _ hε
      (hεc.trans h₄) ((mul_le_mul_of_nonneg_left hεc hB₃).trans h₁) (le_trans ?_ h₂) (le_trans ?_ h₃)
      hV₀
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hεc (by positivity)
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hεc (by positivity)
  obtain ⟨H, hH, w, hmove, hbound⟩ := hcomp D hfit heM₁ W hϱ hset
    (fun j b ↦ (hB j b).trans h₅)
  -- the critical fields of the data are one orbit, and the axial gauge fixes the element
  have hUeq : U = SupportField.restrict W.sites
      ((U₀.extend 1).spacingMove hH w) := by
    have hlay := hmin.containsLayerBlocks
    have havg : (Data.averages hr (U₀.extend 1)).EqOnLayers D W.sites V₀ :=
      (hlay.averages_extend_eqOnLayers hr Subset.rfl U₀ 1 V₀.background).trans
        ⟨fun j hj b hb h h' ↦ by
          rw [Data.averages_apply_of_le hr _ hj]
          exact hset.isCritical.mem_constraintSet.2 j hj b hb h h'⟩
    have hU' := (hlay.isCritical_congr (hV.trans (havg.expMul hG B).symm)).1 hU
    obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 ((hmove.isCritical_iff _).1 hU')
    have hΩ := hmin.containsΩOneBonds.Ω_one_subset
    have hax₀ : D.IsAxialGauge (TransportRule.mean S hr hG) hr (U₀.extend 1) := by
      refine (DomainSeq.isAxialGauge_congr hΩ fun b hb ↦ SupportField.extend_congr _ _ U₀ hb).1
        (?_ : D.IsAxialGaugeOn W.sites _ hr V₀ U₀)
      rw [hU₀]
      exact hmin.isAxialGaugeOn_axialMinimiser _ (hV₀.mono (hεc.trans h₄))
    have hax₂ := hax
    rw [hUu] at hax₂
    refine hUu.trans (hmin.containsΩOneBonds.gauge_eq_self (V := V') hu ?_ hax₂)
    exact (DomainSeq.isAxialGauge_congr hΩ fun _ hb ↦
      ((SupportField.extend_of_mem _ (SupportField.restrict W.sites _) hb).trans rfl).symm).1
        (hax₀.isAxialGaugeOf_iff.1 hmove.isAxialGaugeOf)
  subst hU₀
  exact ⟨H, hH, w, hUeq, hmove, hbound⟩

/-- **Two real minimisers inside a treated component** (Core, `prop:third-inside`, the second identity
of `eq:third-inside` with the second line of `eq:third-inside-bounds`): there are `κ > 0`, `A ≥ 0`, `ϱ`
and `c₀ > 0`, depending on the numbers `K` of `thm:minimiser` and `Q` of `prop:comparison` only, with
the property described at the top of the file, for data `V₀` which are regular with a constant
`ε ≤ c₀` on a support `W` and for `‖B‖ ≤ β ≤ c₀`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_spacingMove_thirdInside [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 < c₀ ∧ c₀ ≤ K.a₁v ∧ ∀ ⦃C : CubeSystem⦄, C.L = L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄,
      P.oldOrder n < n → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R]
        ⦃D : DomainSeq C.toScales e he R⦄, ℓ.HasOldLayers P X D → K.Fits D →
      ϱ ≤ ((R * C.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      ∀ ⦃V₀ : Data G C.toScales⦄, IsRegularData hr D W.sites V₀ ε →
      ∀ ⦃B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace hG⦄ ⦃b₀ β : ℝ⦄, 0 ≤ b₀ → β ≤ c₀ →
      (∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) →
      (∀ j (hj : j ≤ C.k), ∀ b ∈ D.layerBonds j hj,
        (C.cells j hj).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B j b = 0) →
      (∀ j (hj : j ≤ C.k), ∀ b ∈ D.layerBonds j hj,
        (C.cells j hj).centre b.2 ∈ ℓ.thirdInsideSites P X 16 → ‖LieSpace.val (B j b)‖ ≤ b₀) →
      ∀ ⦃V V' : Data G C.toScales⦄ ⦃U : SupportField G W.sites⦄,
      IsCritical hr D W.sites hG Q.a₀ V U →
      V.EqOnLayers D W.sites (Data.expMul hG B V₀) →
      D.IsAxialGaugeOn W.sites (TransportRule.mean C.toScales hr hG) hr V' U →
      ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
        U = SupportField.restrict W.sites (((axialMinimiser hr D W.sites hG
          (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v V₀).extend 1).spacingMove hH w) ∧
        ∀ x ∈ ℓ.thirdInsideSites P X 8,
          comparisonFieldSize ((axialMinimiser hr D W.sites hG
              (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v V₀).extend 1) H
              (C.spacing (D.toDomSeq.sc x)) x ≤
            A * ((b₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
              oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) ∧
          ‖((w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * ((b₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
              oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) := by
  have hδ := Q.δ₂_pos
  have hB₆ := Q.B₆_nonneg
  have hCtm := Q.Ctm_pos.le
  obtain ⟨ϱ, C₁, c₀, -, hc₀, h₄, hmain⟩ := hK.exists_eq_spacingMove_axialMinimiser hQ
  obtain ⟨q, hq⟩ : ∃ q, q = 8 * (2 * Q.B₆) * summationC1 L (1 / 2) (Q.δ₂ / 2) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := hq ▸ mul_nonneg (by positivity) (summationC1_nonneg _ _ _)
  refine ⟨Q.δ₂ / 64, (1 + Q.Ctm) * (q * Real.exp (5 * (Q.δ₂ / 4))),
    max ϱ (max (Real.log L * (64 / Q.δ₂)) (max L (summationR1 L (1 / 2) (Q.δ₂ / 2)))), c₀,
    by positivity, by positivity, hc₀, h₄, ?_⟩
  rintro C rfl n ℓ P X hh e he R _ D hD hfit hϱ heM₁ W ε hε hεc V₀ hV₀ B b₀ β hb₀ hβc hBβ hB₀ hBb V V' U
    hU hV hax
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃, hr1⟩ := hϱ
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hBβ 0 (0, 0))
  obtain ⟨H, hH, w, hUeq, -, hbound⟩ := hmain rfl hfit hϱ₁ W hε hεc hV₀
    (fun j b ↦ (hBβ j b).trans hβc) hU hV hax
  refine ⟨H, hH, w, hUeq, fun x hx ↦ ?_⟩
  have hlog : 16 * Real.log C.L ≤ Q.δ₂ / 4 * ((R * C.L ^ e : ℕ) : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hδ] at hϱ₂
    linarith only [hϱ₂]
  have hgrow := hD.rowGrowthLE hh (by positivity : 0 ≤ Q.δ₂ / 4) hlog hb₀ hβ (b := D.lieRows hG B)
    (fun c hc ↦ (congrArg LieSpace.val
      (hB₀ _ c.2.1 _ (D.mem_layerBonds_lbondSite c) hc)).trans (map_zero _))
    (fun c hc ↦ hBb _ c.2.1 _ (D.mem_layerBonds_lbondSite c) hc) (fun c ↦ hBβ _ _) hx
  rw [show 2 * (Q.δ₂ / 4) = Q.δ₂ / 2 by ring,
    show Q.δ₂ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1) / 16 : ℝ) =
      Q.δ₂ / 64 * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring] at hgrow
  obtain ⟨s, hs⟩ : ∃ s, s = (b₀ + Real.exp (-(Q.δ₂ / 64 *
    (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
      oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x) := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := hs ▸ mul_nonneg (add_nonneg hb₀ (mul_nonneg (Real.exp_nonneg _) hβ))
    (oldLayerDecay_nonneg _ _ _)
  rw [mul_assoc, ← hs] at hgrow
  rw [← hs]
  have hRM : C.L ≤ R * C.L ^ e := by exact_mod_cast hϱ₃
  have hu := mul_nonneg (Real.exp_nonneg (5 * (Q.δ₂ / 4))) hs₀
  have hsize := hbound.size_le_of_rowGrowthLE hδ (by positivity) hRM hr1 hu hgrow
  have hgauge := hbound.norm_gauge_sub_one_le_of_rowGrowthLE hδ (by positivity) hCtm hRM hr1 hu hgrow
  rw [← hq] at hsize hgauge
  have hQ₀ : 0 ≤ q * (Real.exp (5 * (Q.δ₂ / 4)) * s) := mul_nonneg hq₀ hu
  have hCQ := mul_nonneg hCtm hQ₀
  constructor
  · refine hsize.trans ?_
    linarith only [hCQ]
  · refine hgauge.trans ?_
    linarith only [hQ₀]

/-- **A minimiser with trivial data in a set is there a move of the trivial field** (Core,
`prop:third-inside`, the proof of the third identity; `prop:comparison`(i)–(iii) and
`cor:axial-straight`): there are `ϱ`, `A ≥ 0` and `c₀ > 0`, depending on the numbers `K` of
`thm:minimiser` and `Q` of `prop:comparison` only, with the following property.

Let `U` be the minimal configuration in the axial gauge of a sequence `D` on a support `W`, for data
`V` which are regular with a constant `a ≤ c₀`, and let `Y` be a set as in `HasTrivialDataBound`: a
union of blocks without points of `Ω_{n+1}`, whose points within `(4M_c + 1)a_n` of the complement
lie in `Ω_n`, with `V = 1` on the bonds of the layers in `Y ∩ W`.  Then `U = (e^{ia₀H})^w` on
`Y ∩ W`, and at a site at the distance `(d + 4M_c + 3)a_n` from the complement of `Y` the left side of
`eq:comparison` and `‖w - 1‖` are at most `A e^{-δ₂d/2} a`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_spacingMove_one_of_trivialData
    [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ ϱ A c₀ : ℝ, 0 ≤ A ∧ 0 < c₀ ∧ ∀ ⦃S : Scales⦄, S.L = L → 11 ≤ S.L →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V : Data G S⦄ ⦃a : ℝ⦄, 0 ≤ a →
      a ≤ c₀ → IsRegularData hr D W.sites V a →
      -- the localised sequence
      ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) ⦃n : ℕ⦄ (hn : n ≤ S.k)
        ⦃Y : Finset (Site S.size)⦄ ⦃hg : eMc + 1 ≤ S.mT + S.k⦄, 0 < M₁ → M₁ ≤ S.L ^ eMc →
        K.eM₁ ≤ eMc → K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc → ϱ ≤ ((27 * S.L ^ eMc : ℕ) : ℝ) →
      -- the region
        (S.grid (eMc + 1) hg).IsUnion Y → (S.cells n hn).IsUnion Y → Disjoint Y (D.Ω (n + 1)) →
        (∀ x ∈ Y, x ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) → x ∈ D.Ω n) →
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W.sites) →
          V j b.1 b.2 = 1) →
      ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
        SupportField.restrict (Y ∩ W.sites) ((axialMinimiser hr D W.sites hG
            (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1) =
          SupportField.restrict (Y ∩ W.sites) ((1 : GField G S.size).spacingMove hH w) ∧
        ∀ (x : Site S.size) (d : ℝ),
          (∀ y ∉ Y, (d + (4 * S.L ^ eMc + 3)) * S.L ^ n ≤ Blocks.dinf x y) →
          comparisonFieldSize (1 : GField G S.size) H (S.spacing
              ((D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).toDomSeq.sc x)) x ≤
            A * (Real.exp (-(Q.δ₂ / 2 * d)) * a) ∧
          ‖((w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * (Real.exp (-(Q.δ₂ / 2 * d)) * a) := by
  have hL₁ := K.one_lt_L
  have hB₃ := K.B₃_nonneg
  have hCtm := Q.Ctm_pos.le
  obtain ⟨ϱ, C₁, c, hC₁, hc, hca, hmain⟩ := hK.exists_eq_spacingMove_axialMinimiser hQ
  obtain ⟨Cs, hCs, cs, hcs, havg⟩ := exists_bondDeviation_averages_localisedSeq_le hr hG
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  obtain ⟨c₀, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hc₀⟩ : ∃ d : ℝ, (1 * d ≤ K.a₁v ∧ K.B₃ * d ≤ cs ∧
      K.B₃ * d ≤ Q.a₀ ∧ (L : ℝ) ^ 2 * K.B₃ * d ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * K.B₃) * d ≤ Q.εMax ∧ 2 * ((L : ℝ) ^ 2 * K.B₃) * d ≤ c ∧
      Cs * K.B₃ * d ≤ r ∧ Real.pi / 2 * (Cs * K.B₃) * d ≤ c ∧
      K.B₃ * (2 * ((L : ℝ) ^ 2 * K.B₃)) * d ≤ Q.a₀) ∧ d ∈ Set.Ioi 0 :=
    (((eventually_mul_le_nhdsGT 1 K.a₁v_pos).and
      ((eventually_mul_le_nhdsGT K.B₃ hcs).and
      ((eventually_mul_le_nhdsGT K.B₃ Q.a₀_pos).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃)
        (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL₁))).and
      ((eventually_mul_le_nhdsGT (2 * ((L : ℝ) ^ 2 * K.B₃)) Q.εMax_pos).and
      ((eventually_mul_le_nhdsGT (2 * ((L : ℝ) ^ 2 * K.B₃)) hc).and
      ((eventually_mul_le_nhdsGT (Cs * K.B₃) hr.pos).and
      ((eventually_mul_le_nhdsGT (Real.pi / 2 * (Cs * K.B₃)) hc).and
      (eventually_mul_le_nhdsGT (K.B₃ * (2 * ((L : ℝ) ^ 2 * K.B₃))) Q.a₀_pos))))))))).and
        self_mem_nhdsWithin).exists
  replace hc₀ : 0 < c₀ := hc₀
  have hCB : 0 ≤ Cs * K.B₃ := mul_nonneg hCs₀ hB₃
  refine ⟨ϱ, (1 + Q.Ctm) * (C₁ * (Real.pi / 2 * (Cs * K.B₃))), c₀, by positivity, hc₀, ?_⟩
  rintro S rfl hL e he R _ D hD heM₁ W V a ha₀ ha hV eMc M₁ heMc heMc_le hR n hn Y hg hM₁pos hM₁ he₁
    hR₂ hϱ hYg hYu hYn hYnear hVY
  have haa : a ≤ K.a₁v := ha.trans (by rwa [one_mul] at h₁)
  have hα : 0 ≤ K.B₃ * a := mul_nonneg hB₃ ha₀
  have hBa : K.B₃ * a ≤ K.B₃ * c₀ := mul_le_mul_of_nonneg_left ha hB₃
  have hLa : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 2 * ((S.L : ℝ) ^ 2 * K.B₃) * c₀ := by
    rw [← mul_assoc ((S.L : ℝ) ^ 2), ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hCa : Cs * (K.B₃ * a) ≤ Cs * K.B₃ * c₀ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hCB
  -- the localised sequence, with its support `Y ∩ W`
  obtain ⟨D', hD'def⟩ : ∃ D', D' = D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : D'.Support K.eM₁ heM₁ K.R₂, W'.sites = Y ∩ W.sites := by
    subst hD'def
    exact ⟨W.localisedInter hYg (he₁.trans (Nat.le_succ _)) hM₁pos hR₂, rfl⟩
  have hD' : K.Fits D' := ⟨rfl, he₁, hR₂.trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    hD.ten_mul_lt⟩
  have hΩ : ∀ j, D'.Ω j ⊆ D.Ω j := fun j ↦ hD'def ▸ DomainSeq.localisedSeq_Ω_subset j
  have hDmin := hK.minimiserHyp hD W
  have hcolW := W.hasCollar hD.two_le_R₂_mul
  have hD'min := hK.minimiserHyp hD' W'
  have hcol := W'.hasCollar hD'.two_le_R₂_mul
  have hWW : W'.sites ⊆ W.sites := hW' ▸ inter_subset_right
  have hblocks := hcol.containsLayerBlocks hD'.two_mul_L_le
  obtain ⟨𝔱, h𝔱⟩ : ∃ 𝔱, 𝔱 = TransportRule.mean S hr hG := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V := ⟨_, rfl⟩
  -- the averages of `U` are regular on the localised sequence, and `U` is minimal for them
  have hregA : IsRegularData hr D' W'.sites (Data.averages hr (U₀.extend 1))
      (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * a))) :=
    hU₀ ▸ (hK.isComparisonSetting_axialMinimiser (Q := Q) hD hD' W W' hΩ hWW 𝔱 ha₀ haa (hBa.trans h₃)
      (by linarith only [hLa, h₄]) (hLa.trans h₅) hV).isRegularData
  have hε' : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * a)) := by positivity
  have hεa : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ K.a₁v := (hLa.trans h₆).trans hca
  have hres : SupportField.restrict W'.sites (U₀.extend 1) = axialMinimiser hr D' W'.sites hG 𝔱
      K.a₀v K.a₁v (Data.averages hr (U₀.extend 1)) :=
    hDmin.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages hcolW
      hD'min.toMinimiserUniquenessHyp hcol hWW hΩ (hV.mono haa)
      ((SupportField.restrict_extend _ _).trans hU₀) (hregA.mono hεa)
  have hcrit := hD'min.isCritical_axialMinimiser_of_le 𝔱 hε' hεa hregA
    (((mul_le_mul_of_nonneg_left hLa hB₃).trans_eq (mul_assoc _ _ _).symm).trans h₉)
  have haxA := hD'min.isAxialGaugeOn_axialMinimiser 𝔱 (hregA.mono hεa)
  rw [← hres] at hcrit haxA
  -- the averages are near `1`, and are `1` except near the complement of `Y`
  have hconstr : U₀ ∈ constraintSet hr D W.sites hG (K.B₃ * a) V := hU₀ ▸
    ⟨hDmin.axialMinimiser_mem_regularFields 𝔱 ha₀ haa hV,
      (hDmin.isMinimal_axialMinimiser 𝔱 (hV.mono haa)).1.2⟩
  have hav := havg .mean D hDmin.containsΩOneBonds.Ω_one_subset hα (hBa.trans h₂) U₀ hconstr
    (by subst hU₀ h𝔱; exact hDmin.isAxialGaugeOn_axialMinimiser _ (hV.mono haa)) heMc heMc_le hR hn
    hL hM₁ hYu hYn hYnear hVY
  rw [← hD'def, ← hW'] at hav
  have hext := hblocks.averages_extend_eqOnLayers hr hWW U₀ 1 V.background
  have hdev : (Data.averages hr (U₀.extend 1)).DeviationOnLayersLe D' W'.sites 1
      (Cs * (K.B₃ * a)) := fun j hj b hb hb₁ hb₂ ↦ by
    rw [bondDeviation_congr (hext.layer j hj b hb hb₁ hb₂) rfl]
    exact (hav j hj b hb (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)).1
  obtain ⟨B, hBeq, hBn, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG
    (mul_nonneg hCs₀ hα) (hCa.trans h₇)
  have hB_ne : ∀ j (hj : j ≤ S.k), ∀ b ∈ D'.layerBonds j hj, B j b ≠ 0 →
      b ∈ S.bondsWithin j hj (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n)) := fun j hj b hbD hb ↦ by
    have hbW : b ∈ S.bondsWithin j hj W'.sites :=
      by_contra fun h ↦ hb (hB₀ j hj b fun h' ↦ h (Scales.mem_bondsWithin.2 h'))
    have h' := Scales.mem_bondsWithin.1 hbW
    refine (hav j hj b hbD hbW).2 fun h ↦ hb ?_
    have := hBd j b
    rw [bondDeviation_congr (V' := (1 : Data G S) j) ((hext.layer j hj b hbD h'.1 h'.2).trans h) rfl,
      bondDeviation_self, ENNReal.toReal_zero, mul_zero] at this
    exact LieSpace.val_injective (by rw [norm_le_zero_iff.1 this, map_zero])
  -- the trivial configuration is the minimal one for the trivial data
  have hone : axialMinimiser hr D' W'.sites hG 𝔱 K.a₀v K.a₁v 1 = 1 :=
    axialMinimiser_one hD'.two_mul_L_le hblocks hD'min.containsΩOneBonds hD'min.minimalOrbit
      K.a₀v_pos.le K.a₁v_pos.le (h𝔱 ▸ TransportRule.mean_transportsOne hr hG)
  have hBc : Real.pi / 2 * (Cs * (K.B₃ * a)) ≤ c := by
    have h := mul_le_mul_of_nonneg_left hCa (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith only [h, h₈]
  obtain ⟨H, hH, w, hEq, hmove, -⟩ := hmain rfl hD' hϱ W' le_rfl hc.le (isRegularData_one hr D' _)
    (fun j b ↦ (hBn j b).trans hBc) hcrit hBeq (h𝔱 ▸ haxA)
  rw [← h𝔱, hone, SupportField.extend_one_one] at hEq hmove
  have hEq' : SupportField.restrict (Y ∩ W.sites) (U₀.extend 1) =
      SupportField.restrict (Y ∩ W.sites) ((1 : GField G S.size).spacingMove hH w) := by
    rw [← hW']
    exact hEq
  rw [← h𝔱, ← hU₀, ← hD'def]
  refine ⟨H, hH, w, hEq', fun x d hx ↦ ?_⟩
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (Nat.cast_pos.2 S.L_pos) n
  have hrow : D'.RowDistGE B d (SmallFieldBlocks.bc D'.toDomSeq x) := fun j hj b hb hBb ↦ by
    obtain ⟨y, hy, hby⟩ := mem_siteNbhd.1 (Scales.mem_bondsWithin.1 (hB_ne j hj b hb hBb)).1
    have k₁ := hx y (mem_compl.1 hy)
    have k₂ : (Blocks.dinf x y : ℝ) ≤ Blocks.dinf x ((S.cells j hj).centre b.2) +
        (4 * S.L ^ eMc + 1) * S.L ^ n := by
      exact_mod_cast (Blocks.dinf_triangle x ((S.cells j hj).centre b.2) y).trans
        (Nat.add_le_add_left hby _)
    have k₃ : d + 2 ≤ (Blocks.dinf x ((S.cells j hj).centre b.2) : ℝ) / (S.L : ℝ) ^ n := by
      rw [le_div_iff₀ hLn]
      linarith only [k₁, k₂]
    have k₄ := D'.dinf_div_pow_le_siteDist
      (by rw [hD'def]; exact DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) x
        ((S.cells j hj).centre b.2)
    have k₅ := D'.siteDist_triangle x (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells j hj).centre b.2)
    have k₆ := D'.siteDist_bc_le x
    linarith only [k₃, k₄, k₅, k₆]
  have hs := hmove.size_le_of_rowDistGE hrow hBn
  have hw := hmove.norm_gauge_sub_one_le_of_rowDistGE hrow hBn
  obtain ⟨T, hT⟩ : ∃ T, T = C₁ * Real.exp (-(Q.δ₂ / 2 * d)) * (Real.pi / 2 * (Cs * (K.B₃ * a))) :=
    ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := hT ▸ by positivity
  have hA : (1 + Q.Ctm) * (C₁ * (Real.pi / 2 * (Cs * K.B₃))) * (Real.exp (-(Q.δ₂ / 2 * d)) * a) =
      T + Q.Ctm * T := by
    rw [hT]
    ring
  rw [hA]
  rw [← hT] at hs hw
  exact ⟨hs.trans (le_add_of_nonneg_right (mul_nonneg hCtm hT₀)),
    hw.trans (le_add_of_nonneg_left hT₀)⟩

end CoreLean.WilsonLoop

end
