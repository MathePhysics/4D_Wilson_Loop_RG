module

public import CoreLean.WilsonLoop.Core.AxialMinimiserPlaquettes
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
  have hL := K.one_lt_L
  have hδ := Q.δ₂_pos
  have hB₆ := Q.B₆_nonneg
  have hCtm := Q.Ctm_pos.le
  obtain ⟨ϱ, C₁, -, hcomp⟩ := hQ.exists_isComparisonMove_and_hasComparisonBounds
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
  have hmin := hK.minimiserHyp hfit W
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG)
    K.a₀v K.a₁v V₀ := ⟨_, rfl⟩
  have hset : IsComparisonSetting hG hr D W.sites D W.sites V₀ U₀ Q
      (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε))) := by
    rw [hU₀]
    refine hK.isComparisonSetting_axialMinimiser hfit hfit W W (fun _ ↦ Subset.rfl) Subset.rfl _ hε
      (hεc.trans h₄) ((mul_le_mul_of_nonneg_left hεc hB₃).trans h₁) (le_trans ?_ h₂) (le_trans ?_ h₃)
      hV₀
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hεc (by positivity)
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hεc (by positivity)
  obtain ⟨H, hH, w, hmove, hbound⟩ := hcomp D hfit heM₁ W hϱ₁ hset
    (fun j b ↦ (hBβ j b).trans (hβc.trans h₅))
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
    have hax₀ : D.IsAxialGauge (TransportRule.mean C.toScales hr hG) hr (U₀.extend 1) := by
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

end CoreLean.WilsonLoop

end
