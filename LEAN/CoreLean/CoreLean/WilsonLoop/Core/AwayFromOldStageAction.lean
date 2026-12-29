module

public import CoreLean.WilsonLoop.Core.OldRegionStageAction

/-!
# The response of the action away from the old region — `prop:wilson-local-complex`, Step B

The plaquettes of a small and old component `X` outside `Y_h = W_h^{∼3}` are at the weighted
distance of at least `⅓ L M R_{h+1}` from the bonds within half the side of the cubes of `𝗋_{h+1}`
of `W_h^{∼2}`.  So their action changes by an exponentially small amount with the data at these
bonds, at any complex data near those of a regular centre.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.scaledSiteCount_stageLocalSeq_le`: the number `𝒩ˢ_X` of a
  stage is at most that of the first one.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_pairMinimiser_sub_le_sum`: the
  action at two complex data by the growth of the difference of their rows.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_away_sub_le`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(iii)), `cor:label-data-orders`,
  `lem:distance`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **The number `𝒩ˢ_X` decreases with the stage** (Core, `cor:label-data-orders`): the layers of a
later stage are coarser. -/
theorem Label.IsSmallOld.scaledSiteCount_stageLocalSeq_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (m : ℕ) (T : Finset (Site C.size)) :
    (hX.stageLocalSeq hL 𝔫 m).scaledSiteCount T ≤
      (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T := by
  rw [DomainSeq.scaledSiteCount_eq_sum, DomainSeq.scaledSiteCount_eq_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have h₀ := C.spacing_pos 0
  have h₁ := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x)
  have h₂ : C.spacing ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x) ≤
      C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x) :=
    C.spacing_monotone (((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff x _).1
    (hX.stageLocalSeq_Ω_mono hL 𝔫 (Nat.zero_le m) _
      (((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff x _).2 le_rfl)))
  have h₃ := h₁.trans_le h₂
  gcongr

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The action of a stage at two complex data, by the growth of the difference of the rows**
(Core, `prop:wilson-local-complex`, Step B, (B1)): there are `δ > 0`, `C₂ ≥ 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` and `Kd` only, with the following property.  Let `M_c ≥ ϱ`, let the
data at the real centre `Z` be regular with the constant `a ≤ c₀`, and let `W₁`, `W₂` be data of the
stage `m` near those of the centre (`Label.IsSmallOld.IsStageMovePair`), whose rows differ by a
function which has from every `x` in `Q` the growth `δ` with the number `κ_x`.  Let `|ζ| ≤ w₀` be a
weight which vanishes at the plaquettes of `X ∩ W⁺` based outside `Q`.  Then

`|A(ζ, U^{ax}_X(W₂)) - A(ζ, U^{ax}_X(W₁))| ≤ C₂ w₀ ∑_{x ∈ Q} κ_x (a₀/a_i)⁴`, `i` the layer of `x`.

This is `HasSupportMovedMinimiser.exists_norm_action_pairMinimiser_sub_le` where the smallness of
the plaquettes and of the rows themselves is not used. -/
theorem HasSupportMovedMinimiser.exists_norm_action_pairMinimiser_sub_le_sum
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₂ ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, m ≤ P.depth →
      ∀ {W₁ W₂ : ComplexData N C.toScales} {s κ : ℝ}, 0 ≤ s → 9 * s ≤ a →
      hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn (ℓ.componentSupport X), |ζ p| ≤ w₀) →
      ∀ {Q : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn (ℓ.componentSupport X), ζ p ≠ 0 → p.1 ∈ Q) →
      ∀ {κ' : Site C.size → ℝ}, (∀ x ∈ Q, 0 ≤ κ' x) →
      (∀ x ∈ Q, (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W₂ -
        hX.stageRows hL 𝔫 Z m W₁) δ (κ' x)
            (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)) →
      ‖plaquetteActionOn (ℓ.componentSupport X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
          plaquetteActionOn (ℓ.componentSupport X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁)‖ ≤
        C₂ * w₀ * ∑ x ∈ Q, κ' x *
          (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4 := by
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hS.exists_norm_action_pairMinimiser_sub_le hK
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨δ, 252 * C₂, ϱ,
    min (min c₁ K.a₁v) (min 1 (min (1 / 512 / (Real.sqrt N * (L ^ 2 * K.B₃ + 1)))
      (1 / 8192 / (C₂ + 1)))), hδ, by positivity, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ m hm W₁ W₂ s κ hs hsa h ζ w₀ hw₀
    hζ Q hQ κ' hκ' hrow
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  simp only [le_min_iff] at hac
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL m
    (hX.realLabelData hL 𝔫 Z.data Z.coord m)
  have hUreg := H.axialMinimiser_mem_regularFields
    (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) ha
    (hac.1.2.trans h𝔫.a₁v_eq.ge) (hZ.isRegularData m (by omega))
  rw [← hU'] at hUreg
  obtain rfl := h𝔫.L_eq
  have hlog2 : s < Real.log 2 := by linarith [Real.log_two_gt_d9, hac.2.1]
  have hC₂s : C₂ * s ≤ 1 / 8192 := by
    have := (le_div_iff₀ (by positivity)).1 hac.2.2.2
    have : C₂ * (9 * s) ≤ C₂ * a := mul_le_mul_of_nonneg_left hsa hC₂
    have : 0 ≤ C₂ * s := by positivity
    linarith
  have hαin : Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 1 / 512 := by
    have h := (le_div_iff₀ (by positivity)).1 hac.2.2.1
    have : 0 ≤ Real.sqrt N * a := by positivity
    linarith
  -- rows of at most `y` have the growth `δ'` with the number `y`
  have hgrow {b : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom → Matrix (Fin N) (Fin N) ℂ} {y δ' : ℝ}
      (hδ' : 0 ≤ δ') (hy : 0 ≤ y) (hb : ∀ c, ‖b c‖ ≤ y) (z : Site C.size) :
      (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE b δ' y z := fun c ↦
    (hb c).trans (le_mul_of_one_le_right hy (Real.one_le_exp
      (mul_nonneg hδ' ((hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _))))
  have hsup {W : ComplexData N C.toScales} (hW : ∀ i (hi : i ≤ C.k),
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W i))
      (c) : ‖hX.stageRows hL 𝔫 Z m W c‖ ≤ s :=
    (norm_le_pi_norm _ c).trans (ComplexData.layerRows_toLayer_mem_rowPolydiscC hs hlog2 hW).2
  have key := H₁ hMc hϱ h𝔫 h𝔱 ha hac.1.1 hZ (m := m) (by omega) hs hsa h.isMoveOn_left
    h.isMoveOn_right subset_rfl (w₀ := fun _ ↦ w₀) (fun _ ↦ hw₀) hζ hQ
    (α := fun _ ↦ (C.L : ℝ) ^ 2 * (K.B₃ * a)) (β := fun _ ↦ s)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ hαin)
    (fun p hp _ ↦ DomainSeq.plaqDev_extend_le_of_mem_regularFields_sc _ _ (by positivity) hUreg 1
      hp) (fun _ _ ↦ hs) (fun _ _ ↦ by linarith) hκ'
    (fun _ _ ↦ hgrow hδ.le hs (hsup h.isMoveOn_left) _)
    (fun _ _ ↦ hgrow hδ.le hs (hsup h.isMoveOn_right) _) hrow
  refine key.trans ?_
  have hbr : Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) + 80 * (C₂ * s) ≤ 1 := by linarith
  calc _ ≤ 252 * ∑ x ∈ Q, w₀ * (C₂ * κ' x * 1 *
        (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) (by norm_num)
        have := hκ' x hx
        gcongr
    _ = _ := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring

/-- **The action on the plaquettes away from the old region responds little to data near it** (Core,
`prop:wilson-local-complex`, Step B, (B1)(iii)): there are `C₁ ≥ 0`, `δ > 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` and `Kd` only, with the following property.  Let `M_c ≥ ϱ`, let the
data at the real centre `Z` be regular with the constant `a ≤ c₀`, and let `W₁` and `W₂ = e^{iY}W₁`,
`‖Y‖ ≤ κ`, be data of the stage `m` near those of the centre (`Label.IsSmallOld.IsStageMovePair`)
which differ only at bonds within `½σ` of `W_h^{∼2}`, `σ` the side of the cubes of `𝗋_{h+1}`.  Let
`|ζ| ≤ w₀` be a weight which vanishes at the plaquettes in `Y_h = W_h^{∼3}`, and `A` a set of sites
which contains the base points of the plaquettes of `X` with `ζ ≠ 0`.  Then

`|A(ζ, U^{ax}_X(W₂)) - A(ζ, U^{ax}_X(W₁))| ≤ C₁ w₀ κ 𝒩ˢ(A) e^{-δ L M R_{h+1}}`,

with the number `𝒩ˢ(A)` of the sites of `A` in the units of the layers of the first stage, which is
`𝒩ˢ_X` for `A = X`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_away_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ c₀ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, m ≤ P.depth →
      ∀ {W₁ W₂ : ComplexData N C.toScales} {s κ : ℝ}, 0 ≤ s → 9 * s ≤ a →
      hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ → κ ≤ c₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 → ∃ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
          2 * dinf w ((C.cells i hi).centre b.2) ≤
            C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) →
      ∀ {A : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 → p.1 ∈ A) →
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁)‖ ≤
        C₁ * w₀ * κ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount A *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by
  classical
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hS.exists_norm_action_pairMinimiser_sub_le_sum hK
  refine ⟨C₂ * 48 * Real.exp δ, δ / 6, ϱ, min c₁ (1 / 16), by positivity, by positivity,
    by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ m hm W₁ W₂ s κ hs hsa h hκc hdiff ζ w₀ hw₀
    hζ hζY A hA
  have hκ := h.nonneg
  simp only [le_min_iff] at hac hκc
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  -- rows of at most `48 κ` have the growth `δ / 2` with this number
  have hgrow (z : Site C.size) : (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE
      (hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) (δ / 2) (48 * κ) z := fun c ↦
    (h.norm_stageRows_sub_le (by linarith [hac.2]) hκc.2 c).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
        (mul_nonneg (by positivity) ((hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _))))
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Site C.size), Q = {x ∈ A |
      ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ dinf w x + 1} := ⟨_, rfl⟩
  have hrow (x) (hx : x ∈ Q) : (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE
      (hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) δ
        (48 * κ * Real.exp (-(δ / 2 * (T / 3 - 2))))
        (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x) := by
    rw [hQ, mem_filter] at hx
    have key := (hgrow (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)).of_le_siteDist
        (ε := δ / 2) (ρ := T / 3 - 2) (by positivity) (by positivity) fun c hc ↦ by
          obtain ⟨w, hw, hwc⟩ := hdiff _ c.2.1 _
            ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c) fun e ↦
              hc (Label.IsSmallOld.stageRows_sub_eq_zero e)
          replace hwc : 2 * dinf w ((hX.stageLocalSeq hL 𝔫 m).lbondCentre c) ≤
            C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := hwc
          have hxw := hx.2 w hw
          have h₁ := hX.div_three_le_siteDist hL 𝔫 hm
            (x := (hX.stageLocalSeq hL 𝔫 m).lbondCentre c) (y := x) (fun w' hw' ↦
              Label.mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hw (by
                have := dinf_triangle w ((hX.stageLocalSeq hL 𝔫 m).lbondCentre c) w'
                omega)) (by
              have := dinf_triangle w ((hX.stageLocalSeq hL 𝔫 m).lbondCentre c) x
              omega)
          have h₂ := (hX.stageLocalSeq hL 𝔫 m).siteDist_bc_le x
          have h₃ := (hX.stageLocalSeq hL 𝔫 m).siteDist_triangle x
            (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)
            ((hX.stageLocalSeq hL 𝔫 m).lbondCentre c)
          rw [← hT, DomainSeq.siteDist_comm] at h₁
          linarith
    rwa [add_halves] at key
  -- the plaquettes off the support lie in `Y_h`
  have hsupp := plaquettesIn_mono (ℓ.componentSupport_subset X)
  have hzero (p) (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
      (hp' : p ∉ plaquettesIn (ℓ.componentSupport X)) : ζ p = 0 := by_contra fun h0 ↦
    hp' (hX.mem_plaquettesIn_componentSupport (k := 2) hp (hζY p hp h0))
  rw [plaquetteActionOn_eq_of_subset (ℓ.componentSupport_subset X) hzero,
    plaquetteActionOn_eq_of_subset (ℓ.componentSupport_subset X) hzero]
  have key := H₁ hMc hϱ h𝔫 h𝔱 ha hac.1 hZ hm hs hsa h hw₀ (fun p hp ↦ hζ p (hsupp hp)) (Q := Q)
    (fun p hp h0 ↦ ?_)
    (fun _ _ ↦ by positivity) hrow
  · refine key.trans ?_
    have hEe : Real.exp (-(δ / 2 * (T / 3 - 2))) = Real.exp δ * Real.exp (-(δ / 6 * T)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← hT, hEe]
    have hcount : ∑ x ∈ Q, (C.spacing 0 /
        C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4 ≤
        (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount A := by
      refine le_trans ?_ (hX.scaledSiteCount_stageLocalSeq_le hL 𝔫 m _)
      rw [DomainSeq.scaledSiteCount_eq_sum]
      exact sum_le_sum_of_subset_of_nonneg (hQ ▸ filter_subset _ _) fun _ _ _ ↦ by positivity
    rw [← mul_sum]
    calc _ ≤ C₂ * w₀ * (48 * κ * (Real.exp δ * Real.exp (-(δ / 6 * T))) *
          (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount A) := by gcongr
      _ = _ := by ring
  · -- a plaquette outside `Y_h` has a corner outside `W_h^{∼3}`
    replace hp := hsupp hp
    obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
    obtain ⟨y, hy, hy₃⟩ := not_subset.1 fun h' ↦ hζY p hp h0 (mem_plaquettesIn.2 ⟨hlt, h'⟩)
    rw [hQ, mem_filter]
    refine ⟨hA p hp h0, fun w hw ↦ ?_⟩
    have h₁ := Label.distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 w hw y (mem_compl.2 hy₃)
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1
      (plaqCorners_subset_siteNbhd hlt.ne (mem_singleton_self p.1) (mem_plaqCorners_self ..) hy)
    rw [mem_singleton.1 hz] at hyz
    have := dinf_triangle w p.1 y
    have := dinf_comm y p.1
    omega

end CoreLean.WilsonLoop
