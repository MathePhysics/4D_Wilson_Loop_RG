module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.CriticalActionComparison
public import CoreLean.WilsonLoop.Core.OldRegionRowGrowth

/-!
# A plaquette away from the old region at real fields — `prop:wilson-local-complex`, (B0)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B0).  Let `U^♮_0` be the reference field of the box and `U''` the configuration of the last stage
at `B' = 0`, both with values in `G`.  On `Y = X ∩ (W_h^{∼1})ᶜ` they are critical for the sequence
`{Ω^Y_i}`, and their averages differ on the boundary bonds in `W_h^{∼2} \ W_h^{∼1}` only.  So one
term of the action changes from the one to the other by the exponential of the weighted distance of
the plaquette from these bonds (`prop:comparison`(ii)).

The estimate is for one plaquette, as it is continued to complex averages plaquette by plaquette.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_lastStage_sub_le`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B0)), `prop:last-tests` ("Away from the old region"),
  `prop:comparison`(ii), `lem:last-tests-supports`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

/-- The action on a support with the weight `1` of one of its plaquettes is the term of this
plaquette. -/
theorem plaquetteActionOn_single {N m : ℕ} [NeZero m] {W : Finset (Site m)}
    {p : Site m × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) (U : Config N m) :
    plaquetteActionOn W (Pi.single p 1) U = actionTerm U p.2.1 p.2.2 p.1 := by
  rw [plaquetteActionOn, sum_eq_single_of_mem p hp fun q _ hq ↦ by
    rw [Pi.single_eq_of_ne hq, Complex.ofReal_zero, zero_mul], Pi.single_eq_same,
    Complex.ofReal_one, one_mul]

/-- The term of a plaquette with its corners in `W` reads a configuration on the bonds in `W`. -/
theorem actionTerm_congr_of_bondsIn {N m : ℕ} [NeZero m] {W : Finset (Site m)}
    {p : Site m × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) {U U' : Config N m}
    (h : ∀ b ∈ bondsIn W, U b.1 b.2 = U' b.1 b.2) :
    actionTerm U p.2.1 p.2.2 p.1 = actionTerm U' p.2.1 p.2.2 p.1 := by
  rw [actionTerm, actionTerm, plaq_congr_of_bondsIn h (mem_plaquettesIn.1 hp).2]

/-- The term of a plaquette with its corners in `W` reads a gauge field on `W` only. -/
theorem actionTerm_extend_restrict {N m : ℕ} [NeZero m] {G : GaugeGroup N} {W : Finset (Site m)}
    {p : Site m × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) (B U : GField G m) :
    actionTerm ((SupportField.restrict W U).extend B).toConfig p.2.1 p.2.2 p.1 =
      actionTerm U.toConfig p.2.1 p.2.2 p.1 :=
  actionTerm_congr_of_bondsIn hp fun b hb ↦ by
    rw [GField.toConfig_apply, SupportField.extend_of_mem B _ hb]
    rfl

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The averages of `U''` and `U^♮_0` at `B' = 0`** (Core, the proof of `prop:wilson-terms`, and
`prop:last-tests`, "Away from the old region"): on `Y` those of `U''` are `e^{iB}` times those of
`U^♮_0`, where the rows of `B` are at most `2 (C_s B₃ a + 2ϑ)`, and vanish off the boundary bonds
in `boxHoleRim`.  So, seen from a site at the weighted distance `d` from these bonds, they have
every growth `δ` with the number `2 (C_s B₃ a + 2ϑ) e^{-δd}`. -/
theorem Label.IsSmallOld.LastStageReference.exists_rowGrowthLE_of_zero {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {eMc : ℕ}
    {α a ϑ Cs cs : ℝ} {W₀ : Data G C.toScales} {U₀ F : GField G C.size}
    (h : hX.LastStageReference hL 𝔫 α a 0 ϑ (fun _ _ ↦ 0) W₀ U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs)
    (hΔ : Cs * (K.B₃ * a) + 2 * ϑ ≤ r)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W₀) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      (Data.averages 𝔫.cubeTest.hr F).EqOnLayers (hX.boxHoleSeq hL 𝔫)
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
        (Data.expMul hG B (Data.averages 𝔫.cubeTest.hr U₀)) ∧
      ‖(hX.boxHoleSeq hL 𝔫).lieRows hG B‖ ≤ 2 * (Cs * (K.B₃ * a) + 2 * ϑ) ∧
      ∀ {δ d : ℝ} {y : Site C.size}, 0 ≤ δ →
        (∀ i (hi : i ≤ C.k) b, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
            (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
          d ≤ (hX.boxHoleSeq hL 𝔫).siteDist y ((C.cells i hi).centre b.2)) →
        (hX.boxHoleSeq hL 𝔫).RowGrowthLE ((hX.boxHoleSeq hL 𝔫).lieRows hG B) δ
          (2 * (Cs * (K.B₃ * a) + 2 * ϑ) * Real.exp (-(δ * d))) y := by
  have hΔ₀ : 0 ≤ 2 * (Cs * (K.B₃ * a) + 2 * ϑ) := by
    have := h.a_nonneg
    have := h.ϑ_nonneg
    have := K.B₃_nonneg
    have := hs.one_le
    positivity
  obtain ⟨B, hEq, hB, hB'⟩ := h.exists_eqOnLayers_expMul hS h𝔱 hs ha hacs (by rwa [add_zero]) hF
  simp only [add_zero] at hB
  have hrow : ‖(hX.boxHoleSeq hL 𝔫).lieRows hG B‖ ≤ 2 * (Cs * (K.B₃ * a) + 2 * ϑ) :=
    (pi_norm_le_iff_of_nonneg hΔ₀).2 fun _ ↦ hB _ _
  refine ⟨B, hEq, hrow, fun {δ d y} hδ hd ↦ ?_⟩
  have h₀ : (hX.boxHoleSeq hL 𝔫).RowGrowthLE ((hX.boxHoleSeq hL 𝔫).lieRows hG B) 0
      (2 * (Cs * (K.B₃ * a) + 2 * ϑ)) y := fun c' ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]
    exact (norm_le_pi_norm _ c').trans hrow
  have h₂ := h₀.of_le_siteDist (ρ := d) hΔ₀ hδ fun c' hc' ↦ ?_
  · rwa [zero_add] at h₂
  refine hd c'.scale c'.2.1 (c'.1.2.2, (hX.boxHoleSeq hL 𝔫).lbondSite c')
    (by_contra fun hn ↦ hc' ?_)
  have h₁ := hB' c'.scale c'.2.1 _ hn
  rw [hX.boxLieField_zero hL] at h₁
  exact (congrArg LieSpace.val h₁).trans (map_zero _)

/-- **One plaquette away from the old region, at real fields** (Core, `prop:wilson-local-complex`,
Step B, (B0), on the real slice): there are `δ > 0`, `C₀ ≥ 0`, `ϱ` and `c > 0`, depending on the
numbers `K` and `Kd` only, with the following property.  Let `M_c ≥ ϱ`, and let `W₀` be the data of
the last stage at `B' = 0` with the reference field `U^♮_0` (`Label.IsSmallOld.LastStageReference`),
where the numbers `α`, `a` and `ϑ` are at most `c`.  Let `p` be a plaquette in `X ∩ (W_h^{∼1})ᶜ`
based at `x`, of the layer `i` of `{Ω^Y_i}`, and let the weighted distance of the block of `x` from
the boundary bonds in `W_h^{∼2} \ W_h^{∼1}` be at least `d`.  Then the terms of `p` in the actions
of the configuration `U''` of the last stage and of `U^♮_0` differ by at most
`C₀ (a₀/a_i)⁴ e^{-δd}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_lastStage_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₀ ϱ c : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {α a ϑ : ℝ} {W₀ : Data G C.toScales}
        {U₀ : GField G C.size},
      hX.LastStageReference hL 𝔫 α a 0 ϑ (fun _ _ ↦ 0) W₀ U₀ → α ≤ c → a ≤ c → ϑ ≤ c →
      ∀ {p : Site C.size × Fin 4 × Fin 4},
      p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) →
      ∀ {d : ℝ}, (∀ i (hi : i ≤ C.k) b, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
        d ≤ (hX.boxHoleSeq hL 𝔫).siteDist
          (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq p.1) ((C.cells i hi).centre b.2)) →
      ‖actionTerm ((hX.localMinimiser hL 𝔫 P.depth W₀).extend 1).toConfig p.2.1 p.2.2 p.1 -
          actionTerm U₀.toConfig p.2.1 p.2.2 p.1‖ ≤
        C₀ * (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ * d)) := by
  classical
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨δ, C₁, ϱ, c₁, hδ, hC₁, hc₁, H⟩ := hS.exists_norm_plaquetteActionOn_critical_sub_le hK
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hcs := hs.pos
  have ha₁ := K.a₁v_pos
  have hB₃ := K.B₃_nonneg
  have hreg₀ := regAvgSmallConst_pos (N := N) (G := G) hr.pos (zero_lt_one.trans K.one_lt_L)
  have hrpos := hr.pos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Cs * K.B₃ + 2 := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (K.a₁v) (cs / (K.B₃ + 1))) (min (min (r / m) (c₁ / (2 * m)))
    (min (regAvgSmallConst G r L / ((L : ℝ) ^ 2 + 1)) (c₁ / (2 * (L : ℝ) ^ 2 + 1)))) := ⟨_, rfl⟩
  have hcle := hc.le
  simp only [le_min_iff] at hcle
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hcle
  rw [le_div_iff₀ (by positivity)] at h₂ h₃ h₄ h₅ h₆
  refine ⟨δ, C₁ * (2 * r), ϱ, c, hδ, by positivity, by rw [hc]; positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX α a ϑ W₀ U₀ h hα ha hϑ p hp d hd
  have hα₀ := h.α_nonneg
  have ha₀ := h.a_nonneg
  have hϑ₀ := h.ϑ_nonneg
  obtain ⟨F, hF₀⟩ : ∃ F, F = (hX.localMinimiser hL 𝔫 P.depth W₀).extend 1 := ⟨_, rfl⟩
  have hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W₀ := by
    rw [hF₀, SupportField.restrict_extend]
  have hΔ : Cs * (K.B₃ * a) + 2 * ϑ ≤ m * c := by
    rw [hm]
    nlinarith [mul_nonneg hCs.le hB₃]
  obtain ⟨B, hEq, hB, hrow⟩ := h.exists_rowGrowthLE_of_zero h𝔫 h𝔱 hs (ha.trans h₁) (by nlinarith)
    (by linarith) hF
  have hU₀ := h.isCritical_restrict h𝔫
  have hU := Label.IsSmallOld.isCritical_restrict_lastStage h𝔫 (ha.trans h₁) h.isRegularData hF
  rw [h𝔫.a₀v_eq] at hU₀ hU
  have hfits := h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) (hX.boxHoleSeq hL 𝔫)
  have he : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq, h𝔫.L_eq]
  have hRM : (L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq, h𝔫.L_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (L : ℝ) ^ eMc by positivity]
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hreg := (h.isRegularData_averages h𝔫 (by nlinarith [sq_nonneg (C.L : ℝ)])).mono
    (show _ ≤ c₁ by nlinarith [sq_nonneg (C.L : ℝ)])
  have key : ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
          (Pi.single p 1) ((SupportField.restrict
            ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
              F).extend 1).toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
          (Pi.single p 1) ((SupportField.restrict
            ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
              U₀).extend 1).toConfig‖ ≤ _ :=
    H hfits he le_rfl (hϱ.trans hRM) (h𝔫.boxHoleSupport hX hL) hreg
    (hB.trans (by linarith)) hEq hU₀ hU
    subset_rfl (ζ := Pi.single p 1) (w₀ := 1) (fun _ ↦ zero_le_one)
    (fun q _ ↦ by
      by_cases hq : q = p
      · rw [hq, Pi.single_eq_same, abs_one, Pi.one_apply]
      · rw [Pi.single_eq_of_ne hq, abs_zero]
        exact zero_le_one)
    (Q := {p.1}) (fun q _ hq ↦ by
      by_cases h : q = p
      · rw [h, mem_singleton]
      · exact absurd (Pi.single_eq_of_ne h _) hq)
    (κ := fun _ ↦ 2 * (Cs * (K.B₃ * a) + 2 * ϑ) * Real.exp (-(δ * d)))
    (fun _ _ ↦ by positivity) (fun x hx ↦ by rw [mem_singleton.1 hx]; exact hrow hδ.le hd)
  rw [sum_singleton, Pi.one_apply, one_mul, plaquetteActionOn_single hp,
    plaquetteActionOn_single hp, actionTerm_extend_restrict hp, actionTerm_extend_restrict hp,
    hF₀] at key
  refine key.trans ?_
  have := C.spacing_pos ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)
  have := C.spacing_pos 0
  calc _ = C₁ * (2 * (Cs * (K.B₃ * a) + 2 * ϑ)) *
        (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ * d)) := by ring
    _ ≤ _ := by gcongr; linarith

end CoreLean.WilsonLoop
