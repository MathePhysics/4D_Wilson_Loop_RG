module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.CriticalActionComparison
public import CoreLean.WilsonLoop.Core.LastStagePair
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

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_critical_sub_le`: one
  plaquette of two critical fields on a support.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_lastStage_sub_le`: the
  configuration of the last stage and `U^♮_0`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_isLastStagePair_sub_le`: two
  configurations of the last stage whose data agree off `W_h^{∼1}`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B0), (B1)(ii)), `prop:last-tests` ("Away from the
  old region"), `prop:comparison`(ii), `lem:last-tests-supports`.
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

/-- **One plaquette of two critical fields** (Core, `prop:comparison`(ii)): there are `δ > 0`,
`C₀ ≥ 0`, `ϱ` and `c > 0`, depending on the numbers `K` and `Kd` only, with the following property.
Let `F₁` and `F₂` be critical on a support `W` of a sequence of domains for the data `V₁` and `V₂`,
where `V₁` is regular with the constant `c` and `V₂ = e^{iB}V₁` with rows of `B` of at most
`m ≤ c`.  Let `p` be a plaquette in `W`, based at `x` of the layer `i`, and let the weighted
distance of the block of `x` from the bonds `b` with `B(b) ≠ 0` be at least `d`.  Then the terms of
`p` in the actions of the two fields differ by at most `C₀ m (a₀/a_i)⁴ e^{-δd}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_critical_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₀ ϱ c : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}
      (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
      {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      (W : D.Support K.eM₁ h𝔫.eM₁_le K.R₂) {Y : Finset (Site C.size)}, W.sites = Y →
      ∀ {V₁ V₂ : Data G C.toScales} {F₁ F₂ : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr D Y V₁ c →
      IsCritical 𝔫.cubeTest.hr D Y 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₁
        (SupportField.restrict _ F₁) →
      IsCritical 𝔫.cubeTest.hr D Y 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₂
        (SupportField.restrict _ F₂) →
      ∀ {B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG} {m : ℝ}, 0 ≤ m → m ≤ c →
      ‖D.lieRows hG B‖ ≤ m → V₂.EqOnLayers D Y (Data.expMul hG B V₁) →
      ∀ {p : Site C.size × Fin 4 × Fin 4}, p ∈ plaquettesIn Y → ∀ {d : ℝ},
      (∀ b, D.lieRows hG B b ≠ 0 →
        d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq p.1) (D.lbondCentre b)) →
      ‖actionTerm F₂.toConfig p.2.1 p.2.2 p.1 - actionTerm F₁.toConfig p.2.1 p.2.2 p.1‖ ≤
        C₀ * m * (C.spacing 0 / C.spacing (D.toDomSeq.sc p.1)) ^ 4 * Real.exp (-(δ * d)) := by
  classical
  obtain ⟨δ, C₁, ϱ, c, hδ, hC₁, hc, H⟩ := hS.exists_norm_plaquetteActionOn_critical_sub_le hK
  refine ⟨δ, C₁, ϱ, c, hδ, hC₁, hc, ?_⟩
  intro eMc hMc hϱ C 𝔫 h𝔫 D W Y hY V₁ V₂ F₁ F₂ hreg hF₁ hF₂ B m hm hmc hB hEq p hp d hd
  subst hY
  rw [h𝔫.a₀v_eq] at hF₁ hF₂
  have hfits := h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) D
  have he : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq, h𝔫.L_eq]
  have hRM : (L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq, h𝔫.L_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (L : ℝ) ^ eMc by positivity]
  have hrow : D.RowGrowthLE (D.lieRows hG B) δ (m * Real.exp (-(δ * d)))
      (SmallFieldBlocks.bc D.toDomSeq p.1) := by
    have h₀ : D.RowGrowthLE (D.lieRows hG B) 0 m (SmallFieldBlocks.bc D.toDomSeq p.1) :=
      fun b ↦ by
        rw [zero_mul, Real.exp_zero, mul_one]
        exact (norm_le_pi_norm _ b).trans hB
    simpa only [zero_add] using h₀.of_le_siteDist hm hδ.le hd
  obtain rfl := h𝔫.r_eq
  have key : ‖plaquetteActionOn W.sites (Pi.single p 1)
        ((SupportField.restrict W.sites F₂).extend 1).toConfig -
      plaquetteActionOn W.sites (Pi.single p 1)
        ((SupportField.restrict W.sites F₁).extend 1).toConfig‖ ≤ _ :=
    H hfits he le_rfl (hϱ.trans hRM) W hreg (hB.trans hmc) hEq hF₁ hF₂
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
    (κ := fun _ ↦ m * Real.exp (-(δ * d)))
    (fun _ _ ↦ by positivity) (fun x hx ↦ by rw [mem_singleton.1 hx]; exact hrow)
  rw [sum_singleton, Pi.one_apply, one_mul, plaquetteActionOn_single hp,
    plaquetteActionOn_single hp, actionTerm_extend_restrict hp, actionTerm_extend_restrict hp]
    at key
  exact key.trans_eq (by ring)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Rows which vanish off the boundary bonds** (Core, the proof of `prop:last-tests`, "Away from
the old region"): let `B` be a field on the bonds of `{Ω^Y_i}` with `|B| ≤ m`, which vanishes off
the boundary bonds in `boxHoleRim`.  Its rows are at most `m`, and the distance of a site from the
boundary bonds bounds that from the rows which are not `0`. -/
theorem Label.IsSmallOld.lieRows_boxHoleSeq_of_eq_zero {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG} {m : ℝ} (hm : 0 ≤ m)
    (hB : ∀ i b, ‖LieSpace.val (B i b)‖ ≤ m)
    (hB₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.boxHoleSeq hL 𝔫).layerBonds i hi,
      ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b → B i b = 0) :
    ‖(hX.boxHoleSeq hL 𝔫).lieRows hG B‖ ≤ m ∧ ∀ {y : Site C.size} {d : ℝ},
      (∀ i (hi : i ≤ C.k) b, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
        d ≤ (hX.boxHoleSeq hL 𝔫).siteDist y ((C.cells i hi).centre b.2)) →
      ∀ b, (hX.boxHoleSeq hL 𝔫).lieRows hG B b ≠ 0 →
        d ≤ (hX.boxHoleSeq hL 𝔫).siteDist y ((hX.boxHoleSeq hL 𝔫).lbondCentre b) :=
  ⟨(pi_norm_le_iff_of_nonneg hm).2 fun _ ↦ hB _ _, fun hd b hb ↦
    hd b.scale b.2.1 (b.1.2.2, (hX.boxHoleSeq hL 𝔫).lbondSite b) (by_contra fun hn ↦ hb
      ((congrArg LieSpace.val (hB₀ b.scale b.2.1 _
        ((hX.boxHoleSeq hL 𝔫).mem_layerBonds_lbondSite b) hn)).trans (map_zero _)))⟩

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
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨δ, C₁, ϱ, c₁, hδ, hC₁, hc₁, H⟩ := hS.exists_norm_actionTerm_critical_sub_le hK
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
  refine ⟨δ, C₁ * c₁, ϱ, c, hδ, by positivity, by rw [hc]; positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX α a ϑ W₀ U₀ h hα ha hϑ p hp d hd
  have hα₀ := h.α_nonneg
  have ha₀ := h.a_nonneg
  have hϑ₀ := h.ϑ_nonneg
  have hF : SupportField.restrict _ ((hX.localMinimiser hL 𝔫 P.depth W₀).extend 1) =
      hX.localMinimiser hL 𝔫 P.depth W₀ := SupportField.restrict_extend _ _
  have hΔ : Cs * (K.B₃ * a) + 0 + 2 * ϑ ≤ m * c := by
    rw [hm]
    nlinarith [mul_nonneg hCs.le hB₃]
  obtain ⟨B, hEq, hB, hB₀⟩ := h.exists_eqOnLayers_expMul h𝔫 h𝔱 hs (ha.trans h₁) (by nlinarith)
    (by linarith) hF
  have hreg := (h.isRegularData_averages h𝔫 (by
    rw [h𝔫.r_eq, h𝔫.L_eq]
    nlinarith [sq_nonneg (L : ℝ)])).mono
      (show _ ≤ c₁ by rw [h𝔫.L_eq]; nlinarith [sq_nonneg (L : ℝ)])
  obtain ⟨hBn, hBd⟩ := Label.IsSmallOld.lieRows_boxHoleSeq_of_eq_zero hc₁.le
    (fun i b ↦ (hB i b).trans (by linarith)) fun i hi b _ hb ↦
      (hB₀ i hi b hb).trans (congrFun (congrFun (hX.boxLieField_zero hL) i) b)
  have hU := Label.IsSmallOld.isCritical_restrict_lastStage h𝔫 (ha.trans h₁) h.isRegularData hF
  have key := H hMc hϱ h𝔫 (h𝔫.boxHoleSupport hX hL) (h𝔫.boxHoleSupport_sites hX hL) hreg
    (h.isCritical_restrict h𝔫) hU hc₁.le le_rfl hBn hEq hp (hBd hd)
  exact key.trans_eq (by ring)

/-- **One plaquette of two configurations of the last stage** (Core, the proof of
`prop:wilson-terms`, step (5b), and of `prop:wilson-local-complex`, Step B, (B1)(ii)): there are
`δ > 0`, `C₀ ≥ 0`, `ϱ` and `c > 0`, depending on the numbers `K` and `Kd` only, with the following
property.  Let the data `W₁` and `W₂` of the last stage be regular with the constant `a ≤ c` and
agree on the bonds of the layers with no end in `W_h^{∼1}`, and let `F₁` and `F₂` be the minimal
configurations for them.  For a plaquette `p` in `X ∩ (W_h^{∼1})ᶜ` as in
`exists_norm_actionTerm_lastStage_sub_le`, the terms of `p` in the two actions differ by at most
`C₀ (a₀/a_i)⁴ e^{-δd}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_isLastStagePair_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₀ ϱ c : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {a : ℝ} {W₁ W₂ : Data G C.toScales}
        {F₁ F₂ : GField G C.size}, hX.IsLastStagePair hL 𝔫 a W₁ W₂ F₁ F₂ → a ≤ c →
      ∀ {p : Site C.size × Fin 4 × Fin 4},
      p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) →
      ∀ {d : ℝ}, (∀ i (hi : i ≤ C.k) b, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
        d ≤ (hX.boxHoleSeq hL 𝔫).siteDist
          (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq p.1) ((C.cells i hi).centre b.2)) →
      ‖actionTerm F₂.toConfig p.2.1 p.2.2 p.1 - actionTerm F₁.toConfig p.2.1 p.2.2 p.1‖ ≤
        C₀ * (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ * d)) := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨δ, C₁, ϱ, c₁, hδ, hC₁, hc₁, H⟩ := hS.exists_norm_actionTerm_critical_sub_le hK
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hcs := hs.pos
  have ha₁ := K.a₁v_pos
  have hB₃ := K.B₃_nonneg
  have hreg₀ := regAvgSmallConst_pos (N := N) (G := G) hr.pos (zero_lt_one.trans K.one_lt_L)
  have hrpos := hr.pos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (Cs * K.B₃) + 1 := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (K.a₁v) (cs / (K.B₃ + 1))) (min (min (r / m) (c₁ / m))
    (min (regAvgSmallConst G r L / ((L : ℝ) ^ 2 * K.B₃ + 1))
      (c₁ / (2 * ((L : ℝ) ^ 2 * K.B₃) + 1)))) := ⟨_, rfl⟩
  have hcle := hc.le
  simp only [le_min_iff] at hcle
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hcle
  rw [le_div_iff₀ (by positivity)] at h₂ h₃ h₄ h₅ h₆
  refine ⟨δ, C₁ * c₁, ϱ, c, hδ, by positivity, by rw [hc]; positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX a W₁ W₂ F₁ F₂ h ha p hp d hd
  have ha₀ := h.nonneg
  have hBa : 0 ≤ K.B₃ * a := mul_nonneg hB₃ ha₀
  have hBc : K.B₃ * a ≤ K.B₃ * c := mul_le_mul_of_nonneg_left ha hB₃
  have hCB : Cs * (K.B₃ * a) ≤ Cs * (K.B₃ * c) := mul_le_mul_of_nonneg_left hBc hCs.le
  have hLB : (L : ℝ) ^ 2 * (K.B₃ * a) ≤ (L : ℝ) ^ 2 * (K.B₃ * c) :=
    mul_le_mul_of_nonneg_left hBc (sq_nonneg _)
  have hCB₀ : 0 ≤ Cs * (K.B₃ * a) := mul_nonneg hCs.le hBa
  have hc₀ : 0 ≤ c := ha₀.trans ha
  rw [hm] at h₃ h₄
  obtain ⟨B, hEq, hB, hB₀⟩ := h.exists_eqOnLayers_expMul h𝔫 h𝔱 hs (ha.trans h₁) (by linarith)
    (by linarith)
  have hreg := (Label.IsSmallOld.isRegularData_averages_lastStage h𝔫 ha₀ (ha.trans h₁)
    h.isRegularData_left h.restrict_left (by rw [h𝔫.r_eq, h𝔫.L_eq]; linarith)).mono
      (show _ ≤ c₁ by rw [h𝔫.L_eq]; linarith)
  obtain ⟨hBn, hBd⟩ := Label.IsSmallOld.lieRows_boxHoleSeq_of_eq_zero hc₁.le
    (fun i b ↦ (hB i b).trans (by linarith)) hB₀
  have hU₁ := Label.IsSmallOld.isCritical_restrict_lastStage h𝔫 (ha.trans h₁)
    h.isRegularData_left h.restrict_left
  have hU₂ := Label.IsSmallOld.isCritical_restrict_lastStage h𝔫 (ha.trans h₁)
    h.isRegularData_right h.restrict_right
  have key := H hMc hϱ h𝔫 (h𝔫.boxHoleSupport hX hL) (h𝔫.boxHoleSupport_sites hX hL) hreg
    hU₁ hU₂ hc₁.le le_rfl hBn hEq hp (hBd hd)
  exact key.trans_eq (by ring)

end CoreLean.WilsonLoop
