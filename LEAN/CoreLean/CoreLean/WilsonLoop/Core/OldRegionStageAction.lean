module

public import CoreLean.WilsonLoop.Core.ComplexComparisonPair
public import CoreLean.WilsonLoop.Core.OldRegionWeight
public import CoreLean.WilsonLoop.Core.StageActionSupport

/-!
# The response of the action of a stage to its data — `prop:wilson-local-complex`, Step B

Step B of the proof of `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the first order of the action of the plaquettes
near the old region, or away from it, in the fields of a small and old component at complex data.
Here the action of the configuration `c^{(m)}_X` of a stage is compared at two complex data of the
stage near those of the real centre, for any weight, with bounds which depend on the site.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_pairMinimiser_sub_le`: any
  weight.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_oldNbhd_sub_le`: the plaquettes
  of `Y_h`, for a change of the data far from the old region, as in (B1)(iv).

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(iii)–(iv)), `prop:comparison`(ii),
  `lem:weighted-action`, `lem:distance`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The rows of complex data against the data of the centre** at the bonds of the layers of the
stage `m` (Core, `prop:wilson-local-complex`, Step 1: the function `B̂_m`). -/
abbrev Label.IsSmallOld.stageRows {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (m : ℕ)
    (W : ComplexData N C.toScales) : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom → Mat :=
  layerRows (W.toLayer (hX.stageLocalSeq hL 𝔫 m))
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex.toLayer (hX.stageLocalSeq hL 𝔫 m))

/-- **The action of a stage at two complex data** (Core, `prop:wilson-local-complex`, Step B, (B1),
by `prop:comparison`(ii) and `lem:weighted-action`): there are `δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` and `Kd` only, with the following property.  Let `M_c ≥ ϱ`, let the
data at the real centre `Z` be regular with the constant `a ≤ c₀`, and let `W₁`, `W₂` be complex
data which on the bonds of the layers of the stage `m` are moves of those of the centre by at most
`s`, `9s ≤ a`.  Let `|ζ| ≤ ω_x` be a weight on the plaquettes in `Y ⊆ X ∩ W⁺` based at `x` which
vanishes unless `x` lies in `Q`, and let the plaquettes `p` of nonzero weight of the configuration
`c^{(m)}` of the centre have `|c^{(m)}(∂p) - 1| ≤ α_x (a₀/a_i)²`, `i` the layer of `x`.  Let the
rows `b₁`, `b₂` of `W₁`, `W₂` against the data of the centre have from every `x` in `Q` the growth
`δ` with the number `β_x`, `C β_x < 1/4096`, and `b₂ - b₁` with the number `κ_x`.  Then

`|A(ζ, U^{ax}_X(W₂)) - A(ζ, U^{ax}_X(W₁))| ≤
  252 ∑_{x ∈ Q} ω_x C κ_x (√𝗇 α_x + 80 C β_x)(a₀/a_i)⁴`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_pairMinimiser_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₂ ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, P.oldOrder n + m ≤ n →
      ∀ {W₁ W₂ : ComplexData N C.toScales} {s : ℝ}, 0 ≤ s → 9 * s ≤ a →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W₁ i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W₂ i)) →
      ∀ {Y : Finset (Site C.size)}, Y ⊆ ℓ.componentSupport X →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : Site C.size → ℝ}, (∀ x, 0 ≤ w₀ x) →
      (∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) →
      ∀ {Q : Finset (Site C.size)}, (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) →
      ∀ {α β κ : Site C.size → ℝ}, (∀ x ∈ Q, 0 ≤ α x) →
      (∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512) →
      (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → (plaqDev
        ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p : ℝ) ≤
        α p.1 * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc p.1)) ^ 2) →
      (∀ x ∈ Q, 0 ≤ β x) → (∀ x ∈ Q, C₂ * β x < 1 / 4096) → (∀ x ∈ Q, 0 ≤ κ x) →
      (∀ x ∈ Q, (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W₁) δ (β x)
        (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)) →
      (∀ x ∈ Q, (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W₂) δ (β x)
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)) →
      (∀ x ∈ Q, (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W₂ -
        hX.stageRows hL 𝔫 Z m W₁) δ (κ x)
            (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)) →
      ‖plaquetteActionOn Y ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
          plaquetteActionOn Y ζ (hX.pairMinimiser hL 𝔫 Z m W₁)‖ ≤
        252 * ∑ x ∈ Q, w₀ x * (C₂ * κ x * (Real.sqrt N * α x + 80 * (C₂ * β x)) *
          (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4) := by
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hK.exists_norm_plaquetteActionOn_pair_sub_le Kd
  have ha₁v := K.a₁v_pos
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  refine ⟨δ, C₂, ϱ, min (min c₁ (K.a₁v / Kd.Cd')) 1, hδ, hC₂, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ m hm W₁ W₂ s hs hsa hW₁ hW₂ Y hY ζ w₀ hw₀
    hζ Q hQ α β κ hα hαs hP hβ hβs hκ hg₁ hg₂ hg
  simp only [le_min_iff] at hac
  have hac₂ := (le_div_iff₀' hCd').1 hac.1.2
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 h𝔱 ha hac₂ hZ hm
  have hreg := hZ.isRegularData m hm
  have hlog2 : s < Real.log 2 := by linarith [Real.log_two_gt_d9, hac.2]
  have hrows {W : ComplexData N C.toScales} (hW : ∀ i (hi : i ≤ C.k),
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W i)) :
      retainedBackgroundMovedData
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer (hX.stageLocalSeq hL 𝔫 m))
        (layerRows (W.toLayer _) ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex.toLayer _)) =
        W.toLayer (hX.stageLocalSeq hL 𝔫 m) := funext fun c ↦
    expU_I_smul_layerRows_mul (((hW _ c.2.1).norm_mul_inv_sub_one_le (by linarith [hac.2])
      ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c)).trans_lt (by linarith [hac.2]))
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL m
    (hX.realLabelData hL 𝔫 Z.data Z.coord m)
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen hU'
  have hRM : (C.L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (C.L : ℝ) ^ eMc by positivity]
  have key := H₁ (D := hX.stageLocalSeq hL 𝔫 m) (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _)
    (hϱ.trans hRM) (h𝔫.stageSupport hX hL m) hac.1.1 le_rfl le_rfl hs (by linarith) hcen hreg
    hZ.radius_eq hZ.bound_eq hreg
    (fun c ↦ (congrArg (fun u : GLN ↦ ‖(u : Mat) - 1‖) (mul_inv_cancel _)).trans_le (by simp)) hU'
    hY hw₀ hζ hQ hα hαs hP hβ hβs hκ
    (ComplexData.layerRows_toLayer_mem_rowPolydiscC hs hlog2 hW₁)
    (ComplexData.layerRows_toLayer_mem_rowPolydiscC hs hlog2 hW₂) hg₁ hg₂ hg
  rw [hrows hW₁, hrows hW₂] at key
  exact key

/-! ### The rows of two data of one stage -/

section Rows

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (m : ℕ)

/-- **Complex data of the stage `m` near the data of the centre** (Core,
`prop:wilson-local-complex`, Step 1): `W` is a move of the data of the centre `Z` by at most `β a_n`
at every bond of the layers, and by at most `β a_i` at the bonds of the layer `i` which start in
`W_h^{∼7}` or, for `i < n₀`, have an end in `Λ_X`. -/
structure Label.IsSmallOld.HasSpacedStageRows (W : ComplexData N C.toScales) (β : ℝ) : Prop where
  /-- The number `β` is nonnegative. -/
  nonneg : 0 ≤ β
  /-- The data as a move of those of the centre on all bonds of the layers. -/
  isMoveOn : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) (β * C.spacing n) (W i)
  /-- The rows near the old region and in the box. -/
  near : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
    ((C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 7 ∨
      i < P.baseOrder C n ∧ b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X)) →
    ∃ Y : Mat, ‖Y‖ ≤ β * C.spacing i ∧ W i b.1 b.2 = expU (Complex.I • Y) *
      (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i b.1 b.2

/-- **Two complex data of the stage `m` which differ by a small move** (Core,
`prop:wilson-local-complex`, Step B, (B1)): `W₁` and `W₂` are moves of the data of the centre `Z` by
at most `s`, and `W₂ = e^{iY}W₁` with `‖Y‖ ≤ κ` on the bonds of the layers. -/
structure Label.IsSmallOld.IsStageMovePair (W₁ W₂ : ComplexData N C.toScales) (s κ : ℝ) :
    Prop where
  /-- The number `κ` is nonnegative. -/
  nonneg : 0 ≤ κ
  /-- The first data as a move of those of the centre. -/
  isMoveOn_left : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W₁ i)
  /-- The second data as a move of those of the centre. -/
  isMoveOn_right : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W₂ i)
  /-- The second data as a move of the first. -/
  step : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
    ∃ Y : Mat, ‖Y‖ ≤ κ ∧ W₂ i b.1 b.2 = expU (Complex.I • Y) * W₁ i b.1 b.2

end Rows

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {m : ℕ} {W W₁ W₂ : ComplexData N C.toScales} {s β κ : ℝ}

/-- The difference of the rows of the two data. -/
theorem IsStageMovePair.norm_stageRows_sub_le (h : hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ)
    (hs : s ≤ 1 / 9) (hκ : κ ≤ 1 / 16) (c : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) :
    ‖(hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) c‖ ≤ 48 * κ := by
  have hc := (hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c
  obtain ⟨Y, hY, e⟩ := h.step _ c.2.1 _ hc
  refine (norm_layerRows_sub_le (Y := Y)
    (((h.isMoveOn_left _ c.2.1).norm_mul_inv_sub_one_le (by linarith) hc).trans (by linarith))
    (hY.trans hκ) e).trans ?_
  linarith

omit [NeZero N] in
/-- The rows of the two data agree at the bonds where the data do. -/
theorem stageRows_sub_eq_zero {c : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom}
    (h : W₂ c.scale c.1.2.2 ((hX.stageLocalSeq hL 𝔫 m).lbondSite c) =
      W₁ c.scale c.1.2.2 ((hX.stageLocalSeq hL 𝔫 m).lbondSite c)) :
    (hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) c = 0 := by
  rw [Pi.sub_apply, sub_eq_zero]
  change (-Complex.I) • Average.logU (W₂ _ _ _ * _) = (-Complex.I) • Average.logU (W₁ _ _ _ * _)
  rw [h]

omit [NeZero N] in
/-- The rows of data near those of the centre, seen from the old region. -/
theorem HasSpacedStageRows.rowGrowthLE (h : hX.HasSpacedStageRows hL 𝔫 Z m W β) (hm : m ≤ P.depth)
    (hsn : β * C.spacing n ≤ 1 / 9) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : 2 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W) δ
        (C.L ^ 3 * β * C.spacing (P.oldOrder n))
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x) := by
  have hlog2 := Real.log_two_gt_d9
  have hβ := h.nonneg
  have hrow (c : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) {Y : Mat} {y : ℝ}
      (hY : ‖Y‖ ≤ y) (hy : y ≤ β * C.spacing n)
      (e : W c.scale c.1.2.2 ((hX.stageLocalSeq hL 𝔫 m).lbondSite c) = expU (Complex.I • Y) *
        (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex c.scale c.1.2.2
          ((hX.stageLocalSeq hL 𝔫 m).lbondSite c)) :
      ‖hX.stageRows hL 𝔫 Z m W c‖ ≤ y := by
    have h' : hX.stageRows hL 𝔫 Z m W c = Y := layerRows_eq_of_eq_expU_mul
      (V := W.toLayer (hX.stageLocalSeq hL 𝔫 m)) (c := c)
      (V₀ := (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex.toLayer _)
      ((hY.trans (hy.trans hsn)).trans_lt (by linarith)) e
    exact h' ▸ hY
  have hin (c : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) : c.scale ≤ n :=
    DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)
      ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c)
  have key := hX.rowGrowthLE_stageLocalSeq hL 𝔫 hm hδ hlog hβ le_rfl
    (b := hX.stageRows hL 𝔫 Z m W) (fun c hc ↦ ?_) (fun c ↦ ?_) hx
  · refine fun c ↦ (key c).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [add_zero]
    have := C.spacing_monotone (hX.sc_stageLocalSeq_le hL 𝔫 hm hx)
    gcongr
  · obtain ⟨Y, hY, e⟩ := h.near _ c.2.1 _ ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c) hc
    rw [add_zero]
    exact hrow c hY (mul_le_mul_of_nonneg_left (C.spacing_monotone (hin c)) hβ) e
  · obtain ⟨Y, -, hY, e⟩ := h.isMoveOn _ c.2.1 _
      ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c)
    rw [add_zero]
    exact hrow c hY le_rfl e

/-- The rows of the second data seen from the old region. -/
theorem IsStageMovePair.rowGrowthLE_right (h : hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ)
    (h₁ : hX.HasSpacedStageRows hL 𝔫 Z m W₁ β) (hs : s ≤ 1 / 9)
    (hκ : κ ≤ 1 / 16) (hm : m ≤ P.depth) (hsn : β * C.spacing n ≤ 1 / 9) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : 2 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (hX.stageLocalSeq hL 𝔫 m).RowGrowthLE (hX.stageRows hL 𝔫 Z m W₂) δ
      (C.L ^ 3 * β * C.spacing (P.oldOrder n) + 48 * κ)
        (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x) := fun c ↦ by
  have h₁ := h₁.rowGrowthLE hm hsn hδ hlog hx c
  have h₂ := h.norm_stageRows_sub_le hs hκ c
  have hexp : 1 ≤ Real.exp (δ * (hX.stageLocalSeq hL 𝔫 m).siteDist
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)
        ((C.cells c.scale c.2.1).centre ((hX.stageLocalSeq hL 𝔫 m).lbondSite c))) :=
    Real.one_le_exp (mul_nonneg hδ ((hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _))
  have hκ₀ := h.nonneg
  calc ‖hX.stageRows hL 𝔫 Z m W₂ c‖ =
        ‖hX.stageRows hL 𝔫 Z m W₁ c + (hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) c‖ := by
          rw [Pi.sub_apply, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁
        (h₂.trans (le_mul_of_one_le_right (by positivity) hexp)))
    _ = _ := by ring

end Label.IsSmallOld

/-! ### The response on the old region -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- The sum over the sites of the old region, with the weight `e = E` in `W'` and `e = 1`
outside. -/
private theorem oldNbhd_sum_le {ι : Type*} [DecidableEq ι] {W W' : Finset ι} {a : ι → ℝ}
    (ha : ∀ x, 0 < a x) {a₀ ah aJ w₀ C₂ κ q ν α αi β E : ℝ} (hah : 0 < ah) (hw₀ : 0 ≤ w₀)
    (hC₂ : 0 ≤ C₂) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hν : 0 ≤ ν) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h₁ : ν * αi + 80 * (C₂ * β) ≤ 1) {e : ι → ℝ} (hE : 0 ≤ E) (heE : ∀ x ∈ W', e x = E)
    (he₁ : ∀ x ∉ W', e x = 1) :
    252 * ∑ x ∈ W, w₀ * (C₂ * (κ * (q * (a x / aJ) ^ 4 * e x)) *
        (ν * (if x ∈ W' then αi else α) + 80 * (C₂ * β)) * (a₀ / a x) ^ 4) ≤
      252 * w₀ * (C₂ * κ * q) * (#W * (a₀ / ah) ^ 4) * (ah / aJ) ^ 4 *
        (ν * α + 80 * (C₂ * β) + E) := by
  have hterm (x) (_ : x ∈ W) : w₀ * (C₂ * (κ * (q * (a x / aJ) ^ 4 * e x)) *
      (ν * (if x ∈ W' then αi else α) + 80 * (C₂ * β)) * (a₀ / a x) ^ 4) ≤
        w₀ * (C₂ * κ * q) * (a₀ / aJ) ^ 4 * (ν * α + 80 * (C₂ * β) + E) := by
    have hx := ha x
    have h : e x * (ν * (if x ∈ W' then αi else α) + 80 * (C₂ * β)) ≤
        ν * α + 80 * (C₂ * β) + E := by
      split_ifs with hx
      · rw [heE x hx]
        have : 0 ≤ ν * α + 80 * (C₂ * β) := by positivity
        have := mul_le_mul_of_nonneg_left h₁ hE
        linarith
      · rw [he₁ x hx]
        linarith
    calc _ = w₀ * (C₂ * κ * q) * (a₀ / aJ) ^ 4 *
          (e x * (ν * (if x ∈ W' then αi else α) + 80 * (C₂ * β))) := by field_simp
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  field_simp

/-- **The action on the plaquettes near the old region responds little to far data** (Core,
`prop:wilson-local-complex`, Step B, (B1)(iv)): there are `C₁ ≥ 0`, `δ > 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` and `Kd` only, with the following property.  Let `M_c ≥ ϱ`, let the
data at the real centre `Z` be regular with the constant `a ≤ c₀`, and let `W₁` and `W₂ = e^{iY}W₁`,
`‖Y‖ ≤ κ`, be data of the stage `m` near those of the centre (`Label.IsSmallOld.IsStageMovePair`),
the first with the rows of Step 1 (`Label.IsSmallOld.HasSpacedStageRows`).  Let them differ only at
bonds of the layers `i ≥ J`, `J ≥ h`, at the distance of at least `½σ` from `W_h^{∼2}`,
`σ` the side of the cubes of `𝗋_{h+1}`.  Let the plaquettes of `c^{(m)}` of the centre in
`Y_h = W_h^{∼3}` with a corner outside `W_h^{∼2}` be at most `α` in the unit `a_h`, and
let `|ζ| ≤ w₀` be a weight which vanishes at the plaquettes outside `Y_h`.  Then

`|A(ζ, U^{ax}_X(W₂)) - A(ζ, U^{ax}_X(W₁))| ≤
  C₁ w₀ κ (L M R_{h+1})⁴ (a_h/a_J)⁴ (α + β a_h + κ + e^{-δ L M R_{h+1}})`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_oldNbhd_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ c₀ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, m ≤ P.depth →
      ∀ {W₁ W₂ : ComplexData N C.toScales} {s β κ : ℝ}, 0 ≤ s → 9 * s ≤ a →
      hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ →
      hX.HasSpacedStageRows hL 𝔫 Z m W₁ β → β * C.spacing n ≤ c₀ → κ ≤ c₀ →
      ∀ {J : ℕ}, P.oldOrder n ≤ J →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 → J ≤ i ∧ ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
            2 * dinf w ((C.cells i hi).centre b.2)) →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ c₀ →
      (∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2) →
        (plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p : ℝ) ≤
          α * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2) →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) →
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁)‖ ≤
        C₁ * w₀ * κ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          (C.spacing (P.oldOrder n) / C.spacing J) ^ 4 *
          (α + β * C.spacing (P.oldOrder n) + κ +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  classical
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hS.exists_norm_action_pairMinimiser_sub_le hK
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hCd' : 1 ≤ Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have hCd₀ : 0 < Kd.Cd' := by linarith
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨252 * C₂ * 48 * L ^ 8 * 100 ^ 4 * (Real.sqrt N + 80 * C₂ * (L ^ 3 + 48) + Real.exp δ),
    δ / 6, max ϱ (Real.log L * (8 / δ)),
    min (min c₁ (K.a₁v / Kd.Cd')) (min (1 / 16) (min (1 / 512 / (Real.sqrt N * (L ^ 2 * K.B₃ + 1)))
      (1 / 16384 / (C₂ * (L ^ 3 + 48) + 1)))), by positivity, by positivity, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ m hm W₁ W₂ s β κ hs hsa h h₁ hβc hκc J hJ
    hdiff α hα hαc hP ζ w₀ hw₀ hζ hζY
  have hβ := h₁.nonneg
  have hκ := h.nonneg
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hh := hX.oldOrder_lt
  simp only [le_min_iff] at hac hβc hκc hαc
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂⟩ := hϱ
  have haK := (le_div_iff₀' hCd₀).1 hac.1.2
  have ha₁ : a ≤ K.a₁v := (le_mul_of_one_le_left ha hCd').trans haK
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast K.L_pos
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL m
    (hX.realLabelData hL 𝔫 Z.data Z.coord m)
  have hUreg := H.axialMinimiser_mem_regularFields
    (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) ha
    (ha₁.trans h𝔫.a₁v_eq.ge) (hZ.isRegularData m (by omega))
  rw [← hU'] at hUreg
  have hRM : (L : ℝ) ^ eMc ≤ ((27 * L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (L : ℝ) ^ eMc by positivity]
  obtain rfl := h𝔫.L_eq
  have hlog : 8 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [mul_div, div_le_iff₀ hδ] at hϱ₂
    nlinarith
  have hlog₀ : 0 ≤ Real.log C.L := Real.log_nonneg hL₁
  have hsn := C.spacing_pos n
  have hsh := C.spacing_pos (P.oldOrder n)
  have hshn : β * C.spacing (P.oldOrder n) ≤ β * C.spacing n :=
    mul_le_mul_of_nonneg_left (C.spacing_monotone hh.le) hβ
  have hY₃ : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num)
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(δ / 2 * (T / 3 - 2))) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := hE ▸ Real.exp_nonneg _
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = C.L ^ 3 * β * C.spacing (P.oldOrder n) + 48 * κ := ⟨_, rfl⟩
  have hβ'₀ : 0 ≤ β' := by rw [hβ']; positivity
  have hβ's : C₂ * β' ≤ 1 / 8192 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hshn.trans hβc.2.2.2)
    have h₂ := (le_div_iff₀ (by positivity)).1 hκc.2.2.2
    have h₃ : 0 ≤ C₂ * (β * C.spacing (P.oldOrder n)) := by positivity
    have h₄ : 0 ≤ C₂ * κ := by positivity
    have h₅ : 0 ≤ β * C.spacing (P.oldOrder n) := by positivity
    have h₆ : 0 ≤ C.L ^ 3 * (C₂ * κ) := by positivity
    rw [hβ']
    linarith
  have hαin₀ : 0 ≤ (C.L : ℝ) ^ 2 * (K.B₃ * a) := by positivity
  have hαin : Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 1 / 512 := by
    have h := (le_div_iff₀ (by positivity)).1 hac.2.2.1
    have : 0 ≤ Real.sqrt N * a := by positivity
    linarith
  have hαs : Real.sqrt N * α ≤ 1 / 512 := by
    have h := (le_div_iff₀ (by positivity)).1 hαc.2.2.1
    have : 0 ≤ Real.sqrt N * α * (C.L ^ 2 * K.B₃) := by positivity
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site C.size → ℝ, ρ = fun x ↦
      if x ∈ ℓ.oldNbhd X (P.oldOrder n) 2 then T / 3 - 2 else 0 := ⟨_, rfl⟩
  have hb0 (c) (hc : (hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) c ≠ 0) :=
    hdiff _ c.2.1 _ ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c) fun e ↦
      hc (Label.IsSmallOld.stageRows_sub_eq_zero e)
  -- the rows of the difference
  have hrow (x) (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :=
    DomainSeq.rowGrowthLE_of_layer_gain (D := hX.stageLocalSeq hL 𝔫 m) (J := J) (κ := 48 * κ)
      (ρ := ρ x) (x := x) (b := hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁) hδ.le hlog
      (by positivity) fun c hc ↦ by
        obtain ⟨hcJ, hcd⟩ := hb0 c hc
        replace hcJ : J ≤ c.scale := hcJ
        refine ⟨h.norm_stageRows_sub_le (by linarith [hac.2.1]) hκc.2.1 c, ?_, ?_⟩
        · rw [hρ]
          dsimp only
          split_ifs with hx₂
          · have h₁ := hX.div_three_le_siteDist hL 𝔫 hm (x := x)
              (y := (hX.stageLocalSeq hL 𝔫 m).lbondCentre c) (fun w hw ↦
                Label.mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hx₂ (by omega)) ((hcd x hx₂).trans
                (Nat.le_add_right _ _))
            have h₂ := (hX.stageLocalSeq hL 𝔫 m).siteDist_bc_le x
            have h₃ := (hX.stageLocalSeq hL 𝔫 m).siteDist_triangle x
              (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x)
              ((hX.stageLocalSeq hL 𝔫 m).lbondCentre c)
            rw [← hT] at h₁
            linarith
          · exact (hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _
        · obtain hle | hlt := le_or_gt J (2 + (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)
          · rw [show J - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x = 0 by omega, Nat.cast_zero,
              mul_zero]
            exact (hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _
          · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
              (((hX.stageLocalSeq hL 𝔫 m).pathsMeet_lbondSite 𝔫.two_mul_L_le_mul_pow_eMc _
                c).le_siteDist ((hX.stageLocalSeq hL 𝔫 m).bc_notMem_Ω_sc_succ x))
            have : ((J - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x : ℕ) : ℝ) +
                (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x + 1 ≤ (c.scale - 1 : ℕ) := by
              exact_mod_cast (by omega : J - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x +
                (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x + 1 ≤ c.scale - 1)
            linarith
  -- the data agree on the layer zero, so that the plaquettes off the support cancel
  have hsupp := plaquettesIn_mono (ℓ.componentSupport_subset X)
  have hs9 : s ≤ 1 / 9 := by linarith [hac.2.1]
  rw [hS.plaquetteActionOn_pairMinimiser_sub_eq hMc h𝔫 ha haK hZ (by omega)
    ((by linarith : s ≤ a).trans (le_mul_of_one_le_left ha Kd.one_le_Cd))
    (by linarith [Real.log_two_gt_d9]) (DomainSeq.exists_rows_of_isMoveOn hs hs9 h.isMoveOn_left)
    (DomainSeq.exists_rows_of_isMoveOn hs hs9 h.isMoveOn_right)
    (fun b _ _ hb ↦ by_contra fun hne ↦ by
      have h₀ := (hdiff 0 (Nat.zero_le _) _ hb hne).1
      have h₁ := hX.isActive.one_le_oldOrder
      omega) ζ]
  have key := H₁ hMc hϱ₁ h𝔫 h𝔱 ha hac.1.1 hZ (m := m) (by omega) hs hsa h.isMoveOn_left
    h.isMoveOn_right subset_rfl (w₀ := fun _ ↦ w₀) (fun _ ↦ hw₀) (fun p hp ↦ hζ p (hsupp hp))
    (Q := ℓ.oldNbhd X (P.oldOrder n) 3)
    (fun p hp h0 ↦ (mem_plaquettesIn.1 (hζY p (hsupp hp) h0)).2 (mem_plaqCorners_self ..))
    (α := fun x ↦ if x ∈ ℓ.oldNbhd X (P.oldOrder n) 2 then (C.L : ℝ) ^ 2 * (K.B₃ * a) else α)
    (β := fun _ ↦ β') (fun x _ ↦ by split_ifs; exacts [hαin₀, hα])
    (fun x _ ↦ by split_ifs; exacts [hαin, hαs]) (fun p hp h0 ↦ ?_) (fun _ _ ↦ hβ'₀)
    (fun _ _ ↦ by linarith) (fun x _ ↦ by positivity)
    (fun x hx c ↦ (h₁.rowGrowthLE hm (by linarith [hβc.2.1]) hδ.le (by linarith) hx c).trans
      (mul_le_mul_of_nonneg_right (by rw [hβ']; linarith) (Real.exp_nonneg _)))
    (fun x hx ↦ hβ' ▸ h.rowGrowthLE_right h₁ (by linarith [hac.2.1]) hκc.2.1 hm
      (by linarith [hβc.2.1]) hδ.le (by linarith) hx) hrow
  · refine key.trans ?_
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.sqrt N * α + 80 * (C₂ * β') + E := ⟨_, rfl⟩
    have hB₀ : 0 ≤ B := by rw [hB]; positivity
    refine (oldNbhd_sum_le (W' := ℓ.oldNbhd X (P.oldOrder n) 2)
      (a := fun x ↦ C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) (fun x ↦ C.spacing_pos _)
      hsh hw₀ hC₂ (by positivity : 0 ≤ 48 * κ) (by positivity : 0 ≤ (C.L : ℝ) ^ 8)
      (Real.sqrt_nonneg _) hα hβ'₀ (by linarith)
      (E := E) (e := fun x ↦ Real.exp (-(δ / 2 * ρ x))) hE₀ (fun x hx ↦ by
        rw [hρ, hE]; dsimp only; rw [ite_eq_left hx]) (fun x hx ↦ by
        rw [hρ]; dsimp only; rw [ite_eq_right hx, mul_zero, neg_zero, Real.exp_zero])).trans ?_
    rw [← hB]
    have hcard := hX.card_oldNbhd_mul_le (k := 3) (by norm_num)
    rw [← hT, mul_pow] at hcard
    rw [← hT]
    -- the bracket
    have hEe : E = Real.exp δ * Real.exp (-(δ / 6 * T)) := by
      rw [hE, ← Real.exp_add]
      ring_nf
    obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(δ / 6 * T)) := ⟨_, rfl⟩
    have he₀ : 0 ≤ e := he ▸ Real.exp_nonneg _
    rw [← he] at hEe ⊢
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * C.spacing (P.oldOrder n) := ⟨_, rfl⟩
    have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
    rw [← hτ]
    have hBle : B ≤ (Real.sqrt N + 80 * C₂ * (C.L ^ 3 + 48) + Real.exp δ) * (α + τ + κ + e) := by
      have h₁ : B = Real.sqrt N * α + 80 * C₂ * (C.L ^ 3 * τ + 48 * κ) + Real.exp δ * e := by
        rw [hB, hβ', hEe, hτ]
        ring
      have h₂ : 0 ≤ Real.sqrt N * (τ + κ + e) := by positivity
      have h₃ : 0 ≤ 80 * C₂ * (C.L ^ 3 * (α + κ + e) + 48 * (α + τ + e)) := by positivity
      have h₄ : 0 ≤ Real.exp δ * (α + τ + κ) := by positivity
      rw [h₁]
      linarith
    calc _ ≤ 252 * w₀ * (C₂ * (48 * κ) * C.L ^ 8) * (100 ^ 4 * T ^ 4) *
            (C.spacing (P.oldOrder n) / C.spacing J) ^ 4 *
          ((Real.sqrt N + 80 * C₂ * (C.L ^ 3 + 48) + Real.exp δ) * (α + τ + κ + e)) :=
        mul_le_mul (by gcongr) hBle hB₀ (by positivity)
      _ = _ := by ring
  · split_ifs with hx₂
    · exact DomainSeq.plaqDev_extend_le_of_mem_regularFields_sc _ _ (by positivity) hUreg 1 hp
    · refine (hP p (hζY p (hsupp hp) h0) fun h' ↦ hx₂ ((mem_plaquettesIn.1 h').2
        (mem_plaqCorners_self ..))).trans ?_
      have hsc := C.spacing_monotone (hX.sc_stageLocalSeq_le hL 𝔫 hm
        ((mem_plaquettesIn.1 (hζY p (hsupp hp) h0)).2 (mem_plaqCorners_self ..)))
      have h₀ := C.spacing_pos 0
      have h₁ := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc p.1)
      gcongr

end CoreLean.WilsonLoop
