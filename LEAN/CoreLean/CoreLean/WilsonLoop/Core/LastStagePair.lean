module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# Two configurations of the last stage with the same data away from the old region

Let `X` be a small and old component, `h` its old order, `{Ω^X_i}` the sequence of the last stage on
`X`, and `U₁`, `U₂` minimal configurations on `X` for data `W₁`, `W₂` which are regular with the
constant `a` and agree on the bonds of the layers with no end in `W_h^{∼1}`.  Then `U₁` and `U₂`
differ away from `W_h^{∼2}` by a multiple of `a e^{-¼ δ₂ M R_h}` (Core, the proof of
`prop:wilson-terms`, steps (2) and (5b), "The comparison on `Y`").

This is the comparison "Away from the old region" of `prop:last-tests`
(`Core/AwayFromOldRegion.lean`) for two configurations of the same kind.  There one of the two is
the background of the box, which is critical for the minimal sequence of `X`, and the averages on
the boundary bonds are compared through `1`.  Here both are configurations of the last stage, and
their averages on the boundary bonds are compared through the straight extension of the common data
of the layer `h`.  So no bound of the averages in `W_h^{∼3}` is needed, and the constants do not
depend on the size of the data on `𝐁_0`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLastStagePair`: the two configurations.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:

* `exists_gauge_eq_localMinimiser`: a minimal configuration is a gauge transform of the one in the
  axial gauge.
* `IsLastStagePair.bondDeviation_averages_le_of_isBoundaryBond`: the averages on the boundary bonds.
* `IsLastStagePair.exists_isTwoMinimisersSetting`: the setting of `lem:two-minimisers`(ii), with
  `b₁ = 0`.
* `IsLastStagePair.norm_action_boxShellActionWeight_sub_le`: the actions with the weight `ζ`.

## References

* Core, `prop:wilson-terms` (steps (2) and (5b) of the proof), `prop:last-tests`,
  `eq:hole-sequence`, `lem:last-tests-supports`, `lem:two-minimisers`, `lem:two-minimisers-near`,
  `cor:axial-straight`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The averages of straight extensions -/

/-- **The averages of a straight extension read the field on the cells of the bond** (Core,
`def:average`, `def:cube-minimiser`(i)): if two fields on `T^{(j)}` agree on the bonds with both
ends in a union `Y` of cells of `T^{(j)}`, the averages of their straight extensions of a scale
`i ≤ j` agree on the bonds in `Y`. -/
theorem fieldAverage_straightExt_congr_of_isUnion {S : Scales} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) {V V' : GField G (S.cellNum j)}
    {Y : Finset (Site S.size)} (hY : (S.cells j hj).IsUnion Y)
    (h : ∀ e ∈ S.bondsWithin j hj Y, V e.1 e.2 = V' e.1 e.2) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsWithin i (hij.trans hj) Y) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj V) b.1 b.2 =
      fieldAverage S hr i (hij.trans hj) (straightExt S j hj V') b.1 b.2 := by
  have hV : EqOnBondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn Y) V V' := fun e he ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 he
    exact h e (Scales.mem_bondsWithin.2
      ⟨CubeGrid.mem_pointsIn.1 h₁, CubeGrid.mem_pointsIn.1 h₂⟩)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  exact fieldAverage_apply_congr S hr hj hY
    (fun μ x hx hx' ↦ hV.straightExt hY (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hij b.1 b.2 h₁ h₂

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {a : ℝ}
  {W W₁ W₂ : Data G C.toScales} {F₁ F₂ : GField G C.size} {r : ℝ} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Cs cs : ℝ}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}

variable (hX hL 𝔫) in
/-- **Two configurations of the last stage with the same data away from the old region** (Core, the
proof of `prop:wilson-terms`, step (5b)): the data `W₁`, `W₂` are regular on `X` for `{Ω^X_i}` with
the constant `a`, they agree on the bonds of the layers in `X` with no end in `W_h^{∼1}`, and `F₁`,
`F₂` are continuations to the torus of the minimal configurations for them in the axial gauge. -/
structure IsLastStagePair (a : ℝ) (W₁ W₂ : Data G C.toScales) (F₁ F₂ : GField G C.size) :
    Prop where
  /-- The constant of the regular data is not negative. -/
  nonneg : 0 ≤ a
  /-- The data `W₁` are regular on `X` for `{Ω^X_i}`. -/
  isRegularData_left : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
    (ℓ.componentSupport X) W₁ a
  /-- The data `W₂` are regular on `X` for `{Ω^X_i}`. -/
  isRegularData_right : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
    (ℓ.componentSupport X) W₂ a
  /-- The data agree off `W_h^{∼1}`. -/
  data_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
    b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W₂ i b.1 b.2 = W₁ i b.1 b.2
  /-- On `X` the field `F₁` is the minimal configuration for `W₁`. -/
  restrict_left : SupportField.restrict _ F₁ = hX.localMinimiser hL 𝔫 P.depth W₁
  /-- On `X` the field `F₂` is the minimal configuration for `W₂`. -/
  restrict_right : SupportField.restrict _ F₂ = hX.localMinimiser hL 𝔫 P.depth W₂

/-! ### The gauge -/

/-- **A minimal configuration is a gauge transform of the one in the axial gauge** (Core,
`thm:minimiser`(i′)), for regular data of the last stage. -/
theorem exists_gauge_eq_localMinimiser (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a)
    {U : SupportField G (ℓ.componentSupport X)}
    (hU : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W U) :
    ∃ u : Site C.size → G.carrier, hX.localMinimiser hL 𝔫 P.depth W = U.gauge u := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have hreg := hW.mono (ha.trans hS.a₁v_eq.ge)
  rw [localMinimiser, H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq]
  obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 (H.minimalOrbit.isMinimal_orbit W _
    H.a₁v_nonneg le_rfl hreg U _ hU (H.isMinimal_axialMinimiser 𝔫.𝔱 hreg))
  exact ⟨u, hu⟩

/-! ### The averages -/

/-- **The averages of two configurations of the last stage on the boundary bonds** (Core, the proof
of `prop:last-tests`, "Away from the old region", and of `prop:wilson-terms`, step (5b)): if the
data agree on the bonds of the layers with no end in `W_h^{∼1}`, then at a bond of a scale `i < h`
with both ends in the blocks `B^h(c')` of a bond `c'` of `T^{(h)}` between `W_h^{∼1}` and `W_h^{∼2}`
the averages differ by at most `2 C_s B₃ a`.  Both are within `C_s B₃ a` of the average of the
straight extension of the common data of the layer `h` (`cor:axial-straight`). -/
theorem IsLastStagePair.bondDeviation_averages_le_of_isBoundaryBond
    (h : hX.IsLastStagePair hL 𝔫 a W₁ W₂ F₁ F₂) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1) hi b) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr F₂ i) (Data.averages 𝔫.cubeTest.hr F₁ i) b ≤
      ENNReal.ofReal (2 * (Cs * (K.B₃ * a))) := by
  obtain ⟨ha₀, hW₁, hW₂, hW, hF₁, hF₂⟩ := h
  obtain ⟨hih, c, hcA, hbc⟩ := hb
  have hh := (P.oldOrder_le n).trans ℓ.ord_le
  have hcA' := hcA.trans (sdiff_subset_sdiff (oldNbhd_mono (by norm_num : 2 ≤ 3)) Subset.rfl)
  have hY := C.isUnion_bondCells hh c
  have h₁ := bondDeviation_straightExt_averages_le hS h𝔱 hs ha₀ ha hW₁ hacs hF₁ hY hcA' hih.le hbc
  have h₂ := bondDeviation_straightExt_averages_le hS h𝔱 hs ha₀ ha hW₂ hacs hF₂ hY hcA' hih.le hbc
  have he := fieldAverage_straightExt_congr_of_isUnion 𝔫.cubeTest.hr hih.le hh hY
      (V := W₂ (P.oldOrder n))
    (V' := W₁ (P.oldOrder n)) (fun e he ↦ by
      have heA := Scales.bondsWithin_mono hcA' he
      obtain ⟨e₁, e₂⟩ := Scales.mem_bondsWithin.1 heA
      refine hW _ hh e (mem_inter.2
        ⟨(hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 heA).1,
          Scales.bondsWithin_mono (sdiff_subset.trans (hX.oldNbhd_subset_unionSites le_rfl
            hX.oldOrder_lt (by norm_num))) heA⟩) fun h ↦ ?_
      exact (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 e₁).2 (mem_sdiff.1 e₂).2) hbc
  rw [bondDeviation_congr he rfl, bondDeviation_comm] at h₂
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg ha₀)
  refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₂ h₁).trans_eq ?_)
  rw [← ENNReal.ofReal_add hCs hCs, two_mul]

/-! ### The comparison -/

/-- **The averages of two configurations of the last stage on `Y`** (Core, the proof of
`prop:wilson-terms`, steps (2) and (5b)): if the data are regular with the constant `a` and agree on
the bonds of the layers with no end in `W_h^{∼1}`, then on `Y = X \ W_h^{∼1}` the averages of `F₂`
are `e^{iB}` times those of `F₁`, where `B` vanishes off the boundary bonds in `boxHoleRim` and is
at most `4 C_s B₃ a`. -/
theorem IsLastStagePair.exists_eqOnLayers_expMul
    (h : hX.IsLastStagePair hL 𝔫 a W₁ W₂ F₁ F₂) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs) (har : 2 * (Cs * (K.B₃ * a)) ≤ r) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      (Data.averages 𝔫.cubeTest.hr F₂).EqOnLayers (hX.boxHoleSeq hL 𝔫)
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
        (Data.expMul hG B (Data.averages 𝔫.cubeTest.hr F₁)) ∧
      (∀ i b, ‖LieSpace.val (B i b)‖ ≤ 4 * (Cs * (K.B₃ * a))) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.boxHoleSeq hL 𝔫).layerBonds i hi,
        ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b → B i b = 0 := by
  obtain ⟨ha₀, hW₁, hW₂, hW, hF₁, hF₂⟩ := id h
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg ha₀)
  -- the averages agree off the boundary bonds
  have hoff {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (hX.boxHoleSeq hL 𝔫).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ))
      (hbS : ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
      bondDeviation (Data.averages 𝔫.cubeTest.hr F₂ i) (Data.averages 𝔫.cubeTest.hr F₁ i) b =
        0 := by
    obtain ⟨hbX, hbW⟩ := hX.mem_stageDataBonds_of_not_isBoundaryBond hL 𝔫 hb hbY hbS
    have hbP := hX.mem_bondsWithin_supportPlus_of_notMem_oldNbhd (mem_inter.1 hbX).2 hbW
    rw [bondDeviation_congr ((averages_lastStage_eq hS ha₀ ha hW₂ hF₂ hbX hbP).trans
      ((hW i hi b hbX hbW).trans (averages_lastStage_eq hS ha₀ ha hW₁ hF₁ hbX hbP).symm)) rfl,
      bondDeviation_self]
  have hdev : (Data.averages 𝔫.cubeTest.hr F₂).DeviationOnLayersLe (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
      (Data.averages 𝔫.cubeTest.hr F₁) (2 * (Cs * (K.B₃ * a))) := fun i hi b hb h₁ h₂ ↦ by
    by_cases hbS : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b
    · exact h.bondDeviation_averages_le_of_isBoundaryBond hS h𝔱 hs ha hacs
        (hbS.mono inter_subset_left)
    · rw [hoff hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩) hbS]
      exact zero_le
  obtain ⟨B, hEq, hB, hB', hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG
    (by positivity) har
  refine ⟨B, hEq, fun i b ↦ (hB i b).trans (by nlinarith [Real.pi_le_four]), fun i hi b hb hbS ↦ ?_⟩
  by_cases hbY : (C.cells i hi).centre b.2 ∈
      (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ ∧
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈
        (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ
  · refine LieSpace.val_injective (norm_le_zero_iff.1 ((hB' i b).trans_eq ?_) |>.trans
      (map_zero _).symm)
    rw [hoff hb (Scales.mem_bondsWithin.2 hbY) hbS, ENNReal.toReal_zero, mul_zero]
  · exact hB₀ i hi b hbY

/-- **Two configurations of the last stage on `Y` are a pair of `lem:two-minimisers`(ii)** (Core,
the proof of `prop:wilson-terms`, steps (2) and (5b)): if the data are regular with the constant `a`
and agree on the bonds of the layers with no end in `W_h^{∼1}`, then `U₁` and `U₂` are on
`Y = X \ W_h^{∼1}` in the setting for their averages, with `b₁ = 0`, and `b₂ = 4 C_s B₃ a` on the
boundary bonds. -/
theorem IsLastStagePair.exists_isTwoMinimisersSetting
    (h : hX.IsLastStagePair hL 𝔫 a W₁ W₂ F₁ F₂) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs) (har : 2 * (Cs * (K.B₃ * a)) ≤ r)
    (hα : K.IsOperationClass Kd eMc (K.B₃ * a)) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      K.IsTwoMinimisersSetting hr hG eMc Kd (hS.boxHoleSupport hX hL)
        (Data.averages 𝔫.cubeTest.hr F₁) (Data.averages 𝔫.cubeTest.hr F₂)
        (SupportField.restrict _ F₁) (SupportField.restrict _ F₂) B
        (fun i ↦ {b | ∃ hi : i ≤ C.k, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b})
        0 (4 * (Cs * (K.B₃ * a))) := by
  obtain ⟨B, hEq, hB, hB₀⟩ := h.exists_eqOnLayers_expMul hS h𝔱 hs ha hacs har
  obtain ⟨ha₀, hW₁, hW₂, hW, hF₁, hF₂⟩ := h
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg ha₀)
  have hU₁ := isCritical_restrict_lastStage hS ha hW₁ hF₁
  have hU₂ := isCritical_restrict_lastStage hS ha hW₂ hF₂
  rw [hS.a₀v_eq] at hU₁ hU₂
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hreg := (isRegularData_averages_lastStage hS ha₀ ha hW₁ hF₁ hα.le_regAvgSmallConst).mono
    hα.le_εStar
  exact ⟨B,
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hU₁
      isCritical_right := hU₂
      isRegularData := hreg
      b₁_nonneg := le_rfl
      b₂_nonneg := by positivity
      eqOnLayers := hEq
      norm_le_of_notMem := fun i hi b hb hbS ↦ by
        rw [hB₀ i hi b hb fun h ↦ hbS ⟨hi, h⟩, map_zero, norm_zero]
      norm_le_of_mem := fun i _ b _ _ ↦ hB i b }⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The plaquettes of the weight `ζ` lie in the support `X ∩ W⁺`** (Core, `prop:wilson-terms`,
step (0)): they have no corner in `W_h^{∼2}`. -/
theorem boxShellActionWeight_eq_zero_of_notMem_componentSupport
    (hX : ℓ.IsSmallOld P.toOperationParams X) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hpS : p ∉ plaquettesIn (ℓ.componentSupport X)) :
    ℓ.boxShellActionWeight P.toOperationParams X p = 0 := by
  by_contra h
  obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
  exact hpS (mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ hX.mem_componentSupport_of_notMem_oldNbhd
    (k := 2) (hpX hz) (mem_sdiff.1 (hX.plaqCorners_subset_boxShellRegion hlt.ne h hz)).2⟩)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The action with the weight `ζ` over `X` is that over the support `X ∩ W⁺`. -/
theorem plaquetteActionOn_boxShellActionWeight_eq (hX : ℓ.IsSmallOld P.toOperationParams X)
    (U : Config N C.size) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.boxShellActionWeight P.toOperationParams X) U =
      plaquetteActionOn (ℓ.componentSupport X) (ℓ.boxShellActionWeight P.toOperationParams X) U :=
  plaquetteActionOn_eq_of_subset (ℓ.componentSupport_subset X)
    (fun _ ↦ hX.boxShellActionWeight_eq_zero_of_notMem_componentSupport) U

omit [CompactSpace G.carrier] [NeZero N] in
/-- A sum with the weight `ζ` over the plaquettes in `X` is that over the plaquettes in the support
`X ∩ W⁺`. -/
theorem sum_boxShellActionWeight_mul_eq (hX : ℓ.IsSmallOld P.toOperationParams X)
    (f : Site C.size × Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        ℓ.boxShellActionWeight P.toOperationParams X p * f p =
      ∑ p ∈ plaquettesIn (ℓ.componentSupport X),
        ℓ.boxShellActionWeight P.toOperationParams X p * f p :=
  (sum_subset (plaquettesIn_mono (ℓ.componentSupport_subset X)) fun p hp hpS ↦ by
    rw [hX.boxShellActionWeight_eq_zero_of_notMem_componentSupport hp hpS, zero_mul]).symm

/-- **The actions with the weight `ζ` of two configurations of the last stage** (Core, the proof of
`prop:wilson-terms`, step (5b), "The comparison on `Y`"): with `ζ = ζ_X(1 - ζ₁)`, whose plaquettes
have their corners in `X^{∼-1} \ W_h^{∼2}`,

`|A(ζ, U₂) - A(ζ, U₁)| ≤ 40 C_c C_s (B₃a)² e^{-¼ δ₂ M R_h} · 12 N (100 L² M R_{h+1})⁴`.

The smallness conditions are those of `prop:last-tests` with `0` in the place of `δ` and `½ C_s B₃a`
in that of `ϑ`, with which the deviation on the boundary bonds is `2 C_s B₃ a`. -/
theorem IsLastStagePair.norm_action_boxShellActionWeight_sub_le
    (h : hX.IsLastStagePair hL 𝔫 a W₁ W₂ F₁ F₂) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs (K.B₃ * a) (K.B₃ * a) a 0 (Cs * (K.B₃ * a) / 2)) :
    ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxShellActionWeight P.toOperationParams X) F₂.toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxShellActionWeight P.toOperationParams X) F₁.toConfig‖ ≤
      40 * Q.Cc * Cs * (K.B₃ * a) ^ 2 * Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (12 * P.depth * (100 * (C.L ^ 2 * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) := by
  classical
  have hcl := hsm.isOperationClass
  obtain ⟨B, hB⟩ := h.exists_isTwoMinimisersSetting (Kd := Kd) hS h𝔱 hs hsm.a_le hsm.B₃_mul_le_cs
    (by linarith [hsm.deviation_le]) hcl
  set D := hX.stageLocalSeq hL 𝔫 P.depth
  set ζ := ℓ.boxShellActionWeight P.toOperationParams X
  set Z := (C.pi n ℓ.ord_le).unionSites X
  set Pl := {p ∈ plaquettesIn Z | ζ p ≠ 0} with hPl
  have hmem {p} (hp : p ∈ Pl) := mem_filter.1 hp
  have hne {p} (hp : p ∈ Pl) := (mem_plaquettesIn.1 (hmem hp).1).1.ne
  have hreg {p} (hp : p ∈ Pl) := hX.plaqCorners_subset_boxShellRegion (hne hp) (hmem hp).2
  have hp₂ {p} (hp : p ∈ Pl) : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 :=
    fun h ↦ (mem_sdiff.1 (hreg hp (mem_plaqCorners_self ..))).2 (h (mem_plaqCorners_self ..))
  have hc {p} (hp : p ∈ Pl) := plaqCorners_subset_siteNbhd_compl_oldNbhd (hne hp) (hp₂ hp)
  have hj {p} (hp : p ∈ Pl) : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (hX.boxHoleSeq hL 𝔫).Ω (D.plaqMinLayer p) :=
    hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫 (hne hp) ((hreg hp).trans sdiff_subset) (hp₂ hp)
      ((D.plaqMinLayer_le_sc (mem_plaqCorners_self ..)).trans (hX.sc_le hL 𝔫 _))
      (D.plaqCorners_subset_Ω_plaqMinLayer p)
  have key := hK.abs_action_sub_le_sum hB (by linarith [hsm.room]) hcl
    (restrict_lastStage_mem_regularFields hS h.nonneg hsm.a_le h.isRegularData_left
      h.restrict_left)
    (restrict_lastStage_mem_regularFields hS h.nonneg hsm.a_le h.isRegularData_right
      h.restrict_right) (Pl := Pl)
    (fun p hp ↦ mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 (hmem hp).1).1, subset_inter
      (mem_plaquettesIn.1 (hmem hp).1).2 ((hc hp).trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩) ζ
    (j := D.plaqMinLayer) (fun p hp z hz ↦ ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff z _).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hj hp hz)))
    (d := fun _ ↦ C.M * C.R (P.oldOrder n) / 2)
    (fun p hp z hz i hi b _ ⟨_, hb⟩ y hy ↦ hX.le_siteDist_bc_boxHoleSeq hL 𝔫 (hc hp hz) hb hy)
    F₁ F₂
  rw [SupportField.extend_restrict, SupportField.extend_restrict] at key
  have hact (F : GField G C.size) : plaquetteActionOn Z ζ F.toConfig =
      plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) F.toConfig := by
    rw [← plaquetteActionOn_eq_plaquetteAction (W := Z) fun p hp ↦
      ite_eq_right fun h ↦ absurd (mem_plaquettesIn.1 (hmem h).1).2 hp]
    refine sum_congr rfl fun p hp ↦ ?_
    by_cases h₂ : ζ p = 0 <;> simp [hPl, hp, h₂]
  have hre (F : GField G C.size) : plaquetteActionOn Z ζ F.toConfig =
      ((plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) F.toConfig).re : ℂ) := by
    rw [hact]
    exact Complex.ext rfl (im_plaquetteAction_eq_zero _ (GField.isGaugeField_toConfig _))
  rw [hre, hre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  refine key.trans ?_
  have hsum : ∑ p ∈ Pl, |ζ p| * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 4 ≤
      12 * P.depth * (100 * (C.L ^ 2 * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
      (hX.sum_boxShellActionWeight_mul_le hL 𝔫 Z)
  have hCc := Q.Cc_nonneg
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ 40 * Q.Cc * Cs * (K.B₃ * a) ^ 2 *
      Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n))))))
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  ring_nf

end Label.IsSmallOld

end CoreLean.WilsonLoop
