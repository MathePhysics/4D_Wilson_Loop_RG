module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.RegularFieldsAntitone
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The plaquettes of the last stage away from the old region

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:last-tests`, "Away from the
old region") compares the configuration `U''` of the last stage of a small and old component `X`
with `U^♮_0`, the background of the box in the gauge of `prop:box-general`(iii), at the plaquettes
of `X^{∼-1}` with a corner outside `W_h^{∼2}`.  The two are in the setting of
`lem:two-minimisers`(ii) on `Y = X \ W_h^{∼1}` (`Core/AwayFromOldRegion.lean`), with data which
differ by at most `δ` off the boundary bonds near `W_h^{∼1}`.  These bonds are at the weighted
distance at least `½ M R_h` from the plaquettes, so that the plaquettes and the actions differ by
the size of `B'` and a term with the factor `e^{-¼ δ₂ M R_h}`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsLastStageSmall`: the smallness conditions.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:

* `le_siteDist_bc_boxHoleSeq`: the distance of these plaquettes from the boundary bonds
  (`lem:last-tests-supports`(iii)).
* `plaqCorners_subset_boxHoleSeq_Ω`: their layers are those of `{Ω^X_i}`
  (`lem:last-tests-supports`(iv)).
* `LastStageReference.abs_plaqDev_sub_le`: **the comparison of the plaquettes**,
  `eq:last-tests-away` before the exponential is bounded.
* `LastStageReference.plaqDev_le`: the bound of the plaquettes of `U''` from one of those of
  `U^♮_0`, as in `eq:wilson-base-plaquettes`.
* `LastStageReference.plaqDev_le_of_subset_stageLocalSeq_Ω`: the same bound up to the complement of
  `X`, `lem:label-data-real`(ii) for the last stage.
* `LastStageReference.abs_action_sub_le`: **the comparison of the actions** with a weight, the step
  (2) of the proof of `prop:wilson-terms`.

## Implementation notes

* **`lem:two-minimisers`(ii)** is the hypothesis `TwoMinimisersComparison`.  The Core's proof of
  `prop:wilson-terms` repeats its proof, with the form `𝓗_Y`, and then bounds the derivative of the
  action along `𝓗_Y`; here the action is compared through the plaquettes (`lem:action`(i)).
* **The layer** of a plaquette is given by a number `j` with the corners in `Ω^X_j` or `Ω^Y_j`; the
  best one is the least index of the layers of the corners.

## References

* Core, `prop:last-tests`, `eq:last-tests-away`, `prop:wilson-terms`, `lem:last-tests-supports`,
  `lem:two-minimisers`, `eq:operation-class`, `eq:box-background-class`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-! ### The plaquettes with a corner outside `W_h^{∼2}` -/

section Geometry

/-- **The corners of a plaquette with a corner outside `W_h^{∼2}`** are within the distance `1` of
the complement of `W_h^{∼2}`. -/
theorem plaqCorners_subset_siteNbhd_compl_oldNbhd {p : Site C.size × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2)
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1 := by
  obtain ⟨x, hx, hx₂⟩ := not_subset.1 hp₂
  exact plaqCorners_subset_siteNbhd hp (mem_compl.2 hx₂) hx

include hX in
/-- The points within the distance `1` of the complement of `W_h^{∼2}` lie outside of
`W_h^{∼1}`. -/
theorem siteNbhd_compl_oldNbhd_two_subset :
    siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1 ⊆ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ := by
  refine fun x hx ↦ mem_compl.2 fun hx₁ ↦ ?_
  obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hx
  have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 1 1 x hx₁ v hv
  have h₁ : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  omega

/-- **The centres of the blocks near the complement of `W_h^{∼2}`** (Core, the proof of
`lem:last-tests-supports`(iii)): the centre of the block of `{Ω^Y_i}` of a point within the distance
`1` of the complement of `W_h^{∼2}` is within the distance `a_h` of it.  The blocks of the scales
up to `h` do not cross the boundary of `W_h^{∼2}`, and those of larger scales do not meet it. -/
theorem bc_boxHoleSeq_mem_siteNbhd {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) :
    SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x ∈
      siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ (C.L ^ P.oldOrder n) := by
  have hhk : P.oldOrder n + 1 ≤ C.k := hX.oldOrder_lt.trans_le ℓ.ord_le
  have hW {z : Site C.size} (hz : z ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
      (hX.boxHoleSeq hL 𝔫).toDomSeq.sc z ≤ P.oldOrder n :=
    DomainSeq.sc_le_of_notMem fun h ↦ disjoint_left.1
      (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫) (oldNbhd_mono (by norm_num) hz)
        (hX.boxHoleSeq_Ω_subset hL 𝔫 _ h)
  by_cases hx₂ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2
  · obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hx
    have h₁ : Blocks.dinf x (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x) <
        C.L ^ (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x := SmallFieldBlocks.dinf_bc_lt _ x
    have h₂ := Nat.pow_le_pow_right C.L_pos (hW hx₂)
    have h₃ := Blocks.dinf_triangle (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x) x v
    rw [Blocks.dinf_comm _ x] at h₃
    exact mem_siteNbhd.2 ⟨v, hv, by omega⟩
  · refine subset_siteNbhd _ _ (mem_compl.2 fun h ↦ hx₂ ?_)
    have hsc := hW h
    rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf, DomainSeq.sc_centre_cubeOf le_rfl] at hsc
    exact (DomainSeq.bc_toDomSeq_mem_iff (Nat.le_of_succ_le hhk)
      ((isUnion_oldNbhd hX.oldOrder_lt 2).of_dvd ((C.cells_side_dvd_cells _ hhk
        (Nat.le_succ _)).trans (C.cells_side_dvd_r _))) hsc).1 h

/-- **The distance of a plaquette from the boundary bonds** (Core, the proof of
`lem:last-tests-supports`(iii)): at least `½ L M R_{h+1}` from the centre of the block of a point
within the distance `1` of the complement of `W_h^{∼2}` to the ends of a boundary bond in
`boxHoleRim`. -/
theorem half_mul_le_siteDist_bc_boxHoleSeq {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) {y : Site (C.cellNum i)}
    (hy : y ∈ bondEnds b) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2 ≤ (hX.boxHoleSeq hL 𝔫).siteDist
      (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x) ((C.cells i hi).centre y) := by
  refine hX.half_mul_le_siteDist_boxHoleSeq hL 𝔫 (hX.bc_boxHoleSeq_mem_siteNbhd hL 𝔫 hx) ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb.mem_bondsWithin
  rcases mem_bondEnds.1 hy with rfl | rfl
  exacts [h₁, h₂]

/-- **The distance of a plaquette from the boundary bonds** (Core, `lem:last-tests-supports`(iii)):
at least `½ M R_h`, as in `half_mul_le_siteDist_bc_boxHoleSeq`. -/
theorem le_siteDist_bc_boxHoleSeq {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) {y : Site (C.cellNum i)}
    (hy : y ∈ bondEnds b) :
    (C.M * C.R (P.oldOrder n) : ℝ) / 2 ≤ (hX.boxHoleSeq hL 𝔫).siteDist
      (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x) ((C.cells i hi).centre y) := by
  linarith [hX.half_mul_le_siteDist_bc_boxHoleSeq hL 𝔫 hx hb hy, hX.mul_R_oldOrder_le]

/-- **The layers of a plaquette away from `W_h^{∼1}`** (Core, `lem:last-tests-supports`(iv)): if the
corners of a plaquette in `X^{∼-1}` with a corner outside `W_h^{∼2}` lie in `Ω^X_j`, `j ≤ n`, then
they lie in `Ω^Y_j`. -/
theorem plaqCorners_subset_boxHoleSeq_Ω {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    (hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1)
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {j : ℕ} (hj : j ≤ n)
    (hpj : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.boxHoleSeq hL 𝔫).Ω j := fun _ hz ↦
  (hX.mem_boxHoleSeq_Ω_iff_mem_reducedΩ hL 𝔫 hj (hpX hz)
    (siteNbhd_mono Subset.rfl (Nat.one_le_pow _ _ C.L_pos)
      (plaqCorners_subset_siteNbhd_compl_oldNbhd hp hp₂ hz))).2
        (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 j (hpj hz))

end Geometry

end Label.IsSmallOld

/-! ### The smallness conditions -/

variable [CompactSpace G.carrier] [NeZero N]

/-- **The smallness conditions of the comparison away from the old region** (Core, the proof of
`prop:last-tests`, `eq:a-star`), on the numbers `α`, `a`, `δ`, `ϑ` of
`Label.IsSmallOld.LastStageReference` and a number `α'`, the Core's `2 B₃ a_⋆`, with
`eq:operation-class`, for the numbers `C_s`, `c_s` of `cor:axial-straight` and `Q` of
`lem:two-minimisers`(ii). -/
structure MinimiserConstants.IsLastStageSmall {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants) (eMc : ℕ)
    (Cs cs α' α a δ ϑ : ℝ) : Prop where
  isOperationClass : K.IsOperationClass Kd eMc α'
  /-- `𝔘_X(α) ⊆ 𝔘_X(α')`. -/
  α_le : α ≤ α'
  /-- `𝔘_X(B₃ a) ⊆ 𝔘_X(α')`. -/
  B₃_mul_le : K.B₃ * a ≤ α'
  a_le : a ≤ K.a₁v
  B₃_mul_le_cs : K.B₃ * a ≤ cs
  /-- The deviation on the boundary bonds is below the radius of the logarithm. -/
  deviation_le : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r
  /-- `b₁ + b₂ ≤ 8 C_s B₃ a_∘`. -/
  room : δ + 2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc

/-- **The smallness conditions hold for small numbers** (Core, `eq:a-star`): there are bounds `a₀`
of `a_⋆` and `s` of `δ` and `ϑ`, depending on the numbers of the lemmas only, with which
`IsLastStageSmall` holds for `α' = 2 B₃ a_⋆`, `a = 2 a_⋆` and every `α ≤ α'`. -/
theorem MinimiserConstants.exists_forall_isLastStageSmall {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) {hr : G.IsLogRadius r} {hG : G.LieInput} {Cs cs : ℝ}
    (hs : IsAxialStraightConstants hr hG Cs cs) (Kd : BackgroundFieldNumbers)
    (Q : LocalisedBackgroundConstants) (eMc : ℕ) :
    ∃ a₀ s : ℝ, 0 < a₀ ∧ 0 < s ∧ ∀ {a α δ ϑ : ℝ}, 0 ≤ a → a ≤ a₀ → α ≤ 2 * K.B₃ * a →
      δ ≤ s → ϑ ≤ s → K.IsLastStageSmall Kd Q eMc Cs cs (2 * K.B₃ * a) α (2 * a) δ ϑ := by
  have hr₀ := hr.pos
  have hB₃ := K.B₃_pos
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; positivity
  have ev (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ b :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero c hb)
  obtain ⟨a₀, ha₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev (2 * K.B₃) (twoMinimisersThreshold_pos (N := N))).and <|
      (ev ((L : ℝ) ^ 2 * (2 * K.B₃)) (regAvgSmallConst_pos (G := G) hr₀ K.L_pos)).and <|
      (ev (2 * ((L : ℝ) ^ 2 * (2 * K.B₃))) (K.εStar_pos Kd eMc)).and <|
      (ev 2 K.a₁v_pos).and <| (ev (2 * K.B₃) hs.pos).and <|
      (ev (4 * (Cs * K.B₃)) hr₀).and
      (ev (8 * (Cs * K.B₃)) hroom)).exists
  refine ⟨a₀, min (r / 8) (8 * Q.Cs * K.B₃ * Q.aCirc / 14), ha₀, by positivity, ?_⟩
  intro a α δ ϑ ha haa hα hδ hϑ
  obtain ⟨hδr, hδq⟩ := le_min_iff.1 hδ
  obtain ⟨hϑr, hϑq⟩ := le_min_iff.1 hϑ
  have mono {x b : ℝ} (hx : 0 ≤ x) (h : x * a₀ ≤ b) : x * a ≤ b :=
    (mul_le_mul_of_nonneg_left haa hx).trans h
  have h₁ := mono (by positivity) h₁
  have h₂ := mono (by positivity) h₂
  have h₃ := mono (by positivity) h₃
  have h₄ := mono (by positivity) h₄
  have h₅ := mono (by positivity) h₅
  have h₆ := mono (by positivity) h₆
  have h₇ := mono (by positivity) h₇
  exact
    { isOperationClass :=
        { nonneg := by positivity
          le_twoMinimisersThreshold := h₁
          le_regAvgSmallConst := by linarith
          le_εStar := by linarith }
      α_le := hα
      B₃_mul_le := by linarith
      a_le := h₄
      B₃_mul_le_cs := by linarith
      deviation_le := by linarith
      room := by linarith }

namespace Label.IsSmallOld.LastStageReference

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {α a δ ϑ : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
  {U₀ F : GField G C.size} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants} {Cs cs α' : ℝ}

omit [NeZero N] in
/-- The reference with a smaller bound of `B'`, in particular `δ = 0` for `B' = 0`. -/
theorem of_box_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) {δ' : ℝ} (hδ' : 0 ≤ δ')
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ δ') :
    hX.LastStageReference hL 𝔫 α a δ' ϑ B' W U₀ :=
  { h with
    δ_nonneg := hδ'
    box := fun i hi b hb ↦ ⟨(h.box i hi b hb).1, hB' i hi b hb⟩ }

omit [NeZero N] in
/-- `U^♮_0 ∈ 𝔘_Y(α)` for the sequence `{Ω^Y_i}`. -/
theorem restrict_mem_regularFields (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) :
    SupportField.restrict
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) U₀ ∈
      regularFields (hX.boxHoleSeq hL 𝔫) _ 𝔫.cubeTest.hG α :=
  DomainSeq.regularFields_subset_of_Ω_subset _ _ (hX.boxHoleSeq_Ω_subset_freeSeq_Ω hL 𝔫) _ _ _
    (restrict_mem_regularFields_of_subset inter_subset_left h.mem_regularFields)

/-- `U'' ∈ 𝔘_Y(B₃ a)` for the sequence `{Ω^Y_i}` (Core, `eq:operation-class`). -/
theorem restrict_lastStage_mem_regularFields (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    SupportField.restrict
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) F ∈
      regularFields (hX.boxHoleSeq hL 𝔫) _ 𝔫.cubeTest.hG (K.B₃ * a) :=
  DomainSeq.regularFields_subset_of_Ω_subset _ _ (hX.boxHoleSeq_Ω_subset hL 𝔫) _ _ _
    (restrict_mem_regularFields_of_subset inter_subset_left
      (hF ▸ (h.localMinimiser_mem hS ha).1))

/-- **`U''` and `U^♮_0` on `Y` are in the setting of `lem:two-minimisers`(ii), and in `𝔘_Y(α')`**
(Core, the proof of `prop:last-tests`, "Away from the old region"). -/
theorem exists_isTwoMinimisersSetting_and_mem (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      K.IsTwoMinimisersSetting hr hG eMc Kd (hS.boxHoleSupport hX hL)
        (Data.averages 𝔫.cubeTest.hr U₀) (Data.averages 𝔫.cubeTest.hr F)
        (SupportField.restrict _ U₀) (SupportField.restrict _ F) B
        (fun i ↦ {b | ∃ hi : i ≤ C.k, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b})
        δ (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ)) ∧
      SupportField.restrict _ U₀ ∈
        regularFields (hX.boxHoleSeq hL 𝔫) (hS.boxHoleSupport hX hL).sites hG α' ∧
      SupportField.restrict _ F ∈
        regularFields (hX.boxHoleSeq hL 𝔫) (hS.boxHoleSupport hX hL).sites hG α' := by
  have hcl := hsm.isOperationClass
  have hα := (mul_le_mul_of_nonneg_left hsm.α_le (sq_nonneg (C.L : ℝ)))
  obtain ⟨B, hB, -⟩ := h.exists_isTwoMinimisersSetting (Kd := Kd) hS h𝔱 hs hsm.a_le
    hsm.B₃_mul_le_cs
    (hα.trans (hS.L_eq ▸ hcl.le_regAvgSmallConst.trans_eq (by rw [hS.r_eq])))
    ((mul_le_mul_of_nonneg_left hα zero_le_two).trans (hS.L_eq ▸ hcl.le_εStar)) hsm.deviation_le hF
  exact ⟨B, hB, regularFields_mono hsm.α_le h.restrict_mem_regularFields,
    regularFields_mono hsm.B₃_mul_le (h.restrict_lastStage_mem_regularFields hS hsm.a_le hF)⟩

/-- **The plaquettes of `U''` and `U^♮_0` away from the old region** (Core, `eq:last-tests-away`
with the distance `d ≤ ½ L M R_{h+1}` of the plaquettes from the boundary bonds): let `p` be a
plaquette of `X` with a corner outside `W_h^{∼2}` and with its corners in `Ω^Y_j`.  Then

`| |U''(∂p) - 1| - |U^♮_0(∂p) - 1| | ≤
  10 C_c (δ + 2 e^{-½ δ₂ d} (C_s B₃ a + δ + 2ϑ)) (a₀/a_j)²`. -/
theorem abs_plaqDev_sub_le_of_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {j : ℕ}
    (hpj : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.boxHoleSeq hL 𝔫).Ω j) {d : ℝ}
    (hd : d ≤ C.L * C.M * C.R (P.oldOrder n + 1) / 2) :
    |(plaqDev F p : ℝ) - plaqDev U₀ p| ≤
      10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 2 * d)) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) * (C.spacing 0 / C.spacing j) ^ 2 := by
  obtain ⟨B, hB, h₁, h₂⟩ := h.exists_isTwoMinimisersSetting_and_mem hS h𝔱 hs hsm hF
  obtain ⟨hp', hpX⟩ := mem_plaquettesIn.1 hp
  have hc := plaqCorners_subset_siteNbhd_compl_oldNbhd hp'.ne hp₂
  have key := hK.abs_plaqDev_sub_le hB hsm.room hsm.isOperationClass h₁ h₂ (p := p) (j := j)
    (d := d)
    (mem_plaquettesIn.2 ⟨hp', subset_inter hpX (hc.trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩)
    (fun z hz ↦ ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff z j).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hpj hz)))
    (fun z hz i hi b _ ⟨_, hb⟩ y hy ↦ hd.trans
      (hX.half_mul_le_siteDist_bc_boxHoleSeq hL 𝔫 (hc hz) hb hy)) U₀ F
  rw [SupportField.extend_restrict, SupportField.extend_restrict, abs_sub_comm] at key
  exact key

/-- **The plaquettes of `U''` and `U^♮_0` away from the old region** (Core, `eq:last-tests-away`
without the bound of the exponential): let `p` be a plaquette of `X` with a corner outside
`W_h^{∼2}` and with its corners in `Ω^Y_j`.  Then

`| |U''(∂p) - 1| - |U^♮_0(∂p) - 1| | ≤
  10 C_c (δ + 2 e^{-¼ δ₂ M R_h} (C_s B₃ a + δ + 2ϑ)) (a₀/a_j)²`. -/
theorem abs_plaqDev_sub_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {j : ℕ}
    (hpj : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.boxHoleSeq hL 𝔫).Ω j) :
    |(plaqDev F p : ℝ) - plaqDev U₀ p| ≤
      10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) * (C.spacing 0 / C.spacing j) ^ 2 := by
  refine (h.abs_plaqDev_sub_le_of_le hS h𝔱 hK hs hsm hF hp hp₂ hpj
    (div_le_div_of_nonneg_right hX.mul_R_oldOrder_le zero_le_two)).trans_eq ?_
  ring_nf

/-- **The plaquettes of `U''` away from the old region** (Core, the last step of
`eq:last-tests-away` and `eq:wilson-base-plaquettes`): if a plaquette `p` of `X^{∼-1}` with a corner
outside `W_h^{∼2}` has its corners in `Ω^X_j`, `j ≤ n`, and `|U^♮_0(∂p) - 1| ≤ β (a₀/a_n)²`, then

`|U''(∂p) - 1| ≤ (β + 10 C_c (δ + 2 e^{-¼ δ₂ M R_h} (C_s B₃ a + δ + 2ϑ))) (a₀/a_j)²`. -/
theorem plaqDev_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1)
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {j : ℕ} (hj : j ≤ n)
    (hpj : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j) {β : ℝ} (hβ : 0 ≤ β)
    (hU₀ : (plaqDev U₀ p : ℝ) ≤ β * (C.spacing 0 / C.spacing n) ^ 2) :
    (plaqDev F p : ℝ) ≤
      (β + 10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ)))) * (C.spacing 0 / C.spacing j) ^ 2 := by
  have key := (abs_sub_le_iff.1 (h.abs_plaqDev_sub_le hS h𝔱 hK hs hsm hF hp hp₂
    (hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫 (mem_plaquettesIn.1 hp).1.ne hpX hp₂ hj hpj))).1
  have hsp : (C.spacing 0 / C.spacing n) ^ 2 ≤ (C.spacing 0 / C.spacing j) ^ 2 := by
    have h₀ := C.spacing_pos 0
    have := C.spacing_pos j
    have := div_nonneg h₀.le (C.spacing_pos n).le
    have := C.spacing_monotone hj
    gcongr
  linarith [hU₀.trans (mul_le_mul_of_nonneg_left hsp hβ)]

/-- **The plaquettes of `U''` in all of `X` away from the old region** (Core,
`lem:label-data-real`(ii) for `m = N`): if a plaquette `p` of `X` with a corner outside `W_h^{∼2}`
has its corners in `Ω^X_j`, then

`|U''(∂p) - 1| ≤ (α + 10 C_c (δ + 2 e^{-¼ δ₂ L M R_{h+1}} (C_s B₃ a + δ + 2ϑ))) (a₀/a_j)²`.

In contrast to `plaqDev_le` the plaquette may lie near the complement of `X`, where `U^♮_0` has the
bound `α (a₀/a_j)²` only.  The Core compares `U''` with the minimiser for the data `1` in `W_h^{∼2}`
(`lem:join-plaquettes`), here it is compared with `U^♮_0`. -/
theorem plaqDev_le_of_subset_stageLocalSeq_Ω (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {j : ℕ}
    (hpj : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j) :
    (plaqDev F p : ℝ) ≤
      (α + 10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ)))) * (C.spacing 0 / C.spacing j) ^ 2 := by
  obtain ⟨hp', hpX⟩ := mem_plaquettesIn.1 hp
  have hc := plaqCorners_subset_siteNbhd_compl_oldNbhd hp'.ne hp₂
  have hpY : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.boxHoleSeq hL 𝔫).Ω j := fun z hz ↦
    (hX.mem_boxHoleSeq_Ω_iff hL 𝔫 (siteNbhd_mono Subset.rfl (Nat.one_le_pow _ _ C.L_pos)
      (hc hz))).2 (hpj hz)
  have key := (abs_sub_le_iff.1 (h.abs_plaqDev_sub_le_of_le hS h𝔱 hK hs hsm hF hp hp₂ hpY le_rfl)).1
  have hU₀ : (plaqDev ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) U₀).extend U₀) p : ℝ) ≤
        α * (C.spacing 0 / C.spacing j) ^ 2 :=
    MinimiserConstants.plaqDev_extend_le_of_le_sc (Z := hS.boxHoleSupport hX hL) h.α_nonneg
      h.restrict_mem_regularFields (mem_plaquettesIn.2 ⟨hp', subset_inter hpX
        (hc.trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩)
      (fun z hz ↦ ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff z j).1
        ((DomainSeq.mem_toDomSeq_Ω _).2 (hpY hz))) U₀
  rw [SupportField.extend_restrict] at hU₀
  have e : Q.δ₂ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2) =
      Q.δ₂ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)) := by ring
  rw [e] at key
  linarith

omit [NeZero N] in
/-- **The plaquettes of `U^♮_0` in `X^{∼-1}`** (Core, `eq:box-background-class`): at most
`α (a₀/a_n)²`, as `X^{∼-1}` lies in the top domain of the minimal sequence of `X`. -/
theorem plaqDev_reference_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    {p : Site C.size × Fin 4 × Fin 4} (hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1) :
    (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := by
  have := plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG h.α_nonneg h.mem_regularFields U₀
    ℓ.ord_le (x := p.1) (ν := p.2.1) (ρ := p.2.2)
    (subset_inter (hpX.trans ((C.r n ℓ.ord_le).shrinkSites_subset _ _)) (hpX.trans (by
      rw [minimalSeq_Ω, minimalΩ_of_le le_rfl]
      exact componentInterior_subset_minimalDomain (ℓ := ℓ) hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl)))
  rwa [SupportField.extend_restrict] at this

/-- **The actions of `U''` and `U^♮_0` away from the old region** (Core, the proof of
`prop:wilson-terms`, step (2)): for a set `Π` of plaquettes of `X`, each with a corner outside
`W_h^{∼2}`, a weight `ζ`, and a function `j` with the corners of `p ∈ Π` in `Ω^Y_{j(p)}`,

`|A(ζ χ_Π, U'') - A(ζ χ_Π, U^♮_0)| ≤ 10 C_c α' (δ + 2 e^{-¼ δ₂ M R_h} (C_s B₃ a + δ + 2ϑ))
  ∑_{p ∈ Π} |ζ(p)| (a₀/a_{j(p)})⁴`. -/
theorem abs_action_sub_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {Pl : Finset (Site C.size × Fin 4 × Fin 4)}
    (hPl : Pl ⊆ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hPl₂ : ∀ p ∈ Pl, ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2)
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) {j : Site C.size × Fin 4 × Fin 4 → ℕ}
    (hj : ∀ p ∈ Pl, plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.boxHoleSeq hL 𝔫).Ω (j p)) :
    |(plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) F.toConfig).re -
        (plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) U₀.toConfig).re| ≤
      10 * Q.Cc * α' * (δ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) *
          ∑ p ∈ Pl, |ζ p| * (C.spacing 0 / C.spacing (j p)) ^ 4 := by
  obtain ⟨B, hB, h₁, h₂⟩ := h.exists_isTwoMinimisersSetting_and_mem hS h𝔱 hs hsm hF
  have hc (p) (hp : p ∈ Pl) := plaqCorners_subset_siteNbhd_compl_oldNbhd
    (mem_plaquettesIn.1 (hPl hp)).1.ne (hPl₂ p hp)
  have key := hK.abs_action_sub_le_sum hB hsm.room hsm.isOperationClass h₁ h₂ (Pl := Pl)
    (fun p hp ↦ mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 (hPl hp)).1, subset_inter
      (mem_plaquettesIn.1 (hPl hp)).2 ((hc p hp).trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩) ζ
    (j := j) (fun p hp z hz ↦ ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff z _).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hj p hp hz)))
    (d := fun _ ↦ C.M * C.R (P.oldOrder n) / 2)
    (fun p hp z hz i hi b _ ⟨_, hb⟩ y hy ↦ hX.le_siteDist_bc_boxHoleSeq hL 𝔫 (hc p hp hz) hb hy)
    U₀ F
  rw [SupportField.extend_restrict, SupportField.extend_restrict, abs_sub_comm] at key
  refine key.trans_eq ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  ring_nf

end Label.IsSmallOld.LastStageReference

end CoreLean.WilsonLoop
