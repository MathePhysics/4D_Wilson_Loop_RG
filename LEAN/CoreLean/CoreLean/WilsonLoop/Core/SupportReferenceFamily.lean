module

public import CoreLean.WilsonLoop.Core.BackgroundFieldContinuity
public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.EvaluationReference
public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge

/-!
# The reference fields of the coordinates from the minimisers on a support

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies the coordinates of the fluctuation,
`thm:fluctuation-coordinates`, twice: to a step of the order `n` (the last paragraph of the theorem)
and to a stage of the operation `𝐑` (`lem:stage-coordinates`).  Both times the reference field is
the average `V^{(n)} = M^n(U)` (`eq:evaluation-field`) of a minimal configuration `U` on a support,
whose data depend on the field `W` on `𝖼'`, and the hypotheses of the theorem follow from the same
three facts:

* the sets, the data on the layer `Γ_n` and `V^{(n)}` form a setting of the coordinates, by
  `prop:unit-linearising`(iv);
* `W ↦ V^{(n)}` is continuous, by `thm:background-field`(iii);
* `M(V^{(n)})(c) = M^{n+1}(U)(c) = W(c)`, since `c` is a bond of the layer `Γ_{n+1}` and `U` has the
  data `W` there.

This file proves this once, for the sets `𝔖` of the coordinates of a part of a step
(`DomainSeq.IsPartOfStep`): bonds `𝖼'` of the layer `Γ_{n+1}` and bonds `𝖻'` which meet `Ω_{n+1}`,
such that the other bonds of the blocks of `𝖼'` do not meet `Ω_{n+1}`.  The sets
`𝖼(Ω_{n+1})`, `𝖻(Ω_{n+1})` of a step are one case (`Core/StepReferenceFamily.lean`); for a stage
`𝖼(D_j)`, `𝖻(D_j)` are the bonds near one part `D_j` of the domain of the scale `j + 1`
(`Core/StageCoordinates.lean`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsPartOfStep`: the sets of the coordinates of a part of a step.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isPartOfStep_stepCoordinateSets`: the sets of a step of the last
  order.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.continuousOn_restrict_evaluationField`:
  `V^{(n)}` on the bonds which meet `Ω_{n+1}` is continuous in the data where the minimiser is.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isReferenceFamily_evaluationReference`: in the
  setting of `thm:minimiser` for tests which use the mean transports, the fields `V^{(n)}`,
  completed by the fixed field (`evaluationReference`), are a reference family;
  `IsMinimalOrbit.exists_isReferenceFamily_evaluationReference`: the statement at the numbers of
  `thm:minimiser`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_avgLoopsAt_evaluationReference`: the loops of the
  bonds of `𝖼'` for these fields are as small as one likes if the data are regular enough, the
  condition of `lem:central-bond`; `DomainSeq.IsPartOfStep.avgLoopsAt_evaluationReference`: with
  the explicit bound.

## Implementation notes

The data are asked to be continuous up to the order `p` with `Ω_{p+1} = ∅` only, and no condition
on the support is needed for this: the minimiser does not read them above `p`
(`axialMinimiser_congr_of_forall_le`).  For a step `p = n + 1`; for a stage `p` is the order of
the label, and above it the data are averages of the field of the order `p`, which need not be
continuous.

## References

* Core, `thm:fluctuation-coordinates`, `lem:stage-coordinates`(i), `prop:unit-linearising`(iv),
  `thm:background-field`(iii), `eq:evaluation-field`, `lem:average-domain`(i),
  `prop:regular-averages`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The sets of a part of a step -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {n : ℕ}
  (hn : n + 1 ≤ S.k)

/-- **The sets of the coordinates of a part of a step of the order `n`** of a sequence of domains
(Core, `thm:fluctuation-coordinates`, the case of a step, and `lem:stage-coordinates`(i)): `𝖼'`
consists of bonds of the layer `Γ_{n+1}`, `𝖻'` of bonds of `T^{(n)}` which meet `Ω_{n+1}`, and no
bond of `𝖿'`, that is no other bond of the blocks of `𝖼'`, meets `Ω_{n+1}`. -/
structure IsPartOfStep (𝔖 : CoordinateSets S.L (S.cellNum (n + 1))) : Prop where
  /-- `𝖼'` consists of bonds of the layer `Γ_{n+1}`. -/
  coarse_subset : 𝔖.coarse ⊆ D.layerBonds (n + 1) hn
  /-- The bonds of `𝖻'` meet `Ω_{n+1}`. -/
  fine_subset : 𝔖.fine ⊆ (D.stepCoordinateSets n hn).fine
  /-- The bonds of `𝖿'` do not meet `Ω_{n+1}`. -/
  notMem_of_mem_fixedBonds : ∀ b ∈ 𝔖.fixedBonds, b ∉ (D.stepCoordinateSets n hn).fine

/-- **The sets of a step to the last domain**: `𝖼(Ω_{n+1})` and `𝖻(Ω_{n+1})`, if
`Ω_{n+2} = ∅`. -/
theorem isPartOfStep_stepCoordinateSets (hΩ : D.Ω (n + 2) = ∅) :
    D.IsPartOfStep hn (D.stepCoordinateSets n hn) where
  coarse_subset c hc := by
    rw [D.layerBonds_eq_sdiff, show D.Ω (n + 1 + 1) = ∅ from hΩ, Scales.bondsMeeting_empty,
      Finset.sdiff_empty]
    exact hc
  fine_subset := Finset.Subset.refl _
  notMem_of_mem_fixedBonds _ hb := hb.1

namespace IsPartOfStep

variable {D hn} {𝔖 : CoordinateSets S.L (S.cellNum (n + 1))} (h : D.IsPartOfStep hn 𝔖)
include h

/-- The bonds of `𝖼'` are bonds of `𝖼(Ω_{n+1})`. -/
theorem coarse_subset_coarse : 𝔖.coarse ⊆ (D.stepCoordinateSets n hn).coarse := fun c hc ↦ by
  have := h.coarse_subset hc
  rw [D.layerBonds_eq_sdiff] at this
  exact (Finset.mem_sdiff.1 this).1

/-- The bonds of `𝖿'` are bonds of the fixed field of the step. -/
theorem fixedBonds_subset : 𝔖.fixedBonds ⊆ (D.stepCoordinateSets n hn).fixedBonds := fun b hb ↦
  have ⟨c, hc, hbc⟩ := hb.2
  ⟨h.notMem_of_mem_fixedBonds b hb, c, h.coarse_subset_coarse hc, hbc⟩

end IsPartOfStep

end DomainSeq

/-! ### The loops of the reference field -/

/-- **The loops of the reference field are small with the constant of the data** (Core, the term
`8 L² √n α`, `α = 2 B_3 a_⋆`, of the bound of the loops in the proof of `lem:stage-coordinates`(ii);
`lem:average-domain`(i), `prop:regular-averages`(ii)): let `𝔖` be the sets of a part of a step of
the order `n`, let `W` contain the blocks of the bonds of `𝖼(Ω_{n+1})`, and let the data `V` be
regular with a constant `ε ≤ a^v_1` with `B_3 ε ≤ c₂`, where `B_3 ≥ 0`.  Then the plaquettes of the
minimiser `U` in the blocks of `c ∈ 𝖼'`, which lie in `W ∩ Ω_n`, are at most `B_3 ε (a₀/a_n)²`,
those of `M^n(U)` are at most `2 B_3 ε`, and the loops of `c` for the reference field
`V^{(n)} = M^n(U)`, completed by the fixed field, are within `8 √N L² B_3 ε` of `1`. -/
theorem DomainSeq.IsPartOfStep.avgLoopsAt_evaluationReference {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {n : ℕ}
    {hn : n + 1 ≤ S.k} {𝔖 : CoordinateSets S.L (S.cellNum (n + 1))} (h𝔖 : D.IsPartOfStep hn 𝔖)
    {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} (H : D.MinimiserHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S)
    (hW : ∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn c ⊆ W) {ε ρ : ℝ}
    (hε : ε ≤ a₁v) (hB₃ : 0 ≤ B₃) (hc₂ : B₃ * max ε 0 ≤ regAvgSmallConst G r S.L)
    (hρ : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (2 * (B₃ * max ε 0))) ≤ ρ) {V : Data G S}
    (hV : IsRegularData hr D W V ε) {F : GField G (S.L * S.cellNum (n + 1))}
    (hF : ∀ b ∈ 𝔖.fixedBonds,
      (V n).cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 = F b.1 b.2)
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hc : c ∈ 𝔖.coarse) :
    (evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F V).toConfig.AvgLoopsAt ρ S.L c.1 c.2 := by
  have hα : 0 ≤ B₃ * max ε 0 := mul_nonneg hB₃ (le_max_right _ _)
  have hcΩ := h𝔖.coarse_subset_coarse hc
  have hU := H.axialMinimiser_mem 𝔱 hε hV
  have hP := plaqDev_fieldAverage_le_two_mul_of_cells S hr hn (S.isUnion_bondCells hn c) n.le_succ
    (V := stepBackgroundField hr D W hG 𝔱 a₀v a₁v V) hα hc₂ fun x ν ρ hx ↦
      plaqDev_extend_le_of_mem_regularFields D hG hα hU.1 V.background (by omega)
        (Finset.subset_inter (hx.trans (hW c hcΩ))
          (hx.trans (D.bondCells_subset_Ω_pred_of_mem_bondsMeeting H.two_mul_L_le hn hcΩ)))
  refine (Config.avgLoopsAt_congr S.odd_L (S.two_le_cellNum _) fun σ w hw hw' ↦ ?_).1
    (S.avgLoopsAt_of_plaqDev_le hn (S.isUnion_bondCells hn c) le_rfl (by positivity) hρ c.1 c.2
      (S.centre_mem_bondCells_left hn c) (S.centre_mem_bondCells_right hn c) hP)
  exact congrArg Subtype.val (CoordinateSets.glue_restrict_apply_of_mem_bondsIn (b := (σ, w))
    (fun b hb ↦ (D.fieldAverage_cast_apply_of_mem_fixedBonds hn H.two_mul_L_le hU.2 hW
      (h𝔖.fixedBonds_subset hb)).trans (hF b hb)) hc ⟨hw, hw'⟩).symm

/-! ### The reference family -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`V^{(n)}` on the bonds which meet `Ω_{n+1}` is continuous in the data** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step, from `thm:background-field`(iii)) on a set of
data regular with a constant `ε ≤ a^v_1` on which the minimiser is continuous
(`IsMinimalOrbit.exists_continuousOn_axialMinimiser`).  At a bond which meets `Ω_{n+1}`, `M^n(U)`
reads `U` on the blocks of order `n` of the bond, which lie in `W ∩ Ω_{n-1}`, where `U ∈ 𝔘(B_3 ε)`
has the plaquettes of the domain of the averages (`mem_fineAvgDomainOn_of_plaqDev_le_of_cells`, for
`B_3 ε < a^v_0 ≤ c₂`), on which the average is continuous (`continuousOn_evaluationField_apply`). -/
theorem IsMinimalOrbit.continuousOn_restrict_evaluationField (h : K.IsMinimalOrbit hr hG)
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    (hK : K.Fits D) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
    (𝔱 : TransportRule G S) {n : ℕ} (hn : n + 1 ≤ S.k) {B : Finset (Fin 4 × Site _)}
    (hB : B ⊆ (D.stepCoordinateSets n hn).fine) {ε : ℝ} (hε : ε ≤ K.a₁v) {s : Set (Data G S)}
    (hs : ∀ V ∈ s, IsRegularData hr D W.sites V ε)
    (hcont : ContinuousOn (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v) s) :
    ContinuousOn (fun V ↦ GField.restrict B
      ((evaluationField hr D W.sites hG 𝔱 K.a₀v K.a₁v n hn V).cast
        (S.L_mul_cellNum_succ (by omega)).symm)) s := by
  have H := h.minimiserHyp hK W
  have hα : 0 ≤ K.B₃ * max ε 0 := mul_nonneg K.B₃_nonneg (le_max_right _ _)
  have hB₃ : K.B₃ * max ε 0 ≤ regAvgSmallConst G r S.L :=
    (K.B₃_mul_lt_a₀v (max_le hε K.a₁v_pos.le)).le.trans H.a₀v_le
  refine continuousOn_pi.2 fun b ↦ ?_
  -- the bond as a bond of `T^{(n)}`, whose blocks lie in `W ∩ Ω_{n-1}`
  have hb : (b.1.1, b.1.2.cast (S.L_mul_cellNum_succ (by omega))) ∈
      S.bondsMeeting n (by omega) (D.Ω (n + 1)) :=
    (DomainSeq.mem_fine_stepCoordinateSets_iff _ hn).1 (hB b.2)
  have hXW := W.bondCells_subset_sites hK.two_mul_L_le hK.two_le_R₂_mul (i := n) (j := n + 1)
    (by omega) (by omega) (by omega) hb
  have hXΩ : S.bondCells (by omega) (b.1.1, b.1.2.cast (S.L_mul_cellNum_succ (by omega))) ⊆
      D.Ω (n - 1) :=
    D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hK.two_mul_L_le _
      (Scales.bondsMeeting_mono (D.Ω_anti n.le_succ) hb)
  refine (continuousOn_evaluationField_apply hn hcont
    (b.1.1, b.1.2.cast (S.L_mul_cellNum_succ (by omega))) fun V hV ↦ ?_).congr fun V _ ↦ ?_
  · exact mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr _
      (S.isUnion_bondCells _ _) hα hB₃ fun x ν ρ hx ↦
        plaqDev_extend_le_of_mem_regularFields _ hG hα
          (H.axialMinimiser_mem 𝔱 hε (hs V hV)).1 _ (by omega)
          (Finset.subset_inter (hx.trans hXW) (hx.trans hXΩ))
  · simp only [GField.restrict_apply, GField.cast_apply_eq]

/-- **The hypotheses of `thm:fluctuation-coordinates` for the averages of minimal configurations, at
the numbers of `thm:minimiser`** (Core, `thm:fluctuation-coordinates`, the case of a step and its
proof, `lem:stage-coordinates`(i) and its proof): for a connected `G`, at numbers `K` at which
`thm:minimiser` holds, there is a number `c > 0`, depending on `K` only, with the property of
`exists_isReferenceFamily_evaluationReference`, which states it at the numbers of tests, for every
sequence of domains which fits `K`, the minimisers being in the axial gauge of the mean
transports.

The number `c` stands for the Core's conditions on the constant `ε₁` of the data:
`thm:background-field` holds for `ε₁` and `ε₁ ≤ a^v_1`, with `2 B_3 a^v_1 ≤ α_ul`
(`prop:unit-linearising`(iv)). -/
theorem IsMinimalOrbit.exists_isReferenceFamily_evaluationReference [ConnectedSpace G.carrier]
    (h : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂) ⦃n p : ℕ⦄ (hn : n + 1 ≤ S.k), n + 1 ≤ p → D.Ω (p + 1) = ∅ →
      ∀ ⦃𝔖 : CoordinateSets S.L (S.cellNum (n + 1))⦄, D.IsPartOfStep hn 𝔖 →
      ∀ {F : GField G (S.L * S.cellNum (n + 1))} {𝒲 : Set (𝔖.coarse → G.carrier)}
        {V : (𝔖.coarse → G.carrier) → Data G S}, MeasurableSet 𝒲 →
        (∀ i ≤ p, ContinuousOn (fun w ↦ V w i) 𝒲) →
        (∀ w ∈ 𝒲, IsRegularData hr D W.sites (V w) c) →
        (∀ w ∈ 𝒲, ∀ b ∈ 𝔖.fixedBonds,
          (V w n).cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 = F b.1 b.2) →
        (∀ w ∈ 𝒲, ∀ c : 𝔖.coarse, V w (n + 1) c.1.1 c.1.2 = w c) →
        IsReferenceFamily hr 𝔖 F 𝒲 fun w ↦ evaluationReference hr D W.sites hG
          (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn 𝔖 F (V w) := by
  obtain ⟨c₀, hc₀, hcont⟩ := h.exists_continuousOn_axialMinimiser
  obtain ⟨β, hβ, hset⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage G r L
  set c := min (min K.a₁v (β / K.B₃)) c₀ with hc_def
  have hc : 0 < c := lt_min (lt_min K.a₁v_pos (div_pos hβ K.B₃_pos)) hc₀
  have hca : c ≤ K.a₁v := (min_le_left _ _).trans (min_le_left _ _)
  have hcβ : K.B₃ * max c 0 ≤ β := (le_div_iff₀' K.B₃_pos).1
    (max_le ((min_le_left _ _).trans (min_le_right _ _)) (div_nonneg hβ.le K.B₃_nonneg))
  refine ⟨c, hc, fun S e he R _ D hK heM₁ W n p hn hnp hΩ 𝔖 h𝔖 F 𝒲 V' h𝒲 hV' hreg' hF hw ↦ ?_⟩
  -- the data above the order `p` are not read, and may be replaced by `1`
  obtain ⟨V, hVV', hV⟩ : ∃ V : (𝔖.coarse → G.carrier) → Data G S,
      (∀ w, ∀ i ≤ p, V w i = V' w i) ∧ ContinuousOn V 𝒲 := by
    refine ⟨fun w i ↦ if i ≤ p then V' w i else 1, fun w i hi ↦ ite_eq_left hi,
      continuousOn_pi.2 fun i ↦ ?_⟩
    by_cases hi : i ≤ p
    · simpa only [hi, ↓reduceIte] using hV' i hi
    · simpa only [hi, ↓reduceIte] using continuousOn_const
  have hreg : ∀ w ∈ 𝒲, IsRegularData hr D W.sites (V w) c := fun w hw' ↦
    (isRegularData_congr_of_forall_le (hVV' w) hΩ).2 (hreg' w hw')
  have e : (fun w ↦ evaluationReference hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n
      hn 𝔖 F (V' w)) = fun w ↦ evaluationReference hr D W.sites hG (TransportRule.mean S hr hG)
        K.a₀v K.a₁v n hn 𝔖 F (V w) := funext fun w ↦ evaluationReference_congr (by
    rw [evaluationField, evaluationField, stepBackgroundField, stepBackgroundField,
      axialMinimiser_congr_of_forall_le (hVV' w) hΩ, Data.background, Data.background,
      hVV' w 0 p.zero_le]) fun _ _ ↦ rfl
  rw [e]
  have hL := hK.L_eq
  have hRM := hK.two_mul_L_le
  have hcells : ∀ b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn b ⊆ W.sites :=
    fun b hb ↦ W.bondCells_subset_sites hRM hK.two_le_R₂_mul hn (by omega) le_rfl hb
  have hmem := fun w hw ↦
    (h.minimiserHyp hK W).axialMinimiser_mem (TransportRule.mean S hr hG) hca (hreg w hw)
  refine IsReferenceFamily.glue_restrict (Vref := fun w ↦ (evaluationField hr D W.sites hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn (V w)).cast
        (S.L_mul_cellNum_succ (by omega)).symm)
    S.odd_L (by have := S.three_le_cellNum_succ hn; omega) h𝒲 ?_ (fun w hw' ↦ ?_)
    fun w hw' ↦ funext fun b ↦ ?_
  · -- `thm:background-field`(iii)
    exact (h.continuousOn_restrict_evaluationField hK W _ hn h𝔖.fine_subset hca
      (s := {V | IsRegularData hr D W.sites V c}) (fun _ hV ↦ hV)
      ((hcont D hK W).mono fun V hV ↦ IsRegularData.mono hV (min_le_right _ _))).comp hV hreg
  · -- `prop:unit-linearising`(iv)
    refine (hset hr hL D hRM hn hcells hG (mul_nonneg K.B₃_nonneg (le_max_right _ _)) hcβ
      (hmem w hw').1 (hmem w hw').2).mono h𝔖.coarse_subset_coarse h𝔖.fixedBonds_subset
        fun b hb ↦ congrArg Subtype.val ?_
    rw [hVV' w n (by omega)]
    exact hF w hw' b hb
  · -- the data of the layer `n + 1`
    have hb := h𝔖.coarse_subset b.2
    have hbW := hcells _ (h𝔖.coarse_subset_coarse b.2)
    have := (hmem w hw').2 (n + 1) hn b hb (hbW (S.centre_mem_bondCells_left hn b))
      (hbW (S.centre_mem_bondCells_right hn b))
    rw [fieldAverage_succ, hVV' w _ hnp, hw w hw'] at this
    exact this

variable (K hr hG) in
/-- **The hypotheses of `thm:fluctuation-coordinates` for the averages of minimal configurations**
(Core, `thm:fluctuation-coordinates`, the case of a step and its proof, `lem:stage-coordinates`(i)
and its proof): for a connected `G` and numbers `K` of `thm:minimiser` there is a number `c > 0`,
depending on `K` only, with the following property.  Let `H` be tests in the setting of
`thm:minimiser` (`HistoryTests.MinimiserSetting`) with the mean transports, and `W` a support of a
sequence of domains with a block size at least `M_c` and `Ω_{p+1} = ∅`: a sequence of a label, or a
localised sequence.  Let `𝔖` be the sets of the coordinates of a part of a step of an order `n < p`
(`DomainSeq.IsPartOfStep`), and `w ↦ V_w` data which depend continuously on the field `w` on `𝖼'` in
a Borel set `𝒲` up to the order `p`, above which they are not read, are regular on `W` with the
constant `c`, and are equal to a field `F` on `𝖿'` and to `w` on `𝖼'`.  Then the averages
`V^{(n)}_w = M^n(U)` of the minimal configurations of the data `V_w` on `𝖻'`, completed by `F`
(`evaluationReference`), are a reference family (`IsReferenceFamily`) on `𝒲`.

The users are the case of a step (`HistoryTests.exists_isStepReferenceFamily`) and that of a stage
(`exists_isStageReferenceConstant`). -/
theorem exists_isReferenceFamily_evaluationReference [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
      H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R], eMc ≤ e → ∀ (D : DomainSeq C.toScales e he R)
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n p : ℕ} (hn : n + 1 ≤ C.k),
      n + 1 ≤ p → D.Ω (p + 1) = ∅ →
      ∀ {𝔖 : CoordinateSets C.L (C.cellNum (n + 1))}, D.IsPartOfStep hn 𝔖 →
      ∀ {F : GField G (C.L * C.cellNum (n + 1))} {𝒲 : Set (𝔖.coarse → G.carrier)}
        {V : (𝔖.coarse → G.carrier) → Data G C.toScales}, MeasurableSet 𝒲 →
        (∀ i ≤ p, ContinuousOn (fun w ↦ V w i) 𝒲) →
        (∀ w ∈ 𝒲, IsRegularData H.cubeTest.hr D W.sites (V w) c) →
        (∀ w ∈ 𝒲, ∀ b ∈ 𝔖.fixedBonds,
          (V w n).cast (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 = F b.1 b.2) →
        (∀ w ∈ 𝒲, ∀ c : 𝔖.coarse, V w (n + 1) c.1.1 c.1.2 = w c) →
        IsReferenceFamily H.cubeTest.hr 𝔖 F 𝒲 fun w ↦ evaluationReference H.cubeTest.hr D W.sites
          H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v n hn 𝔖 F (V w) := by
  by_cases hK : K.IsMinimalOrbit hr hG
  swap
  · exact ⟨1, one_pos, fun H hS ↦ absurd hS.isMinimalOrbit hK⟩
  obtain ⟨c, hc, hfam⟩ := hK.exists_isReferenceFamily_evaluationReference
  refine ⟨c, hc, fun {eMc C} H hS hm e he R _ hle D heM₁ W n p hn hnp hΩ 𝔖 h𝔖 F 𝒲 V ↦ ?_⟩
  rw [hS.𝔱_eq hm, hS.cubeTest_eq]
  exact hfam D (hS.fits hle (Nat.pos_of_ne_zero (NeZero.ne R)) D) W hn hnp hΩ h𝔖

variable (K hr hG) in
/-- **The loops of the reference field are small for regular data** (Core, the proof of
`lem:stage-coordinates`(ii), and the condition of `lem:central-bond`): at numbers `K` of
`thm:minimiser`, for every `ρ > 0` there is a number `c > 0`, depending on `K` and `ρ` only, such
that in the setting of `exists_isReferenceFamily_evaluationReference`, for data regular with the
constant `c` and equal to the fixed field `F` on `𝖿'`, the loops of the bonds of `𝖼'` for the
reference field are within `ρ` of `1`.  The rule of the transports is any, and the group need not be
connected. -/
theorem exists_avgLoopsAt_evaluationReference {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
      H.MinimiserSetting K hr hG eMc →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R], eMc ≤ e → ∀ (D : DomainSeq C.toScales e he R)
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n : ℕ} (hn : n + 1 ≤ C.k)
      {𝔖 : CoordinateSets C.L (C.cellNum (n + 1))}, D.IsPartOfStep hn 𝔖 →
      ∀ {F : GField G (C.L * C.cellNum (n + 1))} {V : Data G C.toScales},
        IsRegularData H.cubeTest.hr D W.sites V c →
        (∀ b ∈ 𝔖.fixedBonds,
          (V n).cast (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 = F b.1 b.2) →
        ∀ c' ∈ 𝔖.coarse, (evaluationReference H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱
          H.cubeTest.a₀v H.cubeTest.a₁v n hn 𝔖 F V).toConfig.AvgLoopsAt ρ C.L c'.1 c'.2 := by
  have hB := K.B₃_pos
  set A : ℝ := Real.sqrt N * (4 * (L : ℝ) ^ 2 * (2 * K.B₃)) with hA
  have hA₀ : 0 ≤ A := by positivity
  refine ⟨min K.a₁v (ρ / (A + 1)), lt_min K.a₁v_pos (by positivity),
    fun {eMc C} H hS e he R _ hle D heM₁ W n hn 𝔖 h𝔖 F V hV hF c' hc' ↦ ?_⟩
  set c := min K.a₁v (ρ / (A + 1))
  have hc : 0 < c := lt_min K.a₁v_pos (by positivity)
  have hcA : A * c ≤ ρ := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right K.a₁v (ρ / (A + 1)) : c ≤ _)
    nlinarith
  have hfit := hS.fits hle (Nat.pos_of_ne_zero (NeZero.ne R)) D
  have hH := hS.minimiserHyp hle D W
  refine h𝔖.avgLoopsAt_evaluationReference hH H.𝔱
    (fun b hb ↦ W.bondCells_subset_sites hfit.two_mul_L_le hfit.two_le_R₂_mul hn (by omega) le_rfl
      hb) ((min_le_left _ _).trans_eq hS.a₁v_eq.symm) hB.le ?_ ?_ hV hF hc'
  · rw [max_eq_left hc.le]
    exact (K.B₃_mul_lt_a₀v (min_le_left _ _)).le.trans (hS.a₀v_eq.symm.trans_le hH.a₀v_le)
  · rw [max_eq_left hc.le, hS.L_eq]
    exact (show _ = A * c by rw [hA]; ring).trans_le hcA

end MinimiserConstants

end WilsonLoop

end CoreLean
