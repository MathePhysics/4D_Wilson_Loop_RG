module

public import CoreLean.WilsonLoop.Core.LabelDataAtPair

/-!
# The data of the label at a real pair

At a real pair, that is at data with values in `G` and coordinates with values in `𝔤` equal to
those of the centre, the recursion of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:label-data`) for complex data gives the data and the configurations of the recursion with
values in `G` (`Label.IsSmallOld.realLabelData`): the minimiser at the regular data of the base is
the base (`DomainSeq.complexAxialMinimiser_base`), the holomorphic average of a regular field is its
average (`exists_fieldAverage_eq_complexAverage`), and the linearising transformation at a gauge
field and a form with values in `𝔤` gives the coordinates of `thm:fluctuation-coordinates`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsBackgroundCentre`: the centre consists of bases of the
  background field.

## Main statements

* `CoreLean.WilsonLoop.exists_fieldAverage_extend_eq_complexAverage`: the average of a field of
  `𝔘_W(α)` as the holomorphic average of any continuation, at the bonds of the scale `n` which meet
  `Ω_n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_pairLabelData_eq_of_pairMinimiser_eq`: about any
  centre, the recursion at real data gives the data with values in `G` if the minimisers about the
  centre are at them those with values in `G`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_pairLabelData_eq`: at the centre the data and the
  configurations of the recursion are those with values in `G`.

## References

* Core `def:label-data`, `def:chain-pair`(ii) and the remark after it, `lem:label-data-background`,
  `lem:stage-coordinates`(i), `prop:unit-linearising`(iv), `lem:average-domain`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The average of a regular field as a holomorphic average -/

section Average

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)}

/-- **The plaquettes on the blocks of a bond which meets `Ω_n`** (Core, `lem:layer-bonds`(ii)): if
the plaquettes of `U` in `W ∩ Ω_j` are at most `α (a₀/a_j)²`, then those in the blocks of a bond of
`T^{(n)}` which meets `Ω_n` and whose blocks lie in `W` are at most `L²α (a₀/a_n)²`, as the blocks
lie in `Ω_{n-1}`. -/
theorem DomainSeq.plaqLeOnBlocks_of_plaqDev_le (hRM : 2 * S.L ≤ R * S.L ^ e)
    {α : ℝ} (hα : 0 ≤ α) {U : GField G S.size}
    (hU : ∀ j ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2)
    {n : ℕ} (hn : n ≤ S.k) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.bondsMeeting n hn (D.Ω n)) (hbW : S.bondCells hn b ⊆ W) :
    S.PlaqLeOnBlocks hn b U ((S.L : ℝ) ^ 2 * α) := by
  have hL : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  refine Scales.plaqLeOnBlocks_iff.2 fun x ν κ hx ↦
    (plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (hU _ ((Nat.sub_le n 1).trans hn))
      (Finset.subset_inter (hx.trans hbW)
        (hx.trans (D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hb)))).trans ?_
  rcases n with _ | n
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hα (one_le_pow₀ hL)) (sq_nonneg _)
  · rw [Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul n]
    exact (by ring : α * ((S.spacing 0 / S.spacing (n + 1)) ^ 2 * (S.L : ℝ) ^ 2) = _).le

/-- **The plaquettes of a regular field on the blocks of a bond** (Core, `def:regular-fields`(i),
`lem:layer-bonds`(ii)): for `U ∈ 𝔘_W(α)` and a bond of `T^{(n)}` which meets `Ω_n` and whose blocks
lie in `W`, they are at most `L²α (a₀/a_n)²`, as the blocks lie in `Ω_{n-1}`. -/
theorem DomainSeq.plaqLeOnBlocks_extend_of_mem_regularFields (hRM : 2 * S.L ≤ R * S.L ^ e)
    {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {U : SupportField G W} (hU : U ∈ regularFields D W hG α)
    (B : GField G S.size) {n : ℕ} (hn : n ≤ S.k) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.bondsMeeting n hn (D.Ω n)) (hbW : S.bondCells hn b ⊆ W) :
    S.PlaqLeOnBlocks hn b (U.extend B) ((S.L : ℝ) ^ 2 * α) :=
  D.plaqLeOnBlocks_of_plaqDev_le hRM hα (((mem_regularFields_iff_extend U B).1 hU).1) hn hb hbW

/-- **The average of a regular field is the holomorphic average of any continuation** (Core,
`def:average`, `lem:average`(ii), `lem:average-domain`(ii)): there is `c > 0`, depending on `G`, `r`
and `L`, such that for `U ∈ 𝔘_W(α)`, `0 ≤ α ≤ c`, and a field `F` of the torus which is `U` on `W`,
`M^n(U) = M^n(F)` at the bonds of `T^{(n)}` which meet `Ω_n` and whose blocks lie in `W`. -/
theorem exists_fieldAverage_extend_eq_complexAverage [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)}
      (hG : G.LieInput) {U : SupportField G W} {α : ℝ}, 0 ≤ α → α ≤ c →
      U ∈ regularFields D W hG α → ∀ {F : GField G S.size}, SupportField.restrict W F = U →
      ∀ (B : GField G S.size) {n : ℕ} (hn : n ≤ S.k), ∀ b ∈ S.bondsMeeting n hn (D.Ω n),
        S.bondCells hn b ⊆ W → ((fieldAverage S hr n hn (U.extend B) b.1 b.2 : G.carrier) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.complexAverage n hn F.toConfig b.1 b.2 := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := by omega
    positivity
  refine ⟨c / (L : ℝ) ^ 2, by positivity, fun {S} hS e he R D hRM W hG U α hα hαc hU F hF B n hn b
    hb hbW ↦ ?_⟩
  subst hS
  have hrad : S.blockRadius = S.L / 2 := by
    have := S.L_eq_two_mul_blockRadius_add_one
    omega
  have hcong (B' : GField G S.size) : fieldAverage S hr n hn (U.extend B) b.1 b.2 =
      fieldAverage S hr n hn (U.extend B') b.1 b.2 :=
    fieldAverage_apply_congr_of_bondCells S hr hn b fun μ x hx hx' ↦
      SupportField.extend_congr B B' U (mem_bondsIn.2 ⟨hbW hx, hbW hx'⟩)
  rw [hcong F]
  refine (H hrad (by positivity) ((le_div_iff₀' hL).1 hαc)
    (D.plaqLeOnBlocks_extend_of_mem_regularFields hRM hα hU F hn hb hbW)).trans ?_
  rw [← hF, SupportField.extend_restrict]

end Average

/-! ### The bonds read by the coordinates of a part of a step -/

section Step

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {n : ℕ}
  {hn : n + 1 ≤ S.k} {𝔖 : CoordinateSets S.L (S.cellNum (n + 1))}
  {W : Finset (Site S.size)}

/-- **The bonds of `𝖻'` meet `Ω_n`, and their blocks lie in `W`** (Core, `lem:layer-bonds`(i),
`def:support`). -/
theorem DomainSeq.IsPartOfStep.bondCells_subset_of_mem_fine [NeZero R] (h𝔖 : D.IsPartOfStep hn 𝔖)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W)
    {b : Fin 4 × Site (S.L * S.cellNum (n + 1))} (hb : b ∈ 𝔖.fine) :
    (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega))) ∈
        S.bondsMeeting n (by omega) (D.Ω n) ∧
      S.bondCells (by omega) (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega))) ⊆ W := by
  have h := (D.mem_fine_stepCoordinateSets_iff hn).1 (h𝔖.fine_subset hb)
  exact ⟨Scales.bondsMeeting_mono (D.Ω_anti n.le_succ) h,
    hW.bondCells_subset hRM _ (by omega) n.le_succ h⟩

/-- **The bonds of the blocks of the bonds of `𝖼'` meet `Ω_n`, and their blocks lie in `W`** (Core,
`lem:layer-bonds`(ii), `def:support`). -/
theorem DomainSeq.IsPartOfStep.bondCells_subset_of_mem_bondsIn (h𝔖 : D.IsPartOfStep hn 𝔖)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W) {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : c ∈ 𝔖.coarse) {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∈ Form1.bondsIn (blockPair S.L c.1 c.2)) :
    (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega))) ∈
        S.bondsMeeting n (by omega) (D.Ω n) ∧
      S.bondCells (by omega) (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega))) ⊆ W := by
  have hcΩ := h𝔖.coarse_subset_coarse hc
  have hcells := S.isUnion_bondCells hn c
  have h := Scales.unitBond_symm_mem_bondsWithin_of_blockPair hcells (Scales.mem_bondsWithin.2
    ⟨S.centre_mem_bondCells_left hn c, S.centre_mem_bondCells_right hn c⟩) hb.1 hb.2
  have h' := Scales.mem_bondsWithin.1 h
  refine ⟨Scales.mem_bondsMeeting.2
    (Or.inl (D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hcΩ h'.1)),
    (S.bondCells_subset _ (hcells.of_dvd (pow_dvd_pow _ n.le_succ)) h'.1 h'.2).trans
      (hW.bondCells_subset hRM hn (by omega) le_rfl hcΩ)⟩

end Step

/-! ### The recursion at the centre -/

namespace Label.IsSmallOld

open GaugeGroup

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {G : GaugeGroup N}
  [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

/-- **The centre `Z` consists of bases of the background field** (Core, `def:label-data`(ii),
`thm:background-field` with `thm:support`): at every stage `m ≤ N` the field of `Z` is a
continuation of the configuration `c^{(m)}_X[U]`, and it is a base of the background field on `X`
for the regular data `𝖵^{(m)}_X[U]`, with the radius and the bound of `Z`. -/
structure IsBackgroundCentre (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) : Prop where
  /-- The field is a continuation of the configuration of the stage. -/
  restrict_field : ∀ m, P.oldOrder n + m ≤ n →
    SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) (Z.field m) =
      hX.realLabelConfig hL 𝔫 Z.data Z.coord m
  /-- The field is a base of the background field. -/
  isBase : ∀ m, P.oldOrder n + m ≤ n →
    (hX.stageLocalSeq hL 𝔫 m).IsSupportBackgroundBase 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v (hX.realLabelData hL 𝔫 Z.data Z.coord m)
      (Z.field m) Z.radius Z.bound

variable {hX hL 𝔫}

/-- At the regular data of the centre the minimiser of a stage is the field of the centre (Core,
the remark after `def:chain-pair`). -/
theorem IsBackgroundCentre.pairMinimiser_toComplex {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    (hZ : hX.IsBackgroundCentre hL 𝔫 Z) {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    hX.pairMinimiser hL 𝔫 Z m (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex =
      (Z.field m).toConfig := by
  rw [pairMinimiser, complexLocalMinimiser, ComplexData.toLayer_toComplex]
  exact DomainSeq.complexAxialMinimiser_base (hZ.isBase m hm)

omit [NeZero N] in
/-- **One step of the recursion at data with values in `G`** (Core, `eq:label-data`): if the
reference field `M^j(U^{ax}_X(V))` forms a setting of the coordinates of the stage, and is the
holomorphic average of a configuration `F` at the bonds of `T^{(j)}` which meet the domain of the
order `j` of the `(m+1)`-th sequence and whose blocks lie in `X`, then the step with values in `G`
is the step for complex data with the reference field `M^j(F)`. -/
theorem toComplex_realStageStep {m : ℕ} (hm : P.oldOrder n + m < n) {V : Data G C.toScales}
    {F : Config N C.size} {F₀ : Config N (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hW : (hX.stageLocalSeq hL 𝔫 (m + 1)).HasCollar ((C.pi n ℓ.ord_le).unionSites X))
    (hset : IsCoordinateSetting G 𝔫.cubeTest.r
      (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm) F₀
      ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig)
    (hF : ∀ b ∈ C.bondsMeeting (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
        ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m)),
      C.bondCells (hm.trans_le ℓ.ord_le).le b ⊆ (C.pi n ℓ.ord_le).unionSites X →
        ((hX.localReferenceField hL 𝔫 m hm V b.1 b.2 : G.carrier) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le F b.1 b.2)
    {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG}
    (hB : (1 + 2 * (C.L : ℝ) ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤
      unitFixedRadius 𝔫.cubeTest.r C.L) :
    (hX.realStageStep hL 𝔫 m hm B V).toComplex =
      ℓ.complexStageData P X 𝔫.cubeTest.r (P.oldOrder n + m) hm
        (C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le F)
        (lieForm 𝔫.cubeTest.hG _ B) V.toComplex := by
  have h3 : 3 ≤ C.cellNum (P.oldOrder n + m + 1) := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  rw [realStageStep, hX.toComplex_stageFieldData 𝔫.cubeTest.hr hset
    ((hset.norm_unitProj_le 𝔫.cubeTest.hr C.odd_L (by omega) _).trans hB)]
  refine complexStageData_congr (fun b hb ↦ ?_) fun c hc b hb ↦ ?_
  · have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
        (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
      rw [hX.fine_stageCoordinateSets]
      exact Finset.mem_map_of_mem _ hb
    have h := hpart.bondCells_subset_of_mem_fine hRM hW hb'
    simp only [Site.cast_cast_symm] at h
    exact hF b h.1 h.2
  · have h := hpart.bondCells_subset_of_mem_bondsIn hRM hW hc hb
    rw [Config.cast_apply_eq, Config.cast_apply_eq]
    exact hF _ h.1 h.2

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The recursion at real data, about any centre** (Core, `def:label-data`, the recursion in the
proof of `lem:label-data-background`): at numbers `K` of `thm:minimiser` there is `c > 0`, depending
on `K` only, with the following property.  Let `V` be data with values in `G` and `B` coordinates of
at most `c`, and suppose that at every stage `m + 1` at which the recursion about the centre `Z`
gives the data `𝖵^{(m+1)}_X` with values in `G`, these are regular with the constant `c` and the
minimiser about `Z` is at them, on the bonds in `X`, the configuration `c^{(m+1)}_X` with values in
`G`.  Then the recursion about `Z` gives at every stage the data with values in `G`. -/
theorem exists_pairLabelData_eq_of_pairMinimiser_eq :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
      {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {V : Data G C.toScales}
      {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG},
      (∀ m, P.oldOrder n + m < n →
        hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms (m + 1) =
          (hX.realLabelData hL 𝔫 V B (m + 1)).toComplex →
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
          ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 V B (m + 1)) c ∧
        ∀ b (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)),
          hX.pairMinimiser hL 𝔫 Z (m + 1) (hX.realLabelData hL 𝔫 V B (m + 1)).toComplex b.1 b.2 =
            (hX.realLabelConfig hL 𝔫 V B (m + 1) ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ c) → ∀ m,
        hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m =
          (hX.realLabelData hL 𝔫 V B m).toComplex := by
  obtain ⟨β, hβ, hset⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage G r L
  obtain ⟨c₁, hc₁, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, one_pos, fun 𝔫 hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 + 2 * L ^ 3 * unitConst r L := ⟨_, rfl⟩
  have hA : 0 < A := by
    rw [hAdef]
    have := unitConst_pos hr.pos hL0
    positivity
  have ha₇ := unitFixedRadius_pos hr.pos hL0
  obtain ⟨c, hc, hca, hcβ, hcA⟩ : ∃ c > (0 : ℝ), c ≤ K.a₁v ∧ K.B₃ * c ≤ min β c₁ ∧
      A * c ≤ unitFixedRadius r L :=
    ⟨min (min K.a₁v (min β c₁ / K.B₃)) (unitFixedRadius r L / A),
      lt_min (lt_min K.a₁v_pos (div_pos (lt_min hβ hc₁) K.B₃_pos)) (div_pos ha₇ hA),
      (min_le_left _ _).trans (min_le_left _ _),
      (le_div_iff₀' K.B₃_pos).1 ((min_le_left _ _).trans (min_le_right _ _)),
      (le_div_iff₀' hA).1 (min_le_right _ _)⟩
  refine ⟨c, hc, fun {eMc C} 𝔫 hS {n ℓ P X} hX hL {Z V B} hstage hB ↦ ?_⟩
  -- the step from `m + 1` to `m`
  have hstep (m : ℕ) (hm : P.oldOrder n + m < n)
      (h : hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms (m + 1) =
        (hX.realLabelData hL 𝔫 V B (m + 1)).toComplex) :
      hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m =
        (hX.realLabelData hL 𝔫 V B m).toComplex := by
    obtain ⟨hreg, hconf⟩ := hstage m hm h
    have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
    have hU := H.axialMinimiser_mem 𝔫.𝔱 (hca.trans hS.a₁v_eq.ge) hreg
    rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hU
    rw [max_eq_left hc.le] at hU
    have hα : 0 ≤ K.B₃ * c := mul_nonneg K.B₃_nonneg hc.le
    rw [hX.pairLabelData_of_lt hL 𝔫 Z hm, pairLabelConfig, h, hX.realLabelData_of_lt hL 𝔫 hm]
    obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
    have hs := hset 𝔫.cubeTest.hr rfl _ H.two_mul_L_le (hm.trans_le ℓ.ord_le)
      (fun c hc ↦ H.hasCollar.bondCells_subset H.two_mul_L_le _ (by omega) le_rfl hc)
      𝔫.cubeTest.hG hα (hcβ.trans (min_le_left _ _)) hU.1 hU.2
    refine (toComplex_realStageStep hm H.two_mul_L_le H.hasCollar
      (hs.mono hpart.coarse_subset_coarse hpart.fixedBonds_subset fun _ _ ↦ rfl)
      (fun b hb hbX ↦ (havg rfl _ H.two_mul_L_le 𝔫.cubeTest.hG hα (hcβ.trans (min_le_right _ _))
        hU.1 (SupportField.restrict_extend 1 _) _ _ b hb hbX).trans
          (Scales.complexAverage_congr fun b' hb' ↦ ?_))
      (hAdef ▸ (mul_le_mul_of_nonneg_left (hB m hm) hA.le).trans hcA)).symm
    have hb'' := bondsIn_mono hbX hb'
    exact (congrArg Subtype.val (SupportField.extend_of_mem 1 _ hb'')).trans (hconf b' hb'').symm
  have key (d : ℕ) : ∀ m, n - (P.oldOrder n + m) ≤ d →
      hX.pairLabelData hL 𝔫 Z V.toComplex B.toForms m =
        (hX.realLabelData hL 𝔫 V B m).toComplex := by
    induction d with
    | zero =>
        intro m hm
        rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega),
          hX.realLabelData_of_not_lt hL 𝔫 (by omega)]
    | succ d ih =>
        intro m hm
        by_cases hlt : P.oldOrder n + m < n
        · exact hstep m hlt (ih (m + 1) (by omega))
        · exact ih m (by omega)
  exact fun m ↦ key _ m le_rfl

/-- **The data of the label at a real pair** (Core, `def:label-data`, the recursion in the proof of
`lem:label-data-background`): at numbers `K` of `thm:minimiser` there is `c > 0`, depending on `K`
only, with the following property.  Let `Z` be a centre of bases of the background field whose data
`𝖵^{(m+1)}_X[U]` are regular with the constant `c` and whose coordinates are at most `c`.  Then the
recursion at the initial data and the coordinates of `Z` gives, at every stage, the data
`𝖵^{(m)}_X[U]` with values in `G` and, for `h + m ≤ n`, the configuration of `Z`, which is
`c^{(m)}_X[U]` on `X`. -/
theorem exists_pairLabelData_eq :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
      {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsBackgroundCentre hL 𝔫 Z →
      (∀ m, P.oldOrder n + m < n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
        ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 Z.data Z.coord (m + 1)) c) →
      (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c) → ∀ m,
        hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms m =
            (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex ∧
          (P.oldOrder n + m ≤ n →
            hX.pairLabelConfig hL 𝔫 Z Z.data.toComplex Z.coord.toForms m =
              (Z.field m).toConfig) := by
  obtain ⟨c, hc, H⟩ := exists_pairLabelData_eq_of_pairMinimiser_eq K hr hG
  refine ⟨c, hc, fun {eMc C} 𝔫 hS {n ℓ P X} hX hL {Z} hZ hreg hB m ↦ ?_⟩
  have key := H 𝔫 hS hX hL (fun m hm _ ↦ ⟨hreg m hm, fun b hb ↦ by
    rw [hZ.pairMinimiser_toComplex hm, ← hZ.restrict_field (m + 1) hm]
    rfl⟩) hB m
  refine ⟨key, fun hm ↦ ?_⟩
  rw [pairLabelConfig, key]
  exact hZ.pairMinimiser_toComplex hm

end Label.IsSmallOld

end CoreLean.WilsonLoop
