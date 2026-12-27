module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ChainSequences
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.JacobianLevelTerm
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.OperationFactorsSupport
public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The data `V''` of the old sequence of the chain

The chain from the old background of a treated term to the new one starts from the data `V''` of the
old sequence `{Ω''_j}` (Core, `def:chain-members`): in a treated component `X` the data `V^{(N)}` of
the last stage, elsewhere the data of the label.  This file defines `V''` and proves its regularity,
the first lemma of `sec:chain` (`lem:term-data`), at the level of a label and the products of the
operation.  The statement on the fields of a term is in `Core/TermDataRegular.lean`.

## Main definitions

* `Label.chainOldData`: the data `V''`.

## Main results

* `Label.AreSmallOld.chainOldData_of_mem_bondsMeeting`, `Label.chainOldData_of_mem_layerBonds`:
  `V''` is `V^{(N)}` in the components, and the data of the label on the bonds of its layers.
* `Label.chainOldData_gauge`: `V''` is gauge covariant.
* `Label.IsSmallOld.isRegularData_oldNbhd_nine`: the regularity of the data of `U^{(N)}_{n,X}` on
  `X` is that of `V^{(N)}` on `W_{n-1}^{∼9}`.
* `Label.AreSmallOld.isRegularData_chainOldData`: the regularity of `V''` on any set, from that of
  the data of the label and of the last stages.
* `Label.AreSmallOld.isRegularData_chainOldData_of_operationGaugeProduct_ne_zero`: `lem:term-data`,
  where the products `Π^Θ_X` do not vanish.

## References

* Core, `lem:term-data`, `def:chain-sequences`, `def:chain-members`, `def:successive-sequences`,
  `def:preparatory-tests`, `eq:stage-factors`, `eq:operation-factors`, `prop:last-tests`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem} {n : ℕ}

section Def

variable (ℓ : Label C n) (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (hr : G.IsLogRadius r)

open Classical in
/-- **The data `V''` of the old sequence** (Core, `def:chain-members`, `def:chain-sequences`(i),
`def:successive-sequences`(ii)), for the data `V` of the label and the treated components `𝒳`: on
the bonds with an end in a component `X ∈ 𝒳` the data `V^{(N)}` of the last stage in `X`, and `V` on
the others.  A bond may meet two components; they give the same value
(`AreSmallOld.chainOldData_of_mem_bondsMeeting`).  It is the `V` of `Label.RChoice.ThirdLinkHyp`,
whose data `𝖵^{(0)}` is that of the label. -/
def chainOldData (V : Data G C.toScales) : Data G C.toScales := fun i μ y ↦
  if h : ∃ X ∈ 𝒳, ∃ hi : i ≤ C.k, (μ, y) ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X) then
    ℓ.stageData P h.choose hr V P.depth i μ y
  else V i μ y

end Def

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {hr : G.IsLogRadius r} {V : Data G C.toScales}

/-- **Where the stages keep the data of the label** (Core, `def:successive-sequences`(ii)): the
stage of the scale `i - 1` gives new data to the bonds of `T^{(i)}` with an end in a subset of
`X \ Ω_i` and none in `Ω_i`. -/
theorem stageData_apply_eq (m : ℕ) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (h : i ≤ n → b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω i) →
      b ∈ C.bondsMeeting i hi (ℓ.Ω i)) :
    ℓ.stageData P X hr V m i b.1 b.2 = V i b.1 b.2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : P.oldOrder n + m < n
    · rw [stageData_succ hm]
      rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hne
      · refine (stageNext_of_notMem _ fun hb ↦ ?_).trans ih
        obtain ⟨h₁, h₂⟩ := mem_stageCoarseBonds.1 hb
        refine h₂ (h (by omega) (Scales.bondsMeeting_mono (fun x hx ↦ ?_) h₁))
        exact mem_sdiff.2 ⟨(mem_inter.1 hx).1, (mem_sdiff.1 (mem_inter.1 hx).2).2⟩
      · rw [stageNext_of_ne _ hne, ih]
    · rw [stageData_succ_of_not_lt hm, ih]

namespace IsSmallOld

/-- `W_{n-1}^{∼9} ⊆ X`. -/
theorem oldNbhd_nine_subset_unionSites (hX : ℓ.IsSmallOld P X) :
    ℓ.oldNbhd X (n - 1) 9 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  have := hX.oldOrder_lt
  exact hX.oldNbhd_subset_unionSites (by omega) (by omega) (by norm_num)

omit [CompactSpace G.carrier] in
/-- **On `W_{n-1}^{∼9}` the last localised sequence is the reduced sequence** (Core,
`def:successive-sequences`(i), (iii)): this set lies in the domains `Ω_i(X)`, `i ≤ n`, of the
minimal sequence of `X`. -/
theorem mem_stageLocalSeq_depth_iff (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (n - 1) 9) (i : ℕ) :
    x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ↔ x ∈ ℓ.reducedΩ P X i := by
  have hh := hX.oldOrder_lt
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le,
    mem_inter, and_iff_left_iff_imp]
  intro hxΩ
  have hin : i ≤ n := not_lt.1 fun h ↦ by simp [reducedΩ_of_gt h] at hxΩ
  rw [minimalΩ_of_le hin]
  cases i with
  | zero => simp [minimalDomain_zero]
  | succ i =>
    exact hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le (by omega) (by omega)
      (by omega) hx

/-- **The regularity of the data of `U^{(N)}_{n,X}` is that of the data of the last stage, away from
the boundary of `X`** (Core, `def:successive-sequences`(iii)): if the data of the localised
configuration formed with `W` are regular on `X` with the constant `a`, then so is `W` on
`W_{n-1}^{∼9}`, for the same sequence.  The data `M^i(Q^{s*}_n W_n)` of the localisation are on
bonds next to the boundary of `X` only. -/
theorem isRegularData_oldNbhd_nine (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} {W : Data G C.toScales} {a : ℝ}
    (h : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 P.depth W) a) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (n - 1) 9) W a := by
  have hn := hX.one_le
  have heq : (hX.stageLocalData hL 𝔫 P.depth W).EqOnLayers (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.oldNbhd X (n - 1) 9) W := by
    refine ⟨fun i hi b hb h₁ h₂ ↦ hX.stageLocalData_of_mem hL 𝔫 hi ?_⟩
    rw [DomainSeq.mem_layerBonds] at hb ⊢
    simpa only [hX.mem_stageLocalSeq_depth_iff hL 𝔫 h₁, hX.mem_stageLocalSeq_depth_iff hL 𝔫 h₂,
      stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le] using hb
  refine (heq.isRegularData_iff_of_isUnion 𝔫.two_mul_L_le_mul_pow_eMc ℓ.ord_le ?_
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)).1
      (h.mono_set hX.oldNbhd_nine_subset_unionSites)
  refine (isUnion_oldNbhd (by omega) 9).of_dvd ?_
  exact Scales.cells_side_dvd_cells _ _ (by omega) |>.trans
    ((C.cells_side_dvd_pi _).trans (C.pi_side_dvd_r_of_le le_rfl _))

end IsSmallOld

/-- **In a component of `𝒳` the data `V''` are those of its last stage.**  So the definition does
not depend on the choice of the component at a bond which meets two of them: the stages of neither
change it (`IsSmallOld.bondsMeeting_sdiff_Ω_subset`). -/
theorem AreSmallOld.chainOldData_of_mem_bondsMeeting (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) {i : ℕ}
    (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    ℓ.chainOldData P 𝒳 hr V i b.1 b.2 = ℓ.stageData P X hr V P.depth i b.1 b.2 := by
  classical
  have h : ∃ Y ∈ 𝒳, ∃ hi : i ≤ C.k,
      (b.1, b.2) ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites Y) := ⟨X, hX, hi, hb⟩
  unfold chainOldData
  rw [dite_eq_left h]
  obtain ⟨hY, _, hbY⟩ := h.choose_spec
  generalize h.choose = Y at hY hbY ⊢
  rcases eq_or_ne Y X with rfl | hne
  · rfl
  have key {Y Z : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ 𝒳) (hZ : Z ∈ 𝒳) (hne : Y ≠ Z)
      (hbZ : b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites Z)) :
      ℓ.stageData P Y hr V P.depth i b.1 b.2 = V i b.1 b.2 := by
    refine stageData_apply_eq _ hi fun hin hb' ↦ absurd hbZ fun hbZ ↦ ?_
    have hd := disjoint_left.1 ((h𝒳 Y hY).disjoint_unionSites (h𝒳 Z hZ) hne)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
      (h𝒳 Y hY).oldNbhd_nine_subset_unionSites ((h𝒳 Y hY).bondsMeeting_sdiff_Ω_subset hi hin
        (Scales.bondsMeeting_mono (sdiff_subset_sdiff subset_rfl (ℓ.toDomainSeq.Ω_anti hin)) hb')))
    exact (Scales.mem_bondsMeeting.1 hbZ).elim (hd h₁) (hd h₂)
  exact (key hY hX hne hb).trans (key hX hY hne.symm hbY).symm

/-- **`V''` is the data of the label where no stage changes them**: at a bond of `T^{(i)}` which has
an end in `Ω_i` if it has one in `X \ Ω_i` for some `X ∈ 𝒳`. -/
theorem chainOldData_eq {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (h : ∀ X ∈ 𝒳, i ≤ n → b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω i) →
      b ∈ C.bondsMeeting i hi (ℓ.Ω i)) :
    ℓ.chainOldData P 𝒳 hr V i b.1 b.2 = V i b.1 b.2 := by
  classical
  unfold chainOldData
  split_ifs with hX
  · exact stageData_apply_eq _ hi (h _ hX.choose_spec.1)
  · rfl

/-- **`V''` and the data of the label agree on the bonds of the layers of the label** (Core,
`def:successive-sequences`(ii): "`V^{(m+1)}` equals `V^{(m)}` on the bonds which belong to both
determining sets").  This is the hypothesis `data_eq` of `Label.RChoice.ThirdLinkHyp` on the data
`𝖵^{(0)}` of the label and `V''`, for all the bonds of its layers. -/
theorem chainOldData_of_mem_layerBonds {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) :
    ℓ.chainOldData P 𝒳 hr V i b.1 b.2 = V i b.1 b.2 :=
  chainOldData_eq hi fun _ _ _ _ ↦
    Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1

/-- **The data `V''` are gauge covariant.**  With `isRegularData_gauge_iff` the regularity of `V''`
below holds in every gauge, in particular in that of `def:box-fluctuation`(iv). -/
theorem chainOldData_gauge (u : Site C.size → G.carrier) :
    ℓ.chainOldData P 𝒳 hr (V.gauge u) = (ℓ.chainOldData P 𝒳 hr V).gauge u := by
  classical
  funext i μ y
  by_cases hi : i ≤ C.k
  · by_cases h : ∃ X ∈ 𝒳, ∃ hi : i ≤ C.k,
        (μ, y) ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X)
    · rw [chainOldData, dite_eq_left h, stageData_gauge]
      exact Data.gauge_apply_congr (b := (μ, y)) hi (by rw [chainOldData, dite_eq_left h]) rfl rfl
    · rw [chainOldData, dite_eq_right h]
      exact Data.gauge_apply_congr (b := (μ, y)) hi (by rw [chainOldData, dite_eq_right h]) rfl rfl
  · rw [Data.gauge_apply_of_not_le _ _ hi, chainOldData, dite_eq_right (by simp [hi]),
      Data.gauge_apply_of_not_le _ _ hi, chainOldData, dite_eq_right (by simp [hi])]

/-! ### The regularity -/

/-- **The data `V''` are regular for the old sequence** (Core, `lem:term-data` and its proof), on
any set `W`: if the data of the label are regular on `W` with the constant `a`, and in every
component `X ∈ 𝒳` the data of `U^{(N)}_{n,X}` are regular on `X` with the constant `a'`, then `V''`
is regular on `W` with the constant `max a a'`.

If a block of a plaquette meets `X \ Ω_n = W_{n-1}^{∼8}` for an `X ∈ 𝒳`, the blocks lie in
`W_{n-1}^{∼9}`, where the old sequence is the last localised sequence of `X` and `V''` the data of
the last stage.  Otherwise the plaquette is one of the data of the label: outside `X \ Ω_n` the
stages change neither the domains nor the data. -/
theorem AreSmallOld.isRegularData_chainOldData (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} {W : Finset (Site C.size)} {a a' : ℝ}
    (hV : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq W V a)
    (h : ∀ X (hX : X ∈ 𝒳), IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      ((C.pi n ℓ.ord_le).unionSites X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth
        (ℓ.stageData P X 𝔫.cubeTest.hr V P.depth)) a') :
    IsRegularData 𝔫.cubeTest.hr (h𝒳.chainOldSeq hL) W
      (ℓ.chainOldData P 𝒳 𝔫.cubeTest.hr V) (max a a') := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hcell {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : x ∈ C.plaqCells hj p :=
    C.plaqCornerSites_subset_plaqCells hj p hx
  have hjn : j ≤ n := not_lt.1 fun h ↦ by simp [chainOldΩ_of_gt h] at hx₀Ω
  by_cases hX : ∃ X ∈ 𝒳, ∃ z ∈ C.plaqCells hj p, z ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n
  · -- a block meets `X \ Ω_n`: the blocks lie in `W_{n-1}^{∼9}`
    obtain ⟨X, hX, z, hz, hzX⟩ := hX
    have hX' := h𝒳 X hX
    have hp₉ : C.plaqCells hj p ⊆ ℓ.oldNbhd X (n - 1) 9 := fun x hx ↦ by
      by_contra hx'
      have hn := hX'.one_le
      rw [hX'.unionSites_sdiff_Ω_eq_oldNbhd] at hzX
      have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 8 1 z hzX x
        (mem_compl.2 hx')
      have h₂ := Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hz hx
      have h₃ : 2 * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
        Nat.mul_le_mul_right _ (((show 2 ≤ C.L by omega).trans C.L_le_M).trans
          (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
      have h₄ := Nat.pow_le_pow_right C.L_pos hjn
      have h₅ := pow_pos C.L_pos n
      rw [Nat.sub_add_cancel hn] at h₁
      omega
    have hpX := hp₉.trans hX'.oldNbhd_nine_subset_unionSites
    have hΩ (i : ℕ) (x) (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
        x ∈ (h𝒳.chainOldSeq hL).Ω i ↔ x ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω i := by
      rw [hX'.mem_stageLocalSeq_depth_iff hL 𝔫 (hp₉ (hcell hx)), chainOldSeq_Ω,
        h𝒳.mem_chainOldΩ_iff hX (hpX (hcell hx))]
    exact ((hX'.isRegularData_oldNbhd_nine hL (h X hX)).plaqDev_le_of_eqOn_plaqCells hp
      (fun x hx ↦ hp₉ (hcell hx)) (hΩ j) (fun x hx ↦ (hΩ (j + 1) x hx).2) fun i hi _ b hb ↦
        h𝒳.chainOldData_of_mem_bondsMeeting hX hi (Scales.bondsWithin_subset_bondsMeeting _
          (Scales.bondsWithin_mono hpX hb))).trans (le_max_right _ _)
  -- the plaquette is one of the data of the label
  push Not at hX
  have hmem {X} (hX' : X ∈ 𝒳) {x} (hx : x ∈ C.plaqCells hj p)
      (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.Ω n := by
    by_contra h
    exact hX X hX' x hx (mem_sdiff.2 ⟨hxX, h⟩)
  have hΩ (i : ℕ) (x) (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
      x ∈ (h𝒳.chainOldSeq hL).Ω i ↔ x ∈ ℓ.toDomainSeq.Ω i := by
    by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
    · obtain ⟨X, hX', hxX⟩ := mem_treatedRegion.1 hxZ
      refine ⟨fun h ↦ ?_, (h𝒳.Ω_subset_chainOldΩ i ·)⟩
      have hin : i ≤ n := not_lt.1 fun h' ↦ by simp [chainOldΩ_of_gt h'] at h
      exact ℓ.toDomainSeq.Ω_anti hin (hmem hX' (hcell hx) hxX)
    · exact mem_chainOldΩ_of_notMem_treatedRegion hxZ
  refine (hV.plaqDev_le_of_eqOn_plaqCells hp hpW (hΩ j) (fun x hx ↦ (hΩ (j + 1) x hx).2)
    fun i hi hij b hb ↦ chainOldData_eq hi fun X hX' hin h ↦ ?_).trans (le_max_left _ _)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have key {x} (hx : x ∈ C.plaqCells hj p)
      (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω i) : False :=
    (mem_sdiff.1 hxX).2 (ℓ.toDomainSeq.Ω_anti hin (hmem hX' hx (mem_sdiff.1 hxX).1))
  exact ((Scales.mem_bondsMeeting.1 h).elim (key h₁) (key h₂)).elim

/-- **`lem:term-data`** (Core), for the products of the operation: where the data of the label are
regular on `W` with a constant `a ≤ 2 a_⋆` and `Π^Θ_X` does not vanish for the components `X ∈ 𝒳`,
the data `V''` is regular on `W` for the old sequence with the constant `2 a_⋆`.  For
`W = ℓ.supportPlus` this is the hypothesis on `V''` of `AreSmallOld.isRegularData_chainBoxData`.

In the components the Core refers to the step on the regularity of the data in the proof of
`prop:last-tests`.  Its three cases are needed there, where the indicator `𝟏^{(N)}_X` is to be
shown equal to one.  Here the indicator is a factor of `φ_{N-1}`, hence of `Π^Θ_X`
(`eq:stage-factors`, `eq:operation-factors`), and it gives the bound `2 a_⋆` at once, in every
gauge. -/
theorem AreSmallOld.isRegularData_chainOldData_of_operationGaugeProduct_ne_zero
    {P : ROperationParams} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} {W : Finset (Site C.size)} {a : ℝ}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {A : (j : ℕ) → Form1 N (C.cellNum j)}
    (hV : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq W V a) (ha : a ≤ 2 * P.aStar)
    (h : ∀ X (hX : X ∈ 𝒳), (h𝒳 X hX).operationGaugeProduct hL 𝔫 (R X) s V A ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (h𝒳.chainOldSeq hL) W
      (ℓ.chainOldData P.toOperationParams 𝒳 𝔫.cubeTest.hr V) (2 * P.aStar) := by
  refine (h𝒳.isRegularData_chainOldData hL hV fun X hX ↦ ?_).mono (max_le ha le_rfl)
  have h₁ := P.one_le_depth
  have hN := (h𝒳 X hX).isActive.depth_lt
  obtain ⟨m, hm⟩ : ∃ m, P.depth = m + 1 := ⟨P.depth - 1, by omega⟩
  rw [hm]
  exact IsSmallOld.isRegularData_stageData_succ_of_stageFactor_ne_zero
    (IsSmallOld.stageFactor_ne_zero_of_operationProduct_ne_zero (h X hX)
      (m := m) (by unfold OperationParams.oldOrder; omega))

end CoreLean.WilsonLoop.Label
