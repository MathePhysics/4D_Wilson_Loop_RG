module

public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.LabelDataStep

/-!
# The data of the label at a real pair at every stage, from those of the last

The induction downwards in the stage `m` in the proof of `lem:label-data-real` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), for arbitrary data of the last stage `m = N` with (i)
and (ii).  The bound of (ii) grows by `10 C_c A δ_j` in the step from `m + 1` to `m`, `j = h + m`,
so that it stays below a multiple of the size of the fields at every stage.  The plaquettes near
`D_j` which the step of (i) reads have their corners in `𝖷_⋆`, and `(a₀/a_{j(p)})² ≤ (a₀/a_j)²`.  So
the constant of (i) is the same at every stage.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_oldFarSites_of_dinf_le`: the points of `X` near `D_j`
  lie in `𝖷_⋆`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_realLabelData_of_lastStage`: the induction.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_abs_plaqDev_realLabelConfig_sub_le`: the plaquettes
  of the configuration of a stage against those of the last stage, anywhere in `X`.

## References

* Core, `lem:label-data-real`, `lem:reduced-regions`(iii), `def:label-data`(iii),
  `lem:two-minimisers`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup SupportField Cubes Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {r : ℝ}

/-! ### The layers of the plaquettes near `D_j` -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The points of `X` within `2 a_j` of `D_j` lie in `𝖷_⋆`**, `h ≤ j < n` (Core, the proof of
`lem:label-data-real`(i)): `D_j` lies outside `Z''_{j+1}`, which contains `W_h^{∼3}`, and for
`j > h` the set `W_h^{∼2} ⊆ Z''_j` is far from it in units of `a_j` (`distGE_reducedΩ`). -/
theorem mem_oldFarSites_of_dinf_le {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hjn : j < n)
    {x w : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hw : w ∈ ℓ.stageDomain P X j) (hxw : dinf x w ≤ 2 * C.L ^ j) : x ∈ ℓ.oldFarSites P X := by
  refine mem_filter.2 ⟨hx, fun y hy ↦ ?_⟩
  obtain ⟨hwX, hwΩ⟩ := mem_inter.1 hw
  have hwΩ := (mem_sdiff.1 hwΩ).1
  have hw' := (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le hhj) hwX).1 hwΩ
  have hn := hX.oldOrder_lt
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 2 1 y hy w (mem_compl.2 fun h ↦
    hw' (hX.reducedRegion_mono (Nat.le_succ _) (Nat.succ_le_succ hhj)
      (hX.reducedRegion_oldOrder_add_one ▸ h)))
  have h₂ := dinf_triangle y x w
  rw [dinf_comm y x] at h₂
  have h₃ := pow_pos C.L_pos j
  rcases hhj.eq_or_lt with rfl | hj
  · have h₄ := C.two_mul_pow_le_M_mul_R_mul_pow (P.oldOrder n + 1) (P.oldOrder n + 1)
    have h₅ : 28 * C.L ^ P.oldOrder n ≤ C.L ^ (P.oldOrder n + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hL
    omega
  · have hyj : y ∈ ℓ.reducedRegion P X j :=
      hX.reducedRegion_mono (Nat.le_succ _) (Nat.succ_le_of_lt hj)
        (hX.reducedRegion_oldOrder_add_one ▸ oldNbhd_mono (by norm_num) hy)
    have h₄ := hX.distGE_reducedΩ hL (by omega) (hjn.trans_le ℓ.ord_le) y (mem_compl.2 fun h ↦
      (mem_reducedΩ_iff_of_mem_unionSites hj (hX.reducedRegion_subset_unionSites j hyj)).1 h hyj)
        w hwΩ
    have h₅ : 27 * C.L ^ j ≤ 27 * C.L ^ C.eM * C.L ^ j :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    omega

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The plaquettes of the layer of the scale `j` of the regions lie in the domain of the index `j`
of `𝒮^X_m`**, `j ≤ h + m`: the size `(a₀/a_{j(p)})²` is at most `(a₀/a_j)²` (Core, the proof of
`lem:label-data-real`(i)). -/
theorem sq_spacing_div_le_of_plaquettesIn_cascadeLayer {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {j m : ℕ} (hhj : P.oldOrder n ≤ j) (hjn : j < n)
    (hjm : j ≤ P.oldOrder n + m) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.cascadeLayer P X j)) :
    (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 2 ≤
      (C.spacing 0 / C.spacing j) ^ 2 := by
  have h₀ := (C.spacing_pos 0).le
  refine pow_le_pow_left₀ (div_nonneg h₀ (C.spacing_pos _).le) (div_le_div_of_nonneg_left h₀
    (C.spacing_pos j) (C.spacing_monotone (le_inf' _ _ fun x hx ↦ ?_))) 2
  have hx := (mem_plaquettesIn.1 hp).2 hx
  refine ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff x j).1 ((DomainSeq.mem_toDomSeq_Ω _).2 ?_)
  rw [hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m hjn.le
    (hX.unionSites_sdiff_Ω_subset_componentInterior hjn (mem_sdiff.1 hx).1), stageΩ_of_le hjm]
  exact hX.cascadeLayer_subset_reducedΩ hhj hx

omit [CompactSpace G.carrier] [NeZero N] in
/-- The lowest index `j_m(p)` of a layer of `𝒮^X_m` with a corner of `p` grows with the stage: the
size `(a₀/a_{j_{m+1}(p)})²` is at most `(a₀/a_{j_m(p)})²` (Core, the proof of
`lem:label-data-real`(ii)). -/
theorem sq_spacing_div_plaqMinLayer_succ_le {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (m : ℕ) (p : Site C.size × Fin 4 × Fin 4) :
    (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 (m + 1)).plaqMinLayer p)) ^ 2 ≤
      (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 2 := by
  have h₀ := (C.spacing_pos 0).le
  refine pow_le_pow_left₀ (div_nonneg h₀ (C.spacing_pos _).le) (div_le_div_of_nonneg_left h₀
    (C.spacing_pos _) (C.spacing_monotone (le_inf' _ _ fun x hx ↦ ?_))) 2
  refine (DomainSeq.plaqMinLayer_le_sc _ hx).trans ?_
  refine ((hX.stageLocalSeq hL 𝔫 (m + 1)).toDomSeq.mem_iff x _).1
    ((DomainSeq.mem_toDomSeq_Ω _).2 ?_)
  exact hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _
    ((DomainSeq.mem_toDomSeq_Ω _).1 (((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff x _).2 le_rfl))

/-! ### The induction in the stage -/

/-- **The data of the label at a real pair at every stage, from those of the last** (Core,
`lem:label-data-real`(i) and (ii), the steps from `m + 1` to `m`).  There are `c > 0` and `A ≥ 1`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the
numbers of the tests and `lem:two-minimisers`(ii) at `Kd`, `Q`, and let `0 ≤ a ≤ a^v_1`,
`B₃a ≤ c`, `α = B₃a` as in `eq:operation-class` (the Core's `a = 2a_⋆`).  Let the coordinates of
the stage of the scale `j`, `h ≤ j < n`, have the bound `δ_j ≤ c`, `Aδ_j ≤ 8 C_s B₃ a_∘`, let
`t ≥ 0` and `T = t + 10 C_c A ∑_{h ≤ j < n} δ_j ≤ c`, and `2T + 4Aδ_j ≤ a`.  If the data `W` of the
last stage are regular on `X` with the constant `a`, and the plaquettes `p` of its minimal
configuration with corners in `𝖷_⋆` are at most `t (a₀/a_{j(p)})²`, then for every stage `m`

* (i) the data `𝖵^{(m)}_X` are regular on `X` with the constant `a`;
* (ii) the plaquettes `p` of `c^{(m)}_X` with corners in `𝖷_⋆` are at most
  `(t + 10 C_c A ∑_{h + m ≤ j < n} δ_j) (a₀/a_{j_m(p)})²`. -/
theorem exists_realLabelData_of_lastStage (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd Q → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
      (hL : 28 ≤ C.L) {W : Data G C.toScales}
      {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {a t : ℝ} {δ : ℕ → ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → K.IsOperationClass Kd eMc (K.B₃ * a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ δ (P.oldOrder n + m)) →
      (∀ j, P.oldOrder n ≤ j → j < n → δ j ≤ c ∧ A * δ j ≤ 8 * Q.Cs * K.B₃ * Q.aCirc ∧
        2 * (t + 10 * Q.Cc * A * ∑ i ∈ Ico (P.oldOrder n) n, δ i) + 4 * (A * δ j) ≤ a) →
      0 ≤ t → t + 10 * Q.Cc * A * ∑ i ∈ Ico (P.oldOrder n) n, δ i ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        W a →
      (∀ p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X),
        (plaqDev ((hX.localMinimiser hL 𝔫 P.depth W).extend 1) p : ℝ) ≤
          t * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2) →
      ∀ m, P.oldOrder n + m ≤ n →
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
          (hX.realLabelData hL 𝔫 W B m) a ∧
        ∀ p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X),
          (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
            (t + 10 * Q.Cc * A * ∑ i ∈ Ico (P.oldOrder n + m) n, δ i) *
              (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 2 := by
  obtain ⟨c₁, A, hc₁, hA, hdev⟩ := exists_deviationOnLayersLe_realStageStep hr hG L
  obtain ⟨c₂, hc₂, hstep⟩ := exists_stepAverage_realStageStep hr L
  by_cases hL0 : 0 < L
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have hs := regAvgSmallConst_pos (G := G) hr.pos hL0
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hr₀ := hr.pos
  refine ⟨min (min c₁ c₂) (min (regAvgSmallConst G r L) (r / A)), Real.pi / 2 * A, by positivity,
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hA, ?_⟩
  intro K eMc Kd Q hK C 𝔫 hS n ℓ P X hX hL W B a t δ ha haK hac hα hB hδ ht hT hreg hplaq m hm
  simp only [le_min_iff] at hac hT hδ
  obtain ⟨d, hd⟩ : ∃ d, P.oldOrder n + m + d = n := ⟨n - (P.oldOrder n + m), by omega⟩
  induction d generalizing m with
  | zero =>
    have hmN : m = P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder at hd
      omega
    subst hmN
    rw [realLabelConfig, hX.realLabelData_of_not_lt hL 𝔫 (by omega), Ico_eq_empty (by omega),
      sum_empty, mul_zero, add_zero]
    exact ⟨hreg, hplaq⟩
  | succ d ih =>
    have hlt : P.oldOrder n + m < n := by omega
    obtain ⟨hV, hq⟩ := ih (m + 1) (by omega) (by omega)
    obtain ⟨hδc, hδQ, hδa⟩ := hδ _ (Nat.le_add_right _ m) hlt
    have hCc := Q.Cc_nonneg
    have hδ₀ (j : ℕ) (hj : j ∈ Ico (P.oldOrder n) n) : 0 ≤ δ j := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hj).1
      exact (norm_nonneg _).trans (hB l (mem_Ico.1 hj).2)
    have hδm := hδ₀ _ (mem_Ico.2 ⟨Nat.le_add_right _ m, hlt⟩)
    have hAδ : 0 ≤ A * δ (P.oldOrder n + m) := mul_nonneg hA₀.le hδm
    have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hAδ' : A * δ (P.oldOrder n + m) ≤ Real.pi / 2 * A * δ (P.oldOrder n + m) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left hAδ hπ
    have hsum : ∑ i ∈ Ico (P.oldOrder n + (m + 1)) n, δ i ≤ ∑ i ∈ Ico (P.oldOrder n) n, δ i :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.le_add_right _ _))
        fun j hj _ ↦ hδ₀ j hj
    have hsum₀ : 0 ≤ ∑ i ∈ Ico (P.oldOrder n + (m + 1)) n, δ i :=
      sum_nonneg fun j hj ↦ hδ₀ j (Ico_subset_Ico_left (Nat.le_add_right _ _) hj)
    have hT' := add_le_add_right (mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ 10 * Q.Cc * (Real.pi / 2 * A))) t
    have hT₀ : 0 ≤ t + 10 * Q.Cc * (Real.pi / 2 * A) *
        ∑ i ∈ Ico (P.oldOrder n + (m + 1)) n, δ i := by positivity
    have hdevm := hdev hS hX hL hlt ha haK hac.1.1 hδc.1.1 hV (hB m hlt)
    have havg := hstep hS hX hL hlt ha haK hac.1.2 hV ((hB m hlt).trans hδc.1.2)
    rw [realLabelConfig, hX.realLabelData_of_lt hL 𝔫 hlt]
    -- (i)
    have h₁ : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X)
        (hX.realStageStep hL 𝔫 m hlt (B m hlt) (hX.realLabelData hL 𝔫 W B (m + 1))) a := by
      refine (isRegularData_realStageStep_max hV havg hAδ hdevm hT₀
        (hT'.trans (hT.2.1.trans_eq (by rw [hS.r_eq, hS.L_eq]))) fun q hq' hnear ↦ ?_).mono
          (max_le le_rfl (by linarith))
      refine (hq q (mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hq').1, fun x hx ↦ ?_⟩)).trans
        (mul_le_mul_of_nonneg_left (hX.sq_spacing_div_le_of_plaquettesIn_cascadeLayer hL 𝔫
          (Nat.le_add_right _ _) hlt (by omega) hq') hT₀)
      obtain ⟨w, hw, hxw⟩ := hnear x hx
      exact hX.mem_oldFarSites_of_dinf_le hL (Nat.le_add_right _ _) hlt
        (mem_sdiff.1 (mem_sdiff.1 ((mem_plaquettesIn.1 hq').2 hx)).1).1 hw hxw
    refine ⟨h₁, fun p hp ↦ ?_⟩
    -- (ii)
    have hstep₂ := abs_plaqDev_realStageStep_sub_le hK hS ha haK hα hV h₁ hAδ
      ((le_div_iff₀' hA₀).1 hδc.2.2) (by rwa [← mul_assoc]) hdevm
      (plaquettesIn_mono (filter_subset _ _) hp) (i := (hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)
      fun z hz ↦ DomainSeq.plaqMinLayer_le_sc _ hz
    have hmin := (hq p hp).trans (mul_le_mul_of_nonneg_left
      (hX.sq_spacing_div_plaqMinLayer_succ_le hL 𝔫 m p) hT₀)
    have hIco : ∑ i ∈ Ico (P.oldOrder n + m) n, δ i =
        δ (P.oldOrder n + m) + ∑ i ∈ Ico (P.oldOrder n + (m + 1)) n, δ i :=
      sum_eq_sum_Ico_succ_bot hlt _
    rw [hIco]
    rw [realLabelConfig] at hmin
    linarith [(abs_le.1 hstep₂).2]

/-! ### The plaquettes of a stage against those of the last stage -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- The localised sequences of the stages have the same domains up to the index of the stage:
`Ω_i` of `𝒮^X_m` is that of `𝒮^X_N` for `i ≤ h + m` (Core, `def:successive-sequences`(iii)). -/
theorem stageLocalSeq_Ω_eq_depth {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m i : ℕ}
    (hi : i ≤ P.oldOrder n + m) (hin : i ≤ n) :
    (hX.stageLocalSeq hL 𝔫 m).Ω i = (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := by
  rw [stageLocalSeq, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hin,
    DomainSeq.localisedSeq_Ω_of_le hin, stageSeq_Ω, stageSeq_Ω, stageΩ_of_le hi,
    stageΩ_depth hX.isActive.depth_lt.le]

/-- **The plaquettes of the configuration of a stage against those of the last stage** (Core, the
proofs of `lem:label-data-real`(ii) and of `prop:wilson-local-complex`, Step 0, "from `m + 1` to
`m`").  With `c`, `A` depending on `G`, `r_G` and `L` only, let the numbers be as in
`exists_realLabelData_of_lastStage`, and let the data of all stages be regular with the constant
`a`.  Then at every plaquette `p` of `X` with its corners in the domain of the index `i` of `𝒮^X_m`

`| |c^{(m)}_X(∂p) - 1| - |c^{(N)}_X(∂p) - 1| | ≤ 10 C_c A ∑_{h + m ≤ j < n} δ_j (a₀/a_i)²`.

In contrast to `exists_realLabelData_of_lastStage` the plaquette may lie anywhere in `X`, and the
bound of the last stage is not used; the regularity of the stages is a hypothesis. -/
theorem exists_abs_plaqDev_realLabelConfig_sub_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd Q → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
      (hL : 28 ≤ C.L) {W : Data G C.toScales}
      {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {a : ℝ} {δ : ℕ → ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → K.IsOperationClass Kd eMc (K.B₃ * a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ δ (P.oldOrder n + m)) →
      (∀ j, P.oldOrder n ≤ j → j < n → δ j ≤ c ∧ A * δ j ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) →
      (∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 W B m) a) →
      ∀ m, P.oldOrder n + m ≤ n → ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ∀ i,
        plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 m).Ω i →
          |(plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) -
              plaqDev ((hX.realLabelConfig hL 𝔫 W B P.depth).extend 1) p| ≤
            10 * Q.Cc * A * (∑ j ∈ Ico (P.oldOrder n + m) n, δ j) *
              (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨c₁, A, hc₁, hA, hdev⟩ := exists_deviationOnLayersLe_realStageStep hr hG L
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hr₀ := hr.pos
  refine ⟨min c₁ (r / A), Real.pi / 2 * A, by positivity,
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hA, ?_⟩
  intro K eMc Kd Q hK C 𝔫 hS n ℓ P X hX hL W B a δ ha haK hac hα hB hδ hreg m hm p hp i hi
  simp only [le_min_iff] at hac hδ
  obtain ⟨d, hd⟩ : ∃ d, P.oldOrder n + m + d = n := ⟨n - (P.oldOrder n + m), by omega⟩
  induction d generalizing m with
  | zero =>
    have hmN : m = P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder at hd
      omega
    rw [hmN, sub_self, abs_zero, Ico_eq_empty (by omega), sum_empty, mul_zero, zero_mul]
  | succ d ih =>
    have hlt : P.oldOrder n + m < n := by omega
    have hV := hreg (m + 1) (by omega)
    have hV' := hreg m hm
    have hih := ih (m + 1) (by omega)
      (hi.trans (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i)) (by omega)
    obtain ⟨⟨hδc, hδr⟩, hδQ⟩ := hδ _ (Nat.le_add_right _ m) hlt
    have hδm : 0 ≤ δ (P.oldOrder n + m) := (norm_nonneg _).trans (hB m hlt)
    rw [hX.realLabelData_of_lt hL 𝔫 hlt] at hV'
    have hstep := abs_plaqDev_realStageStep_sub_le hK hS ha haK hα hV hV'
      (mul_nonneg hA₀.le hδm) ((le_div_iff₀' hA₀).1 hδr) (by rwa [← mul_assoc])
      (hdev hS hX hL hlt ha haK hac.1 hδc hV (hB m hlt)) hp (i := i)
      fun z hz ↦ ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff z i).1
        ((DomainSeq.mem_toDomSeq_Ω _).2 (hi hz))
    rw [← hX.realLabelData_of_lt hL 𝔫 hlt] at hstep
    have hIco : ∑ j ∈ Ico (P.oldOrder n + m) n, δ j =
        δ (P.oldOrder n + m) + ∑ j ∈ Ico (P.oldOrder n + (m + 1)) n, δ j :=
      sum_eq_sum_Ico_succ_bot hlt _
    refine (abs_sub_le _ _ _).trans ((add_le_add hstep hih).trans_eq ?_)
    rw [hIco]
    ring

end CoreLean.WilsonLoop.Label.IsSmallOld
