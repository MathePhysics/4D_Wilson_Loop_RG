module

public import CoreLean.WilsonLoop.Core.ComponentBody
public import CoreLean.WilsonLoop.Core.MinimiserSmallness
public import CoreLean.WilsonLoop.Core.RegularDataOpen
public import CoreLean.WilsonLoop.Core.StageChainInterior
public import CoreLean.WilsonLoop.Core.StageReferenceContinuity
public import CoreLean.WilsonLoop.Core.StepOuterWeightContinuity

/-!
# The domain of the coordinates of a stage is open where the stage holds with room

Core (`BALABAN_CORE.tex`), `lem:stage-coordinates`, `def:preparatory-tests`, `def:cascade`. The set
`𝒲 = {φ_m ≠ 0}` is given by the cascade `χ^{(m+1)}_X` and by the regularity of the data. The
regularity is an open condition (`IsRegularData.eventually_of_small`), the minimiser is continuous
in regular data (`thm:background-field`(iii)), and the cascade is a product of soft test functions
of the plaquettes of the minimiser.

* `Label.cascadeThreshold_ne_zero`: the thresholds of the cascade do not vanish.
* `MinimiserConstants.IsStageNumbers.eventually_isRegularData`: near a stage with room the data are
  regular.
* `MinimiserConstants.IsStageNumbers.continuousAt_cascadeFunction`: the cascade is continuous at a
  stage with room.
* `MinimiserConstants.IsStageNumbers.eventually_mem_stageCoordinateDomain`: near a stage with room
  the variables stay in the domain of the coordinates of the stage.
-/

@[expose] public section

open Filter Finset Topology

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-! ### The thresholds -/

theorem CubeSystem.cascadeNumber_ne_zero {C : CubeSystem} {ε : ℕ → ℝ≥0∞} {c : ℝ} {i : ℕ}
    (hc : 0 < c) (hε : ε i ≠ 0) : C.cascadeNumber ε c i ≠ 0 := by
  have h₀ := C.toScales.spacing_pos 0
  have hi := C.toScales.spacing_pos i
  exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hε)
      (ENNReal.ofReal_pos.2 (by positivity)).ne'

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {ε : ℕ → ℝ≥0∞} {m : ℕ}

/-- **The numbers of the regions of the cascade do not vanish** (Core, `def:cascade`), since
`β ≤ 1/4`. -/
theorem ne_zero_of_mem_cascadeMarks (hε : ∀ i ≤ n, ε i ≠ 0) (hm : P.oldOrder n + m ≤ n)
    {x : Site C.size} {t : ℕ × ℝ≥0∞} (ht : t ∈ ℓ.cascadeMarks P X ε m x) : t.2 ≠ 0 := by
  classical
  have hβ := P.β_pos
  have hβ' := P.β_le
  have h1 : ∀ k : ℕ, 0 < 1 - P.β * (1 - (2 : ℝ)⁻¹ ^ k) := fun k ↦ by
    have hk : (0 : ℝ) ≤ 2⁻¹ ^ k := by positivity
    have := mul_le_of_le_one_right hβ.le (by linarith only [hk] : 1 - (2 : ℝ)⁻¹ ^ k ≤ 1)
    linarith only [this, hβ']
  have h2 : 0 < 1 - P.β / 2 := by linarith only [hβ']
  simp only [cascadeMarks, mem_union, mem_image, mem_filter, mem_Ico] at ht
  rcases ht with ⟨i, ⟨⟨-, hi⟩, -⟩, rfl⟩ | ht
  · exact CubeSystem.cascadeNumber_ne_zero (mul_pos (h1 _) (by positivity)) (hε i (by omega))
  · split_ifs at ht
    · rw [mem_singleton] at ht
      exact ht ▸ CubeSystem.cascadeNumber_ne_zero h2 (hε _ hm)
    · exact absurd ht (notMem_empty t)
    · obtain ⟨l, -, rfl⟩ := mem_image.1 ht
      refine CubeSystem.cascadeNumber_ne_zero (mul_pos (mul_pos ?_ h2) (by positivity)) (hε _ hm)
      split_ifs <;> norm_num

/-- **A threshold of the cascade which is a number with the factor `ε_i` does not vanish.** -/
theorem cascadeThreshold_ne_zero (hε : ∀ i ≤ n, ε i ≠ 0) (hm : P.oldOrder n + m ≤ n)
    {p : Site C.size × Fin 4 × Fin 4} {i : ℕ} (h : ℓ.HasCascadeIndex P X ε m p i) :
    ℓ.cascadeThreshold P X ε m p ≠ 0 := by
  obtain ⟨x, -, hx⟩ := h
  exact ne_zero_of_mem_cascadeMarks hε hm hx

end Label

/-! ### The minimiser of the tests -/

/-- **The minimiser is continuous along data continuous at the orders which it reads, for tests in
the setting of `thm:minimiser`** with the mean transports (Core, `thm:background-field`(iii)). -/
theorem continuousOn_axialMinimiser_of_minimiserSetting {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {C : CubeSystem} {H : HistoryTests C G}
      (hS : H.MinimiserSetting K hr hG eMc) (hm : H.UsesMeanTransports) {e : ℕ} {he : e ≤ C.mT}
      {R : ℕ} [NeZero R] (hle : eMc ≤ e)
    (D : DomainSeq C.toScales e he R) {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      {p : ℕ} (hΩ : D.Ω (p + 1) = ∅) {X : Type*} [TopologicalSpace X] {d : X → Data G C.toScales}
    (hd : ∀ i ≤ p, Continuous fun x ↦ d x i) :
    ContinuousOn (fun x ↦ axialMinimiser H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v (d x)) {x | IsRegularData H.cubeTest.hr D W.sites (d x) K.a₁v} := by
  rw [hS.𝔱_eq hm, hS.cubeTest_eq]
  exact hS.isMinimalOrbit.continuousOn_axialMinimiser
      (hS.fits hle (Nat.pos_of_ne_zero (NeZero.ne R)) D) W hΩ hd

/-! ### A stage with room -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
    {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}
    {V : Data G C.toScales}

/-- **Near a stage with room the data are regular** (Core, `def:regular-data`): if the data
`V^{(m+1)}` of the stage are regular with a constant smaller than `a^v_1`, they are regular with any
larger constant `ε'` at all variables near. -/
theorem IsStageNumbers.eventually_isRegularData (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {p : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier}
      {ε ε' : ℝ} (hε : ε < 𝔫.cubeTest.a₁v) (hεε' : ε < ε') (hε' : 0 < ε')
    (h : p ∈ hX.stageRegularSet hL 𝔫 m hm V ε) : ∀ᶠ q in 𝓝 (V, p), q.2 ∈ hX.stageRegularSet hL 𝔫 m
      hm q.1 ε' := by
  have hS := hN.minimiserSetting
  have hK := hS.fits hS.eMc_eq.ge (by norm_num) (hX.stageLocalSeq hL 𝔫 (m + 1))
  have ha : 0 < 𝔫.cubeTest.a₁v := hS.a₁v_eq ▸ K.a₁v_pos
  have h₁ : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V
        p)) (max ε 0) := h.mono (le_max_left _ _)
  have hsmall : Real.sqrt N * (4 * (C.L : ℝ) ^ 2 * max ε 0) < 𝔫.cubeTest.r := by
    have h1 : max ε 0 ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L := by
      have h2 := K.two_mul_a₁v_le_a₀v
      have h3 := K.a₁v_pos
      have h4 := hK.a₀v_le_regAvgSmallConst
      rw [hS.a₁v_eq] at hε
      rw [hS.r_eq]
      exact max_le (by linarith only [h2, h3, h4, hε]) (by linarith only [h2, h3, h4])
    have h5 := sqrt_mul_regAvgSmallConst_le (G := G) (r := 𝔫.cubeTest.r) C.L_pos
    have h6 : Real.sqrt N * (4 * (C.L : ℝ) ^ 2 * max ε 0) ≤ Real.sqrt N *
        (4 * (C.L : ℝ) ^ 2 * regAvgSmallConst G 𝔫.cubeTest.r C.L) := by gcongr
    have h7 := 𝔫.cubeTest.hr.pos
    linarith only [h5, h6, h7]
  exact h₁.eventually_of_small (d := fun q : Data G C.toScales ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ↦
      hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm q.1
        q.2)) (x₀ := (V, p)) (le_max_right _ _) hsmall hK.two_mul_L_le
    (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 (m + 1)) (DomainSeq.localisedSeq_Ω_of_lt
      n.lt_succ_self)
    (fun i hi ↦ (hX.continuous_stageLocalData_stageNewData_uncurry hL 𝔫 hi).continuousAt)
      (max_lt hεε' hε')

variable [ConnectedSpace G.carrier]

/-- **The cascade is continuous at a stage with room** (Core, `def:cascade`,
`thm:background-field`(iii)): where the data of the stage are regular with a constant smaller than
`a^v_1`, the tests of the cascade are the suprema of the plaquettes of the minimiser over its
thresholds. -/
theorem IsStageNumbers.continuousAt_cascadeFunction (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {p : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier}
      (hε₀ : ∀ i ≤ n, 𝔫.ε i ≠ 0) {ε : ℝ} (hε : ε < 𝔫.cubeTest.a₁v)
    (h : p ∈ hX.stageRegularSet hL 𝔫 m hm V ε) :
    ContinuousAt (fun q : Data G C.toScales ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ↦
      hX.cascadeFunction hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm
        q.1 q.2)) (V, p) := by
  classical
  have hS := hN.minimiserSetting
  have hκ := P.cascadeSoftness_pos hN.κs_pos
  have hreg := hN.eventually_isRegularData hX hL hm hε hε (hS.a₁v_eq ▸ K.a₁v_pos) h
  have hU : ContinuousAt
      (fun q : Data G C.toScales × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
      hm).coarse → G.carrier) ↦
      (hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm
        q.1 q.2)).extend 1) (V, p) := by
    have h1 := continuousOn_axialMinimiser_of_minimiserSetting hS hN.usesMeanTransports hS.eMc_eq.ge
        (hX.stageLocalSeq hL 𝔫 (m + 1)) (hS.stageSupport hX hL (m + 1))
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) fun i hi ↦
        hX.continuous_stageLocalData_stageNewData_uncurry hL 𝔫 (hm := hm) hi
    refine (SupportField.continuous_extend 1).continuousAt.comp
        ((h1.continuousAt ?_).congr (.of_forall fun q ↦ ?_))
    · exact hS.a₁v_eq ▸ hreg
    · exact (hX.stageMinimiser_eq hL 𝔫 (hS.minimiserHyp_stageLocalSeq hX hL
        (m + 1)).toMinimiserUniquenessHyp _).symm
  refine tendsto_finsetProd _ fun i _ ↦ continuousAt_softProduct hκ
      (ENNReal.ofReal_pos.2 (by positivity)).ne' fun b _ ↦ ?_
  refine (ContinuousAt.finset_sup_apply (s := (plaquettesIn (ℓ.componentInterior X)).filter fun p ↦
      p.1 ∈ (C.s i.1 ((mem_Icc.1 i.2).2.trans ℓ.ord_le)).sites b ∧ ℓ.HasCascadeIndex P X 𝔫.ε (m + 1)
      p i.1)
    (f := fun p q ↦ (plaqDev
      ((hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm
      q.1 q.2)).extend 1) p : ℝ≥0∞) / ℓ.cascadeThreshold P X 𝔫.ε (m + 1) p)
    fun p hp ↦ ?_).congr (hreg.mono fun q hq ↦ ?_)
  · exact (ENNReal.continuous_div_const _ (cascadeThreshold_ne_zero hε₀ (by omega)
      (mem_filter.1 hp).2.2)).continuousAt.comp
      ((ENNReal.continuous_coe.comp (continuous_plaqDev p)).continuousAt.comp hU)
  · have hq' : hX.IsStageRegular hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X
      (P.oldOrder n + m) hm q.1 q.2) := hq
    simp only [cascadeTest, hq', ↓reduceIte]

/-- **Near a stage with room the variables stay in the domain of the coordinates of the stage**
(Core, `lem:stage-coordinates`, `def:preparatory-tests`; the openness of `𝒲 = {φ_m ≠ 0}` where `φ_m`
holds with room): if the stage `j = h + m` holds with room at the data `V` and the variables
`p = (W, B)`, then at all data and variables near `(V, p)`, `W ∈ 𝒲` and `g_j ‖B‖_∞ ≤ a_8`.

The thresholds `ε_i`, `i ≤ n`, do not vanish (`hε`; the Core has `ε_j > 0` throughout). Without this
the statement is false: with `ε_i = 0` the cascade tests `f_□ = sup dev(U) / ε_i ∈ {0, ∞}`, and
`χ^{(m+1)}_X ≠ 0` becomes the closed condition that the minimiser is flat on the tested plaquettes.
-/
theorem IsStageNumbers.eventually_mem_stageCoordinateDomain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P
    n) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds → LieSpace
        𝔫.cubeTest.hG)}
    (hε : ∀ i ≤ n, 𝔫.ε i ≠ 0) (h : hX.StageRoom hL 𝔫 hm V p) : ∀ᶠ q in 𝓝 (V, p), q.2 ∈
      hX.stageCoordinateDomain hL 𝔫 m hm q.1 := by
  obtain ⟨ε, hε₁, hε₂, hp⟩ := h.regular
  have hW : ContinuousAt
      (fun q : Data G C.toScales ×
      (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds → LieSpace
        𝔫.cubeTest.hG)) ↦ (q.1, q.2.1)) (V, p) := by fun_prop
  have h1 := hW.eventually ((hN.continuousAt_cascadeFunction hX hL hm hε hε₂ hp).eventually_ne
      h.cascadeFunction_ne_zero)
  have h2 := hW.eventually (hN.eventually_isRegularData hX hL hm hε₂ hε₁
      (mul_pos two_pos P.aStar_pos) hp)
  have hB : Continuous fun q : Data G C.toScales ×
      (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds → LieSpace
        𝔫.cubeTest.hG)) ↦
        ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • q.2.2)‖ :=
    ((lieForm 𝔫.cubeTest.hG _).continuous_of_finiteDimensional.comp
      ((continuous_snd.comp continuous_snd).const_smul (𝔫.g (P.oldOrder n + m)))).norm
  exact (h1.and (h2.and (hB.continuousAt.eventually_lt continuousAt_const h.norm_lt))).mono fun q
      hq ↦ ⟨⟨hq.1, hq.2.1⟩, hq.2.2.le⟩

end MinimiserConstants

end CoreLean.WilsonLoop

end
