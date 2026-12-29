module

public import CoreLean.RemLocalFamilies
public import CoreLean.WilsonLoop.Core.GaugeFixingBridge
public import CoreLean.WilsonLoop.Core.LieCForm
public import CoreLean.WilsonLoop.Core.MovedFieldBlocks
public import CoreLean.WilsonLoop.Core.StepActionChangeAnalytic

/-!
# The gauge fixing of a step as a sum over the points of `Γ_{n+1}`

The proof of `lem:remainder-local` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The
gauge fixing and the Jacobian") writes the gauge fixing `𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})` of a step
as a sum over the points `y ∈ Γ_{n+1}` of the functions
`G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'(A)}V^{(n)})(y, x) V^{(n)}(y, x)^{-1})`, holomorphic in the
`𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`.  Upstream has these functions, `RetainedUnit.gaugeY`, in
its coordinates `B' = Bprime σ X` of a setting `σ` (`RemLocalFamilies.lean`).  This file defines
the functions of the points of a step through them and proves that at real `A` they sum to our
gauge fixing of the step (`DomainSeq.stepGaugeFixing`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.stepGaugeFixingPointTerm σ g y A`: upstream's `gaugeY` at the
  point of `y ∈ T^{(n+1)}` and the form `X` of upstream's lattice equal to `A` on `𝖻^*` and to zero
  elsewhere (`lieCForm`); it is zero off `Γ_{n+1}` (`stepGaugeFixingPointTerm_of_notMem`) and
  upstream's `gaugeY` at the form `lieForm A` at real `A` (`stepGaugeFixingPointTerm_toLieC`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.layer_eq_pointsIn_of_eq_empty`: the layer `Γ_j` is `Ω_j ∩ T^{(j)}`
  when `Ω_{j+1}` is empty.
* `CoreLean.WilsonLoop.DomainSeq.map_layer_eq_filter`,
  `CoreLean.WilsonLoop.DomainSeq.sum_layer_cast`: the layer `Γ_j` is upstream's layer, and a sum
  over it is the sum over upstream's layer.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.trans_Vref_eq_one`: the transports of upstream's
  reference configuration from the points of `Γ_{n+1}` are `1`, at a setting of upstream which is
  a coordinate setting of the data of the step (the axial gauge of `U_{n+1}`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm`: **at real `A`, the
  functions of the points of `Γ_{n+1}` sum to the gauge fixing of the step.**

## References

* Core, `eq:gauge-fixing-function`, `def:axial-gauge`, `def:step-setting`,
  `eq:fluctuation-coordinates`, `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Finset Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RelativeAverage
  BlockPaths LatticePaths RetainedGauge RetainedUnit RetainedInteriorParentChain GaugeGroup

variable {N : ℕ}

/-! ### The layers below an empty domain -/

section Layer

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The layer below an empty domain** (`eq:layers`): if `Ω_{j+1}` is empty, the layer `Γ_j` is
the set of the points of `T^{(j)}` in `Ω_j`. -/
theorem layer_eq_pointsIn_of_eq_empty {j : ℕ} {hj : j ≤ S.k} (h : D.Ω (j + 1) = ∅) :
    D.layer j hj = (S.cells j hj).pointsIn (D.Ω j) := by
  ext y
  simp [mem_layer, h]

variable [NeZero R]

open Classical in
/-- **The layer `Γ_j` of `D` is upstream's layer `Γ_j`** (`eq:layers`), read along
`cellNum = nn`: the sites of `T^{(j)}` whose point lies in upstream's `Γ_j`
(`levelPoint_cast_mem_Γ_iff`).  At `j = n + 1` it is `map_layer_eq_stepLayerSites`. -/
theorem map_layer_eq_filter {j : ℕ} (hj : j ≤ S.k) :
    (D.layer j hj).map (Site.castEquiv (D.cellNum_eq_nn hj)).toEmbedding =
      univ.filter fun y ↦ levelPoint D.toSeqDom j y ∈ D.toSeqDom.Γ j := by
  ext y
  obtain ⟨y, rfl⟩ := (Site.castEquiv (D.cellNum_eq_nn hj)).surjective y
  exact (mem_map' _).trans ((D.levelPoint_cast_mem_Γ_iff hj y).symm.trans
    (by rw [mem_filter, Site.castEquiv_apply]; exact (and_iff_right (mem_univ _)).symm))

/-- **A sum over a layer in upstream's coordinates**: a sum over the points `y` of the layer `Γ_j`
of a function of upstream's sites is the sum over the sites of upstream's layer `Γ_j`
(`map_layer_eq_filter`). -/
theorem sum_layer_cast {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : j ≤ S.k)
    (f : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j) → M) :
    open Classical in
    ∑ y ∈ D.layer j hj, f (Site.cast (D.cellNum_eq_nn hj) y) =
      ∑ y ∈ univ.filter (fun y ↦ levelPoint D.toSeqDom j y ∈ D.toSeqDom.Γ j), f y := by
  classical
  rw [← D.map_layer_eq_filter hj]
  exact (sum_map (D.layer j hj) (Site.castEquiv (D.cellNum_eq_nn hj)).toEmbedding f).symm

end Layer

/-! ### The transports of the reference configuration of a step -/

section Reference

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}

/-- **The transports of upstream's reference configuration of a step are trivial** (Core,
`def:axial-gauge`, `def:step-setting`(iii), the proof of `lem:remainder-local`: "the transports of
`V^{(n)}` being `id`"): in the setting of a step with `L ≤ M_c`, `ε₁ ≤ a^v_1` and
`2 max(B₃, 0) ε₁ ≤ c₂`, let `σ` be a setting of upstream which is a coordinate setting of the data
of the step at the background for the mean rule (`CoordSetting.IsUnitFormSetting`).  Its reference
configuration is `V^{(n)}` on the blocks `B(L y)`, `y ∈ Γ_{n+1}`, so that its transports from `y`
are those of `V^{(n)}` (`RelativeAverage.trans_local`), the mean transports
(`meanTrans_eq_blockTransport_parent`, `IsStepSetting.meanDomain_evaluationField`), which are `1`
since `U_{n+1}` is in the axial gauge (`IsAxialGauge.transport_fieldAverage_eq_one`). -/
theorem IsStepSetting.trans_Vref_eq_one (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v) (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    {r₀ : ℝ} {σ : CoordSetting G r₀ (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    {sets : CoordinateSets D.toSeqDom.L (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast
        (D.size_eq_N0_oldSeq n)) sets)
    {y : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hy : levelPoint D.toSeqDom (n + 1) y ∈ D.toSeqDom.Γ (n + 1)) {x : Pts (hS D.toSeqDom)}
    (hx : offP (hS D.toSeqDom) x ≠ 0) :
    trans σ.Vref (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom) x = 1 := by
  have hroom := four_mul_hS_add_two_le_nn D.toSeqDom hn
  set W := evaluationField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v n hn V
  -- the point `z` of `T^{(n)}` with the parent `y` and the coordinate `x`
  set z : Site (S.cellNum n) := (ofs (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y)
    (offP (hS D.toSeqDom) x)).cast (D.cellNum_eq_nn (by omega)).symm with hz
  have hpz : parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))) = y := by
    rw [hz, Site.cast_cast, Site.cast_rfl]
    exact parent_of_child D.toSeqDom hn _ _ (offP_inM _ _)
  have hcz : parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))) = x := by
    rw [hz, Site.cast_cast, Site.cast_rfl]
    exact parentCoordinate_child D.toSeqDom hn _ _
  have hzP := Scales.mem_offCentrePoints.1
    ((D.mem_offCentrePoints_layer_iff hn z).2 ⟨hpz ▸ hy, hcz ▸ hx⟩)
  have hpΩ := (mem_sdiff.1 (D.mem_layer.1 hzP.1)).1
  -- `σ.Vref` is `V^{(n)}` on the block of `y`
  rw [trans_local hroom (V' := W.toConfig.cast (D.cellNum_eq_nn (by omega))) (fun μ w h₁ h₂ ↦
    (hσ.Vref_eqOn_layer y (mem_stepLayerSites.2 hy) (μ, w) ⟨h₁, h₂⟩).trans
      (by rw [D.cast_toConfig_evaluationField hr hG _ a₀v a₁v hn V]; rfl)) x]
  have h := D.meanTrans_eq_blockTransport_parent hn W.toConfig z
  rw [hpz, hcz] at h
  refine h.symm.trans ?_
  rw [← TransportRule.mean_transport_of_meanDomain hr hG hn
      ((hset.meanDomain_evaluationField hLMc hsmall _ hpΩ).mono
        (half_le_self (meanRadiusOf_pos hr.pos).le)),
    hset.transport_evaluationField_eq_one hLMc hε₁ hpΩ]
  rfl

end Reference

/-! ### The functions of the points -/

section Points

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) [NeZero R] (hG : G.LieInput) {n : ℕ} (hn : n + 1 ≤ S.k) {rM : ℝ}

/-- **The function of a point of the gauge fixing of a step** (Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): for a setting `σ` of upstream's
coordinates of the order `n`, a number `g` and a point `y` of `T^{(n+1)}`, the function
`G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'(gX)} σ.Vref)(y, x) σ.Vref(y, x)^{-1})` of the
`𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, with `X` the form of upstream's lattice equal to `A` on
`𝖻^*` and to zero elsewhere (`lieCForm`): upstream's `RetainedUnit.gaugeY` at the point of `y`.
It is `0` unless `y ∈ Γ_{n+1}` (`stepGaugeFixingPointTerm_of_notMem`). -/
def stepGaugeFixingPointTerm
    (σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)
    (g : ℝ) (y : (S.cells (n + 1) hn).Idx)
    (A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) : ℂ :=
  gaugeY D.toSeqDom n σ g (Site.cast (D.cellNum_eq_nn hn) y)
    (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
      (lieCForm hG (D.stepCoordinateSets n hn).starBonds A))

variable {D hG hn}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}

omit [NeZero N] in
/-- **The function of a point off the layer `Γ_{n+1}` is zero.** -/
theorem stepGaugeFixingPointTerm_of_notMem (g : ℝ) {y : (S.cells (n + 1) hn).Idx}
    (hy : y ∉ D.layer (n + 1) hn)
    (A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) :
    D.stepGaugeFixingPointTerm hG hn σ g y A = 0 := by
  classical
  rw [stepGaugeFixingPointTerm, gaugeY, ite_eq_right (mt (D.levelPoint_cast_mem_Γ_iff hn y).1 hy)]

omit [NeZero N] in
/-- **At a real fluctuation the function of a point is upstream's `gaugeY` at its form**: at
`A` with values in `𝔤`, the form `X` is `lieForm` of `A` (`lieCForm_toLieC`). -/
theorem stepGaugeFixingPointTerm_toLieC (g : ℝ) (y : (S.cells (n + 1) hn).Idx)
    (A : D.StepFluct hG n hn) :
    D.stepGaugeFixingPointTerm hG hn σ g y (fun b ↦ LieSpace.toLieC hG (A b)) =
      gaugeY D.toSeqDom n σ g (Site.cast (D.cellNum_eq_nn hn) y)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
          (lieForm hG (D.stepCoordinateSets n hn).starBonds A)) := by
  rw [stepGaugeFixingPointTerm, lieCForm_toLieC]

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {a₀v a₁v B₃ ε₁ : ℝ} {Mc : ℕ} {V : Data G S}

/-- **The functions of the points of `Γ_{n+1}` sum to the gauge fixing of a step** (Core, the proof
of `lem:remainder-local`, "The gauge fixing and the Jacobian": at the background
`Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`, the transports of `V^{(n)}` being `id`): in the
setting of a step with `L ≤ M_c`, `ε₁ ≤ a^v_1` and `2 max(B₃, 0) ε₁ ≤ c₂`, whose field `V^{(n)}`
is a setting of the coordinates for the mean rule, let `σ` be a setting of upstream with the fine
bonds `𝖻(𝒪)` which is a coordinate setting of the data of the step at the background.  For a real
fluctuation `A` whose form `X` (`A` on `𝖻^*`, zero elsewhere) has `‖C(gX)‖_∞` at most upstream's
`a_7` and `unitFixedRadius r L`, and whose moved field `e^{iB'(gA)}V^{(n)}` lies in the domain of
the mean at the points of the blocks of `Γ_{n+1}` but the centres, the functions
`stepGaugeFixingPointTerm σ g y` of the points `y ∈ Γ_{n+1}` sum at `A` to the gauge fixing
`𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` of the step.

The proof: upstream's `sum_gaugeY` sums them to upstream's `gaugeFix`
(`Ω_{n+2} = ∅` making `Γ_{n+1}` the points of `Ω_{n+1}`), which is our gauge-fixing function
(`gaugeFix_eq_gaugeFixingFunction_of_trans_eq_one`): the transports of `σ.Vref` from the points of
`Γ_{n+1}` are `1` (`IsStepSetting.trans_Vref_eq_one`), and the moved field of the step is
upstream's `Ψ` on the blocks of `Γ_{n+1}`
(`IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi`). -/
theorem IsStepSetting.sum_stepGaugeFixingPointTerm
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast
        (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM) {g : ℝ}
    (A : D.StepFluct hG n hn)
    (hX : ‖σ.Cmap ((g : ℂ) • Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
      (lieForm hG (D.stepCoordinateSets n hn).starBonds A))‖ ≤ a7 (hS D.toSeqDom) rM)
    (hX' : ‖σ.Cmap ((g : ℂ) • Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
      (lieForm hG (D.stepCoordinateSets n hn).starBonds A))‖ ≤ unitFixedRadius r S.L)
    (hD : ∀ z ∈ S.offCentrePoints n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1))),
      S.MeanDomain hn (meanRadiusOf r)
        (D.stepMovedField hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A).toConfig z) :
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)),
        D.stepGaugeFixingPointTerm hG hn σ g y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A : ℂ) := by
  classical
  have hlayer : D.layer (n + 1) hn = (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) :=
    D.layer_eq_pointsIn_of_eq_empty hset.Ω_eq_empty
  have hXA : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)
      (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
        (lieForm hG (D.stepCoordinateSets n hn).starBonds A)) =
      lieForm hG (D.stepCoordinateSets n hn).starBonds A := by
    rw [Form1.cast_cast, Form1.cast_rfl]
  simp only [stepGaugeFixingPointTerm_toLieC]
  rw [stepGaugeFixing, ← hlayer,
    D.sum_layer_cast hn (fun y ↦ gaugeY D.toSeqDom n σ g y _), sum_gaugeY]
  refine D.gaugeFix_eq_gaugeFixingFunction_of_trans_eq_one hn hr hG
    (fun y hy x hx ↦ hset.trans_Vref_eq_one hLMc hε₁ hsmall hσ hy hx)
    (fun y hy b hbB ↦ hcs.stepMovedField_cast_apply_eq_Psi hσ hb hrM hXA hX hX'
      (mem_stepLayerSites.2 hy) hbB) (hlayer ▸ hD)

end Points

end CoreLean.WilsonLoop.DomainSeq
