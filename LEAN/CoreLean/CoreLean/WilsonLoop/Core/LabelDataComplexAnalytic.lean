module

public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.NearTrivialOpen

/-!
# The data of the label are holomorphic where they are defined — `lem:label-data-complex`

The last assertion of `lem:label-data-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): along a holomorphic family of the averages `M^n(𝐔)`,
the field `B'` and the coordinates `g_jB_j`, the data `𝖵^{(m)}_X` and the configurations `c^{(m)}_X`
are holomorphic at every point at which the box at a pair and the objects of `def:label-data` are
defined.

The proof is the downward induction of `def:label-data`: the data of the last stage, by the
holomorphy of `V_0[𝐔]`; the configuration of a stage, by that of the minimiser in the data; and the
step `eq:label-data`, by that of the averages and of the linearising transformation
(`analyticAt_linearisedMove_apply`).

## Main statements

* `CoreLean.WilsonLoop.exists_analyticAt_eqOn`: a family holomorphic on a set of bonds continues to
  one which is holomorphic at every bond.
* `CoreLean.WilsonLoop.analyticAt_linearisedMove_apply`: `exp(i[CB - hD̃(CB)]) V` is holomorphic in
  `V` and `B` (`prop:unit-linearising`(iv)).
* `CoreLean.WilsonLoop.Label.IsSmallOld.analyticAt_boxPairReferenceAt`: `V_0[𝐔]` is holomorphic on
  `𝐁_0` in the field `M^n(𝐔)` on the bonds in `X` with no end in `Λ_X`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLabelDataDefined.analyticAt_of_data`: the recursion along
  holomorphic data of the last stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLabelDataDefined.analyticAt`: the theorem.

## References

* Core, `lem:label-data-complex`, `def:label-data`, `prop:unit-linearising`(iv), `def:box-pair`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A family of configurations which is holomorphic on a set `T` of bonds** agrees there with a
family with the same value at the point which is holomorphic at every bond. -/
theorem exists_analyticAt_eqOn {n : ℕ} (T : Set (Fin 4 × Site n)) {V : E → Config N n} {e₀ : E}
    (hV : ∀ b ∈ T, AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) :
    ∃ V' : E → Config N n, (∀ e, ∀ b ∈ T, V' e b.1 b.2 = V e b.1 b.2) ∧ V' e₀ = V e₀ ∧
      ∀ μ y, AnalyticAt ℂ (fun e ↦ (V' e μ y : Mat)) e₀ := by
  classical
  refine ⟨fun e μ y ↦ if (μ, y) ∈ T then V e μ y else V e₀ μ y, fun e b hb ↦ ite_eq_left hb,
    ?_, fun μ y ↦ ?_⟩
  · funext μ y
    exact ite_self _
  · by_cases h : (μ, y) ∈ T
    · simpa only [h, ite_true] using hV _ h
    · simpa only [h, ite_false] using analyticAt_const

/-! ### The linearised move -/

section LinearisedMove

variable {r : ℝ} {L m : ℕ} [NeZero (L * m)]

/-- The linearised move is holomorphic in the matrix coordinates of the configuration and in the
form, at a configuration with the property of `def:coordinate-setting`(iii) with a strict bound and
a form with `‖CB‖ < a_7` (Core, `prop:unit-linearising`(iv)). -/
theorem analyticAt_linearisedMove_ofForm (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {V₀ : Config N (L * m)} {B₀ : Form1 N (L * m)}
    (hN : ∀ c ∈ cs, ∃ ρ < unitNearRadius r L, ∃ u A, IsNearTrivialWith L G V₀ c ρ u A)
    (hB₀ : ‖unitProj r L V₀ cs B₀‖ < unitFixedRadius r L) (σ : Fin 4) (w : Site (L * m)) :
    AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      (linearisedMove r L cs (Config.ofForm q.1) q.2 σ w : Mat)) (Config.toForm V₀, B₀) := by
  have : NeZero m := ⟨by omega⟩
  have hV (σ w) : AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      (Config.ofForm q.1 σ w : Mat)) (Config.toForm V₀, B₀) :=
    (Config.analyticAt_ofForm_apply_toForm V₀ σ w).comp_of_eq analyticAt_fst rfl
  have hproj : AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      unitProj r L (Config.ofForm q.1) cs q.2) (Config.toForm V₀, B₀) := by
    refine analyticAt_unitProj_comp hL hr.lt_one.le hV (fun c hc ↦ ?_) (fun c hc ↦ ?_)
      analyticAt_snd <;> obtain ⟨ρ, hρ, u, A, h⟩ := hN c hc <;>
        simp only [Config.ofForm_toForm]
    · exact (h.mono hρ.le).avgLoopsLtAt hr hL (by omega)
        (unitNearRadius_le_unitRadius hr.pos hL.pos)
    · exact isUnit_unitQc hr hL (by omega) (h.mono hρ.le) unitNearRadius_le_two_mul
  have hlin := analyticAt_unitLinearising_comp hr hL (by omega) (cs := cs) hV hproj
    (fun c hc ↦ by
      obtain ⟨ρ, hρ, u, A, h⟩ := hN c hc
      have hlog : ρ < Real.log 2 := hρ.trans_le ((unitNearRadius_le_div_64 hr.pos hL.pos).trans
        (by linarith [hr.lt_one, Real.log_two_gt_d9]))
      exact (continuousAt_fst.eventually (h.eventually_ofForm hρ hlog)).mono fun q hq ↦
        ⟨_, _, hq⟩)
    ((hproj.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using hB₀)).mono fun q hq ↦ hq.le)
  simp only [linearisedMove, moveC, Units.val_mul, expU_val]
  exact ((NormedSpace.exp_analytic _).comp_of_eq
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hlin σ) w).fun_const_smul rfl).fun_mul (hV σ w)

/-- **`exp(i[CB - hD̃(CB)]) V` is holomorphic along holomorphic families of `V` and `B`** (Core,
`prop:unit-linearising`(iv), `eq:label-data`), at a bond at which `V` is holomorphic, if it is on
the blocks of the bonds of `𝖼'`. -/
theorem analyticAt_linearisedMove_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {V : E → Config N (L * m)} {B : E → Form1 N (L * m)} {e₀ : E}
    (hV : ∀ c ∈ cs, ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2),
      AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) (hB : AnalyticAt ℂ B e₀)
    (hN : ∀ c ∈ cs, ∃ ρ < unitNearRadius r L, ∃ u A, IsNearTrivialWith L G (V e₀) c ρ u A)
    (hB₀ : ‖unitProj r L (V e₀) cs (B e₀)‖ < unitFixedRadius r L) {σ : Fin 4} {w : Site (L * m)}
    (hb : AnalyticAt ℂ (fun e ↦ (V e σ w : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ (linearisedMove r L cs (V e) (B e) σ w : Mat)) e₀ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨V', hV', hV'₀, hV'a⟩ := exists_analyticAt_eqOn
    {b | AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀} fun _ hb ↦ hb
  have key := analyticAt_linearisedMove_ofForm hr hL hm hN hB₀ σ w
  have hX : AnalyticAt ℂ (fun e ↦ (Config.toForm (V' e), B e)) e₀ :=
    (analyticAt_pi_iff.2 fun σ ↦ analyticAt_pi_iff.2 fun w ↦ hV'a σ w).prod hB
  refine (key.comp_of_eq hX (by rw [hV'₀])).congr (.of_forall fun e ↦ ?_)
  simp only [Function.comp_apply, Config.ofForm_toForm]
  exact congrArg Units.val (linearisedMove_apply_congr hL hm (hV' e (σ, w) hb)
    fun c hc b hb ↦ hV' e b (hV c hc b hb))

end LinearisedMove

/-! ### The data of the last stage -/

namespace Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section LastStage

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {Vn : E → Config N (C.cellNum n)}
  {e₀ : E}

/-- **`V_0[𝐔]` is holomorphic on `𝐁_0`** (Core, the remark after `def:box-pair`) in the values of
`M^n(𝐔)` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, the only ones it reads. -/
theorem analyticAt_boxPairReferenceAt {ϑ : ℝ} (hbox : hX.BoxPairProperty hL 𝔫 R s z (Vn e₀) ϑ)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), AnalyticAt ℂ (fun e ↦ (Vn e b.1 b.2 : Mat)) e₀)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) :
    AnalyticAt ℂ (fun e ↦ (ℓ.boxPairReferenceAt P X 𝔫 R s z (Vn e) i b.1 b.2 : Mat)) e₀ := by
  obtain ⟨hin, hbX⟩ := hX.le_and_mem_bondsWithin_of_mem (R := R) hL (.inr hb)
  obtain ⟨W, hW, hW₀, hWa⟩ := exists_analyticAt_eqOn _ hVn
  rw [← hW₀] at hbox
  refine (hbox.isBoxPairDefined.analyticAt_boxPairReference (W := W) (fun b _ ↦ hWa _ _) hi hin hbX
    fun h ↦ hbox.isAverageDefined i hi h b hb).congr (.of_forall fun e ↦ ?_)
  exact congrArg Units.val (hX.boxPairReferenceAt_apply_congr hL (hW e) (.inr hb))

omit [NeZero N] [CompactSpace G.carrier] in
/-- The data of the last stage are holomorphic in their parts (Core, `def:label-data`(i)). -/
theorem analyticAt_lastStageData {P : OperationParams} {hX : ℓ.IsSmallOld P X}
    {V₀ : E → ComplexData N C.toScales} {B : E → ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (F : ComplexData N C.toScales)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      AnalyticAt ℂ (fun e ↦ (Vn e b.1 b.2 : Mat)) e₀)
    (hV₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      AnalyticAt ℂ (fun e ↦ (V₀ e i b.1 b.2 : Mat)) e₀)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, AnalyticAt ℂ (fun e ↦ B e i b) e₀)
    {i : ℕ} (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) :
    AnalyticAt ℂ (fun e ↦ (hX.lastStageData hL 𝔫 (Vn e) (V₀ e) (B e) F i b.1 b.2 : Mat)) e₀ := by
  obtain ⟨v, h⟩ | ⟨hb, h⟩ | ⟨b', hb', h⟩ := hX.lastStageData_apply_cases hL 𝔫 F hi b
  · simp only [h]
    exact analyticAt_const
  · simp only [h, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp_of_eq (hB i hi b hb).fun_const_smul rfl).fun_mul
      (hV₀ i hi b hb)
  · simp only [h]
    exact hVn b' hb'

end LastStage

/-! ### The recursion -/

section Recursion

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P} {e₀ : E} {m : ℕ}

/-- The configuration of a stage is holomorphic on the bonds of `X`, if the data of the stage are
on the bonds of the layers (Core, the remark after `def:chain-pair`). -/
theorem IsLabelDataDefined.analyticAt_pairLabelConfig
    (h : hX.IsLabelDataDefined hL 𝔫 Z (W e₀) (A e₀)) (hm : P.oldOrder n + m ≤ n)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m i b.1 b.2 : Mat)) e₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) :
    AnalyticAt ℂ (fun e ↦ (hX.pairLabelConfig hL 𝔫 Z (W e) (A e) m b.1 b.2 : Mat)) e₀ := by
  have hd := h.config m hm
  have hV' := fun c : LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom ↦
    hV _ c.2.1 _ (DomainSeq.mem_layerBonds_lbondSite _ c)
  by_cases hbW : b ∈ bondsIn ℓ.supportPlus
  · exact hd.analyticAt (V := fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m).toLayer _)
      (hX.stageLocalSeq_Ω_one_subset hL 𝔫 m) hV'
      (mem_bondsIn.2 ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).1, (mem_bondsIn.1 hbW).1⟩,
        mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).2, (mem_bondsIn.1 hbW).2⟩⟩)
  -- a bond which leaves `W⁺` has no end in `Ω₁`
  obtain ⟨h₁, h₂⟩ := (hX.hasCollar_stageSeq_supportPlus hL m).notMem_Ω_one_of_notMem_bondsIn hbW
  exact hd.isSupportBackgroundBase.analyticAt_complexAxialMinimiser_of_notMem_Ω_one
    (V := fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m).toLayer _) hd.norm_mul_inv_sub_one_lt
    hd.layerRows_mem hV'
    (fun h ↦ h₁ (DomainSeq.localisedSeq_Ω_subset 1 h))
    fun h ↦ h₂ (DomainSeq.localisedSeq_Ω_subset 1 h)

/-- The step `eq:label-data` from `m + 1` to `m` preserves the holomorphy of the data (Core,
`def:label-data`(iii)), where it is defined. -/
theorem IsLabelDataDefined.analyticAt_pairLabelData_of_lt
    (h : hX.IsLabelDataDefined hL 𝔫 Z (W e₀) (A e₀)) (hm : P.oldOrder n + m < n)
    (hA : AnalyticAt ℂ (fun e ↦ A e m hm) e₀)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi,
      AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) (m + 1) i b.1 b.2 : Mat)) e₀)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m i b.1 b.2 : Mat)) e₀ := by
  have hj := hm.trans_le ℓ.ord_le
  by_cases h' : ∃ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm
  swap
  · rw [not_exists] at h'
    simp only [fun e ↦ (hX.pairLabelData_apply_of_notMem hL Z (W e) (A e) hm hb h').2]
    exact hV i hi b (hX.pairLabelData_apply_of_notMem hL Z (W e₀) (A e₀) hm hb h').1
  obtain ⟨rfl, hbf⟩ := h'
  replace hbf : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := hbf
  have hcells : (C.cells (P.oldOrder n + m + 1) hj).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
    (CubeGrid.isUnion_unionSites X).of_dvd ((Scales.cells_side_dvd_cells _ ℓ.ord_le hm).trans
      (C.cells_side_dvd_pi ℓ.ord_le))
  -- the averages at the bonds within `X` are holomorphic
  have hav {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
      (hbX : b ∈ C.bondsWithin (P.oldOrder n + m) hj.le ((C.pi n ℓ.ord_le).unionSites X))
      (hd : C.IsAverageDefined (P.oldOrder n + m) hj.le
        (hX.pairLabelConfig hL 𝔫 Z (W e₀) (A e₀) (m + 1)) b) :=
    hd.analyticAt (U := fun e ↦ hX.pairLabelConfig hL 𝔫 Z (W e) (A e) (m + 1)) fun b' hb' ↦
      h.analyticAt_pairLabelConfig (m := m + 1) hm hV (bondsIn_mono (C.bondCells_subset _
        (hcells.of_dvd (pow_dvd_pow _ (Nat.le_succ _))) (Scales.mem_bondsWithin.1 hbX).1
          (Scales.mem_bondsWithin.1 hbX).2) hb')
  have hs := h.step m hm
  simp only [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hbf]
  have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) :=
    ⟨by have := C.three_le_cellNum_succ hj; have := C.L_pos; positivity⟩
  refine analyticAt_linearisedMove_apply 𝔫.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hj)
    (V := fun e ↦ (C.complexAverage (P.oldOrder n + m) hj.le
      (hX.pairLabelConfig hL 𝔫 Z (W e) (A e) (m + 1))).cast (ℓ.cellNum_eq_of_lt hm))
    (fun c hc b hb ↦ ?_) hA hs.near hs.norm_unitProj_lt ?_
  · simp only [Config.cast_apply_eq]
    exact hav (Scales.unitBond_symm_mem_bondsWithin_of_blockPair hcells
      (hX.bondsMeeting_stageDomain_subset_bondsWithin hj le_rfl (mem_stageCoarseBonds.1 hc).1)
        hb.1 hb.2) (hs.average_block c hc b hb)
  · simp only [Config.cast_apply_eq, Site.cast_cast_symm]
    exact hav (hX.bondsMeeting_stageDomain_subset_bondsWithin hj.le (Nat.le_succ _)
      (mem_stageFineBonds.1 hbf).1) (hs.average b hbf)

/-- **The data and the configurations of every stage are holomorphic, along holomorphic data of the
last stage and holomorphic coordinates** (Core, `lem:label-data-complex`, the downward induction of
`def:label-data`), at a point at which the objects of `def:label-data` are defined.  Of the data of
the last stage only the values on the bonds of the layers of `𝒮^X_N` need to be holomorphic. -/
theorem IsLabelDataDefined.analyticAt_of_data
    (h : hX.IsLabelDataDefined hL 𝔫 Z (W e₀) (A e₀))
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      AnalyticAt ℂ (fun e ↦ (W e i b.1 b.2 : Mat)) e₀)
    (hA : ∀ m hm, AnalyticAt ℂ (fun e ↦ A e m hm) e₀) (hm : m ≤ P.depth) :
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m i b.1 b.2 : Mat)) e₀) ∧
      ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        AnalyticAt ℂ (fun e ↦ (hX.pairLabelConfig hL 𝔫 Z (W e) (A e) m b.1 b.2 : Mat)) e₀ := by
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hdata : ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k),
      ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (W e) (A e) m i b.1 b.2 : Mat)) e₀ := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro i hi b hb
      simp only [hX.pairLabelData_of_not_lt hL 𝔫 Z (show ¬P.oldOrder n + P.depth < n by omega)]
      exact hW i hi b hb
    | of_succ m hm ih =>
      intro i hi b hb
      have hm' : P.oldOrder n + m < n := by omega
      exact h.analyticAt_pairLabelData_of_lt hm' (hA m hm') ih hi hb
  exact ⟨hdata m hm, fun b hb ↦ h.analyticAt_pairLabelConfig (by omega) (hdata m hm) hb⟩

end Recursion

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {F : ComplexData N C.toScales}
  {Vn : E → Config N (C.cellNum n)}
  {B : E → ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
  {A : E → StageForms N C n P.toOperationParams} {e₀ : E}

/-- **The data and the configurations of the label are holomorphic where they are defined** (Core,
`lem:label-data-complex`): along a holomorphic family of the averages, the field `B'` and the
coordinates, at whose value at `e₀` the box at a pair and the objects of `def:label-data` are
defined.  With `HasSupportMovedMinimiser.exists_labelData_complex` this holds at every point of the
closed set `IsNearRealFields`, so also at the boundary of the set `𝒫` of the Core. -/
theorem IsLabelDataDefined.analyticAt {ϑ : ℝ}
    (hbox : hX.BoxPairProperty hL 𝔫 R s z (Vn e₀) ϑ)
    (h : hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e₀)
      (ℓ.boxPairReferenceAt P X 𝔫 R s z (Vn e₀)) (B e₀) F) (A e₀))
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), AnalyticAt ℂ (fun e ↦ (Vn e b.1 b.2 : Mat)) e₀)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, AnalyticAt ℂ (fun e ↦ B e i b) e₀)
    (hA : ∀ m hm, AnalyticAt ℂ (fun e ↦ A e m hm) e₀) {m : ℕ} (hm : m ≤ P.depth) :
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e)
        (ℓ.boxPairReferenceAt P X 𝔫 R s z (Vn e)) (B e) F) (A e) m i b.1 b.2 : Mat)) e₀) ∧
      ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        AnalyticAt ℂ (fun e ↦ (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e)
          (ℓ.boxPairReferenceAt P X 𝔫 R s z (Vn e)) (B e) F) (A e) m b.1 b.2 : Mat)) e₀ :=
  h.analyticAt_of_data (fun _ hi b _ ↦ analyticAt_lastStageData F hVn
    (fun _ _ _ hb ↦ analyticAt_boxPairReferenceAt hbox hVn hb) hB hi b) hA hm

end Label.IsSmallOld

end CoreLean.WilsonLoop
