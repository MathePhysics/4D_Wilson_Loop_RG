import CoreLean.WilsonLoop.Core.StepUnitData
import CoreLean.WilsonLoop.Core.UnitFormBridge
import CoreLean.WilsonLoop.Core.UnitFormDataCast

/-!
# The data of the form of a step are upstream's data of the step

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`, `def:unit-form`) there are two descriptions of the data of the form of the unit
lattice:

* ours, `DomainSeq.stepData D r n hn U J` (`Core/StepUnitData.lean`), on the block lattice
  `T^{(n+1)}` of the scales with `cellNum (n + 1)` sites per side, with the set `𝖼(𝒪)` of the bonds
  of `T^{(n+1)}` meeting `Ω_{n+1}` (`Scales.bondsMeeting`) and the layer `Γ_{n+1}` of `D`
  (`DomainSeq.layer`);
* the data in upstream's setting, `UnitFormData.ofSeqDom D.toSeqDom n …`
  (`Core/UnitFormBridge.lean`), on upstream's lattice of the level `n + 1` with
  `nn h m_𝕋 k (n + 1)` sites per side, with the sites `Γ_{n+1}` of upstream's `𝐆^{(2)}`
  (`RetainedUnit.stepLayerSites`); there our form is upstream's `RetainedUnit.unitBil`.

This file identifies the two along the equality of the sizes of the block lattices
(`UnitFormData.cast`), and so states our form of a step as upstream's form at a coordinate setting
of the data (`CoordSetting.IsUnitFormSetting`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Ω_iff`,
  `CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Γ_iff`: upstream's point of a point of
  `T^{(j)}` lies in `Ω_i`, resp. in the layer `Γ_j`, of `D.toSeqDom` iff it does for `D`.
* `CoreLean.WilsonLoop.DomainSeq.cast_mem_cO_iff`, `cast_mem_bO_iff`: upstream's sets `𝖼(𝒪)` and
  `𝖻(𝒪)` of `D.toSeqDom` are the bonds meeting `Ω_{n+1}` of `T^{(n+1)}` and of `T^{(n)}`.
* `CoreLean.WilsonLoop.DomainSeq.map_layer_eq_stepLayerSites`: the layer `Γ_{n+1}` of `D` is
  upstream's set of sites of `𝐆^{(2)}`.
* `CoreLean.WilsonLoop.DomainSeq.stepData_cast`: the transported data of the step are
  `UnitFormData.ofSeqDom` of `D.toSeqDom`; `unitForm_stepData` (the forms agree).
* `CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil`,
  `unitForm_stepData_cast_self`: our form of the step, on the forms supported on `𝖻(𝒪)`, is the
  symmetrisation of upstream's `unitBil`, and upstream's `unitForm` on the diagonal, at a
  coordinate setting of the data.

## Implementation notes

* **The transport.**  The block lattices are identified along `DomainSeq.cellNum_eq_nn` (the
  convention for statements about `D.toSeqDom`), the forms of the unit lattices along
  `DomainSeq.nn_oldSeqDom`: upstream's `T^{(n)}` has `L · cellNum (n + 1)` sites per side.
* **The pair.**  The pair of `stepData` is `pairData` of the old sequence at `U` and `J` read on its
  fine lattice; upstream's old sequence `RetainedUnit.oldSeq D.toSeqDom n` is `D.oldSeqDom n` by
  definition, so the pair needs no transport.

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `def:unit-form`, `eq:unit-form`,
  `eq:unit-gauge-fixing`, `eq:layers`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SequenceAverages MultiscaleAverages RetainedGauge RetainedUnit PairConcrete

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-! ### Upstream's sets of a step -/

/-- The order `n` of a step, `n + 1 ≤ k`, is an order below upstream's `k` of `D.toSeqDom`: the
hypothesis `n < k` of upstream's statements on `D.toSeqDom`, with their type. -/
theorem lt_toSeqDom_k {n : ℕ} (hn : n + 1 ≤ S.k) : n < D.toSeqDom.k :=
  hn

/-- The fine lattice of the scales is upstream's fine lattice of upstream's old sequence
`RetainedUnit.oldSeq D.toSeqDom n` (which is `D.oldSeqDom n`), with the type of upstream's
statements. -/
theorem size_eq_N0_oldSeq (n : ℕ) : S.size = SequenceAverages.N0 (oldSeq D.toSeqDom n) :=
  D.size_eq_N0

/-- Upstream's lattice `T^{(n)}` of `D.toSeqDom` is the unit lattice of `T^{(n+1)}` of the scales,
with `L · cellNum (n + 1)` sites per side (`nn_oldSeqDom`, with the type of upstream's
statements). -/
theorem nn_toSeqDom_eq {n : ℕ} (hn : n + 1 ≤ S.k) :
    nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n = S.L * S.cellNum (n + 1) :=
  D.nn_oldSeqDom hn

/-- **Upstream's point of a point of `T^{(j)}` lies in `Ω_i` of `D.toSeqDom` iff its centre lies in
`Ω_i`.** -/
theorem levelPoint_cast_mem_Ω_iff {i j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    levelPoint D.toSeqDom j (y.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Ω i ↔
      (S.cells j hj).centre y ∈ D.Ω i := by
  rw [D.levelPoint_cast hj]
  exact D.emb_mem_toSeqDom_Ω

/-- **The layers of the two models agree** (`eq:layers`): upstream's point of a point `y` of
`T^{(j)}` lies in upstream's layer `Γ_j = (Ω_j ∩ T^{(j)}) \ Ω_{j+1}` of `D.toSeqDom` iff `y` lies in
the layer `Γ_j` of `D`. -/
theorem levelPoint_cast_mem_Γ_iff {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    levelPoint D.toSeqDom j (y.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Γ j ↔ y ∈ D.layer j hj := by
  refine Iff.trans ?_ (D.mem_layer (c := y)).symm
  rw [Finset.mem_sdiff, SeqDom.Γ, Set.mem_sdiff, Set.mem_inter_iff,
    D.levelPoint_cast_mem_Ω_iff hj, D.levelPoint_cast_mem_Ω_iff hj]
  exact and_congr_left' (and_iff_left (levelPoint_mem_lattice D.toSeqDom hj _))

/-- **Upstream's `𝖼(𝒪)` of `D.toSeqDom` is the set of the bonds of `T^{(n+1)}` meeting `Ω_{n+1}`**
(`def:step-setting`(i)), the bonds read along `cellNum = nn`. -/
theorem cast_mem_cO_iff {n : ℕ} (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    (c.1, c.2.cast (D.cellNum_eq_nn hn)) ∈ cO D.toSeqDom n ↔
      c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)) := by
  refine Iff.trans ?_ Scales.mem_bondsMeeting.symm
  refine or_congr (D.levelPoint_cast_mem_Ω_iff hn _) ?_
  have h := D.levelPoint_cast_mem_Ω_iff (i := n + 1) hn (c.2 + unit _ c.1)
  rw [Site.cast_add_unit] at h
  exact h

/-- **Upstream's `𝖻(𝒪)` of `D.toSeqDom` is the set of the bonds of `T^{(n)}` meeting `Ω_{n+1}`**
(`def:step-setting`(i)), the bonds read along `cellNum = nn`. -/
theorem cast_mem_bO_iff {n : ℕ} (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)) :
    (b.1, b.2.cast (D.cellNum_eq_nn hn)) ∈ bO D.toSeqDom n ↔
      b ∈ S.bondsMeeting n hn (D.Ω (n + 1)) := by
  refine Iff.trans ?_ Scales.mem_bondsMeeting.symm
  refine or_congr (D.levelPoint_cast_mem_Ω_iff hn _) ?_
  have h := D.levelPoint_cast_mem_Ω_iff (i := n + 1) hn (b.2 + unit _ b.1)
  rw [Site.cast_add_unit] at h
  exact h

/-- **The layer `Γ_{n+1}` of `D` is upstream's set of the sites of `𝐆^{(2)}`**
(`eq:unit-gauge-fixing`), read along `cellNum = nn`. -/
theorem map_layer_eq_stepLayerSites {n : ℕ} (hn : n + 1 ≤ S.k) :
    (D.layer (n + 1) hn).map (Site.castEquiv (D.cellNum_eq_nn hn)).toEmbedding =
      stepLayerSites D.toSeqDom n := by
  ext y
  obtain ⟨y, rfl⟩ := (Site.castEquiv (D.cellNum_eq_nn hn)).surjective y
  exact (Finset.mem_map' _).trans ((D.levelPoint_cast_mem_Γ_iff hn y).symm.trans
    mem_stepLayerSites.symm)

/-- **The coarse bonds of the transported sets of the coordinates of a step are upstream's
`𝖼(𝒪)`.** -/
theorem mem_coarse_cast_stepCoordinateSets {n : ℕ} (hn : n + 1 ≤ S.k)
    {c : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))} :
    c ∈ ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)).coarse ↔
      c ∈ cO D.toSeqDom n := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
  rw [CoordinateSets.mem_coarse_cast, Site.cast_symm_cast, coarse_stepCoordinateSets,
    D.cast_mem_cO_iff hn (μ, y)]

/-! ### The data of the form of a step -/

variable (r : ℝ) {n : ℕ} (hn : n + 1 ≤ S.k) (U : Config N S.size) (J : Form1 N S.size)

/-- **The data of the form of a step are upstream's data of the step** (Core, `def:unit-form`):
transported to upstream's lattice of the level `n + 1` (`cellNum = nn`), our data of the step at the
pair `(U, J)` are `UnitFormData.ofSeqDom` of `D.toSeqDom` at the pair read on the fine lattice of
the old sequence, with the transported sets of the coordinates (whose coarse bonds are upstream's
`𝖼(𝒪)`, `mem_coarse_cast_stepCoordinateSets`). -/
theorem stepData_cast :
    (D.stepData r n hn U J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn) =
      UnitFormData.ofSeqDom D.toSeqDom n (D.lt_toSeqDom_k hn) r
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)
        ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) := by
  simp only [UnitFormData.cast, stepData, UnitFormData.ofSeqDom]
  congr 1
  exact D.map_layer_eq_stepLayerSites hn

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **Our form of a step is the form of upstream's data of the step** (Core, `def:unit-form`): the
forms of the unit lattice transported along `cellNum = nn`. -/
theorem unitForm_stepData
    (h : S.L * S.cellNum (n + 1) =
      D.toSeqDom.L * nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))
    (B B' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitForm hG (D.stepData r n hn U J) B B' =
      unitForm hG (UnitFormData.ofSeqDom D.toSeqDom n (D.lt_toSeqDom_k hn) r
          (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)
          ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
        (Form1.cast h B) (Form1.cast h B') := by
  rw [← D.stepData_cast, unitForm_cast]

variable {D r hn U J} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
  {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}

/-- **Our form of a step is the symmetrisation of upstream's `unitBil`** (Core, `eq:unit-form`), on
the forms of upstream's `T^{(n)}` supported on `𝖻(𝒪)`, read on the unit lattice of `T^{(n+1)}`
(`nn_toSeqDom_eq`), at a coordinate setting `σ` of the data (`CoordSetting.IsUnitFormSetting`), if
the operators `(Q G_1 Q^*)^{-1} - 𝖺` and `H_1` of the pair of the step are those of upstream's pair
of the torus (`hblock`, `hH1`; at a pair whose averages agree with the holomorphic ones,
`PairConcrete.Data.AgreesWithHolomorphic.blockOperator_torus`, `H1_torus`). -/
theorem unitForm_stepData_cast_eq_unitBil
    (hblock : blockOperator hG (oldSeq D.toSeqDom n) (D.stepData r n hn U J).pair =
      blockOperator hG (oldSeq D.toSeqDom n) (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hH1 : H1 (oldSeq D.toSeqDom n) hG (D.stepData r n hn U J).pair =
      H1 (oldSeq D.toSeqDom n) hG (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hσ : σ.IsUnitFormSetting (D.lt_toSeqDom_k hn) r (U.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U J) (Form1.cast (D.nn_toSeqDom_eq hn) X)
        (Form1.cast (D.nn_toSeqDom_eq hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) := by
  rw [D.unitForm_stepData r hn U J hG
    (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)), Form1.cast_cast, Form1.cast_cast]
  exact unitForm_ofSeqDom hG hblock hH1 hσ hX hX'

/-- **`eq:unit-form`: our form of a step is upstream's on the diagonal**, on the forms supported on
`𝖻(𝒪)`, under the hypotheses of `unitForm_stepData_cast_eq_unitBil`. -/
theorem unitForm_stepData_cast_self
    (hblock : blockOperator hG (oldSeq D.toSeqDom n) (D.stepData r n hn U J).pair =
      blockOperator hG (oldSeq D.toSeqDom n) (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hH1 : H1 (oldSeq D.toSeqDom n) hG (D.stepData r n hn U J).pair =
      H1 (oldSeq D.toSeqDom n) hG (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hσ : σ.IsUnitFormSetting (D.lt_toSeqDom_k hn) r (U.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U J) (Form1.cast (D.nn_toSeqDom_eq hn) X)
        (Form1.cast (D.nn_toSeqDom_eq hn) X) =
      RetainedUnit.unitForm hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X := by
  rw [D.unitForm_stepData r hn U J hG
    (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)), Form1.cast_cast]
  exact unitForm_ofSeqDom_self hG hblock hH1 hσ hX

end DomainSeq

end WilsonLoop

end CoreLean
