module

public import CoreLean.WilsonLoop.Core.StepUnitData
public import CoreLean.WilsonLoop.Core.UnitCovarianceBridge
public import CoreLean.WilsonLoop.Core.UnitFormBridge
public import CoreLean.WilsonLoop.Core.UnitFormDataCast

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

* `CoreLean.WilsonLoop.DomainSeq.cast_mem_bondsMeeting_iff`: upstream's bonds of `T^{(j)}` with
  an end in `Ω_i` of `D.toSeqDom` are the bonds of `Scales.bondsMeeting j (Ω_i)`;
  `cast_mem_cO_iff`, `cast_mem_bO_iff`: upstream's sets `𝖼(𝒪)` and `𝖻(𝒪)` of `D.toSeqDom` are the
  bonds meeting `Ω_{n+1}` of `T^{(n+1)}` and of `T^{(n)}`.
* `CoreLean.WilsonLoop.DomainSeq.map_layer_eq_stepLayerSites`: the layer `Γ_{n+1}` of `D` is
  upstream's set of sites of `𝐆^{(2)}`.
* `CoreLean.WilsonLoop.DomainSeq.stepData_cast`: the transported data of the step are
  `UnitFormData.ofSeqDom` of `D.toSeqDom`; `unitForm_stepData` (the forms agree).
* `CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil`,
  `unitForm_stepData_cast_eq_unitForm`: our form of the step, on the forms supported on `𝖻(𝒪)`, is
  the symmetrisation of upstream's `unitBil`, and upstream's `unitForm` on the diagonal, at a
  coordinate setting of the data.
* `CoreLean.WilsonLoop.DomainSeq.unitQ_stepData_cast_eq_Qt`: at such a setting, our `Q̃` of the
  step at the bonds of `𝖼(𝒪)` is upstream's `σ.Qt`.
* `CoreLean.WilsonLoop.DomainSeq.cast_centralBondAt`, `centralBondAt_mem_bondsMeeting`: upstream's
  central bond `b₀(c)` is ours, and for `c ∈ 𝖼(𝒪)` it lies in `𝖻(𝒪)`.
* `CoreLean.WilsonLoop.DomainSeq.fine_stepCoordinateSets`,
  `cast_mem_fine_stepCoordinateSets_iff`, `mem_fine_cast_stepCoordinateSets`: the fine bonds of
  the sets of the coordinates of a step are the bonds of `T^{(n)}` meeting `Ω_{n+1}`, upstream's
  `𝖻(𝒪)`; `exists_lieForm_fine_stepCoordinateSets_eq_cast`: a function on them, as a form, is a
  form of upstream's `T^{(n)}` vanishing off `𝖻(𝒪)`.
* `CoreLean.RetainedUnit.CoordSetting.mem_bStar_iff_mem_bStarO`, `bStarL_eq_bStarOL`: at a
  setting with the coarse bonds `𝖼(𝒪)` and the bonds `𝖻(𝒪)`, upstream's `𝖻'^*` is `𝖻^*(𝒪)` and its
  `𝖻^*(Λ)` is `bStarOL`, which does not depend on the setting.
* `CoreLean.WilsonLoop.DomainSeq.cast_mem_bStarOL_iff`: our bonds `𝖻^*(𝒪) ∩ Λ^{(n)}_b` of the unit
  lattice of the step, transported, are upstream's `bStarOL` of the image of `Λ` in the torus;
  `map_unitStarBondsIn_eq_bStarLUnit`: so at a setting with the coarse bonds `𝖼(𝒪)` and the bonds
  `𝖻(𝒪)`, they are its `bStarLUnit`.
* `CoreLean.WilsonLoop.DomainSeq.starIdx`, `starIdx_injective`: upstream's index in `IdxO` of a
  coordinate `(b, a)` of the functions on `𝖻^*(𝒪) ∩ Λ^{(n)}_b` with values in `𝔤`.

## Implementation notes

* **The transport.**  The block lattices are identified along `DomainSeq.cellNum_eq_nn` (the
  convention for statements about `D.toSeqDom`), the forms of the unit lattices along
  `DomainSeq.nn_toSeqDom_eq_L_mul_cellNum`: upstream's `T^{(n)}` has `L · cellNum (n + 1)` sites
  per side.  Upstream's points of `T^{(j)}` in `Ω_i` and in the layers are ours by
  `DomainSeq.levelPoint_cast_mem_Ω_iff`, `levelPoint_cast_mem_Γ_iff`
  (`Core/RegularDataBridge.lean`).
* **The pair.**  The sequence of `stepData` is upstream's old sequence
  `RetainedUnit.oldSeq D.toSeqDom n`, and its pair is `pairData` of it at `U` and `J` read on its
  fine lattice, so the pair needs no transport.

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `def:unit-form`, `eq:unit-form`,
  `eq:unit-gauge-fixing`, `eq:layers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The bonds `𝖻^*` of a setting -/

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {r₀ : ℝ} {σ : CoordSetting G r₀ (hS S) S.mT S.k n}

/-- **The bonds `𝖻'^*` of a setting with the sets of the step are `𝖻^*(𝒪)`** (Core,
`def:step-setting`(ii)): if the coarse and fine bonds of a coordinate setting are `𝖼(𝒪)` and
`𝖻(𝒪)` (as at a setting of the step, `CoordSetting.IsStepAt`), then
`𝖻'^* = 𝖻' \ {b₀(c) | c ∈ 𝖼'}` is `𝖻(𝒪) \ {b₀(c) | c ∈ 𝖼(𝒪)} = bStarO`. -/
theorem CoordSetting.mem_bStar_iff_mem_bStarO (hc : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n)
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n) (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    b ∈ σ.bStar ↔ b ∈ bStarO S n := by
  have hcen : b ∈ σ.central ↔ b ∈ centralBond S n '' cO S n := by
    simp only [CoordSetting.central, Set.mem_image, Finset.mem_coe, hc]
  simp only [CoordSetting.bStar, bStarO, Set.mem_ofPred_eq, Set.mem_sdiff, hb, hcen]

/-- **`𝖻^*(Λ)` of a setting with `𝖻'^* = 𝖻^*(𝒪)` is upstream's `bStarOL`**, which does not depend on
the setting: both are the bonds of `𝖻^*(𝒪)` with both ends in `Λ`. -/
theorem bStarL_eq_bStarOL {rM : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    (hσ : ∀ b, b ∈ σ.bStar ↔ b ∈ bStarO S n) (Λ : Set (Tor (ellT S.L S.mT))) :
    bStarL S n σ Λ = bStarOL S n Λ := by
  ext b
  simp only [bStarL, bStarOL, Finset.mem_filter, Finset.mem_univ, true_and, hσ]

end RetainedUnit

namespace WilsonLoop

open Lattices SequenceAverages MultiscaleAverages RetainedGauge RetainedUnit PairConcrete

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-! ### Upstream's sets of a step -/

/-- **Upstream's bonds of `T^{(j)}` with an end in `Ω_i` are ours**: a bond `(μ, y)` of `T^{(j)}`,
read at upstream's points along `cellNum = nn`, has an end in `Ω_i` of `D.toSeqDom` iff it lies in
`Scales.bondsMeeting j (Ω_i)`.  Upstream's `𝖼(𝒪)` and `𝖻(𝒪)` are the cases `j = n + 1`, `j = n`,
`i = n + 1` (`cast_mem_cO_iff`, `cast_mem_bO_iff`). -/
theorem cast_mem_bondsMeeting_iff {i j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) :
    (levelPoint D.toSeqDom j (b.2.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Ω i ∨
        levelPoint D.toSeqDom j (b.2.cast (D.cellNum_eq_nn hj) + unit _ b.1) ∈ D.toSeqDom.Ω i) ↔
      b ∈ S.bondsMeeting j hj (D.Ω i) := by
  refine Iff.trans ?_ Scales.mem_bondsMeeting.symm
  refine or_congr (D.levelPoint_cast_mem_Ω_iff hj _) ?_
  have h := D.levelPoint_cast_mem_Ω_iff (i := i) hj (b.2 + unit _ b.1)
  rw [Site.cast_add_unit] at h
  exact h

/-- **Upstream's `𝖼(𝒪)` of `D.toSeqDom` is the set of the bonds of `T^{(n+1)}` meeting `Ω_{n+1}`**
(`def:step-setting`(i)), the bonds read along `cellNum = nn`. -/
theorem cast_mem_cO_iff {n : ℕ} (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    (c.1, c.2.cast (D.cellNum_eq_nn hn)) ∈ cO D.toSeqDom n ↔
      c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)) :=
  D.cast_mem_bondsMeeting_iff hn c

/-- **Upstream's `𝖻(𝒪)` of `D.toSeqDom` is the set of the bonds of `T^{(n)}` meeting `Ω_{n+1}`**
(`def:step-setting`(i)), the bonds read along `cellNum = nn`. -/
theorem cast_mem_bO_iff {n : ℕ} (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)) :
    (b.1, b.2.cast (D.cellNum_eq_nn hn)) ∈ bO D.toSeqDom n ↔
      b ∈ S.bondsMeeting n hn (D.Ω (n + 1)) :=
  D.cast_mem_bondsMeeting_iff hn b

/-- **Upstream's central bond `b₀(c)` is ours** (`def:step-setting`(ii)): the central bond
`Scales.centralBondAt n hn c` of a bond `c` of `T^{(n+1)}`, read on upstream's lattice of the
level `n`, is upstream's `RetainedUnit.centralBond` of `c` read on upstream's lattice of the level
`n + 1`, along `cellNum = nn`. -/
theorem cast_centralBondAt {n : ℕ} (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    ((S.centralBondAt n hn c).1, (S.centralBondAt n hn c).2.cast (D.cellNum_eq_nn (by omega))) =
      centralBond D.toSeqDom n (c.1, c.2.cast (D.cellNum_eq_nn hn)) := by
  refine Prod.ext rfl ?_
  have hL : 2 * hS D.toSeqDom + 1 = S.L := S.L_eq_two_mul_blockRadius_add_one.symm
  have h2 : S.L / 2 = hS D.toSeqDom := (hS_eq_div_two D.toSeqDom).symm
  rw [Scales.centralBondAt_snd, Site.cast_natCast]
  funext σ
  simp only [centralBond, cb, cm, bZero, LatticePaths.ofs]
  change _ = up _ _ _ _ _ σ + _
  simp only [up, Site.val_cast_apply, hL]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same, h2]
    push_cast
    rfl
  · simp only [Pi.single_eq_of_ne h, Int.cast_zero, add_zero]

/-- **The central bond `b₀(c)` of a bond `c ∈ 𝖼(𝒪)` lies in `𝖻(𝒪)`** (Core, `def:step-setting`(ii)):
for a bond `c` of `T^{(n+1)}` meeting `Ω_{n+1}`, its central bond meets `Ω_{n+1}`; upstream's
`RetainedUnit.central_mem_bO`, read along `cellNum = nn` (`cast_centralBondAt`). -/
theorem centralBondAt_mem_bondsMeeting {n : ℕ} (hn : n + 1 ≤ S.k)
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hc : c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) :
    S.centralBondAt n hn c ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := by
  rw [← D.cast_mem_bO_iff, D.cast_centralBondAt hn]
  exact central_mem_bO D.toSeqDom hn _ ((D.cast_mem_cO_iff hn c).2 hc)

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

/-- **The fine bonds of the sets of the coordinates of a step are the bonds of `T^{(n)}` meeting
`Ω_{n+1}`** (Core, `def:step-setting`(i), (ii)), read on the unit lattice of `T^{(n+1)}`
(`Scales.unitBond`): the central bonds of the bonds of `𝖼(𝒪)` are among them
(`centralBondAt_mem_bondsMeeting`). -/
theorem fine_stepCoordinateSets {n : ℕ} (hn : n + 1 ≤ S.k) :
    (D.stepCoordinateSets n hn).fine =
      (S.bondsMeeting n (by omega) (D.Ω (n + 1))).map (S.unitBond n hn).toEmbedding := by
  refine Finset.union_eq_left.2 fun b hb ↦ ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
  rw [← Scales.unitBond_centralBondAt (hn := hn)]
  exact Finset.mem_map_of_mem _ (D.centralBondAt_mem_bondsMeeting hn hc)

/-- **A bond of the unit lattice of `T^{(n+1)}` is a fine bond of the sets of the coordinates of a
step iff, as a bond of `T^{(n)}` (`Scales.unitBond`), it meets `Ω_{n+1}`.** -/
theorem mem_fine_stepCoordinateSets_iff {n : ℕ} (hn : n + 1 ≤ S.k)
    {b : Fin 4 × Site (S.L * S.cellNum (n + 1))} :
    b ∈ (D.stepCoordinateSets n hn).fine ↔
      (S.unitBond n hn).symm b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := by
  rw [fine_stepCoordinateSets, Finset.mem_map_equiv]

/-- **A bond of `T^{(n)}`, read on the unit lattice of `T^{(n+1)}`, is a fine bond of the sets of
the coordinates of a step iff it meets `Ω_{n+1}`.** -/
theorem unitBond_mem_fine_stepCoordinateSets_iff {n : ℕ} (hn : n + 1 ≤ S.k)
    {b : Fin 4 × Site (S.cellNum n)} :
    S.unitBond n hn b ∈ (D.stepCoordinateSets n hn).fine ↔
      b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := by
  rw [mem_fine_stepCoordinateSets_iff, Equiv.symm_apply_apply]

/-- **The fine bonds of the sets of the coordinates of a step are upstream's `𝖻(𝒪)`** (Core,
`def:step-setting`(i)): a bond of upstream's `T^{(n)}`, read on the unit lattice of `T^{(n+1)}`
along `nn_n = L · cellNum (n + 1)`, is a fine bond of `stepCoordinateSets n hn` iff it lies in
`𝖻(𝒪)` of `D.toSeqDom`. -/
theorem cast_mem_fine_stepCoordinateSets_iff {n : ℕ} (hn : n + 1 ≤ S.k)
    (b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)) :
    (b.1, b.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) ∈ (D.stepCoordinateSets n hn).fine ↔
      b ∈ bO D.toSeqDom n := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨x, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn (by omega : n ≤ S.k)) x
  refine Iff.trans ?_ (D.cast_mem_bO_iff (by omega) (μ, x)).symm
  rw [mem_fine_stepCoordinateSets_iff]
  simp only [Scales.unitBond, Equiv.coe_fn_symm_mk, Site.cast_cast]
  rfl

/-- **The transported fine bonds of the sets of the coordinates of a step are upstream's `𝖻(𝒪)`**
(Core, `def:step-setting`(i)): the fine bonds of the sets of `UnitFormData.ofSeqDom` of a step
(`stepData_cast`), at the bonds of upstream's `T^{(n)}` read along `nn_n = L · nn_{n+1}`, are
`𝖻(𝒪)` of `D.toSeqDom`; with `mem_coarse_cast_stepCoordinateSets`, the transported sets are
upstream's `𝖼(𝒪)` and `𝖻(𝒪)`. -/
theorem mem_fine_cast_stepCoordinateSets {n : ℕ} (hn : n + 1 ≤ S.k)
    (b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)) :
    (b.1, b.2.cast (D.toSeqDom.nn_eq_L_mul hn)) ∈
        ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)).fine ↔
      b ∈ bO D.toSeqDom n := by
  rw [CoordinateSets.mem_fine_cast, Site.cast_cast]
  exact D.cast_mem_fine_stepCoordinateSets_iff hn b

/-! ### The data of the form of a step -/

variable (r : ℝ) {n : ℕ} (hn : n + 1 ≤ S.k) (U : Config N S.size) (J : Form1 N S.size)

/-- **The data of the form of a step are upstream's data of the step** (Core, `def:unit-form`):
transported to upstream's lattice of the level `n + 1` (`cellNum = nn`), our data of the step at the
pair `(U, J)` are `UnitFormData.ofSeqDom` of `D.toSeqDom` at the pair read on the fine lattice of
the old sequence, with the transported sets of the coordinates (whose coarse bonds are upstream's
`𝖼(𝒪)`, `mem_coarse_cast_stepCoordinateSets`). -/
theorem stepData_cast :
    (D.stepData r n hn U J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn) =
      UnitFormData.ofSeqDom D.toSeqDom n (hn) r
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
      unitForm hG (UnitFormData.ofSeqDom D.toSeqDom n (hn) r
          (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)
          ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
        (Form1.cast h B) (Form1.cast h B') := by
  rw [← D.stepData_cast, unitForm_cast]

variable {D r hn U J} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
  {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}

/-- **Our form of a step is the symmetrisation of upstream's `unitBil`** (Core, `eq:unit-form`), on
the forms of upstream's `T^{(n)}` supported on `𝖻(𝒪)`, read on the unit lattice of `T^{(n+1)}`
(`nn_toSeqDom_eq_L_mul_cellNum`), at a coordinate setting `σ` of the data
(`CoordSetting.IsUnitFormSetting`), if the operators `(Q G_1 Q^*)^{-1} - 𝖺` and `H_1` of the pair
of the step are those of upstream's pair of the torus (`hblock`, `hH1`; at a pair whose averages
agree with the holomorphic ones, `PairConcrete.Data.AgreesWithHolomorphic.blockOperator_torus`,
`H1_torus`). -/
theorem unitForm_stepData_cast_eq_unitBil
    (hblock : blockOperator hG (oldSeq D.toSeqDom n) (D.stepData r n hn U J).pair =
      blockOperator hG (oldSeq D.toSeqDom n) (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hH1 : H1 (oldSeq D.toSeqDom n) hG (D.stepData r n hn U J).pair =
      H1 (oldSeq D.toSeqDom n) hG (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hσ : σ.IsUnitFormSetting (hn) r (U.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U J) (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
          (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) := by
  rw [D.unitForm_stepData r hn U J hG
    (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)), Form1.cast_cast, Form1.cast_cast]
  exact unitForm_ofSeqDom hG hblock hH1 hσ hX hX'

/-- **`eq:unit-form`: our form of a step is upstream's on the diagonal**, on the forms supported on
`𝖻(𝒪)`, under the hypotheses of `unitForm_stepData_cast_eq_unitBil`. -/
theorem unitForm_stepData_cast_eq_unitForm
    (hblock : blockOperator hG (oldSeq D.toSeqDom n) (D.stepData r n hn U J).pair =
      blockOperator hG (oldSeq D.toSeqDom n) (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hH1 : H1 (oldSeq D.toSeqDom n) hG (D.stepData r n hn U J).pair =
      H1 (oldSeq D.toSeqDom n) hG (WalkLocal.retainedFunctionalData Set.univ
        (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)))
    (hσ : σ.IsUnitFormSetting (hn) r (U.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) :
    unitForm hG (D.stepData r n hn U J) (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
      RetainedUnit.unitForm hG D.toSeqDom n Set.univ (U.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X := by
  rw [D.unitForm_stepData r hn U J hG
    (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)), Form1.cast_cast]
  exact unitForm_ofSeqDom_self hG hblock hH1 hσ hX

omit [NeZero N] in
variable (D) in
/-- **A function on the fine bonds of a step, as a form, is a form of upstream's `T^{(n)}`
vanishing off `𝖻(𝒪)`** (Core, `def:step-setting`(i), `def:unit-form`): for a function `B` on the
fine bonds of `stepCoordinateSets n hn` with values in `𝔤`, the form `lieForm B` of the unit
lattice of `T^{(n+1)}` is a form `X` of upstream's `T^{(n)}` vanishing off `𝖻(𝒪)`, read along
`nn_n = L · cellNum (n + 1)` (`cast_mem_fine_stepCoordinateSets_iff`).  The identifications of our
form and our `Q̃` with upstream's at such `X` (`unitForm_stepData_cast_eq_unitBil`,
`unitQ_stepData_cast_eq_Qt`) so apply to `lieForm B`. -/
theorem exists_lieForm_fine_stepCoordinateSets_eq_cast
    (B : (D.stepCoordinateSets n hn).fine → GaugeGroup.LieSpace hG) :
    ∃ X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
      (∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) ∧
      lieForm hG _ B = Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X := by
  refine ⟨Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm (lieForm hG _ B), fun b hb ↦ ?_,
    by rw [Form1.cast_cast]; rfl⟩
  rw [← Site.cast_symm_cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) b.2, Form1.cast_apply_cast]
  exact lieForm_apply_of_notMem B ((D.cast_mem_fine_stepCoordinateSets_iff hn b).not.2 hb)

omit [NeZero N] in
variable (D r J) in
/-- **Our `Q̃` of a step is upstream's `σ.Qt`** (Core, `def:unit-average`(i), `def:unit-form`): if
`σ` is a coordinate setting of the data of the step at `(U, 𝐉)` (`CoordSetting.IsUnitFormSetting`),
then at every bond `c` of `𝖼(𝒪)` (`(stepCoordinateSets n hn).coarse`), `(Q̃ X)(c)` of the average
`V^{(n)}` of the data, at a form `X` of upstream's `T^{(n)}` read on the unit lattice of
`T^{(n+1)}`, is upstream's `σ.Qt X` at `c` read on upstream's lattice of the level `n + 1`
(`CoordSetting.IsUnitFormSetting.unitQ_config_apply_eq_Qt`). -/
theorem unitQ_stepData_cast_eq_Qt
    (hσ : σ.IsUnitFormSetting hn r (U.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n))
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hc : c ∈ (D.stepCoordinateSets n hn).coarse) :
    unitQ r S.L (D.stepData r n hn U J).config
        (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) c.1 c.2 =
      σ.Qt X (c.1, c.2.cast (D.cellNum_eq_nn hn)) := by
  have hcσ : (c.1, c.2.cast (D.cellNum_eq_nn hn)) ∈ σ.cset := by
    rw [hσ.cset_eq, CoordinateSets.mem_coarse_cast, Site.cast_symm_cast]
    exact hc
  have h := hσ.unitQ_config_apply_eq_Qt (Form1.cast (D.size_eq_N0_oldSeq n) J) X hcσ
  rw [← D.stepData_cast,
    UnitFormData.config_cast _ _ _ (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)),
    ← Form1.cast_cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)
      (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)),
    unitQ_cast_apply_cast D.toSeqDom_L.symm] at h
  exact h

omit [NeZero N] in
variable (D) in
/-- **Our bonds `𝖻^*(𝒪) ∩ Λ^{(n)}_b` are upstream's `bStarOL`** (Core, `def:step-setting`(ii),
`def:unit-form`(iii)): a bond `b` of the unit lattice of `T^{(n+1)}`, read on upstream's lattice
`T^{(n)}` of `D.toSeqDom` along `L · cellNum (n + 1) = nn_n`, lies in upstream's set `bStarOL` of
the bonds of `𝖻^*(𝒪) = 𝖻(𝒪) \ {b₀(c) | c ∈ 𝖼(𝒪)}` with both ends in the image of a set `Λ` of fine
sites iff it lies in our set `Scales.unitStarBondsIn` of `Λ`.  Neither side involves a coordinate
setting. -/
theorem cast_mem_bStarOL_iff (hn : n + 1 ≤ S.k) (Λ : Finset (Site S.size))
    (b : Fin 4 × Site (S.L * S.cellNum (n + 1))) :
    (b.1, b.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm) ∈
        bStarOL D.toSeqDom n (S.emb '' (Λ : Set (Site S.size))) ↔
      b ∈ S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ := by
  classical
  obtain ⟨⟨μ, y⟩, rfl⟩ := (S.unitBond n hn).surjective b
  have hy : (S.unitBond n hn (μ, y)).2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm =
      y.cast (D.cellNum_eq_nn (by omega)) := by
    simp only [Scales.unitBond_apply, Site.cast_cast]
  -- the ends in `Λ`
  have hΛ : ∀ z : Site (S.cellNum n),
      levelPoint D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))) ∈
          S.emb '' (Λ : Set (Site S.size)) ↔ (S.cells n (by omega)).centre z ∈ Λ := fun z ↦ by
    rw [D.levelPoint_cast]
    exact S.emb_injective.mem_set_image
  -- the central bonds
  have hcen : (μ, y.cast (D.cellNum_eq_nn (by omega))) ∉
      centralBond D.toSeqDom n '' cO D.toSeqDom n ↔
      ∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.centralBondAt n hn c ≠ (μ, y) := by
    refine ⟨fun hn' c hc' he ↦ hn' ⟨(c.1, c.2.cast (D.cellNum_eq_nn hn)),
      (D.cast_mem_cO_iff hn c).2 hc', ?_⟩, fun H ⟨c, hcO, he⟩ ↦ ?_⟩
    · rw [← D.cast_centralBondAt hn, he]
    · obtain ⟨c, rfl⟩ := (Site.bondCastEquiv (D.cellNum_eq_nn hn)).surjective c
      refine H c ((D.cast_mem_cO_iff hn c).1 hcO) ?_
      have he' := (D.cast_centralBondAt hn c).trans he
      have h1 : (S.centralBondAt n hn c).1 = μ := congrArg Prod.fst he'
      have h2 : (S.centralBondAt n hn c).2 = y := Site.cast_injective _ (congrArg Prod.snd he')
      exact Prod.ext h1 h2
  rw [Scales.mem_unitStarBondsIn, hy, Scales.mem_stepStarBonds, Scales.mem_bondsWithin, bStarOL,
    Finset.mem_filter, ← hcen]
  simp only [Finset.mem_univ, true_and, bStarO, Set.mem_sdiff,
    Scales.unitBond_apply, D.cast_mem_bO_iff (by omega : n ≤ S.k) (μ, y), ← Site.cast_add_unit]
  exact and_congr Iff.rfl (and_congr (hΛ y) (hΛ _))

omit [NeZero N] in
variable (D) in
/-- **Upstream's `𝖻^*(Λ)` at a setting of the step is our `𝖻^*(Λ)`** (Core, `def:step-setting`(ii),
`def:unit-form`(iii)): at a coordinate setting `σ` with the coarse bonds `𝖼(𝒪)` and the fine bonds
`𝖻(𝒪)` (as the setting of the step, `CoordSetting.IsStepAt`), upstream's set `bStarLUnit` of the
bonds of `𝖻'^* = 𝖻(𝒪) \ {b₀(c) | c ∈ 𝖼(𝒪)}` with both ends in the image of a set `Λ` of fine sites
is the set `𝖻^*(𝒪) ∩ Λ^{(n)}_b` of `Scales.unitStarBondsIn`, transported to upstream's unit lattice
along `L · cellNum (n + 1) = L · nn_{n+1}` (`cast_mem_bStarOL_iff`).  The equality `h` of the sizes
always holds (`D.toSeqDom_L`, `D.cellNum_eq_nn`); it is an argument so that the transport can be
named. -/
theorem map_unitStarBondsIn_eq_bStarLUnit (hn : n + 1 ≤ S.k)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hc : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n)
    (Λ : Finset (Site S.size))
    (h : S.L * S.cellNum (n + 1) =
      D.toSeqDom.L * nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1)) :
    (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ).map (Site.bondCastEquiv h).toEmbedding =
      bStarLUnit D.toSeqDom n hn σ (S.emb '' (Λ : Set (Site S.size))) := by
  ext x
  obtain ⟨b, rfl⟩ := (Site.bondCastEquiv h).surjective x
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, ← D.cast_mem_bStarOL_iff hn Λ]
  refine Iff.trans ?_ mem_bStarLUnit.symm
  rw [RetainedUnit.bStarL_eq_bStarOL (CoordSetting.mem_bStar_iff_mem_bStarO hc hb)]
  simp only [Site.bondCastEquiv_apply, Site.cast_cast]

/-! ### Upstream's indices of the coordinates of `𝖻^*(𝒪) ∩ Λ^{(n)}_b` -/

omit [NeZero N] in
variable (D) in
/-- **Upstream's index of a coordinate of `𝖻^*(𝒪) ∩ Λ^{(n)}_b`**: the coordinate `(b, a)` of the
functions on a set `T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b` of the unit lattice with values in `𝔤`, `a` an index of
upstream's orthonormal basis of `𝔤`, is the index `((b.1, b.2), a)` of upstream's `IdxO`, the bond
transported to upstream's lattice `T^{(n)}` (`cast_mem_bStarOL_iff`).  The set `T` is any set equal
to `Scales.unitStarBondsIn`, so that the sets of the levels can be named. -/
def starIdx (hn : n + 1 ≤ S.k) {Λ : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}
    (hT : T = S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
    (p : (_ : T) × Fin (Module.finrank ℝ (RetainedUnit.HS hG))) :
    IdxO hG D.toSeqDom n (S.emb '' (Λ : Set (Site S.size))) :=
  (⟨(p.1.1.1, p.1.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm),
    (D.cast_mem_bStarOL_iff hn Λ _).2 (hT ▸ p.1.2)⟩, p.2)

omit [NeZero N] in
@[simp]
theorem starIdx_fst_coe (hn : n + 1 ≤ S.k) {Λ : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}
    (hT : T = S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
    (p : (_ : T) × Fin (Module.finrank ℝ (RetainedUnit.HS hG))) :
    ((D.starIdx hG hn hT p).1 : Fin 4 × _) =
      (p.1.1.1, p.1.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm) :=
  rfl

omit [NeZero N] in
@[simp]
theorem starIdx_snd (hn : n + 1 ≤ S.k) {Λ : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}
    (hT : T = S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
    (p : (_ : T) × Fin (Module.finrank ℝ (RetainedUnit.HS hG))) :
    (D.starIdx hG hn hT p).2 = p.2 :=
  rfl

omit [NeZero N] in
/-- Upstream's indices of distinct coordinates are distinct. -/
theorem starIdx_injective (hn : n + 1 ≤ S.k) {Λ : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}
    (hT : T = S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ) :
    Function.Injective (D.starIdx hG hn hT) := by
  rintro ⟨⟨⟨μ, x⟩, hb⟩, a⟩ ⟨⟨⟨μ', x'⟩, hb'⟩, a'⟩ h
  simp only [starIdx, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨⟨rfl, hx⟩, rfl⟩ := h
  obtain rfl := Site.cast_injective _ hx
  rfl

end DomainSeq

end WilsonLoop

end CoreLean
