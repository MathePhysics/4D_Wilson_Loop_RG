module

public import CoreLean.WilsonLoop.Core.LevelBlochPlainSetting
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm

/-!
# The covariance of the plain constraint

Core `prop:relative-average`(iv), third identity: the linear part `Q^{pl}(V)` of the plain average
after the covariant derivative is the covariant derivative of the block lattice at the average
`M(V)` after the restriction to the centres, `Q^{pl}(V) D_V λ = D_{M(V)} (λ|_{T^{(j+1)}})`
(upstream's `RelativeAverage.Qpl_D`).  This file reads it on the unit lattice and on the levels of
the chain, where it gives the covariance `M D̄_j = L² D̄_{j+1} P'` of the plain setting of the step
`j + 1` (Supplement `S-prop:current-terms`(b)), and on the Bloch blocks.

## Main statements

* `unitQ_D0L`: `Q̃(V) D_{a, V} λ = D_{a L, M(V)} (λ ∘ L·)` at a bond whose loops lie strictly inside
  the ball of radius `r ≤ 1`.
* `UnitFormData.unitConstraintL2_covariantDerivative`: the same for the constraint `L Q̃` of the
  data of a unit lattice on the `ℓ²` forms, on the torus.
* `UnitFormData.ofLp_unitConstraintL2_apply_of_fine_eq_univ`: on the torus the constraint `L Q̃`
  reads the whole form.
* `ZeroCouplingSetting.levelCoarseForm1L2_symm_chainLevelGaugeAction_succ`: `D̄_{j+1}` read on the
  block lattice of the level `j` is the covariant derivative at the block average of `V^{(j)}`.
* `ZeroCouplingSetting.levelPlainStep_comp_chainLevelGaugeAction`: **`M D̄_j = L² D̄_{j+1} P'`**.
* `ZeroCouplingSetting.levelBlochPlainStep_comp_levelBlochGaugeAction`: the same on the blocks.

## References

* Core `prop:relative-average`(iv), `def:unit-average`(i), `def:average`.
* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Finset Function Representation
open CoreLean.MultiscaleAverages CoreLean.SequenceOperators

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-! ### The unit lattice -/

section Unit

variable {r : ℝ} {L m : ℕ} [NeZero m] [NeZero (L * m)]

/-- **`Q̃(V) D_V λ = D_{M(V)} (λ|_{T^{(j+1)}})` at a bond** (Core `prop:relative-average`(iv), third
identity, on the unit lattice): at a bond `(μ, y)` whose loops lie strictly inside the ball of
radius `r ≤ 1`, for odd `L`, the linear part `Q̃(V)` of the plain average after the covariant
derivative of spacing `a` is the covariant derivative of spacing `a L` at the block average `M(V)`
of `λ` read at the centres `L y` (`RelativeAverage.Qpl_D`, `unitQ_apply_eq_Qpl`). -/
theorem unitQ_D0L (hL : Odd L) (hr : r ≤ 1) {V : Config N (L * m)} {μ : Fin 4} {y : Site m}
    (hV : V.AvgLoopsLtAt r L μ y) (a : ℂ) (lam : Form0 N (L * m)) :
    unitQ r L V (D0L a V lam) μ y =
      D0L (a * L) (V.blockAverage r L) (lam ∘ scaleSite L) μ y := by
  rw [unitQ_apply_eq_Qpl hL hV, D0L_eq_smul_Dfine, map_smul,
    RelativeAverage.Qpl_D (hV.loopsGood hL hr), D0L_eq_smul_Dfine,
    Nat.two_mul_div_two_add_one_of_odd hL, ← Config.blockAverage_eq_avgM hL hV.avgLoopsAt]
  simp only [RelativeAverage.Dfine, Pi.smul_apply, smul_smul, comp_apply, scaleSite_add_unit,
    RelativeAverage.cPlus, mul_inv, Nat.two_mul_div_two_add_one_of_odd hL]

variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero m] in
variable {hG} in
/-- **The constraint on the torus reads the whole form** (Core `def:unit-average`(i)): where `𝖻'`
is all the bonds of the unit lattice, the value of `L Q̃ B` at a bond `c` of `𝖼'` is the projection
onto `𝔤` of `L Q̃` at the form `B` (`lieForm_apply_of_mem`). -/
theorem UnitFormData.ofLp_unitConstraintL2_apply_of_fine_eq_univ
    {d : UnitFormData N L m} (hf : d.sets.fine = univ) (B : LieSpace.L2 hG (Fin 4 × Site (L * m)))
    (c : d.sets.coarse) :
    (d.unitConstraintL2 hG B).ofLp c = LieSpace.proj hG (((L : ℂ) • unitQ d.r L d.config)
      (LieSpace.valForm1L2 hG _ B) c.1.1 c.1.2) := by
  have hB : lieForm hG d.sets.fine (fun b ↦ B.ofLp b.1) = LieSpace.valForm1L2 hG _ B := by
    funext μ x
    rw [lieForm_apply_of_mem _ (hf ▸ mem_univ (μ, x))]
    rfl
  rw [UnitFormData.ofLp_unitConstraintL2_apply, unitConstraint_apply, hB]

variable {hG} in
/-- **`L Q̃ D_{a, V} = L D_{a L, M(V)} P'`** on the `ℓ²` forms of the unit lattice (Core
`prop:relative-average`(iv), third identity): for data on the torus (`𝖻'` all the bonds of the
unit lattice) whose average has its values in `G` and the loops of all its bonds strictly inside
the ball of radius `r ≤ 1`, the constraint after the covariant derivative of real spacing `a` is
`L` times the covariant derivative of spacing `a L` of the block lattice at the block average
`M(V)`, read on the bonds of `𝖼'`, of the restriction of the gauge parameter to the centres
(`unitQ_D0L`). -/
theorem UnitFormData.unitConstraintL2_covariantDerivative {d : UnitFormData N L m} (hL : Odd L)
    (hr : d.r ≤ 1) (hf : d.sets.fine = univ) (hV : d.config.AvgLoopsLtIn d.r L)
    (hGV : LatticeKappa.IsGField G d.config) (a : ℝ) (ω : LieSpace.L2 hG (Site (L * m))) :
    d.unitConstraintL2 hG (covariantDerivative hG (a : ℂ) d.config ω) =
      (L : ℝ) • LieSpace.funLeftL2 hG ((↑) : d.sets.coarse → Fin 4 × Site m)
        (covariantDerivative hG ((a * L : ℝ) : ℂ) (d.config.blockAverage d.r L)
          (LieSpace.funLeftL2 hG (scaleSite L) ω)) := by
  refine PiLp.ext fun c ↦ ?_
  rw [UnitFormData.ofLp_unitConstraintL2_apply_of_fine_eq_univ hf, covariantDerivative,
    LieSpace.compressForm01L2, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars,
    LieSpace.valForm1L2_projForm1L2_of_mem (D0L_mem_lie hG hGV a (LieSpace.valL2_apply_mem ω)),
    smul_apply, Pi.smul_apply, Pi.smul_apply, unitQ_D0L hL hr (hV c.1.1 c.1.2),
    show ((L : ℂ) • _ : Matrix (Fin N) (Fin N) ℂ) = (L : ℝ) • _ from
      (Nat.cast_smul_eq_nsmul ℂ _ _).trans (Nat.cast_smul_eq_nsmul ℝ _ _).symm, map_smul,
    PiLp.smul_apply, Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

end Unit

/-- **The block average reads a transported configuration only through the sizes**: the block
average at `L'` of `X` read on the lattice with `L' q'` sites per side is that at `L = L'` of `X`
read on the lattice with `L q` sites per side, transported along `q = q'`. -/
theorem Config.blockAverage_cast_eq_cast {r : ℝ} {L L' p q q' : ℕ} [NeZero (L * q)]
    [NeZero (L' * q')] (X : Config N p) (e : p = L' * q') (e' : p = L * q) (hL : L = L')
    (hq : q = q') : (X.cast e).blockAverage r L' = ((X.cast e').blockAverage r L).cast hq := by
  subst hL hq
  rfl

/-! ### The levels of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- **The coordinates `𝖻'` of a step are all the bonds of its unit lattice**
(`fine_torusUnitData`). -/
theorem fine_levelSets : (P.levelSets n m j hj).fine = univ :=
  fine_torusUnitData G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj) 1

/-- **The relabelling `e` of the bonds `𝖼(𝕋)` is the transport of the forms of the block lattice**
(`coarse_levelSets`): on the restriction to `𝖼(𝕋)` of a `1`-form of the block lattice, `e` is
`levelCoarseForm1L2`. -/
theorem levelCoarseBondsEquiv_funLeftL2
    (X : LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)))) :
    P.levelCoarseBondsEquiv n m j hj
        (LieSpace.funLeftL2 _ ((↑) : (P.levelSets n m j hj).coarse → _) X) =
      P.levelCoarseForm1L2 n m j hj X := by
  rw [levelCoarseBondsEquiv, LinearIsometryEquiv.trans_apply]
  exact congrArg _ (PiLp.ext fun _ ↦ rfl)

/-- **The averaged configuration of the level `j + 1` is the block average of `V^{(j)}`** (Core
`def:average`, `def:unit-form`: `M^{j+1}(U) = M(M^j(U))`), read on the block lattice of the
level `j` (`Mcfg_inBall`, `levelUnitData_config`). -/
theorem Mpow_succ_eq_cast_blockAverage (U : Config N (P.chainScales n m).size) :
    Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) (j + 1) =
      ((P.levelUnitData n m j hj U).config.blockAverage P.r (P.chainScales n m).L).cast
        (P.levelSize_eq_cellNum (Nat.succ_le_succ hj)).symm := by
  rw [Mpow, Mcfg_inBall (by have := P.le_chainScales_k m (Nat.succ_le_succ hj); omega),
    levelUnitData_config]
  exact Config.blockAverage_cast_eq_cast (L := (P.chainScales n m).L)
    (q := (P.chainScales n m).cellNum (j + 1)) _ _ _
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one _

/-- **The coarse gauge action of the level `j + 1` is the covariant derivative of the block lattice
of the level `j`** (Supplement `S-sec:symbols`, "The operators"; Core `def:differences`):
`D̄_{j+1} ω`, read on the block lattice of the level `j`, is the covariant derivative at the block
average `M(V^{(j)})` of the configuration of the data of the level `j`, at the spacing `L^{j+1}`,
of `ω` read on the block lattice (`Mpow_succ_eq_cast_blockAverage`, `covariantDerivative_cast`). -/
theorem levelCoarseForm1L2_symm_chainLevelGaugeAction_succ (U : Config N (P.chainScales n m).size)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (j + 1)))) :
    (P.levelCoarseForm1L2 n m j hj).symm (P.chainLevelGaugeAction n m U (j + 1) ω) =
      covariantDerivative G.lieInput_of_compactSpace ((L : ℂ) ^ (j + 1))
        ((P.levelUnitData n m j hj U).config.blockAverage P.r (P.chainScales n m).L)
        ((P.levelCoarseL2 n m j hj).symm ω) := by
  have hL : ((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) = L :=
    congrArg Nat.cast (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  rw [chainLevelGaugeAction, levelGaugeAction, hL, P.Mpow_succ_eq_cast_blockAverage n m j hj U,
    covariantDerivative_cast, LinearEquiv.arrowCongr_apply]
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    levelCoarseL2, levelCoarseForm1L2, LinearIsometryEquiv.symm_apply_apply]

variable {P n m j hj} in
/-- **The plain constraint is covariant: `M D̄_j = L² D̄_{j+1} P'`** (Core
`prop:relative-average`(iv), third identity, `Q^{pl} D λ = D̄ (λ|_{T^{(j+1)}})`; Supplement
`S-prop:current-terms`(b)): at a configuration whose configuration `V^{(j)}` of the level has its
values in `G` and the loops of all its bonds strictly inside the ball of radius `r`, the plain
constraint `M = L Q^{pl}` of the step `j + 1` after the coarse gauge action of the level `j` is `L²`
times the coarse gauge action of the level `j + 1` after the restriction `P'` to the sites of
`T^{(j+1)}` (`UnitFormData.unitConstraintL2_covariantDerivative`,
`levelCoarseForm1L2_symm_chainLevelGaugeAction_succ`).  The factor `L²` is that of the
normalisation `L² Q` of the steps of the levels (`levelPlainStep`). -/
theorem levelPlainStep_comp_chainLevelGaugeAction {U : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hGV : LatticeKappa.IsGField G (P.levelUnitData n m j hj U).config) :
    P.levelPlainStep n m j hj U ∘ₗ P.chainLevelGaugeAction n m U j =
      ((L : ℝ) ^ 2 • P.chainLevelGaugeAction n m U (j + 1)) ∘ₗ P.levelRestriction n m j hj := by
  refine LinearMap.ext fun ω ↦ ?_
  have hP : (P.levelCoarseL2 n m j hj).symm (P.levelRestriction n m j hj ω) =
      LieSpace.funLeftL2 _ (scaleSite (P.chainScales n m).L) ((P.levelUnitL2 n m j hj).symm ω) :=
    LinearIsometryEquiv.symm_apply_apply _ _
  have hC : P.chainLevelGaugeAction n m U (j + 1) (P.levelRestriction n m j hj ω) =
      P.levelCoarseForm1L2 n m j hj (covariantDerivative G.lieInput_of_compactSpace
        ((L : ℂ) ^ (j + 1))
        ((P.levelUnitData n m j hj U).config.blockAverage P.r (P.chainScales n m).L)
        (LieSpace.funLeftL2 _ (scaleSite (P.chainScales n m).L)
          ((P.levelUnitL2 n m j hj).symm ω))) := by
    rw [← hP, ← levelCoarseForm1L2_symm_chainLevelGaugeAction_succ,
      LinearIsometryEquiv.apply_symm_apply]
  have hD := P.levelUnitForm1L2_symm_chainLevelGaugeAction n m j hj U ω
  rw [show (L : ℂ) ^ j = ((L ^ j : ℝ) : ℂ) by push_cast; rfl] at hD
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, hC]
  change (L : ℝ) • P.levelCoarseBondsEquiv n m j hj ((P.levelUnitData n m j hj U).unitConstraintL2
    _ ((P.levelUnitForm1L2 n m j hj).symm (P.chainLevelGaugeAction n m U j ω))) = _
  rw [hD, UnitFormData.unitConstraintL2_covariantDerivative (P.chainScales n m).odd_L
    P.isLogRadius.lt_one.le (P.fine_levelSets n m j hj) hV hGV]
  erw [LinearIsometryEquiv.map_smul, levelCoarseBondsEquiv_funLeftL2]
  have e1 : (L : ℝ) * ((P.chainScales n m).L : ℝ) = (L : ℝ) ^ 2 := by
    rw [sq]
    rfl
  have e2 : (((L : ℝ) ^ j * (P.chainScales n m).L : ℝ) : ℂ) = (L : ℂ) ^ (j + 1) := by
    push_cast
    rw [pow_succ]
    rfl
  rw [smul_smul, e1, e2]
  rfl

variable {P n m j hj} in
/-- **The plain constraint is covariant on the blocks: `M_O D̄_{j,O} = L² D̄_{j+1,O} P'_O`**
(Core `prop:relative-average`(iv), third identity; Supplement `S-prop:current-terms`(b), on the
blocks of `S-sec:symbols`, "Cosets"): at a configuration invariant under the translations `T_p` of
the kernel of `ψ₀`, with the conditions of `levelPlainStep_comp_chainLevelGaugeAction`, on every
block.  `D̄_j` and `P'` commute with `T_p` (`isKerIntertwining_chainLevelGaugeAction`,
`isKerIntertwining_levelRestriction`), so that the blocks of the composites are the composites of
the blocks. -/
theorem levelBlochPlainStep_comp_levelBlochGaugeAction
    {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {U : Config N (P.chainScales n m).size} (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hGV : LatticeKappa.IsGField G (P.levelUnitData n m j hj U).config)
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochPlainStep n m j hj ψ₀ O U ∘ₗ
        P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U j O =
      ((L : ℝ) ^ 2 • P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U (j + 1) O) ∘ₗ
        P.levelBlochRestriction n m j hj ψ₀ O := by
  have hD : (siteTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.chainLevelGaugeAction n m U j) :=
    P.isKerIntertwining_chainLevelGaugeAction (θ := AddMonoidHom.id _) hU (by omega)
  rw [← hD.blochBlockMap_comp, levelPlainStep_comp_chainLevelGaugeAction hV hGV,
    (P.isKerIntertwining_levelRestriction n m j hj ψ₀).blochBlockMap_comp, blochBlockMap_smul]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
