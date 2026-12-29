module

public import CoreLean.GridQLayer
public import CoreLean.WilsonLoop.Core.BareMapFamilyLinear
public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
public import CoreLean.WilsonLoop.Core.ChainAverageStencil
public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.FineBondBlochFamily
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol

/-!
# Bloch symbols of the average of the old sequence

## Main statements

* `isDecimatedBondLocalStencil_bareLevelLayerAverage` gives one stencil for the
  average on all sufficiently large tori of the chain.
* `exists_isBlochFibreFamilyAlong_smul_bareLevelLayerAverage`: `L^{2j} Q` is a Bloch vertex family
  in the field on the fine lattice, with a given symbol of the composite of the steps at `0`;
  `exists_isBlochFibreFamilyAlong_bareLevelLayerAverage`: so is `Q`.

## Implementation notes

The stencil is the case of the composite averages
(`isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp`), whose rows are those of the layer average
(`levelLayerAverageAt_apply`).
Both the input form and the configuration are read on the fine lattice.
At zero the composite symbol in the units of the levels carries the factor
`L^(-2j)` when read in the original units.

## References

Core `def:operators`(i), `eq:composite-linear-part`, `prop:relative-average-order`(i),
`def:unit-form`. Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages SequenceAverages
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The fine configuration in the pair of Core `def:unit-form` is the original one.
The average of the sequence is read on the unit lattice by the two isometries. -/
theorem levelLayerAverageAt_eq (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    P.levelLayerAverageAt n m j hj U =
      (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
        (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ
      layerAverageL2 (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U := by
  unfold levelLayerAverageAt
  simp only [levelUnitDataAt, levelUnitData_pair, pairData, Config.cast_cast]
  exact congrArg (fun V ↦ _ ∘ₗ layerAverageL2 (P.levelSeq n m j hj) h𝔤
    (Average.InBall P.r) Average.logU V) (Config.cast_rfl U)

/-- The bare average is real analytic at zero on each torus (Core
`prop:relative-average-order`(i), `def:operators`(i)). -/
theorem analyticAt_bareLevelLayerAverage (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  simp only [levelLayerAverageAt_eq]
  let T := (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ LieSpace.projL2 h𝔤 _
  exact (T.toContinuousLinearMap.analyticAt _).comp
    ((analyticFamilyAt_expField h𝔤 1 0).analyticAt_qseq (S := P.levelSeq n m j hj)
      (by rw [expField_zero, GField.toConfig_one]) P.isLogRadius.pos (LieSpace.valForm1L2 h𝔤 _ f))

/-- **A row of the old-sequence average** (Core `def:operators`(i),
`eq:composite-linear-part`). The layer bond at the cell offset `d` reads the
composite average at that offset from the corresponding centre of the tower. -/
theorem levelLayerAverageAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelLayerAverageAt n m j hj U f).ofLp ((P.levelBondChart n m j hj).equiv (a, d)) =
      LieSpace.proj h𝔤
        (Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU U j (LieSpace.valForm1L2 h𝔤 _ f) d.1
            (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i))) := by
  have h := P.levelLayerAverageAt_eq hj U
  unfold layerAverageL2 at h
  rw [h, (P.isFull_levelSeq n m j hj).Qseq_eq
    (Average.InBall P.r) Average.logU U,
    P.levelBondChart_eq_map_towerBondChart n m j hj]
  rw [levelUnitForm1L2, LieSpace.castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm]
  let e := (P.isFull_levelSeq n m j hj).lbondEquiv
  let c := Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
  let t := (P.towerBondChart n m j (hj.trans n.le_succ)).equiv (a, d)
  let B := Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
    (Average.InBall P.r) Average.logU U j (LieSpace.valForm1L2 h𝔤 _ f)
  change LieSpace.proj h𝔤 (Function.uncurry B (e (e.symm (c.symm (c t))))) = _
  rw [c.symm_apply_apply, e.apply_symm_apply t]
  simp only [t, towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
    towerChart_equiv_apply, Site.cast_intCast]
  rfl

/-- **One stencil for the old-sequence average** (Core `def:operators`(i),
`prop:relative-average-order`(i), Supplement `S-sec:symbols`). The reference torus
`m'` contains the fine box of each row without overlap. The cell side bound on both
tori ensures the single-step boxes used in `GridMaps.Qcomp_agree` fit at every step.  It is the
case of the stencil of the composite averages (`isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp`). -/
theorem isDecimatedBondLocalStencil_bareLevelLayerAverage (hj : j ≤ n)
    (hm : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m).cellNum (n + 1))
    (hm' : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m').cellNum (n + 1))
    (hc : 2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)) <
      (P.chainScales n m').cellNum (n + 1)) :
    IsDecimatedBondLocalStencil (P.towerBondChart n m 0 (Nat.zero_le _))
      (P.levelBondChart n m j hj) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerBondChart n m' 0 (Nat.zero_le _))
        (P.levelBondChart n m' j hj)
        (bareMapFamily h𝔤 (P.levelLayerAverageAt n m' j hj)))
      (bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) :=
  P.isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp (hj.trans n.le_succ) hm hm' hc _ _
    (A := bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj))
    (A' := bareMapFamily h𝔤 (P.levelLayerAverageAt n m' j hj))
    (fun _ _ _ _ ↦ P.levelLayerAverageAt_apply hj _ _ _ _)
    (fun _ _ _ _ ↦ P.levelLayerAverageAt_apply hj _ _ _ _)

/-- At the trivial field the layer average is the composite of the level steps
in the original units, read through the fixed unit-lattice equivalence
(Core `def:operators`(i), `eq:composite-linear-part`). -/
theorem levelLayerAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelLayerAverageAt n m j hj 1 =
      ((L : ℝ) ^ (2 * j))⁻¹ • ((P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap ∘ₗ
        seqComp (P.chainLevelStep n m 1) j) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Qseq_one h𝔤
    (inN := Average.InBall P.r) Average.logU_one
  rw [P.levelStep_levelSeq_one n m j hj] at h
  rw [P.levelLayerAverageAt_eq hj]
  have he := congrArg (fun Q ↦ (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ Q) h
  rw [LinearMap.comp_smul] at he
  refine he.trans ?_
  refine congrArg (_ • ·) (LinearMap.ext fun f ↦ ?_)
  exact congrArg (P.levelUnitForm1L2 n m j hj).symm
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).apply_symm_apply _)

/-- **The fibre symbol of the average at the trivial configuration** (Supplement
`S-sec:symbols`), in the units of the levels: `L^{2j} Q(1)`, read on the unit lattice, has the
symbol of the composite of the steps.  The output relabelling cancels the transport of the output
chart. -/
theorem hasFibreSymbol_smul_levelLayerAverageAt_one {n j : ℕ} (hj : j ≤ n)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) q) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj 1)) q := by
  filter_upwards [hq] with m hm k
  rw [← hm, P.levelBondChart_eq_map_towerBondChart n m j hj, levelLayerAverageAt_one, smul_smul,
    mul_inv_cancel₀ (P.L_pow_pos _).ne', one_smul,
    RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m j)))]
  simp only [levelUnitForm1L2, LieSpace.castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm,
    RealForm.piLp_extendHom_piLpCongrLeft]
  refine LinearMap.ext fun f ↦ ?_
  rw [blochFibre_apply, blochFibre_apply, blochRestrict_map]
  simp only [LinearMap.comp_apply, Equiv.symm_symm]
  congr 1
  funext x
  simp only [LinearMap.funLeft_apply]
  exact congrArg _ ((Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm_apply_apply x)

/-- **The Bloch vertex family of `L^{2j} Q`**, the average in the units of the levels (Core
`def:operators`(i), Supplement `S-eq:vertex-symbols`), for a given continuous periodic symbol `g` of
the composite of the steps, which is the symbol at `0`.  For fixed step and level one reference
torus works for every sufficiently large torus in the chain. -/
theorem exists_isBlochFibreFamilyAlong_smul_bareLevelLayerAverage (hj : j ≤ n)
    {g : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) g)
    (hc : Continuous g) (hp : MomentumPeriodic g) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = g ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj)) s := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hlarge := hK.eventually_gt_atTop (2 * (7 * ((L - 1) / 2) + 2))
  obtain ⟨m', hm', hR⟩ := (hlarge.and (hK.eventually_gt_atTop
    (2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1))))).exists
  refine P.exists_isBlochFibreFamilyAlong_bareMapFamily_of_reference (m' := m')
    (hlarge.mono fun m hm ↦ ?_) (fun m ↦ ?_) (P.hasFibreSymbol_smul_levelLayerAverageAt_one hj hg)
      hc hp
  · simp only [bareMapFamily_smul]
    exact (P.isDecimatedBondLocalStencil_bareLevelLayerAverage hj hm hm' hR).const_smul_reference
      _ _ ((L : ℝ) ^ (2 * j)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  · rw [bareMapFamily_smul]
    exact (P.analyticAt_bareLevelLayerAverage n m j hj).contDiffAt.const_smul ((L : ℝ) ^ (2 * j))

/-- **The Bloch vertex family of the average of the old sequence** (Core
`def:operators`(i), Supplement `S-eq:vertex-symbols`), in the original units: `L^{-2j}` times that
of `exists_isBlochFibreFamilyAlong_smul_bareLevelLayerAverage`. -/
theorem exists_isBlochFibreFamilyAlong_bareLevelLayerAverage (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) s := by
  obtain ⟨_, hg, hc, hp, -⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j (hj.trans n.le_succ)
  obtain ⟨_, -, h⟩ := P.exists_isBlochFibreFamilyAlong_smul_bareLevelLayerAverage hj hg hc hp
  have h' := h.const_smul ((L : ℝ) ^ (2 * j))⁻¹
  simp only [bareMapFamily_smul, Pi.smul_apply, inv_smul_smul₀ (P.L_pow_pos _).ne'] at h'
  exact ⟨_, h'⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
