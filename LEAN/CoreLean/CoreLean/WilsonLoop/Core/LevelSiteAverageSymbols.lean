module

public import CoreLean.WilsonLoop.Core.BareMapFamilyLinear
public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.FineBondBlochFamily
public import CoreLean.WilsonLoop.Core.GridSiteAverage
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne

/-!
# The site average of the old sequence in the fine field

## Main definitions

* `ZeroCouplingSetting.levelSiteAverageAt` reads the real compression of `Q'` (`Qpseq`) on the sites
  of the level `j`.

## Main statements

* `ZeroCouplingSetting.isDecimatedBondLocalStencil_bareLevelSiteAverage`: `Q'` in the fine field
  is a stencil with the coefficients of a single reference torus (`GridMaps.Qpcomp_agree`,
  `Core/ChainReferenceStencil.lean`).
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_smul_bareLevelSiteAverage`: `L^{2j} Q'` is a
  Bloch vertex family in the fine field, with a given symbol of the composite of the coarse gauge
  averages at `0`.

## References

Core `eq:block-average`, `def:operators`(i), (ii).
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages SequenceAverages SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- **The real compression of the average `Q'` of the old sequence of the level `j`** (Core
`def:operators`(i)).  The sequence is full, so the points of its layers are the lattice `T^{(j)}` of
the level `j`, on which `bptL2` reads the values. -/
def levelSiteAverageAt (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →ₗ[ℝ] LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) :=
  ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ
    LieSpace.compressL2 h𝔤 ((Qpseq (P.levelSeq n m j hj)
      (Average.InBall P.r) Average.logU U).restrictScalars ℝ)

/-- **`Q'(1) = L^{-2j} P̃_{j-1}(1) ⋯ P̃_0(1)`** on the lattice of the level `j`: the composite of
the coarse gauge averages of the levels, which is the average in the pinned Laplacian
`levelDeltaPOne` (Core `eq:block-average`, `def:operators`(i), (ii)). -/
theorem levelSiteAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelSiteAverageAt n m j hj 1 =
      ((L : ℝ) ^ (2 * j))⁻¹ • seqComp (P.chainLevelGaugeAverage n m 1) j := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Qpseq_one h𝔤
    (inN := Average.InBall P.r) Average.logU_one
  rw [P.levelGaugeAverage_levelSeq_one n m j hj] at h
  refine (congrArg (((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ ·) h).trans ?_
  rw [LinearMap.comp_smul]
  refine congrArg (_ • ·) (LinearMap.ext fun f ↦ ?_)
  exact ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).apply_symm_apply _

/-- `L^{2j} Q'(1)` is the composite of the coarse gauge averages (`levelSiteAverageAt_one`). -/
theorem smul_levelSiteAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    (L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj 1 =
      seqComp (P.chainLevelGaugeAverage n m 1) j := by
  rw [levelSiteAverageAt_one,
    smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))]

/-- The bare site average is analytic at zero on each torus (Core `eq:block-average`). -/
theorem analyticAt_bareLevelSiteAverage (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily h𝔤 (P.levelSiteAverageAt n m j hj)) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  let T := ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ LieSpace.projL2 h𝔤 _
  exact (T.toContinuousLinearMap.analyticAt _).comp
    ((analyticFamilyAt_expField h𝔤 1 0).analyticAt_qpseq (S := P.levelSeq n m j hj)
      (by rw [expField_zero, GField.toConfig_one]) P.isLogRadius.pos (LieSpace.valL2 h𝔤 _ f))

/-- A row of `Q'` reads the composite at its offset from the centre of the cell
(Core `eq:block-average`, Supplement `S-sec:symbols`). -/
theorem levelSiteAverageAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (d : Fin 4 → Fin (L ^ (n + 1 - j))) :
    (P.levelSiteAverageAt n m j hj U f).ofLp
      ((P.towerChart n m j (hj.trans n.le_succ)).equiv (a, d)) =
      LieSpace.proj h𝔤
        (Qpcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU U j (LieSpace.valL2 h𝔤 _ f)
            (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d i))) := by
  rw [levelSiteAverageAt, (P.isFull_levelSeq n m j hj).Qpseq_eq
    (Average.InBall P.r) Average.logU U]
  let e := (P.isFull_levelSeq n m j hj).bptEquiv
  let t := (P.towerChart n m j (hj.trans n.le_succ)).equiv (a, d)
  let B := Qpcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
    (Average.InBall P.r) Average.logU U j (LieSpace.valL2 h𝔤 _ f)
  change LieSpace.proj h𝔤 (B (e (e.symm t))) = _
  rw [e.apply_symm_apply t]
  simp only [t, towerChart_equiv_apply, Site.cast_intCast]
  rfl

/-- At fixed level `j` a box on one reference torus `m'` suffices for the
site average on every torus `m`. The only size condition is on the reference
cell count (Core `eq:block-average`, Supplement `S-sec:symbols`). -/
theorem isDecimatedBondLocalStencil_bareLevelSiteAverage (hj : j ≤ n)
    (hc : 2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)) <
      (P.chainScales n m').cellNum (n + 1)) :
    IsDecimatedBondLocalStencil (P.towerChart n m 0 (Nat.zero_le _))
      (P.towerChart n m j (hj.trans n.le_succ)) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerChart n m' 0 (Nat.zero_le _))
        (P.towerChart n m' j (hj.trans n.le_succ))
        (bareMapFamily h𝔤 (P.levelSiteAverageAt n m' j hj)))
      (bareMapFamily h𝔤 (P.levelSiteAverageAt n m j hj)) := by
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  have ht := hj.trans n.le_succ
  have hf : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j)) < P.levelSize n m' 0 := by
    have := P.cellNum_le_levelSize (m := m') (Nat.zero_le (n + 1))
    omega
  have hQ := Qpcomp_agree (P.chainScales n m).blockRadius
    (Average.InBall P.r) Average.logU (expField h𝔤 1 b).toConfig
    (expField h𝔤 1 fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
      b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))).toConfig
    (LieSpace.valL2 h𝔤 _ f) (LieSpace.valL2 h𝔤 _ g) j
    (P.le_chainScales_k m ht) (P.le_chainScales_k m' ht)
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j 0) (L ^ (n + 1 - j))
  rw [P.upN_towerTranslationHom ht] at hQ
  erw [P.upN_towerTranslationHom (m := m') ht] at hQ
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelSiteAverageAt_apply]
  refine congrArg (LieSpace.proj _) (hQ (P.agreeOn_expField_reference hf b a)
    (fun v hv ↦ congrArg LieSpace.val
      (P.towerChart_reference_agree (Nat.zero_le _) hc hg hv)) _ ?_).symm
  intro i
  rw [Int.abs_eq_natAbs]
  have := natAbs_blockOffset_le P.odd_L.pow (d i)
  omega

/-- **The Bloch vertex family of `L^{2j} Q'`**, the average in the units of the levels (Core
`def:operators`(i), Supplement `S-eq:vertex-symbols`), for a given continuous periodic symbol `g` of
the composite of the coarse gauge averages, which is the symbol at `0`. -/
theorem exists_isBlochFibreFamilyAlong_smul_bareLevelSiteAverage (hj : j ≤ n)
    {g : EuclideanSpace ℝ (Fin 4) → ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) g)
    (hc : Continuous g) (hp : MomentumPeriodic g) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = g ∧
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j)
        (fun m _ ↦ bareMapFamily h𝔤 ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj)) s := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  obtain ⟨m', hm'⟩ := ((P.tendsto_chainScales_cellNum n (n + 1)).eventually_gt_atTop
    (2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)))).exists
  refine P.exists_isBlochFibreFamilyAlong_bareMapFamily_of_reference (m' := m')
    (.of_forall fun m ↦ ?_) (fun m ↦ ?_) ?_ hc hp
  · simp only [bareMapFamily_smul]
    exact (P.isDecimatedBondLocalStencil_bareLevelSiteAverage hj hm').const_smul_reference _ _
      ((L : ℝ) ^ (2 * j)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  · rw [bareMapFamily_smul]
    exact (P.analyticAt_bareLevelSiteAverage n m j hj).contDiffAt.const_smul ((L : ℝ) ^ (2 * j))
  · simpa only [Pi.smul_apply, smul_levelSiteAverageAt_one] using hg

end CoreLean.WilsonLoop.ZeroCouplingSetting
