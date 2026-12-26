module

public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyInverse
public import CoreLean.WilsonLoop.Core.LevelCurrentTermOne
public import CoreLean.WilsonLoop.Core.LevelDelta2Bounds
public import CoreLean.WilsonLoop.Core.UnitSecondOrderOne

/-!
# The current term of the form of a step is a one-loop vertex family

The current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩` of Core `eq:unit-form` at `U = 1`, in the current
`c = L^{2(n+1)} Q̄_{n+1}ᵀ B` of a field `B` of the top lattice.  By `Hᵀ c = L^{4j} c_j`, with `c_j`
the current of the level `j`, and since `h` lifts the fields to the central bonds, on which
`c_j` is `c_{j+1}`, the operator is `L^{3(j-n)}` times the pairing of the bilinear map of the
coefficients of `C̃^{(2)}` with the current of the level `j + 1`.

## Main definitions

* `ZeroCouplingSetting.levelUnitSecond`: `C̃^{(2)}` between the levels.
* `ZeroCouplingSetting.IsOneLoopFineBond`: one-loop families of operators on the forms of the unit
  lattice of a level.

## Main statements

* `ZeroCouplingSetting.levelCurrentField_central`: the currents of two levels at a central bond.
* `ZeroCouplingSetting.inner_unitSecondOrderL2_one_levelCurrentField`: the pairing of `h C̃^{(2)}`
  with the current of the level.
* `ZeroCouplingSetting.isOneLoopFineBond_levelCurrentTermOne`: the bounds.

## References

* Core `def:unit-average`(i), (ii), `eq:unit-form`.  Supplement `S-prop:current-terms`(b), (d),
  `S-eq:current-leg`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-- The pairing with a function carried by one point. -/
theorem _root_.PiLp.inner_toLp_single_right {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : PiLp 2 fun _ : ι ↦ E) (i : ι) (x : E) :
    ⟪f, WithLp.toLp 2 (Pi.single i x)⟫ = ⟪f.ofLp i, x⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

namespace ZeroCouplingSetting

open LatticePaths MultiscaleAverages
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The currents at the central bonds -/

/-- The bond of `T^{(j)}` between the block of `y` and the next one in the direction `μ`, on the
axis of the blocks. -/
def levelCentralBond (n m j : ℕ) (b : Fin 4 × Site (P.levelSize n m (j + 1))) :
    Fin 4 × Site (P.levelSize n m j) :=
  (b.1, ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j b.2)
    (Pi.single b.1 ((P.chainScales n m).blockRadius : ℤ)))

/-- **One step of the averages on a field carried by a central bond** (Core
`prop:relative-average`(v)). -/
theorem chainLevelStep_one_single_levelCentralBond (m : ℕ) (hj : j ≤ n)
    (b : Fin 4 × Site (P.levelSize n m (j + 1))) (X : LieSpace G.lieInput_of_compactSpace) :
    P.chainLevelStep n m 1 j (WithLp.toLp 2 (Pi.single (P.levelCentralBond n m j b) X)) =
      ((L : ℝ) ^ 2)⁻¹ • WithLp.toLp 2 (Pi.single b X) := by
  have hv {s : ℕ} (a : Fin 4 × Site s) :
      LieSpace.valForm1L2 h𝔤 _ (WithLp.toLp 2 (Pi.single a X)) = Form1.single a X.val := by
    funext ν x
    rw [LieSpace.valForm1L2_apply, Form1.single_apply]
    refine (congrArg LieSpace.val (Pi.single_apply a X (ν, x))).trans ?_
    rw [apply_ite LieSpace.val, map_zero]
  have hr : 2 * (P.chainScales n m).blockRadius + 1 = L :=
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  have hf : P.levelCentralBond n m j b = (b.1, faceSite (P.chainScales n m).blockRadius
      (P.chainScales n m).mT (P.chainScales n m).k j b.1 b.2 fun _ ↦
        ⟨(P.chainScales n m).blockRadius, by omega⟩) := by
    refine Prod.ext rfl (congrArg (ofs _) (funext fun σ ↦ ?_))
    by_cases hσ : σ = b.1
    · subst hσ
      simp
    · simp [hσ, BlockPaths.offP]
  refine Function.LeftInverse.injective (g := LieSpace.projForm1L2 h𝔤 (P.levelSize n m (j + 1)))
    LieSpace.projForm1L2_valForm1L2 ?_
  rw [P.valForm1L2_chainLevelStep_one m (hj.trans n.le_succ), map_smul, hv, hv, hf]
  have h := sq_smul_Qstep_one_single_faceSite (N := N) (h := (P.chainScales n m).blockRadius)
    (m := (P.chainScales n m).mT) (k := (P.chainScales n m).k) (j := j)
    (by rw [chainScales_k]; omega) b.1 b.2 (fun _ ↦
        ⟨(P.chainScales n m).blockRadius, by omega⟩) X.val
  rw [congrArg (Nat.cast (R := ℂ)) hr] at h
  refine h.trans ?_
  rw [← Complex.coe_smul]
  push_cast
  rfl

/-- **The current of a level at a central bond is the current of the next level** (Supplement
`S-eq:current-leg`). -/
theorem levelCurrentField_central (m : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) (b : Fin 4 × Site (P.levelSize n m (j + 1))) :
    P.levelCurrentField n m (hj.trans n.le_succ) B (P.levelCentralBond n m j b) =
      P.levelCurrentField n m (Nat.succ_le_succ hj) B b := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  refine ext_inner_right ℝ fun X ↦ ?_
  have h := P.adjoint_chainLevelStep_levelCurrentField m (Nat.succ_le_succ hj) B
  have h1 := congrArg (fun Y ↦ ⟪Y, WithLp.toLp 2 (Pi.single (P.levelCentralBond n m j b) X)⟫) h
  simp only [LinearMap.adjoint_inner_left, real_inner_smul_left] at h1
  rw [P.chainLevelStep_one_single_levelCentralBond m hj, real_inner_smul_right,
    PiLp.inner_toLp_single_right, PiLp.inner_toLp_single_right] at h1
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hL)) h1).symm

/-! ### The second-order part between the levels -/

/-- **The second-order part `C̃^{(2)}` of the average of the unit lattice of the level `j`** at
`V = 1` (Core `def:unit-average`(i)), from the forms of `T^{(j)}` to those of `T^{(j+1)}`. -/
def levelUnitSecond (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  P.levelSlotBilinear Prod.fst
    (fun s ↦ AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2)
    (unitLogSecond h𝔤 ((L - 1) / 2)) n m j

/-- **The forms of the unit lattice of a level near a block**: at the displacement `v` from the
centre `L y` of a block they are the forms of `T^{(j)}`. -/
theorem levelUnitForm1L2_apply_ofs_up (m : ℕ) (hj : j ≤ n)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (ν : Fin 4) (y : Site (P.levelSize n m (j + 1))) (v : Fin 4 → ℤ) :
    (P.levelUnitForm1L2 n m j hj A).ofLp (ν, ofs (up (P.chainScales n m).blockRadius
        (P.chainScales n m).mT (P.chainScales n m).k j y) v) =
      A.ofLp (ν, ofs (scaleSite (P.chainScales n m).L (y.cast
        (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)) v) := by
  have hs := (P.levelSize_eq_L_mul_cellNum n m j hj)
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  rw [levelUnitForm1L2, LieSpace.castForm1L2_apply]
  refine congrArg A.ofLp ((Equiv.symm_apply_eq _).2 (Prod.ext rfl ?_))
  rw [Site.bondCastEquiv_apply, Site.cast_ofs, up_eq_cast_scaleSite
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one (by rw [chainScales_k]; omega)
    ((congrArg ((P.chainScales n m).L * ·) hc).trans hs.symm), scaleSite_cast, Site.cast_cast]

/-- The central bond of a block of the unit lattice of a level, as a displacement from the centre
of the block. -/
theorem unitCentralBond_bondCastEquiv (m : ℕ) (hj : j ≤ n)
    (b : Fin 4 × Site (P.levelSize n m (j + 1))) :
    unitCentralBond (P.chainScales n m).L (Site.bondCastEquiv
        (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm b) =
      (b.1, ofs (scaleSite (P.chainScales n m).L (b.2.cast
        (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm))
          (Pi.single b.1 ((P.chainScales n m).blockRadius : ℤ))) := by
  have hh : (P.chainScales n m).blockRadius = (P.chainScales n m).L / 2 := by
    have := P.odd_L
    rw [Scales.blockRadius, chainScales_L]
    grind
  have h := unitCentralBond_snd_add_nsmul (L := (P.chainScales n m).L) (Site.bondCastEquiv
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm b) 0
  rw [zero_smul, add_zero, add_zero, ← hh] at h
  exact Prod.ext rfl h

/-- **The pairing of `h C̃^{(2)}` with a form of the level** (Core `def:unit-average`(i), (ii),
`eq:unit-form`): `L³` times the pairing of `C̃^{(2)}` with the values at the central bonds. -/
theorem inner_unitSecondOrderL2_one_levelUnitForm1L2_symm (m : ℕ) (hj : j ≤ n)
    (B B' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    ⟪unitSecondOrderL2 P.r (P.chainScales n m).L 1 h𝔤 B B', (P.levelUnitForm1L2 n m j hj).symm X⟫ =
      (L : ℝ) ^ 3 * ∑ b, ⟪(P.levelUnitSecond n m j (P.levelUnitForm1L2 n m j hj B)
        (P.levelUnitForm1L2 n m j hj B')).ofLp b, X.ofLp (P.levelCentralBond n m j b)⟫ := by
  have hc : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  have hm : 2 ≤ (P.chainScales n m).cellNum (j + 1) :=
    Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj))
  have hh : (P.chainScales n m).blockRadius = (P.chainScales n m).L / 2 := by
    have := P.odd_L
    rw [Scales.blockRadius, chainScales_L]
    grind
  rw [inner_unitSecondOrderL2_one h𝔤 P.isLogRadius.pos (P.chainScales n m).odd_L hm]
  refine congrArg ((L : ℝ) ^ 3 * ·) (((Site.bondCastEquiv hc).sum_comp _).symm.trans ?_)
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [P.unitCentralBond_bondCastEquiv m hj, ← P.levelUnitForm1L2_apply_ofs_up m hj,
    LinearIsometryEquiv.apply_symm_apply,
    proj_unitC2Bilin_one_apply h𝔤 P.isLogRadius.pos (P.chainScales n m).odd_L hh]
  refine congrArg (fun Y ↦ ⟪Y, X.ofLp (P.levelCentralBond n m j b)⟫) ?_
  exact congrArg₂ (fun X Y ↦ unitLogSecond h𝔤 ((L - 1) / 2) b.1 X Y)
    (funext fun s ↦ (P.levelUnitForm1L2_apply_ofs_up m hj B _ _ _).symm)
    (funext fun s ↦ (P.levelUnitForm1L2_apply_ofs_up m hj B' _ _ _).symm)

/-- **The pairing of `h C̃^{(2)}` with the current of the level `j` is that of `C̃^{(2)}` with the
current of the level `j + 1`** (Supplement `S-eq:current-leg`, `S-prop:current-terms`(d)). -/
theorem inner_unitSecondOrderL2_one_levelCurrentField (m : ℕ) (hj : j ≤ n)
    (B B' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    ⟪unitSecondOrderL2 P.r (P.chainScales n m).L 1 h𝔤 B B', (P.levelUnitForm1L2 n m j hj).symm
        (WithLp.toLp 2 (P.levelCurrentField n m (hj.trans n.le_succ) b))⟫ =
      (L : ℝ) ^ 3 * ⟪P.levelUnitSecond n m j (P.levelUnitForm1L2 n m j hj B)
        (P.levelUnitForm1L2 n m j hj B'),
          WithLp.toLp 2 (P.levelCurrentField n m (Nat.succ_le_succ hj) b)⟫ := by
  rw [P.inner_unitSecondOrderL2_one_levelUnitForm1L2_symm m hj, PiLp.inner_apply]
  simp only [P.levelCurrentField_central m hj]

/-! ### The bounds -/

/-- **A family of operators on the forms of the unit lattice of the level `j` with one-loop bounds**
(`IsOneLoopVertexFamily`), in a field of the top lattice, for the translations of the top
lattice. -/
abbrev IsOneLoopFineBond (n j : ℕ) (hj : j ≤ n)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ P.levelFineBondRep n m j) (fun m _ B ↦ A m B) w κ M

/-- The reading of the forms of `T^{(j)}` on the unit lattice of the level has one-loop bounds, as a
constant family. -/
theorem isOneLoopVertexFamily_levelUnitForm1L2_symm (hj : j ≤ n) (κ : ℝ) :
    IsOneLoopVertexFamily atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) j)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ (_ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace) ↦ LinearMap.toContinuousLinearMap
        (P.levelUnitForm1L2 n m j hj).symm.toLinearMap) 0 κ 1 := by
  have h0 := HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    (P.hasFibreSymbol_levelUnitForm1L2_symm hj) (fun _ _ _ ↦ rfl) {0} continuousOn_const
  have hu := IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) j)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap
      (P.levelUnitForm1L2 n m j hj).symm.toLinearMap)
    (fun _ _ ↦ P.isIntertwiningMap_levelUnitForm1L2_symm hj) h0
  exact ⟨_, hu, VertexSymbols.hasOneLoopDegree_const (isSingularFactor_cellL_id 𝔤ᵣ)⟩

/-- The reading of the forms of the unit lattice of the level on `T^{(j)}` has one-loop bounds, as a
constant family. -/
theorem isOneLoopVertexFamily_levelUnitForm1L2 (hj : j ≤ n) (κ : ℝ) :
    IsOneLoopVertexFamily atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelFineBondRep n m j) (fun m ↦ P.levelBondRep n m (.id _) j)
      (fun m _ (_ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace) ↦ LinearMap.toContinuousLinearMap
        (P.levelUnitForm1L2 n m j hj).toLinearMap) 0 κ 1 :=
  (P.isOneLoopVertexFamily_levelUnitForm1L2_symm hj κ).adjoint.congr fun m _ _ ↦
    LinearIsometryEquiv.adjoint_eq_symm (P.levelUnitForm1L2 n m j hj).symm

/-- **The current term of the form of a step has one-loop bounds** (Supplement
`S-prop:current-terms`(d)), of the degree `0` and the cost `0` of an insertion, with a constant
which depends on `G` and `L` only. -/
theorem isOneLoopFineBond_levelCurrentTermOne (hj : j ≤ n) :
    P.IsOneLoopFineBond n j hj (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelCurrentTermOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 0
      (6 * 1 * (6 * slotPairingConst (unitLogSecond h𝔤 ((L - 1) / 2)) * 1)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
  have hL : (0 : ℝ) < L := by linarith
  have hu := P.isOneLoopVertexFamily_levelUnitForm1L2_symm hj 0
  have hC := (P.isOneLoopLevelBond_pairingOperator_levelSlotBilinear Prod.fst
    (fun s ↦ AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2)
    (unitLogSecond h𝔤 ((L - 1) / 2)) hj P.abs_rep_add_le).adjoint
  have h := (hu.comp (hC.comp hu.adjoint le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).const_smul ((L : ℝ) ^ (3 * j) * ((L : ℝ) ^ (3 * n))⁻¹)
  refine (h.congr fun m _ B ↦ ?_).mono ?_
  · refine ContinuousLinearMap.ext fun A ↦ ext_inner_right ℝ fun A' ↦ ?_
    let u := P.levelUnitForm1L2 n m j hj
    have huu (X : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :
        ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap u.symm.toLinearMap) X = u X :=
      ext_inner_right ℝ fun Y ↦ (ContinuousLinearMap.adjoint_inner_left _ _ _).trans
        (u.inner_map_eq_flip X Y).symm
    have haj : (P.chainScales n m).spacing j = (L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹ := by
      rw [Scales.spacing, chainScales_L, chainScales_k, zpow_sub₀ hL.ne', zpow_natCast,
        zpow_natCast, div_eq_mul_inv]
    refine Eq.trans ?_ (P.inner_levelCurrentTermOne hj _ A A').symm
    rw [← LinearMap.adjoint_inner_right, P.adjoint_levelMinimiserOne_currentAverageField m hj,
      real_inner_smul_right, P.inner_unitSecondOrderL2_one_levelCurrentField m hj, smul_apply,
      real_inner_smul_left, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, huu, ContinuousLinearMap.comp_apply, huu,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
      LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left, real_inner_comm,
      ← mul_assoc, ← mul_assoc, haj, chainScales_spacing_zero]
    refine congrArg₂ (· * ·) ?_ rfl
    field_simp
    ring
  · have hK := slotPairingConst_nonneg (unitLogSecond (G := G) h𝔤 ((L - 1) / 2))
    rw [abs_of_pos (by positivity), ← div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).2 (pow_le_pow_right₀ hL1 (by omega)))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
