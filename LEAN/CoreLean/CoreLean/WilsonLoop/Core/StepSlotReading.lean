module

public import CoreLean.WilsonLoop.Core.BoxGradientLower
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.HessianDefectVertexFamily
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily
public import CoreLean.WilsonLoop.Core.SingularFactorTwist
public import CoreLean.WilsonLoop.Core.TowerStepSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwistColumn

/-!
# The readings of a bond field at the bonds near a block

The nonlinear average of one step reads a field `A` on the bonds of the level `i`, for each bond
`(μ, y)` of the level `i + 1`, at the bonds `(ν, L y + w)` with finitely many displacements `w`.
Each reading `A ↦ ((μ, y) ↦ A(ν, L y + w))` commutes with the translations.  Its symbol on the
cells of the top lattice is that of a stencil with one shift at the centres of the blocks, and is
bounded with its derivative in the momentum by a numerical constant, uniformly in the levels.

## Main definitions

* `ZeroCouplingSetting.IsOneLoopLevelBond`: one-loop bounds of the operators between the bond
  fields of two levels.
* `ZeroCouplingSetting.levelSlotReading`: the reading at `(ν, L y + w)`.
* `boxSlotSymbol`, `ZeroCouplingSetting.levelSlotSymbol`: its symbol.

## Main statements

* `isSingularFactor_boxSlotSymbol`: the bounds of the symbol.
* `ZeroCouplingSetting.hasFibreSymbol_levelSlotReading`.
* `ZeroCouplingSetting.isOneLoopLevelBond_levelSlotReading`: the bounds.

## References

* Core `prop:relative-average`(viii).  Supplement `S-sec:symbols` ("Symbols"),
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The symbol on the boxes -/

section Box

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h s s' : ℕ} [NeZero s] {ν : Fin 4} {w : Fin 4 → ℤ}

/-- **The symbol of the reading of a bond field at `(ν, L y + w)`** on the boxes of side `s = L s'`
of the finer level and `s'` of the coarser one: the stencil with the one shift `w` at the centres
of the blocks. -/
def boxSlotSymbol (V : Type*) [AddCommGroup V] [Module ℂ V] (h s s' : ℕ) [NeZero s] (ν : Fin 4)
    (w : Fin 4 → ℤ) : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin s) → V) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin s') → V) :=
  boxStencilSymbol s Prod.fst (fun b ↦ blockCentre h b.2) (fun _ : Unit ↦ w)
    fun _ _ μ ↦ (if μ = ν then 1 else 0 : ℝ) • LinearMap.id

theorem momentumPeriodic_boxSlotSymbol : MomentumPeriodic (boxSlotSymbol V h s s' ν w) :=
  momentumPeriodic_boxStencilSymbol _ _ _ _

open scoped LinearMap.ModuleTopology in
theorem continuous_boxSlotSymbol : Continuous (boxSlotSymbol V h s s' ν w) :=
  continuous_boxStencilSymbol _ _ _ _

/-- The centre of a block as a point of it. -/
private def centrePt (h : ℕ) : BlockPaths.Pts h := fun _ ↦ ⟨h, by omega⟩

private theorem offP_centrePt : BlockPaths.offP h (centrePt h) = 0 :=
  funext fun _ ↦ sub_self _

private theorem slot_row (_ : Fin 4) :
    ∑ _ : Unit, ∑ μ : Fin 4, |(if μ = ν then 1 else 0 : ℝ)| ≤ 1 := by
  simp [apply_ite abs]

private theorem slot_col (μ : Fin 4) :
    ∑ _ : Unit, ∑ _ : Fin 4, |(if μ = ν then 1 else 0 : ℝ)| ≤ 4 := by
  split_ifs <;> simp

private theorem slot_injective : Function.Injective fun r : Unit ↦ (centrePt h, id r) :=
  fun _ _ _ ↦ rfl

private theorem slot_sqrt : √((1 : ℝ) * 4) = 2 := by
  rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

variable [FiniteDimensional ℝ E] (e : RealForm E V)

theorem norm_cellL_boxSlotSymbol_le (hs : s = (2 * h + 1) * s') (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxSlotSymbol V h s s' ν w p)‖ ≤ 2 := by
  have key := norm_cellL_blockStencilSymbol_le (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2)
    (α := fun (_ : Unit) (_ μ : Fin 4) ↦ (if μ = ν then 1 else 0 : ℝ)) (w := fun _ ↦ w) e hs
    Function.injective_id slot_injective zero_le_one slot_row slot_col p
  simp only [offP_centrePt, zero_add, slot_sqrt] at key
  exact key

/-- **The transpose of a reading is bounded in the norm of the supremum**: at most the four bonds of
a site read the same bond.  The bound is that of the columns of the symbol. -/
theorem norm_columnL_phaseTwist_boxSlotSymbol_le [NeZero s'] (hs : s = (2 * h + 1) * s')
    (p : EuclideanSpace ℝ (Fin 4)) :
    ‖PiLp.columnL (phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2)
      (fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2)
        (fun p ↦ e.cellL e (boxSlotSymbol V h s s' ν w p)) p)‖ ≤ 4 := by
  have hc (a : Fin 4 × (Fin 4 → Fin s)) := (sum_norm_boxStencilEntry_block_col (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2)
    (α := fun (_ : Unit) (_ μ : Fin 4) ↦ (if μ = ν then 1 else 0 : ℝ)) (w := fun _ ↦ w) e hs
    Function.injective_id slot_injective a).trans (slot_col a.1)
  have key := norm_columnL_phaseTwist_boxStencilSymbol_le (d := 4) (s := s) (pr := Prod.fst)
    (c := fun _ ↦ (h : ℤ)) (x := fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2)
    (y := fun b ↦ blockCentre h b.2) e e (by norm_num)
    (fun b ↦ boxPosition_eq_blockCentre hs b.2) hc p
  simp only [offP_centrePt, zero_add] at key
  exact key

/-- The derivative of the symbol of a reading, on the periodic parts of the fields, at a
displacement of at most two blocks from the corner of a block. -/
theorem norm_fderiv_phaseTwist_boxSlotSymbol_le [NeZero s'] (hs : s = (2 * h + 1) * s')
    (hw : ∀ μ, |((w μ + h : ℤ) : ℝ)| ≤ 2 * (2 * h + 1 : ℕ)) (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2)
        (fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦
          e.cellL e (boxSlotSymbol V h s s' ν w p)) p u‖ ≤ 8 / s' * ‖u‖ := by
  have key := norm_fderiv_phaseTwist_blockStencilSymbol_le (pr := Prod.fst)
    (pt := fun b : Fin 4 × (Fin 4 → Fin s') ↦ b.2) (ρ := 2)
    (α := fun (_ : Unit) (_ μ : Fin 4) ↦ (if μ = ν then 1 else 0 : ℝ)) (w := fun _ ↦ w) e hs
    Function.injective_id slot_injective zero_le_two (fun _ μ ↦ by
      rw [offP_centrePt, Pi.zero_apply, zero_add]
      exact hw μ) zero_le_one slot_row slot_col p u
  simp only [offP_centrePt, zero_add, slot_sqrt] at key
  exact key.trans_eq (by ring)

/-- **The bounds of the symbol of a reading** at a displacement of at most two blocks from the
corner of a block (Supplement `S-prop:current-terms`(d)): it is a regular factor, with a numerical
constant. -/
theorem isSingularFactor_boxSlotSymbol [NeZero s'] (hs : s = (2 * h + 1) * s')
    (hw : ∀ μ, |((w μ + h : ℤ) : ℝ)| ≤ 2 * (2 * h + 1 : ℕ)) :
    IsSingularFactor 0 40 fun p ↦ e.cellL e (boxSlotSymbol V h s s' ν w p) := by
  have h1 : (1 : ℝ) ≤ s' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hp : MomentumPeriodic fun p ↦ e.cellL e (boxSlotSymbol V h s s' ν w p) := fun ℓ hℓ p ↦ by
    beta_reduce
    rw [momentumPeriodic_boxSlotSymbol ℓ hℓ]
  have key := IsSingularFactor.of_phaseTwist (M := 8) (a := 0)
    (φ := fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2)
    (φ' := fun b : Fin 4 × (Fin 4 → Fin s') ↦ boxPosition s' b.2) hp zero_le_two zero_le_two
    (fun a ↦ norm_boxPosition_le_two a.2) (fun b ↦ norm_boxPosition_le_two b.2)
    (fun q _ ↦ ?_) fun q hq ↦ ?_
  · exact key.mono (by norm_num)
  · rw [neg_zero, Real.rpow_zero, mul_one]
    exact (norm_cellL_boxSlotSymbol_le e hs q).trans (by norm_num)
  · have h0 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    refine (HasFDerivBound.of_forall_norm_le (K := 8) (by norm_num) ?_ fun u ↦
      (norm_fderiv_phaseTwist_boxSlotSymbol_le e hs hw q u).trans ?_).mono ?_
    · exact differentiable_phaseTwist_cellL_boxStencilSymbol _ _ _ q
    · gcongr
      exact div_le_self (by norm_num) h1
    · rw [neg_zero, Real.rpow_zero, mul_one]
      linarith

end Box

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **A family of operators from the bond fields of the level `i` to those of the level `j` with
one-loop bounds** (`IsOneLoopVertexFamily`), in a field of the top lattice, for the translations of
the top lattice. -/
abbrev IsOneLoopLevelBond (n : ℕ) {i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))
    (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.towerBondChart n m i hi)
    (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) i)
    (fun m ↦ P.levelBondRep n m (.id _) j) (fun m _ B ↦ A m B) w κ M

/-- **The reading of a bond field of the level `i` at a bond near the blocks**: the value of
`levelSlotReading n m i ν w A` at the bond `(μ, y)` of the level `i + 1` is `A(ν, L y + w)`. -/
def levelSlotReading (n m i : ℕ) (ν : Fin 4) (w : Fin 4 → ℤ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (i + 1))) :=
  LieSpace.funLeftL2 h𝔤 fun b ↦ (ν, ofs (up (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k i b.2) w)

@[simp]
theorem levelSlotReading_apply (n m i : ℕ) (ν : Fin 4) (w : Fin 4 → ℤ)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)))
    (b : Fin 4 × Site (P.levelSize n m (i + 1))) :
    (P.levelSlotReading n m i ν w A).ofLp b = A.ofLp (ν, ofs (up (P.chainScales n m).blockRadius
      (P.chainScales n m).mT (P.chainScales n m).k i b.2) w) :=
  rfl

/-- **The readings commute with the translations of the top lattice** (Supplement
`S-sec:symbols`, "Cosets"). -/
theorem isIntertwiningMap_levelSlotReading {n m i : ℕ} (hi : i ≤ n) (ν : Fin 4) (w : Fin 4 → ℤ) :
    (P.levelBondRep n m (.id _) i).IsIntertwiningMap (P.levelBondRep n m (.id _) (i + 1))
      (P.levelSlotReading n m i ν w) := by
  refine ⟨fun g A ↦ PiLp.ext fun b ↦ ?_⟩
  have hk : i < (P.chainScales n m).k := by rw [chainScales_k]; omega
  change A.ofLp (ν, P.towerTranslationHom n m i g.toAdd + ofs _ w) =
    A.ofLp (ν, ofs (up _ _ _ _ (P.towerTranslationHom n m (i + 1) g.toAdd + b.2)) w)
  rw [LevelsBridge.up_add _ _ _ _ hk, P.up_towerTranslationHom hi, ofs, ofs, add_assoc]

/-- **The symbol of the reading** on the cells of the levels `i` and `i + 1` (Supplement
`S-sec:symbols`, "Symbols"). -/
def levelSlotSymbol (n i : ℕ) (ν : Fin 4) (w : Fin 4 → ℤ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + 1)))) → 𝔤ᶜ) :=
  haveI := P.neZero_pow (n + 1 - i)
  boxSlotSymbol 𝔤ᶜ ((L - 1) / 2) (L ^ (n + 1 - i)) (L ^ (n + 1 - (i + 1))) ν w p

/-- **The fibres of the reading are `levelSlotSymbol`** (Supplement `S-sec:symbols`,
"Symbols"). -/
theorem hasFibreSymbol_levelSlotReading {n i : ℕ} (hi : i ≤ n) (ν : Fin 4) (w : Fin 4 → ℤ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m i (by omega))
      (fun m ↦ P.towerBondChart n m (i + 1) (by omega))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m i))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (i + 1)))) (P.levelSlotReading n m i ν w))
      (P.levelSlotSymbol n i ν w) := by
  have := P.neZero_pow (n + 1 - i)
  have e (m : ℕ) : (cellForm (Fin 4 × Site (P.levelSize n m i))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (i + 1)))) (P.levelSlotReading n m i ν w) =
      LinearMap.funLeft ℂ 𝔤ᶜ (Prod.map id (up (P.chainScales n m).blockRadius
        (P.chainScales n m).mT (P.chainScales n m).k i)) ∘ₗ
        stencilOp (fun (_ : Unit) μ ↦ (w μ : ZMod (P.levelSize n m i)))
          fun _ (_ : Fin 4) μ ↦ (if μ = ν then 1 else 0 : ℝ) • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ) := by
    rw [levelSlotReading, extendHom_funLeftL2]
    refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
    rw [LinearMap.funLeft_apply, LinearMap.comp_apply, LinearMap.funLeft_apply, stencilOp_apply]
    simp only [ite_smul, one_smul, zero_smul, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single ν (fun μ _ hμ ↦ by rw [ite_eq_right hμ, LinearMap.zero_apply])
      (by simp), ite_eq_left rfl]
    rfl
  simp only [e]
  refine hasFibreSymbol_funLeft_comp_stencilOp (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m i (by omega))
    (o := fun (t : Fin 4 → Fin (L ^ (n + 1 - i))) μ ↦ blockOffset _ (t μ))
    (c₀ := fun _ ↦ -(((L ^ (n + 1 - i) - 1) / 2 : ℕ) : ℤ))
    (fun t μ ↦ by simp [blockOffset, sub_eq_add_neg])
    (fun m ↦ P.towerChart_isAffineIntChart n m i (by omega))
    (c' := fun m ↦ P.towerBondChart n m (i + 1) (by omega)) _ (pr := Prod.fst)
    (y := fun b ↦ blockCentre ((L - 1) / 2) b.2) (fun m b ↦ ?_) (fun _ ↦ w)
    fun _ _ μ ↦ (if μ = ν then 1 else 0 : ℝ) • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ)
  rw [towerBondChart, FundamentalChart.prodSnd_equiv_apply,
    (P.towerChart_isAffineIntChart n m (i + 1) (by omega)).equiv_zero, Prod.map_apply,
    up_intCast (by rw [chainScales_k]; omega),
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  simp only [P.mul_blockOffset_eq hi]
  rfl

/-! ### The bounds -/

section Bounds

variable {n i : ℕ} {ν : Fin 4} {w : Fin 4 → ℤ}

/-- **The bounds of the symbol of a reading** at a displacement of at most two blocks from the
corner of a block (`isSingularFactor_boxSlotSymbol`). -/
theorem isSingularFactor_levelSlotSymbol (hi : i ≤ n)
    (hw : ∀ μ, |((w μ + ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L) :
    IsSingularFactor 0 40 fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.levelSlotSymbol n i ν w p) := by
  have := P.neZero_pow (n + 1 - i)
  have := P.neZero_pow (n + 1 - (i + 1))
  exact isSingularFactor_boxSlotSymbol 𝔤ᵣ (P.pow_sub_eq_mul hi)
    (by simpa only [P.two_mul_half_add_one] using hw)

/-- **The transpose of a reading is bounded in the norm of the supremum** by `4` at the momentum
`0`. -/
theorem norm_columnL_levelSlotSymbol_zero_le (hi : i ≤ n) :
    ‖PiLp.columnL ((𝔤ᵣ).cellL 𝔤ᵣ (P.levelSlotSymbol n i ν w 0))‖ ≤ 4 := by
  have := P.neZero_pow (n + 1 - i)
  have := P.neZero_pow (n + 1 - (i + 1))
  have h := norm_columnL_phaseTwist_boxSlotSymbol_le (V := 𝔤ᶜ) (ν := ν) (w := w) 𝔤ᵣ
    (P.pow_sub_eq_mul hi) 0
  rwa [phaseTwist_apply_zero] at h

/-- **The readings of a bond field near the blocks have one-loop bounds** (Supplement
`S-prop:current-terms`(d)), as constant families, with a numerical constant. -/
theorem isOneLoopLevelBond_levelSlotReading (hi : i ≤ n)
    (hw : ∀ μ, |((w μ + ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L) (κ : ℝ) :
    P.IsOneLoopLevelBond n (hi.trans n.le_succ) (Nat.succ_le_succ hi)
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelSlotReading n m i ν w)) 0 κ 40 := by
  have := P.neZero_pow (n + 1 - i)
  have h0 := HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    (P.hasFibreSymbol_levelSlotReading hi ν w) momentumPeriodic_boxSlotSymbol {0}
    continuous_boxSlotSymbol.continuousOn
  exact ⟨_, IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) i)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) (i + 1))
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelSlotReading n m i ν w))
    (fun _ _ ↦ P.isIntertwiningMap_levelSlotReading hi ν w) h0,
    VertexSymbols.hasOneLoopDegree_const (P.isSingularFactor_levelSlotSymbol hi hw)⟩

end Bounds

end ZeroCouplingSetting

end CoreLean.WilsonLoop
