module

public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.LevelStepOperatorBounds
public import CoreLean.WilsonLoop.Core.StepSlotReading

/-!
# Local linear maps between two levels at `U = 1`

The averages, the gauge-fixing map and the map `C` of the star bonds at the trivial configuration
are given by one linear formula for all the levels and all the tori (Core
`prop:relative-average`(viii), "One function for all scales"): the value at a bond `(μ, y)` of the
level `i + 1` is `g_μ` of the values of the form of the level `i` at the bonds `(ν, L y + w)`, for
the integer offsets `w` of a box.  Such a map is a finite sum of readings of the form near the
blocks, each followed by a linear map of the values.  Its symbol is a regular factor with a
constant which depends on the formula only.

## Main definitions and statements

* `ZeroCouplingSetting.levelBondMap`, `isOneLoopLevelBond_levelBondMap`: a linear map of the values
  which depends on the direction of the bond, and its bounds.
* `ZeroCouplingSetting.levelSlotLinear`: the map with the formula `g`.
* `ZeroCouplingSetting.isOneLoopLevelBond_levelSlotLinear`: its bounds, as a constant family.

## References

* Core `prop:relative-average`(viii).  Supplement `S-sec:symbols` ("Symbols"),
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Linear maps of the values -/

section Values

attribute [local instance] AddAction.prodSnd

variable {H D Y E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V) (e' : RealForm E' V')

/-- The complex extension of a linear map of the values at every point. -/
theorem _root_.RealForm.piLp_extendHom_piMap (a : Y → E →ₗ[ℝ] E') :
    (RealForm.piLp (fun _ : Y ↦ e) 2).extendHom (RealForm.piLp (fun _ : Y ↦ e') 2)
        ((LinearMap.piMap a).withLpMap 2) = LinearMap.piMap fun y ↦ e.extendHom e' (a y) :=
  (RealForm.eq_extendHom_of_incl _ _ fun f ↦ funext fun y ↦ e.extendHom_incl e' (a y) (f y)).symm

/-- **The fibres of a linear map of the values** which depends on the position in the cell only are
that map on the cell. -/
theorem blochFibre_piMap [AddCommGroup H] [AddAction H Y] (c : FundamentalChart H D Y)
    (χ : AddChar H ℂ) (a : D → V →ₗ[ℂ] V') :
    blochFibre c c χ (LinearMap.piMap fun y ↦ a (c.equiv.symm y).2) = LinearMap.piMap a := by
  refine LinearMap.ext fun v ↦ funext fun d ↦ ?_
  rw [blochFibre_apply, blochRestrict_apply]
  simp

variable [FiniteDimensional ℝ E] [Fintype D]

/-- The norm of a linear map of the values at every point of a finite set. -/
theorem norm_cellL_piMap_le {a : D → V →ₗ[ℂ] V'} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ d, ‖e.valueL e' (a d)‖ ≤ M) : ‖e.cellL e' (LinearMap.piMap a)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [← mul_pow]
  gcongr
  exact ((e.valueL e' (a d)).le_opNorm (f d)).trans (by gcongr; exact ha d)

/-- A linear map of the values is a regular factor. -/
theorem isSingularFactor_cellL_piMap {a : D → V →ₗ[ℂ] V'} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ d, ‖e.valueL e' (a d)‖ ≤ M) :
    IsSingularFactor (ι := Fin 4) 0 M fun _ ↦ e.cellL e' (LinearMap.piMap a) := by
  refine IsRegularFactor.isSingularFactor ⟨fun _ _ _ ↦ rfl, fun _ ↦ differentiableAt_const _,
    fun _ ↦ norm_cellL_piMap_le e e' hM ha, fun q ↦ ?_⟩
  rw [fderiv_const_apply, norm_zero]
  exact hM

end Values

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **A linear map of the values of a bond field** which depends on the direction of the bond. -/
def levelBondMap (n m j : ℕ) (a : Fin 4 → Module.End ℝ (LieSpace G.lieInput_of_compactSpace)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  (LinearMap.piMap fun b : Fin 4 × Site (P.levelSize n m j) ↦ a b.1).withLpMap 2

@[simp]
theorem levelBondMap_apply (n m j : ℕ)
    (a : Fin 4 → Module.End ℝ (LieSpace G.lieInput_of_compactSpace))
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))
    (b : Fin 4 × Site (P.levelSize n m j)) :
    (P.levelBondMap n m j a A).ofLp b = a b.1 (A.ofLp b) :=
  rfl

/-- **The bounds of a linear map of the values** (Supplement `S-prop:current-terms`(d)), as a
constant family. -/
theorem isOneLoopLevelBond_levelBondMap (hj : j ≤ n + 1)
    {a : Fin 4 → Module.End ℝ (LieSpace G.lieInput_of_compactSpace)} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ μ, ‖(LieSpace.realForm G.lieInput_of_compactSpace).valueL
      (LieSpace.realForm G.lieInput_of_compactSpace)
      ((LieSpace.realForm G.lieInput_of_compactSpace).extend (a μ))‖ ≤ M) (κ : ℝ) :
    P.IsOneLoopLevelBond n hj hj (fun m _ ↦ LinearMap.toContinuousLinearMap
      (P.levelBondMap n m j a)) 0 κ M := by
  have h : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (P.levelBondMap n m j a))
      fun _ ↦ LinearMap.piMap fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦
        (𝔤ᵣ).extend (a d.1) := by
    refine .of_forall fun m q ↦ ?_
    beta_reduce
    rw [levelBondMap, RealForm.piLp_extendHom_piMap]
    exact (blochFibre_piMap (P.towerBondChart n m j hj) _ fun d ↦ (𝔤ᵣ).extend (a d.1))
  exact P.isOneLoopLevelBond_const hj hj (fun m ↦ ⟨fun g A ↦ rfl⟩) h (fun _ _ _ ↦ rfl)
    continuous_const (isSingularFactor_cellL_piMap 𝔤ᵣ 𝔤ᵣ hM fun d ↦ ha d.1) κ

/-! ### One formula for the values near the blocks -/

/-- **The local map with the formula `g`** (Core `prop:relative-average`(viii)): its value at the
bond `(μ, y)` of the level `i + 1` is `g_μ` of the values `A(ν, L y + w)` at the integer
offsets. -/
def levelSlotLinear (g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace) (n m i : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (i + 1))) :=
  LinearMap.withLpMap 2 <| LinearMap.pi fun b ↦ g b.1 ∘ₗ
    LinearMap.funLeft ℝ _ fun s ↦ (s.1, ofs (up (P.chainScales n m).blockRadius
      (P.chainScales n m).mT (P.chainScales n m).k i b.2) s.2)

variable {g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
    LieSpace G.lieInput_of_compactSpace}

@[simp]
theorem levelSlotLinear_apply (n m i : ℕ)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)))
    (b : Fin 4 × Site (P.levelSize n m (i + 1))) :
    (P.levelSlotLinear g n m i A).ofLp b = g b.1 fun s ↦ A.ofLp (s.1,
      ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k i b.2)
        s.2) :=
  rfl

/-- The coefficient of a formula at an offset of the box `[-R, R]⁴`, read on the torus of side
`2R + 1`. -/
def slotCoeff (g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      LieSpace G.lieInput_of_compactSpace) (R : ℕ) (s : Site (2 * R + 1) × Fin 4) (μ : Fin 4) :
    Module.End ℝ (LieSpace G.lieInput_of_compactSpace) :=
  g μ ∘ₗ LinearMap.single ℝ (fun _ : Fin 4 × (Fin 4 → ℤ) ↦ LieSpace G.lieInput_of_compactSpace)
    (s.2, ZMod.piValMinAbs s.1)

/-- **A local map is a sum of readings**, each followed by a linear map of the values. -/
theorem levelSlotLinear_eq_sum {R : ℕ} (hg : ∀ μ, DependsOn (g μ) (offsetBox (Fin 4) R))
    (n m i : ℕ) : P.levelSlotLinear g n m i = ∑ s : Site (2 * R + 1) × Fin 4,
      P.levelBondMap n m (i + 1) (slotCoeff g R s) ∘ₗ
        P.levelSlotReading n m i s.2 (ZMod.piValMinAbs s.1) := by
  refine LinearMap.ext fun A ↦ PiLp.ext fun b ↦ ?_
  rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type,
    levelSlotLinear_apply]
  simp only [LinearMap.comp_apply, levelBondMap_apply, levelSlotReading_apply, slotCoeff,
    ← map_sum, LinearMap.single_apply]
  exact hg _ fun s hs ↦ (sum_sum_single_piValMinAbs_apply A.ofLp _ hs).symm

/-- The constant of the bounds of a local map: it depends on the formula only. -/
def slotLinearConst (g : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
    LieSpace G.lieInput_of_compactSpace) (R : ℕ) : ℝ :=
  ∑ s : Site (2 * R + 1) × Fin 4, 6 * (∑ μ, ‖(LieSpace.realForm G.lieInput_of_compactSpace).valueL
    (LieSpace.realForm G.lieInput_of_compactSpace)
    ((LieSpace.realForm G.lieInput_of_compactSpace).extend (slotCoeff g R s μ))‖) * 40

omit [NeZero N] in
theorem slotLinearConst_nonneg (R : ℕ) : 0 ≤ slotLinearConst g R := by
  unfold slotLinearConst
  positivity

/-- **The local maps between two levels have one-loop bounds** (Core
`prop:relative-average`(viii); Supplement `S-prop:current-terms`(d)), as constant families, if the
formula reads the points at a distance of at most a block from the block. -/
theorem isOneLoopLevelBond_levelSlotLinear {i R : ℕ} (hi : i ≤ n)
    (hg : ∀ μ, DependsOn (g μ) (offsetBox (Fin 4) R)) (hR : 2 * R ≤ 3 * L) (κ : ℝ) :
    P.IsOneLoopLevelBond n (hi.trans n.le_succ) (Nat.succ_le_succ hi)
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelSlotLinear g n m i)) 0 κ
      (slotLinearConst g R) := by
  have hw (s : Site (2 * R + 1)) (μ : Fin 4) :
      |((ZMod.piValMinAbs s μ + ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L := by
    have h1 : |ZMod.piValMinAbs s μ| ≤ R := by
      have := ZMod.natAbs_valMinAbs_le (s μ)
      rw [ZMod.piValMinAbs_apply, Int.abs_eq_natAbs]
      omega
    have h2 : |ZMod.piValMinAbs s μ + ((L - 1) / 2 : ℕ)| ≤ 2 * L := by
      rw [abs_le] at h1 ⊢
      omega
    exact_mod_cast h2
  have h (s : Site (2 * R + 1) × Fin 4) := (P.isOneLoopLevelBond_levelBondMap
    (Nat.succ_le_succ hi) (a := slotCoeff g R s) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun μ ↦ Finset.single_le_sum (f := fun μ ↦ ‖(𝔤ᵣ).valueL 𝔤ᵣ ((𝔤ᵣ).extend (slotCoeff g R s μ))‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ μ)) κ).comp
    (P.isOneLoopLevelBond_levelSlotReading (ν := s.2) hi (hw s.1) κ) le_rfl le_rfl (add_zero 0)
  refine (IsOneLoopVertexFamily.sum Finset.univ Finset.univ_nonempty fun s _ ↦ h s).congr
    fun m _ _ ↦ ?_
  beta_reduce
  rw [P.levelSlotLinear_eq_sum hg]
  exact ContinuousLinearMap.ext fun A ↦ by simp

end ZeroCouplingSetting

end CoreLean.WilsonLoop
