module

public import CoreLean.WilsonLoop.Core.FibreSymbolSeqComp
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The coarse gauge average at `U = 1` is a decimated stencil, and its symbol

Supplement `S-eq:linear-setting`, `S-sec:symbols` ("Symbols"); Core `eq:block-average`,
`prop:momentum-space`(i).  At the trivial configuration the block average of the `0`-forms is the
mean over the blocks (`SequenceOperators.QpStep_one_apply`): `L² Q'(1)λ` at the site `y` of
`T^{(j+1)}` is `L⁻² Σ_{x ∈ [-h, h]⁴} λ(Ly + x)`.  This is a stencil of `T^{(j)}` with integer
shifts and a real coefficient which do not depend on the torus, read at the sites `Ly` of the
coarse lattice (`MultiscaleAverages.gaugeStepStencil`, `sq_smul_QpStep_one_apply_stencil`).  So the
complex extension of the coarse gauge average `P̃_j(1)` of the levels is that decimated stencil
(`extend_levelGaugeAverage_inBall_one`), which has a limit kernel of finite range in the charts of
the sites of the tower (`exists_hasLimitKernel_chainLevelGaugeAverage_one`) and therefore a
continuous periodic symbol (`exists_hasFibreSymbol_chainLevelGaugeAverage_one`), as the step
`Q̃_j(1)` of the `1`-forms does (`Core/StepStencil.lean`, `Core/TowerFibres.lean`).  The composite
`P_{n+1}(1) = P̃_n(1) ⋯ P̃_0(1)` then has the composite symbol (`exists_hasFibreSymbol_seqComp`,
`ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeAverageOne` in
`Core/LandauSystemOne.lean`).

## Main definitions

* `MultiscaleAverages.gaugeStepStencil h m k j V`: the decimated stencil of the block mean, on the
  functions with values in `V`.

## Main statements

* `MultiscaleAverages.sq_smul_QpStep_one_apply_stencil`: `L² Q'(1)` is the decimated stencil.
* `WilsonLoop.extend_levelGaugeAverage_inBall_one`: so is the complex extension of `P̃_j(1)`.
* `WilsonLoop.ZeroCouplingSetting.exists_hasLimitKernel_chainLevelGaugeAverage_one`,
  `WilsonLoop.ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelGaugeAverage_one`: the limit
  kernel and the symbol of `P̃_j(1)` along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:linear-setting`, `S-sec:symbols` ("Symbols").
* Core `eq:block-average`, `prop:momentum-space`(i).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace MultiscaleAverages

open LatticePaths BlockPaths

variable {h m k j : ℕ}

variable (h m k j) in
/-- **The operator of the coarse gauge average at `U = 1`** (Core `eq:block-average`,
`prop:momentum-space`(i)): the stencil of the shifts `x ∈ [-h, h]⁴` (`BlockPaths.offP`) with the
coefficient `L⁻²` on the `0`-forms of `T^{(j)}`, read at the sites `Ly` of `T^{(j+1)}`, on the
functions with values in any space `V`: `λ ↦ (y ↦ L⁻² Σ_{x ∈ [-h, h]⁴} λ(Ly + x))`
(`gaugeStepStencil_apply`).  It is `L² Q'(1)` (`sq_smul_QpStep_one_apply_stencil`).  The fields
on the sites are read as fields with one component (`Unit × Site`). -/
def gaugeStepStencil (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [SMulCommClass ℂ ℝ V] : (Site (nn h m k j) → V) →ₗ[ℂ] (Site (nn h m k (j + 1)) → V) :=
  LinearMap.funLeft ℂ V (fun y ↦ ((), up h m k j y)) ∘ₗ
    scalarStencilOp ℂ (fun x σ ↦ (offP h x σ : ZMod (nn h m k j)))
      (fun (_ : Pts h) (_ _ : Unit) ↦ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ∘ₗ
    LinearMap.funLeft ℂ V Prod.snd

theorem gaugeStepStencil_apply {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [SMulCommClass ℂ ℝ V] (f : Site (nn h m k j) → V) (y : Site (nn h m k (j + 1))) :
    gaugeStepStencil h m k j V f y =
      (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ • ∑ x : Pts h, f (ofs (up h m k j y) (offP h x)) := by
  simp only [gaugeStepStencil, LinearMap.comp_apply, LinearMap.funLeft_apply,
    scalarStencilOp_apply, Finset.univ_unique, Finset.sum_singleton, Finset.smul_sum]
  rfl

/-- **At the trivial configuration the block average is a decimated stencil** (Core
`eq:block-average`, `prop:momentum-space`(i)): `L² Q'(1) λ` at the site `y` of `T^{(j+1)}` is
`gaugeStepStencil` at `y` (`SequenceOperators.QpStep_one_apply`, `gaugeStepStencil_apply`). -/
theorem sq_smul_QpStep_one_apply_stencil (lam : Form0 N (nn h m k j))
    (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • SequenceOperators.QpStep h m k j 1 lam) y =
      gaugeStepStencil h m k j _ lam y := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Pi.smul_apply, SequenceOperators.QpStep_one_apply,
    gaugeStepStencil_apply, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  field_simp

/-- **The block average at `U = 1` preserves the `𝔤`-valued forms** (Core
`prop:momentum-space`(i)): the coefficient of its stencil is real
(`sq_smul_QpStep_one_apply_stencil`). -/
theorem sq_smul_QpStep_one_apply_mem {G : GaugeGroup N} (hG : G.LieInput)
    {lam : Form0 N (nn h m k j)} (hlam : ∀ x, lam x ∈ G.lie) (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • SequenceOperators.QpStep h m k j 1 lam) y ∈ G.lie := by
  rw [sq_smul_QpStep_one_apply_stencil, gaugeStepStencil, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.funLeft_apply]
  exact scalarStencilOp_apply_mem (M := G.lieSubmodule hG) _ _ (fun a ↦ hlam a.2) _

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup MultiscaleAverages

/-- **The complex extension of the coarse gauge average at `U = 1` is a decimated stencil**: on
the `𝔤^c`-valued `0`-forms, `P̃_j(1)` is `gaugeStepStencil` (`MultiscaleAverages.Mpow_inBall_one`,
`sq_smul_QpStep_one_apply_stencil`, `extendHom_compressL2_eq`), for every radius `r` of the
averages. -/
theorem extend_levelGaugeAverage_inBall_one {G : GaugeGroup N} (hG : G.LieInput) {h m k j : ℕ}
    (r : ℝ) (hj : j ≤ k) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
        (levelGaugeAverage hG h m k (Average.InBall r) Average.logU 1 j) =
      gaugeStepStencil h m k j _ := by
  rw [levelGaugeAverage, Mpow_inBall_one hj]
  refine extendHom_compressL2_eq hG (fun f y ↦ ?_) fun F y ↦ ?_
  · rw [LinearMap.smul_apply]
    exact sq_smul_QpStep_one_apply_mem hG (fun x ↦ LieSpace.valL2_apply_mem f x) y
  rw [LinearMap.smul_apply, sq_smul_QpStep_one_apply_stencil, gaugeStepStencil_apply,
    gaugeStepStencil_apply]
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]

namespace ZeroCouplingSetting

open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- **At `U = 1` the complex extension of the coarse gauge average of the chain is a decimated
stencil** (`extend_levelGaugeAverage_inBall_one`). -/
theorem complexChainLevelGaugeAverage_one {n j : ℕ} (hj : j ≤ n + 1) (m : ℕ) :
    (cellForm (Site (P.levelSize n m j))).extendHom (cellForm (Site (P.levelSize n m (j + 1))))
        (P.chainLevelGaugeAverage n m 1 j) =
      gaugeStepStencil (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k j _ := by
  rw [chainLevelGaugeAverage, towerConfig, Config.cast_one]
  exact extend_levelGaugeAverage_inBall_one _ _ (P.le_chainScales_k m hj)

/-- **A stencil of the sites of a level read at the sites `Ly` of the next has a limit kernel of
finite range**, from the sites of the level `j` to those of the level `j + 1 ≤ n + 1`
(`towerChart`): the stencil acts on the fields `Unit × Site` with one component, read on the fields
on the sites (`HasLimitKernel.comp_funLeft_snd`); the decimation `y ↦ Ly` sends the point `o(t)`
of a cell of the level `j + 1` to the point `L o(t)` of the level `j`
(`MultiscaleAverages.up_intCast`), and the kernel is that of a decimated stencil
(`exists_hasLimitKernel_funLeft_comp_stencilOp`).
The sites' counterpart of `exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp`. -/
theorem exists_hasLimitKernel_towerChart_funLeft_up_comp_stencilOp (n j : ℕ) (hj : j ≤ n)
    {Q V W : Type*} [Fintype Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : Q → Fin 4 → ℤ) (A : Q → Unit → Unit → V →ₗ[ℂ] W) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerChart n m j (by omega))
        (fun m ↦ P.towerChart n m (j + 1) (by omega))
        (fun m ↦ LinearMap.funLeft ℂ W (fun y ↦ ((), MultiscaleAverages.up
          (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j y)) ∘ₗ
          stencilOp (fun q μ ↦ (v q μ : ZMod (P.levelSize n m j))) A ∘ₗ
          LinearMap.funLeft ℂ V Prod.snd) κ := by
  obtain ⟨S, κ, hS, hκ⟩ := exists_hasLimitKernel_funLeft_comp_stencilOp
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (by omega))
    (fun m ↦ P.towerChart_isAffineIntChart n m j (by omega))
    (c' := fun m ↦ P.towerChart n m (j + 1) (by omega))
    (fun m y ↦ ((), MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k j y)) (π := fun _ ↦ ())
    (o' := fun t ν ↦ L * blockOffset _ (t ν)) (fun m t ↦ by
      rw [(P.towerChart_isAffineIntChart n m (j + 1) (by omega)).equiv_zero,
        MultiscaleAverages.up_intCast (by rw [chainScales_k]; omega),
        ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L])
    (Set.finite_range _) v A
  exact ⟨S, _, fun k hk ↦ funext₂ fun _ _ ↦ by rw [hS k hk]; rfl, hκ.comp_funLeft_snd⟩

/-- **The coarse gauge average `P̃_j(1)` is local, with the same kernel on all the large tori**
(Supplement `S-sec:symbols`, "Symbols"): along the chain, the kernel of its complex extension from
the sites of the level `j` to those of the level `j + 1`, read on the cells of `T^{(n+1)}`
(`towerChart`), is eventually that of one operator on the infinite lattice, with finite range: at
`U = 1` it is the decimated stencil `gaugeStepStencil` (`complexChainLevelGaugeAverage_one`,
`exists_hasLimitKernel_towerChart_funLeft_up_comp_stencilOp`). -/
theorem exists_hasLimitKernel_chainLevelGaugeAverage_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerChart n m j (by omega))
        (fun m ↦ P.towerChart n m (j + 1) (by omega))
        (fun m ↦ (cellForm (Site (P.levelSize n m j))).extendHom
          (cellForm (Site (P.levelSize n m (j + 1)))) (P.chainLevelGaugeAverage n m 1 j)) κ := by
  simp only [P.complexChainLevelGaugeAverage_one (show j ≤ n + 1 by omega), gaugeStepStencil,
    scalarStencilOp_eq_stencilOp]
  -- the radius of the blocks is `(L - 1)/2` on every torus of the chain
  exact P.exists_hasLimitKernel_towerChart_funLeft_up_comp_stencilOp n j hj
    (fun x σ ↦ BlockPaths.offP ((L - 1) / 2) x σ)
    fun _ _ _ ↦ (((2 * ((L - 1) / 2) + 1 : ℕ) : ℝ) ^ 2)⁻¹ • LinearMap.id

/-- **The fibres of the coarse gauge average `P̃_j(1)` do not depend on the torus** (Supplement
`S-sec:symbols`, "Symbols"): along the chain, its complex extension has the symbol of a kernel of
finite range (`exists_hasLimitKernel_chainLevelGaugeAverage_one`,
`HasLimitKernel.hasFibreSymbol`), continuous (`continuous_kernelSymbol`) and periodic modulo
`2πℤ^4` (`kernelSymbol_add_of_mem_cubicLattice`). -/
theorem exists_hasFibreSymbol_chainLevelGaugeAverage_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m j (by omega))
        (fun m ↦ P.towerChart n m (j + 1) (by omega))
        (fun m ↦ (cellForm (Site (P.levelSize n m j))).extendHom
          (cellForm (Site (P.levelSize n m (j + 1)))) (P.chainLevelGaugeAverage n m 1 j))
        (kernelSymbol S κ) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasLimitKernel_chainLevelGaugeAverage_one n j hj
  exact ⟨S, κ, hS, h.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS⟩

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
