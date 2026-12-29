module

public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.Core.LevelOperatorsOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar

/-!
# The composite of the steps at `U = 1` is the average `Q_j`

Core `eq:composite-linear-part` defines the linear part of the average of order `j` as the
composite `Q_j(U) = Q(U^{(j-1)}) ⋯ Q(U^{(0)})` of the linear parts of the relative averages of one
step (upstream's `MultiscaleAverages.Qcomp`), and Core `prop:momentum-space`(i) reads it at the
trivial configuration as the straight average: the mean over the block `B^j(y)` of the means along
the straight paths of `L^j` bonds (`Scales.levelAverage`).  This file proves that identity on the
lattices of the scales of a torus, transported along `size = nn … 0` and `cellNum j = nn … j`
(`formCast`).

At `U = 1` each step is the straight average over the blocks of side `L` of the coarse lattice
(`MultiscaleAverages.Qstep_one_apply`, from upstream's `RelativeAverage.Qlin_oneC` through
`sq_smul_Qstep_one_apply`), the averaged configurations are trivial
(`MultiscaleAverages.Mpow_one`), and the straight averages compose
(`Scales.levelAverage_succ`).  So the composite `Q_j(1)` of upstream's tower is `Q_j`
(`Scales.uncurry_Qcomp_one`), and the composite `Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps of the levels,
normalised by `L²` (`levelStep`), is `L^{2j} Q_j` on the `𝔤`-valued `ℓ²` forms
(`Scales.seqComp_levelStep_inBall_one_toLp`).

## Main statements

* `MultiscaleAverages.Qstep_one_apply`: the step `Q(1)` is the straight average `blockLineAverage`
  over the blocks of side `L` around the sites `Ly`.
* `MultiscaleAverages.Qstep_one_mem_lie`, `WilsonLoop.stepsPreserveLie_one`: `Q(1)` preserves
  the `𝔤`-valued forms, and so do the steps at the averaged configurations of `U = 1`.
* `Scales.uncurry_Qcomp_one`: **`Q_j(1) = Q_j`**, for every logarithm with `log 1 = 0`.
* `Scales.seqComp_levelStep_inBall_one_toLp`: `Q̃_{j-1}(1) ⋯ Q̃_0(1) = L^{2j} Q_j` on the `ℓ²`
  fields with values in `𝔤`.

## References

* Core `def:operators`(i), `eq:composite-linear-part`, `prop:momentum-space`(i),
  `prop:relative-average`(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MultiscaleAverages

open WilsonLoop

variable {h m k j : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **At the trivial configuration the step is the straight average** (Core
`prop:relative-average`(v), `prop:momentum-space`(i); upstream's `RelativeAverage.Qlin_oneC`):
`Q(1) A` at the bond `(μ, y)` of `T^{(j+1)}` is the straight average `blockLineAverage` of `A` over
the block of side `L = 2h + 1` around `Ly` (`sq_smul_Qstep_one_apply`). -/
theorem Qstep_one_apply (A : Form1 N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 A μ y = blockLineAverage Mat h (up h m k j) (Function.uncurry A) (μ, y) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := sq_smul_Qstep_one_apply A μ y
  rw [Pi.smul_apply, Pi.smul_apply] at e
  rw [← inv_smul_smul₀ (pow_ne_zero 2 hL) (Qstep h m k j 1 A μ y), e, smul_smul,
    blockLineAverage_apply, ← Complex.coe_smul]
  congr 1
  rw [← mul_inv, ← pow_add]
  push_cast
  rfl

include hG in
/-- **At the trivial configuration the step preserves the `𝔤`-valued forms** (upstream's
`RetainedUnit.Qlin_oneC_mem_lie`): `Q(1) B` takes its values in `𝔤` when `B` does. -/
theorem Qstep_one_mem_lie [NeZero (nn h m k j)] {B : Form1 N (nn h m k j)}
    (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 B μ y ∈ G.lie := by
  rw [Qstep_apply, ← RelativeAverage.oneC_eq_one]
  exact RetainedUnit.Qlin_oneC_mem_lie hG _ _ _ hB

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup MultiscaleAverages

/-- **At the trivial configuration the steps preserve `𝔤`**, for a logarithm with `log 1 = 0`: the
averaged configurations of `1` are `1` (`Mpow_one`, `MultiscaleAverages.Qstep_one_mem_lie`). -/
theorem stepsPreserveLie_one {G : GaugeGroup N} (hG : G.LieInput) {h m k : ℕ}
    {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} (hlog : log 1 = 0) (j : ℕ) :
    StepsPreserveLie G h m k inN log 1 j := fun _ _ _ hB μ y ↦ by
  rw [Mpow_one hlog]
  exact Qstep_one_mem_lie hG hB μ y

/-- The `ℓ²` field of a transported `𝔤`-valued form, read as an upstream form, is the transported
matrix-valued form: `valForm1L2` commutes with `formCast`. -/
theorem valForm1L2_toLp_formCast {G : GaugeGroup N} (hG : G.LieInput) {n n' : ℕ} (h : n = n')
    (A : Fin 4 × Site n → LieSpace hG) :
    LieSpace.valForm1L2 hG n' (WithLp.toLp 2 (formCast _ h A)) =
      Function.curry (formCast Mat h (LieSpace.val ∘ A)) :=
  rfl

namespace Scales

variable (S : Scales) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The sites `Ly` of upstream's tower are the images `stepEmbedding`** of the scales: on the
lattices `T^{(j+1)}` and `T^{(j)}` identified along `cellNum = nn`, upstream's `up` is
`stepEmbedding`. -/
theorem up_cast_eq_cast_stepEmbedding {j : ℕ} (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) :
    up S.blockRadius S.mT S.k j (y.cast (cellNum_eq_nn hj)) =
      (S.stepEmbedding j (by omega) y).cast (cellNum_eq_nn (by omega)) := by
  rw [up_cast_eq_cast_scaleSite hj y (by rw [S.L_mul_cellNum_succ (by omega),
    cellNum_eq_nn (by omega)]), stepEmbedding, Site.cast_cast]

/-- **`Q_j(1) = Q_j`** (Core `eq:composite-linear-part` at `U = 1`, `prop:momentum-space`(i)): the
composite `Q(U^{(j-1)}) ⋯ Q(U^{(0)})` of the linear parts of the relative averages of one step at
the trivial configuration (upstream's `Qcomp`), on the lattices of the scales of a torus, is the
straight average `Q_j = levelAverage j`: on a form `A` of the fine lattice transported to the
lattice `T^{(0)}` of the tower, `Q_j(1) A` is `Q_j A` transported to `T^{(j)}`.  The averaged
configurations of `1` are trivial (`Mpow_one`), each step is the straight average over the blocks
of side `L` (`Qstep_one_apply`), and the straight averages compose (`levelAverage_succ`). -/
theorem uncurry_Qcomp_one (hlog : log 1 = 0) {j : ℕ} (hj : j ≤ S.k)
    (A : Fin 4 × Site S.size → Mat) :
    Function.uncurry (Qcomp S.blockRadius S.mT S.k inN log 1 j
        (Function.curry (formCast Mat S.size_eq_nn A))) =
      formCast Mat (cellNum_eq_nn hj)
        (S.levelAverage Mat j (hj.trans (Nat.le_add_left _ _)) A) := by
  induction j with
  | zero =>
    funext b
    rw [Qcomp_zero, LinearMap.id_apply, Function.uncurry_curry, formCast_apply, formCast_apply,
      S.levelAverage_zero_apply _ S.cellNum_zero, Site.cast_cast]
  | succ j ih =>
    funext ⟨μ, y⟩
    obtain ⟨y, rfl⟩ : ∃ y', Site.cast (cellNum_eq_nn hj) y' = y :=
      ⟨y.cast (cellNum_eq_nn hj).symm, by rw [Site.cast_cast, Site.cast_rfl]⟩
    rw [Qcomp_succ, LinearMap.comp_apply, Mpow_one hlog, Function.uncurry_apply_pair,
      Qstep_one_apply, ih (by omega), blockLineAverage_formCast, formCast_apply, Site.cast_cast,
      Site.cast_rfl, S.levelAverage_succ, blockLineAverage_apply, blockLineAverage_apply,
      L_div_two]
    simp only [Function.comp_apply, S.up_cast_eq_cast_stepEmbedding hj, Site.cast_cast,
      Site.cast_rfl]

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`Q̃_{j-1}(1) ⋯ Q̃_0(1) = L^{2j} Q_j`** (Core `eq:composite-linear-part` at `U = 1`,
`prop:momentum-space`(i)): the composite of the steps of the levels at the trivial configuration
(`levelStep`, normalised by `L²`), on the `𝔤`-valued `ℓ²` field of a form `A` of the fine lattice
transported to `T^{(0)}`, is `L^{2j}` times the `ℓ²` field of the straight average `Q_j A`
transported to `T^{(j)}`.  The composite is the compression of `L^{2j} Q_j(1)`
(`seqComp_levelStep`, the steps at `M^i(1) = 1` preserving `𝔤`, `Qstep_one_mem_lie`), and
`Q_j(1) = Q_j` (`uncurry_Qcomp_one`), which commutes with the inclusion of `𝔤`
(`comp_levelAverage`). -/
theorem seqComp_levelStep_inBall_one_toLp (r : ℝ) {j : ℕ} (hj : j ≤ S.k)
    (A : Fin 4 × Site S.size → LieSpace hG) :
    seqComp (levelStep hG S.blockRadius S.mT S.k (Average.InBall r) Average.logU 1) j
        (WithLp.toLp 2 (formCast _ S.size_eq_nn A)) =
      ((S.L ^ (2 * j) : ℕ) : ℝ) • WithLp.toLp 2 (formCast _ (cellNum_eq_nn hj)
        (S.levelAverage (LieSpace hG) j (hj.trans (Nat.le_add_left _ _)) A)) := by
  rw [seqComp_levelStep hG _ _ _ _ _ _ fun i hi B hB μ y ↦ by
    rw [Mpow_inBall_one (by omega)]
    exact Qstep_one_mem_lie hG hB μ y]
  refine WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
  have hQ := congrFun (S.uncurry_Qcomp_one (inN := Average.InBall r) Average.logU_one hj
    (LieSpace.val ∘ A)) b
  rw [← S.comp_levelAverage LieSpace.val] at hQ
  rw [LieSpace.compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply,
    LieSpace.ofLp_projForm1L2_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
    valForm1L2_toLp_formCast,
    ← Function.uncurry_apply_pair (Qcomp _ _ _ _ _ _ _ _), hQ, formCast_apply, formCast_apply,
    Function.comp_apply, ← S.L_eq_two_mul_blockRadius_add_one, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, map_nsmul, LieSpace.proj_val, ← Nat.cast_smul_eq_nsmul ℝ]

end Scales

end WilsonLoop

end CoreLean
