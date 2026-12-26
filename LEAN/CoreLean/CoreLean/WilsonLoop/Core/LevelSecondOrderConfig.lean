module

public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelLogCoordinates
public import CoreLean.WilsonLoop.Core.LevelSecondOrder
public import CoreLean.WilsonLoop.Core.SequenceSecondOrder

/-!
# The second-order part of the averages of a level at a configuration, step by step

The second-order part `𝖢^{(2)}(U)` of the averages of the first `j` levels is, up to the factor
`a₀ L^{-j} / 2`, the second derivative `S_j(U)` of the dimensionless form `B^{(j)}` at `0`.  Where
the steps are real (`IsRealStep`), it satisfies
`S_{j+1}(A, A') = L^{-2j} C_{V_j}(Q̄_j A, Q̄_j A') + L⁻¹ Q̃_j S_j(A, A')`, with `V_j = M^j(U)` the
averaged configuration, `Q̄_j` the linear average of the first `j` levels at `U`, `Q̃_j` that of one
step, and `C_V` the bilinear map of one step.  At `V = e^{iz}` the coefficients of `C_V` at a bond
are one function of the values of `z` at the bonds of a finite stencil, twice differentiable at `0`,
the same for all the levels and all the tori.

## Main definitions

* `secondDerivL2`: the second derivative at `0` of a map of the `1`-forms, on the `𝔤`-valued ones.
* `ZeroCouplingSetting.levelStepSecondAt`: the bilinear map `C_V` of one step.
* `ZeroCouplingSetting.levelAverageSecondAt`: the second derivative `S_j(U)`.
* `relLogSecondAt`: the coefficients of `C_V`.

## Main statements

* `ZeroCouplingSetting.HasRealSteps.levelAverageSecondAt_succ`: the recursion.
* `ZeroCouplingSetting.levelSecondOrderAt_eq_levelAverageSecondAt`: `𝖢^{(2)}(U)` by `S_j(U)`.
* `contDiffAt_relLogSecondAt`: the regularity of the coefficients.

## References

* Core `def:landau-operators`(iii), `prop:relative-average`(i), (viii), `eq:composite-linear-part`.
  Supplement `S-sec:symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace GridMaps LatticePaths Lattices MultiscaleAverages PairConcrete
  RelativeAverage RemainderLink SequenceAverages SequenceIndex

section Coefficients

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The second derivative of a map of the forms -/

/-- **The second derivative at `0` of a map of the `1`-forms**, on the `𝔤`-valued forms and
projected onto `𝔤`, on the `ℓ²` spaces (as `compressForm1L2`, for the linear maps). -/
def secondDerivL2 {n n' : ℕ} (f : Form1 N n → Form1 N n') :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site n') :=
  LinearMap.mk₂ ℝ (fun A A' ↦ projForm1L2 hG _ (fderiv ℂ (fderiv ℂ f) 0
      (valForm1L2 hG _ A) (valForm1L2 hG _ A')))
    (fun _ _ _ ↦ by rw [map_add, map_add, add_apply, map_add])
    (fun r A _ ↦ by
      rw [map_smul, ← Complex.coe_smul r (valForm1L2 hG _ A), map_smul, smul_apply,
        Complex.coe_smul, map_smul])
    (fun _ _ _ ↦ by rw [map_add, map_add, map_add])
    fun r _ A' ↦ by
      rw [map_smul, ← Complex.coe_smul r (valForm1L2 hG _ A'), map_smul, Complex.coe_smul, map_smul]

variable {hG} in
theorem secondDerivL2_apply {n n' : ℕ} (f : Form1 N n → Form1 N n')
    (A A' : LieSpace.L2 hG (Fin 4 × Site n)) :
    secondDerivL2 hG f A A' = projForm1L2 hG _ (fderiv ℂ (fderiv ℂ f) 0
      (valForm1L2 hG _ A) (valForm1L2 hG _ A')) :=
  rfl

variable {hG} in
/-- The values of the second derivative, where it preserves the `𝔤`-valued forms. -/
theorem valForm1L2_secondDerivL2 {n n' : ℕ} {f : Form1 N n → Form1 N n'}
    (hf : ∀ B B' : Form1 N n, (∀ μ x, B μ x ∈ G.lie) → (∀ μ x, B' μ x ∈ G.lie) →
      ∀ μ x, fderiv ℂ (fderiv ℂ f) 0 B B' μ x ∈ G.lie) (A A' : LieSpace.L2 hG (Fin 4 × Site n)) :
    valForm1L2 hG _ (secondDerivL2 hG f A A') =
      fderiv ℂ (fderiv ℂ f) 0 (valForm1L2 hG _ A) (valForm1L2 hG _ A') :=
  valForm1L2_projForm1L2_of_mem (hf _ _ (valForm1L2_apply_mem A) (valForm1L2_apply_mem A'))

/-! ### The coefficients of one step -/

/-- **The coefficients of the second-order part of one step of the averages** (Core
`prop:relative-average`(viii), `def:landau-operators`(iii)): the second derivative at `0` of the
relative average at a configuration `V` of the reference torus at the bond in the direction `μ`, on
the `𝔤`-valued fields, projected onto `𝔤`. -/
def relLogSecondAt (h : ℕ) (V : Config N (4 * h + 2)) (μ : Fin 4) :
    (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ]
      (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ] LieSpace hG :=
  LinearMap.mk₂ ℝ (fun X Y ↦ LieSpace.proj hG (fderiv ℂ (fderiv ℂ (relLogCoeff h V (μ, ()))) 0
      (fun s ↦ val (X s)) fun s ↦ val (Y s)))
    (fun X X' Y ↦ by
      rw [show (fun s ↦ val ((X + X') s)) = (fun s ↦ val (X s)) + fun s ↦ val (X' s) from
        funext fun _ ↦ map_add _ _ _, map_add, add_apply, map_add])
    (fun r X Y ↦ by
      rw [show (fun s ↦ val ((r • X) s)) = (r : ℂ) • fun s ↦ val (X s) from
        funext fun _ ↦ (map_smul _ _ _).trans (Complex.coe_smul r _).symm, map_smul, smul_apply,
        Complex.coe_smul, map_smul])
    (fun X Y Y' ↦ by
      rw [show (fun s ↦ val ((Y + Y') s)) = (fun s ↦ val (Y s)) + fun s ↦ val (Y' s) from
        funext fun _ ↦ map_add _ _ _, map_add, map_add])
    fun r X Y ↦ by
      rw [show (fun s ↦ val ((r • Y) s)) = (r : ℂ) • fun s ↦ val (Y s) from
        funext fun _ ↦ (map_smul _ _ _).trans (Complex.coe_smul r _).symm, map_smul,
        Complex.coe_smul, map_smul]

theorem relLogSecondAt_apply (h : ℕ) (V : Config N (4 * h + 2)) (μ : Fin 4)
    (X Y : Fin 4 × Site (4 * h + 2) → LieSpace hG) :
    relLogSecondAt hG h V μ X Y = LieSpace.proj hG (fderiv ℂ (fderiv ℂ (relLogCoeff h V (μ, ()))) 0
      (fun s ↦ val (X s)) fun s ↦ val (Y s)) :=
  rfl

/-- **The coefficients at `e^{iz}` are real analytic in `z` at `0`** (Core
`prop:relative-average`(i)): the relative average is jointly analytic in the configuration and the
form. -/
theorem contDiffAt_relLogSecondAt {n : WithTop ℕ∞} (h : ℕ) (μ : Fin 4)
    (X Y : Fin 4 × Site (4 * h + 2) → LieSpace hG) :
    ContDiffAt ℝ n (fun z ↦ relLogSecondAt hG h (UX (WilsonLoop.valForm hG z)) μ X Y) 0 := by
  let F := fun q : (Fin 4 → Site (4 * h + 2) → Matrix (Fin N) (Fin N) ℂ) ×
    (Fin 4 × Site (4 * h + 2) → Matrix (Fin N) (Fin N) ℂ) ↦ relLogCoeff h (UX q.1) (μ, ()) q.2
  have h1 : AnalyticAt ℂ (fun q : (Fin 4 → Site (4 * h + 2) → Matrix (Fin N) (Fin N) ℂ) ×
      (Fin 4 × Site (4 * h + 2) → Matrix (Fin N) (Fin N) ℂ) ↦
        fderiv ℂ (fun b ↦ F (q.1, b)) q.2) (0, 0) :=
    WalkLocal.partial_fderiv_joint_analyticAt (analyticAt_relLogCoeff_UX h (μ, ()))
  have h2 := SFAnalytic.analyticAt_partial_fderiv _ h1
  have h3 : AnalyticAt ℂ (fun x ↦ fderiv ℂ (fun Z ↦ fderiv ℂ (fun b ↦ F (x, b)) Z) 0
      (fun s ↦ val (X s)) fun s ↦ val (Y s)) 0 :=
    (h2.clm_apply analyticAt_const).clm_apply analyticAt_const
  have h4 := h3.restrictScalars (𝕜 := ℝ)
  let V := LinearMap.toContinuousLinearMap (WilsonLoop.valForm (n := 4 * h + 2) hG)
  exact (LieSpace.proj hG).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (h4.comp_of_eq (V.analyticAt 0) (map_zero V)).contDiffAt

end Coefficients

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace

/-! ### One step -/

/-- **The second-order part of one step of the averages at a configuration `V`** of the level `j`
(Core `prop:relative-average`(viii), `def:landau-operators`(iii)): the second derivative at `0` of
the relative average of one step, on the `𝔤`-valued forms. -/
def levelStepSecondAt (n m j : ℕ) (V : Config N (P.levelSize n m j)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  secondDerivL2 h𝔤 (Phi (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k j V)

/-! ### The averages of the first levels -/

/-- **The second derivative `S_j(U)` of `B^{(j)}` at `0`**, on the `𝔤`-valued forms, at a
configuration `U` of the fine lattice (Core `def:landau-operators`(iii)). -/
def levelAverageSecondAt (n m j : ℕ) (U : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  secondDerivL2 h𝔤 fun B ↦ Bseq (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k (Average.InBall P.r) Average.logU U B j

@[simp]
theorem levelAverageSecondAt_zero (n m : ℕ) (U : Config N (P.levelSize n m 0)) :
    P.levelAverageSecondAt n m 0 U = 0 := by
  have h : (fderiv ℂ fun B : Form1 N (P.levelSize n m 0) ↦ Bseq (P.chainScales n m).blockRadius
      (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU U B 0) =
        fun _ ↦ ContinuousLinearMap.id ℂ _ := funext fun _ ↦ fderiv_id
  refine LinearMap.ext₂ fun A A' ↦ ?_
  rw [levelAverageSecondAt, secondDerivL2_apply, h]
  simp

/-- **The steps of the averages at the configuration `U` are real up to the level `j`**: the
averaged configurations `M^i(U)`, `i < j`, are in the domain of `IsRealStep`. -/
def HasRealSteps (n m j : ℕ) (U : Config N (P.levelSize n m 0)) : Prop :=
  ∀ i < j, IsRealStep (P.chainScales n m).blockRadius G (Mpow (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU U i)

section Steps

variable {P} {n m j : ℕ} {V : Config N (P.chainScales n m).size}

/-- One step of the averages on the values of a `𝔤`-valued field. -/
theorem HasRealSteps.valForm1L2_chainLevelStep (hV : P.HasRealSteps n m (j + 1)
      (P.towerConfig n m V))
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    valForm1L2 h𝔤 _ (P.chainLevelStep n m V j A) = (L : ℂ) ^ 2 •
      Qstep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
        (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU (P.towerConfig n m V) j) (valForm1L2 h𝔤 _ A) := by
  have hL : 2 * (P.chainScales n m).blockRadius + 1 = L :=
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  refine (valForm1L2_compressForm1L2_of_mapsTo (fun f μ x ↦ ?_) A).trans ?_
  · rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ← Nat.cast_pow]
    exact G.natCast_smul_mem_lie ((hV j j.lt_succ_self).Qstep_mem_lie _
      (valForm1L2_apply_mem f) μ x) _
  · rw [hL]
    rfl

/-- **`Q̄_j(U) = L^{2j} Q_j(U)`** on the values of a `𝔤`-valued field (Core
`eq:composite-linear-part`). -/
theorem HasRealSteps.valForm1L2_seqComp_chainLevelStep (hV : P.HasRealSteps n m j
      (P.towerConfig n m V))
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    valForm1L2 h𝔤 _ (seqComp (P.chainLevelStep n m V) j A) = (L : ℂ) ^ (2 * j) •
      Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m V) j (valForm1L2 h𝔤 _ A) := by
  have hL : 2 * (P.chainScales n m).blockRadius + 1 = L :=
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  refine (congrArg (fun T ↦ valForm1L2 h𝔤 _ (T A)) (seqComp_levelStep h𝔤 _ _ _ _ _ _
    fun i hi ↦ (hV i hi).Qstep_mem_lie)).trans ?_
  refine (valForm1L2_compressForm1L2_of_mapsTo (fun f μ x ↦ ?_) A).trans ?_
  · rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ← Nat.cast_pow]
    exact G.natCast_smul_mem_lie
      (PairConcrete.Qcomp_mem_lie hV (valForm1L2_apply_mem f) le_rfl μ x) _
  · rw [hL]
    rfl

/-- The dimensionless form `B^{(j)}` is regular at `0` (Core `prop:relative-average`(i)). -/
theorem HasRealSteps.contDiffAt_Bseq {U : Config N (P.levelSize n m 0)} {r : WithTop ℕ∞}
    (hU : P.HasRealSteps n m j U) :
    ContDiffAt ℂ r (fun B ↦ Bseq (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k (Average.InBall P.r) Average.logU U B j) 0 :=
  (Bseq_analyticAt _ _ _ _ _ U j (fun i hi ↦ (hU i hi).anLevel) j le_rfl).contDiffAt

/-- The values of `S_j(U)` are those of the second derivative of `B^{(j)}`. -/
theorem HasRealSteps.valForm1L2_levelAverageSecondAt {U : Config N (P.levelSize n m 0)}
    (hU : P.HasRealSteps n m j U)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    valForm1L2 h𝔤 _ (P.levelAverageSecondAt n m j U A A') =
      fderiv ℂ (fderiv ℂ fun B ↦ Bseq (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k (Average.InBall P.r) Average.logU U B j) 0
          (valForm1L2 h𝔤 _ A) (valForm1L2 h𝔤 _ A') :=
  valForm1L2_secondDerivL2 (fun _ _ hB hB' ↦ fderiv_fderiv_Bseq_mem_lie h𝔤 hU hB hB' le_rfl) A A'

/-- **The recursion of the second-order part of the averages at a configuration** (Core
`def:landau-operators`(iii), `eq:composite-linear-part`). -/
theorem HasRealSteps.levelAverageSecondAt_succ (hV : P.HasRealSteps n m (j + 1)
      (P.towerConfig n m V))
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelAverageSecondAt n m (j + 1) (P.towerConfig n m V) A A' =
      ((L : ℝ) ^ (2 * j))⁻¹ • P.levelStepSecondAt n m j (P.chainLevelConfig n m V j)
          (seqComp (P.chainLevelStep n m V) j A) (seqComp (P.chainLevelStep n m V) j A') +
        (L : ℝ)⁻¹ • P.chainLevelStep n m V j
          (P.levelAverageSecondAt n m j (P.towerConfig n m V) A A') := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  have hLh : 2 * (P.chainScales n m).blockRadius + 1 = L :=
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  have hV' : P.HasRealSteps n m j (P.towerConfig n m V) := fun i hi ↦ hV i (by omega)
  refine Function.LeftInverse.injective (g := projForm1L2 h𝔤 (P.levelSize n m (j + 1)))
    projForm1L2_valForm1L2 ?_
  rw [hV.valForm1L2_levelAverageSecondAt, map_add, map_smul, map_smul, levelStepSecondAt,
    valForm1L2_secondDerivL2 (hV j j.lt_succ_self).fderiv_fderiv_Phi_mem_lie,
    hV.valForm1L2_chainLevelStep, hV'.valForm1L2_levelAverageSecondAt,
    hV'.valForm1L2_seqComp_chainLevelStep, hV'.valForm1L2_seqComp_chainLevelStep]
  refine (fderiv_fderiv_Bseq_succ_apply (fun i hi ↦ (hV i (by omega)).anLevel) _ _).trans ?_
  rw [hLh, ← Complex.coe_smul, ← Complex.coe_smul]
  simp only [map_smul, smul_apply, smul_smul]
  congr 2
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp

end Steps

/-! ### The second-order part of a level -/

section Bridge

open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

/-- The reading of a form of the level on its unit lattice, in the charts by the cells. -/
theorem levelUnitForm1L2_symm_apply_chart {n j : ℕ} (m : ℕ) (hj : j ≤ n)
    (X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    ((P.levelUnitForm1L2 n m j hj).symm X).ofLp ((P.levelBondChart n m j hj).equiv (a, d)) =
      X.ofLp (d.1, ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i)) := by
  have ht : (P.towerBondChart n m j (hj.trans n.le_succ)).equiv (a, d) =
      (d.1, ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i)) := by
    simp only [towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
      towerChart_equiv_apply, Site.cast_intCast]
    rfl
  rw [levelUnitForm1L2, LieSpace.castForm1L2_symm, P.levelBondChart_eq_map_towerBondChart n m j hj,
    ← ht]
  exact congrArg X.ofLp (Equiv.symm_apply_apply _ _)

/-- **The second-order part of the averages of a level at a configuration `U`** (Core
`def:landau-operators`(iii)): `𝖢^{(2)}(U) = (a₀ L^{-j} / 2) S_j(U)`, `a₀ = L^{-(n+1)}`, read on the
bonds of the unit lattice of the level. -/
theorem levelSecondOrderAt_eq_levelAverageSecondAt {n m j : ℕ} (hj : j ≤ n)
    {U : Config N (P.levelSize n m 0)}
    (hU : ContDiffAt ℂ 2 (fun B ↦ Bseq (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k (Average.InBall P.r) Average.logU U B j) 0) :
    P.levelSecondOrderAt n m j hj U = (2 * (L : ℝ) ^ (n + 1) * (L : ℝ) ^ j)⁻¹ •
      (P.levelAverageSecondAt n m j U).compr₂
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  refine LinearMap.ext₂ fun A A' ↦ PiLp.ext fun b ↦ ?_
  obtain ⟨⟨a, d⟩, rfl⟩ := (P.levelBondChart n m j hj).equiv.surjective b
  let e : Form1 N (P.levelSize n m j) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (P.levelSize n m j) ↦
      Matrix (Fin N) (Fin N) ℂ) (ofs (P.towerTranslationHom n m j a) fun i ↦
        blockOffset _ (d.2 i))).comp (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 4 ↦ Site (P.levelSize n m j) → Matrix (Fin N) (Fin N) ℂ) d.1)
  let s : Form1 N (P.levelSize n m 0) →L[ℂ] Form1 N (P.levelSize n m 0) :=
    ((eta L (n + 1) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
  set f := fun B : Form1 N (P.levelSize n m 0) ↦ Bseq (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU U B j with hf
  have hs : ContDiffAt ℂ 2 f (s 0) := by rwa [map_zero]
  have he : (fun A ↦ Bseq (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k (Average.InBall P.r) Average.logU U (((eta L (n + 1) : ℝ) : ℂ) • A) j
        d.1 (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i))) =
      fun A ↦ e (f (s A)) := rfl
  rw [levelSecondOrderAt_apply, he, e.fderiv_fderiv_comp_left_apply
    (f := fun A ↦ f (s A)) (hs.comp 0 s.contDiff.contDiffAt),
    s.fderiv_fderiv_comp_right_apply hs, map_zero]
  change _ = (2 * (L : ℝ) ^ (n + 1) * (L : ℝ) ^ j)⁻¹ • ((P.levelUnitForm1L2 n m j hj).symm
    (P.levelAverageSecondAt n m j U A A')).ofLp _
  rw [P.levelUnitForm1L2_symm_apply_chart m hj, levelAverageSecondAt, secondDerivL2_apply]
  have hr (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
      LieSpace.proj h𝔤 ((r : ℂ) • X) = r • LieSpace.proj h𝔤 X := by
    rw [Complex.coe_smul, map_smul]
  have hc : ((2 * sp L (n + 1) j : ℝ))⁻¹ * (eta L (n + 1) * eta L (n + 1)) =
      (2 * (L : ℝ) ^ (n + 1) * (L : ℝ) ^ j)⁻¹ := by
    rw [sp, eta]
    field_simp
  simp only [s, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]
  rw [← hc]
  refine Eq.trans ?_ (hr _ _)
  push_cast
  rfl

end Bridge

end ZeroCouplingSetting

end CoreLean.WilsonLoop
