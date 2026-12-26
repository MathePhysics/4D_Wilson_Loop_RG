module

public import CoreLean.WilsonLoop.Core.LevelAverageTranspose
public import CoreLean.WilsonLoop.Core.LevelLandauMixedJet
public import CoreLean.WilsonLoop.Core.LevelSecondOrderConfig
public import CoreLean.WilsonLoop.Core.LevelSlotBilinearJet
public import CoreLean.WilsonLoop.Core.LevelStepLie

/-!
# The second-order part of the averages to the first order in the background

`S_j(U)`, the second derivative at `0` of the averages `B^{(j)}(U, B)` of the level `j`, enters the
current term of a step in the operator of the form `(A, A') ↦ ⟨u, S_j(U)(A, A')⟩`, `u` a field of
the level `j`. Along the background `U(x)` of a field `x` of the top lattice, and with a field
`u(x, y)` which is linear in a current `y` to the first order, we compute the mixed derivative in
`x` and `y` of this operator.

The recursion `S_{j+1}(U) = L^{-2j} C_{V_j}(Q̄_j ·, Q̄_j ·) + L⁻¹ Q̃_j S_j(U)`, `V_j = M^j(U)`,
turns the operator of the level `j + 1` in the field `u` into the operator of the level `j` in the
field `L² Q̃_jᵀ u`, up to the factor `L⁻³`, and the second-order part of one step. The latter is a
local bilinear function of the values on the bonds of a stencil with coefficients which are smooth
in `log V_j`. The fields `L^{2(j-i)} Q_{i → j}(U(x))ᵀ u(x, y)` are bounded in the norm of the
supremum, uniformly in the levels, and the factors `L^{-2i}` make the sum over the steps
geometric.

## Main definitions

* `ZeroCouplingSetting.secondOrderJetConst`: the bound of one step.

## Main statements

* `ZeroCouplingSetting.levelStepSecondAt_expField`: the second-order part of one step by its
  coefficients.
* `ZeroCouplingSetting.HasRealSteps.pairingOperator_levelAverageSecondAt_succ`: the recursion of
  the operators.
* `ZeroCouplingSetting.eventually_forall_isRealStep_chainLevelConfig`: the averages of the
  background are in the domain of the logarithm and of the relative average.
* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_pairingOperator_levelAverageSecondAt`:
  **the mixed jet**.

## References

* Core `def:landau-operators`(iii), `eq:composite-linear-part`,
  `prop:relative-average`(viii).
* Supplement `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace GridMaps LatticePaths Lattices MultiscaleAverages PairConcrete
  RelativeAverage RemainderLink SequenceAverages SequenceIndex SequenceOperators
open scoped TowerAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The second-order part of one step at `V = e^{iz}`** (Core `prop:relative-average`(viii)): at
the bond `(μ, y)` it is the bilinear function `relLogSecondAt`, at the values of `z` on the bonds of
the stencil around `L y`, of the values of the two fields on the same bonds. -/
theorem levelStepSecondAt_expField {n m j : ℕ}
    {z : Fin 4 × Site (P.levelSize n m j) → LieSpace G.lieInput_of_compactSpace}
    (hz : AnLevel (expField h𝔤 1 z).toConfig (P.chainScales n m).blockRadius)
    (ha : ∀ d y, AnalyticAt ℂ (relLogCoeff (P.chainScales n m).blockRadius
      (UX (refForm (P.chainScales n m).blockRadius (WilsonLoop.valForm h𝔤 z) y)) d) 0) :
    P.levelStepSecondAt n m j (expField h𝔤 1 z).toConfig = P.levelSlotBilinearAt Prod.fst
      (fun s ↦ AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2) n m j
      fun b ↦ relLogSecondAt h𝔤 ((L - 1) / 2) (UX (WilsonLoop.valForm h𝔤 fun s ↦ z (s.1, ofs (up
        (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j b.2)
          (AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2)))) b.1 := by
  refine LinearMap.ext₂ fun A A' ↦ PiLp.ext fun b ↦ ?_
  rw [levelStepSecondAt, secondDerivL2_apply, LieSpace.ofLp_projForm1L2_apply,
    fderiv_fderiv_Phi_apply hz (by rw [toConfig_expField_one_eq_UX, refConfig_UX]; exact ha _ _),
    toConfig_expField_one_eq_UX, refConfig_UX]
  rfl

variable {P}

/-- **The recursion of the forms of the second-order parts at a configuration** (Core
`def:landau-operators`(iii)), in a field `X` of the level `j + 1`: the second-order part of
the last step in `X`, between the averages, and the form of the level `j` in `L² Q̃_jᵀ X`. -/
theorem HasRealSteps.pairingOperator_levelAverageSecondAt_succ {n m j : ℕ}
    {V : Config N (P.chainScales n m).size}
    (hV : P.HasRealSteps n m (j + 1) (P.towerConfig n m V))
    (X : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m (j + 1)))) :
    LinearMap.toContinuousLinearMap
        ((P.levelAverageSecondAt n m (j + 1) (P.towerConfig n m V)).pairingOperator X) =
      ((L : ℝ) ^ (2 * j))⁻¹ • (ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
          (seqComp (P.chainLevelStep n m V) j)) ∘L
        (LinearMap.toContinuousLinearMap ((P.levelStepSecondAt n m j
          (P.chainLevelConfig n m V j)).pairingOperator X) ∘L
            LinearMap.toContinuousLinearMap (seqComp (P.chainLevelStep n m V) j))) +
      ((L : ℝ) ^ 3)⁻¹ • LinearMap.toContinuousLinearMap
        ((P.levelAverageSecondAt n m j (P.towerConfig n m V)).pairingOperator
          ((L : ℝ) ^ 2 • (P.chainLevelStep n m V j).adjoint X)) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
  rw [add_apply, inner_add_left, smul_apply, smul_apply, real_inner_smul_left,
    real_inner_smul_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left]
  rw [hV.levelAverageSecondAt_succ, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, ← LinearMap.adjoint_inner_left (P.chainLevelStep n m V j),
    real_inner_smul_left, ← mul_assoc]
  congr 2
  field_simp

variable (P)

variable (G L) in
/-- **The steps of the averages are real along the background** (Core `prop:relative-average`(i),
(vii), (viii)): near `x = 0` the averages `M^i(U(x))`, `i ≤ n + 1`, are `e^{iz_i}` with `z_i` in
the domain of `IsRealStep`, on which the relative average is analytic. -/
theorem eventually_forall_isRealStep_chainLevelConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n, ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0, ∀ i ≤ n + 1,
      P.chainLevelConfig n m (P.chainLandauConfig n m x) i =
          (expField h𝔤 1 (P.chainLevelLogField n m i x)).toConfig ∧
        IsRealStep (P.chainScales n m).blockRadius G
          (P.chainLevelConfig n m (P.chainLandauConfig n m x) i) ∧
        ∀ d y, AnalyticAt ℂ (relLogCoeff (P.chainScales n m).blockRadius
          (UX (refForm (P.chainScales n m).blockRadius
            (WilsonLoop.valForm h𝔤 (P.chainLevelLogField n m i x)) y)) d) 0 := by
  obtain ⟨c, hc, ha, hreal⟩ := exists_pos_forall_isRealStep (G := G) h𝔤 G.isClosed_mats
    ((L - 1) / 2)
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P han n
  have hid' : ∀ᶠ m in atTop, ∀ i : Fin (n + 2), ∀ᶠ x in 𝓝 0,
      P.chainLevelConfig n m (P.chainLandauConfig n m x) i =
        (expField h𝔤 1 (P.chainLevelLogField n m i x)).toConfig :=
    .of_forall fun m i ↦ P.eventually_chainLevelConfig_eq_expField n m i (by omega)
  filter_upwards [hid'] with m hm
  have hsm (i : Fin (n + 2)) : ∀ᶠ x in 𝓝 0,
      ‖WilsonLoop.valForm h𝔤 (P.chainLevelLogField n m i x)‖ < c := by
    have hz := (P.analyticAt_chainLevelLogField (j := i) (by omega) (han n m).1
      (han n m).2).continuousAt
    have hv := (LinearMap.continuous_of_finiteDimensional
      (WilsonLoop.valForm h𝔤 (n := P.levelSize n m i))).norm.continuousAt.comp hz
    refine hv.eventually_lt_const ?_
    rw [Function.comp_apply, P.chainLevelLogField_zero (by omega), map_zero, norm_zero]
    exact hc
  filter_upwards [eventually_all.2 hm, eventually_all.2 hsm] with x hx hxc i hi
  have h1 := hx ⟨i, by omega⟩
  have h2 := hxc ⟨i, by omega⟩
  refine ⟨h1, ?_, fun d y ↦ ha d _ ((norm_refForm_le _ y _).trans_lt h2)⟩
  rw [h1, toConfig_expField_one_eq_UX]
  exact hreal _ (fun μ x ↦ valForm_mem_lie _ μ x) h2

/-! ### The mixed jet of the forms -/

/-- The coefficients of the second-order part of one step at `e^{iz}`, `z` the values on the bonds
of the stencil. -/
local notation "stepΓ" => fun μ (z : Fin 4 × Site (4 * ((L - 1) / 2) + 2) → LieSpace h𝔤) ↦
  relLogSecondAt h𝔤 ((L - 1) / 2) (UX (WilsonLoop.valForm h𝔤 z)) μ

/-- The positions of the bonds of the stencil of a step. -/
local notation "stepW" => fun s : Fin 4 × Site (4 * ((L - 1) / 2) + 2) ↦
  AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) (Prod.snd s)

variable (G L) in
/-- The bound of the second-order part of one step between two averages: `M` bounds the averages of
the levels, `C` the averaged configurations and `b` the field. -/
def secondOrderJetConst (M C b : ℝ) : ℝ :=
  6 * M * (6 * (slotJetConst stepΓ (3 * L) * (1 + C) * b) * M)

/-- **The recursion along the background**: the form of the level `i + 1` in the field
`L^{2(j-i-1)} Q_{i+1 → j}ᵀ f`, by the coefficients of the step and the form of the level `i` in
`L^{2(j-i)} Q_{i → j}ᵀ f` (`HasRealSteps.pairingOperator_levelAverageSecondAt_succ`). -/
theorem pairingOperator_levelAverageSecondAt_succ_transpose {n j i m : ℕ} (hj : j ≤ n + 1)
    (hij : i + 1 ≤ j)
    {x : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤}
    (hx : ∀ i ≤ n + 1, P.chainLevelConfig n m (P.chainLandauConfig n m x) i =
          (expField h𝔤 1 (P.chainLevelLogField n m i x)).toConfig ∧
        IsRealStep (P.chainScales n m).blockRadius G
          (P.chainLevelConfig n m (P.chainLandauConfig n m x) i) ∧
        ∀ d y, AnalyticAt ℂ (relLogCoeff (P.chainScales n m).blockRadius
          (UX (refForm (P.chainScales n m).blockRadius
            (WilsonLoop.valForm h𝔤 (P.chainLevelLogField n m i x)) y)) d) 0)
    (f : Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤) :
    LinearMap.toContinuousLinearMap ((P.levelAverageSecondAt n m (i + 1)
        (P.towerConfig n m (P.chainLandauConfig n m x))).pairingOperator (WithLp.toLp 2
          ((L : ℝ) ^ (2 * (j - (i + 1))) • fieldMapL2 h𝔤 (seqCompFrom
            (P.chainLevelStep n m (P.chainLandauConfig n m x)) hij).adjoint f))) =
      ((L : ℝ) ^ (2 * i))⁻¹ • (ContinuousLinearMap.adjoint (P.levelAverageFamily n m i x) ∘L
        (LinearMap.toContinuousLinearMap ((P.levelSlotBilinearAt Prod.fst stepW n m i fun b ↦
          stepΓ b.1 fun s ↦ P.chainLevelLogField n m i x (s.1, ofs (up
            (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k i b.2)
              (stepW s))).pairingOperator
              (WithLp.toLp 2 ((L : ℝ) ^ (2 * (j - (i + 1))) • fieldMapL2 h𝔤 (seqCompFrom
                (P.chainLevelStep n m (P.chainLandauConfig n m x)) hij).adjoint f))) ∘L
          P.levelAverageFamily n m i x)) +
      ((L : ℝ) ^ 3)⁻¹ • LinearMap.toContinuousLinearMap ((P.levelAverageSecondAt n m i
        (P.towerConfig n m (P.chainLandauConfig n m x))).pairingOperator (WithLp.toLp 2
          ((L : ℝ) ^ (2 * (j - i)) • fieldMapL2 h𝔤 (seqCompFrom
            (P.chainLevelStep n m (P.chainLandauConfig n m x))
              (Nat.le_of_succ_le hij)).adjoint f))) := by
  have hV : P.HasRealSteps n m (i + 1) (P.towerConfig n m (P.chainLandauConfig n m x)) :=
    fun i' hi' ↦ (hx i' (by omega)).2.1
  obtain ⟨he, hr, ha⟩ := hx i (by omega)
  rw [he] at hr
  have hX : (L : ℝ) ^ 2 • (P.chainLevelStep n m (P.chainLandauConfig n m x) i).adjoint
      (WithLp.toLp 2 ((L : ℝ) ^ (2 * (j - (i + 1))) • fieldMapL2 h𝔤 (seqCompFrom
        (P.chainLevelStep n m (P.chainLandauConfig n m x)) hij).adjoint f)) =
      WithLp.toLp 2 ((L : ℝ) ^ (2 * (j - i)) • fieldMapL2 h𝔤 (seqCompFrom
        (P.chainLevelStep n m (P.chainLandauConfig n m x))
          (Nat.le_of_succ_le hij)).adjoint f) := by
    rw [seqCompFrom_eq_comp _ hij, LinearMap.adjoint_comp, WithLp.toLp_smul, WithLp.toLp_smul,
      map_smul, smul_smul, ← pow_add, show 2 + 2 * (j - (i + 1)) = 2 * (j - i) by omega]
    rfl
  have h := hV.pairingOperator_levelAverageSecondAt_succ (WithLp.toLp 2
    ((L : ℝ) ^ (2 * (j - (i + 1))) • fieldMapL2 h𝔤 (seqCompFrom
      (P.chainLevelStep n m (P.chainLandauConfig n m x)) hij).adjoint f))
  rw [hX, he, P.levelStepSecondAt_expField hr.anLevel ha] at h
  exact h

/-- **The operators of the forms of the second-order parts along the background** (Supplement
`S-prop:current-terms`(d)), by induction on the level `i ≤ j`: the form of `S_i(U(x))` in the field
`L^{2(j-i)} Q_{i → j}(U(x))ᵀ u(x, y)`. -/
theorem isOneLoopMixedJet_pairingOperator_levelAverageSecondAt {n j : ℕ} (hj : j ≤ n + 1)
    {C M : ℝ}
    (hP : ∀ i (hi : i ≤ n + 1), IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i hi) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ (L : ℝ) ^ (n + 1 - i) • fderiv ℝ (P.chainLevelLogField n m i) 0) C)
    (hreal : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0, ∀ i ≤ n + 1,
      P.chainLevelConfig n m (P.chainLandauConfig n m x) i =
          (expField h𝔤 1 (P.chainLevelLogField n m i x)).toConfig ∧
        IsRealStep (P.chainScales n m).blockRadius G
          (P.chainLevelConfig n m (P.chainLandauConfig n m x) i) ∧
        ∀ d y, AnalyticAt ℂ (relLogCoeff (P.chainScales n m).blockRadius
          (UX (refForm (P.chainScales n m).blockRadius
            (WilsonLoop.valForm h𝔤 (P.chainLevelLogField n m i x)) y)) d) 0)
    (hQ : ∀ i (hi : i ≤ n + 1), IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m i hi) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ P.levelBondRep n m (.id _) i) (fun m _ B ↦ P.levelAverageFamily n m i B) 0 0 M)
    {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {r M₀ : ℝ}
    (hu : HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ u
      (fun m ↦ r • P.levelCurrentField n m hj) M₀) (hM : 0 ≤ M) {i : ℕ} (hij : i ≤ j) :
    P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
      ((P.levelAverageSecondAt n m i
        (P.towerConfig n m (P.chainLandauConfig n m p.1))).pairingOperator (WithLp.toLp 2
          ((L : ℝ) ^ (2 * (j - i)) • fieldMapL2 h𝔤 (seqCompFrom
            (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) hij).adjoint (u m p))))) 0 0
      (((L : ℝ) ^ (2 * i))⁻¹ * (2 * (L : ℝ) ^ 2 * secondOrderJetConst G L M C
        (M₀ + 48 * (stepTransposeConst G L * C) * |r| + 8 * |r|))) := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast (by have := P.three_le_L; omega : 2 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hC : 0 ≤ C := (hP 0 (Nat.zero_le _)).nonneg
  have hid (i) (hi : i ≤ n + 1) : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0,
      P.chainLevelConfig n m (P.chainLandauConfig n m x) i =
        (expField h𝔤 1 (P.chainLevelLogField n m i x)).toConfig :=
    hreal.mono fun m hm ↦ hm.mono fun x hx ↦ (hx i hi).1
  have hb0 := (P.hasBoundedMixedPart_adjoint_seqCompFrom hj hP hid hu le_rfl).nonneg
  set b := M₀ + 48 * (stepTransposeConst G L * C) * |r| + 8 * |r| with hb
  have hb0' : 0 ≤ b := by positivity
  have hK : 0 ≤ secondOrderJetConst G L M C b := by
    have := slotJetConst_nonneg stepΓ (3 * L)
    unfold secondOrderJetConst
    positivity
  have hQ' (i) (hi : i ≤ n + 1) := (hQ i hi).isOneLoopMixedJet_fst
    (.of_forall fun m _ ↦ (P.analyticAt_levelAverageFamily m hi).contDiffAt)
  induction i with
  | zero =>
    -- there is no second-order part before the first step
    refine (((hQ' 0 (Nat.zero_le _)).const_smul 0).congr_of_eventuallyEq
      (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)).mono ?_
    · beta_reduce
      rw [zero_smul, levelAverageSecondAt_zero]
      refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
      simp only [zero_apply, inner_zero_left, LinearMap.coe_toContinuousLinearMap',
        LinearMap.inner_pairingOperator_left, LinearMap.zero_apply, inner_zero_right]
    · rw [abs_zero, zero_mul]
      positivity
  | succ i ih =>
    have hi : i ≤ n := by omega
    have hw := P.hasBoundedMixedPart_adjoint_seqCompFrom hj hP hid hu hij
    have hw' := (hw.mono (M' := b) (by rw [hb]; linarith [abs_nonneg r])).isBoundedFieldJet
      (((P.isBoundedFieldMap_levelCurrentField n (hij.trans hj)).const_smul r).mono
        (by rw [hb]; linarith))
    have hS : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ fderiv ℝ (P.chainLevelLogField n m i) 0) C := by
      have h := (hP i (hi.trans n.le_succ)).const_smul ((L : ℝ) ^ (n + 1 - i))⁻¹
      simp only [smul_smul, inv_mul_cancel₀ (P.L_pow_pos (n + 1 - i)).ne', one_smul] at h
      refine h.mono (mul_le_of_le_one_left hC ?_)
      rw [abs_of_pos (inv_pos.2 (P.L_pow_pos _))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have hstep := P.isOneLoopMixedJet_pairingOperator_levelSlotBilinearAt (ν := Prod.fst)
      (w := stepW)
      hi P.abs_rep_add_le (R := 3 * L) (fun s μ ↦ by
        have h : |AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2 μ +
          ((L - 1) / 2 : ℕ)| ≤ 2 * L := by exact_mod_cast P.abs_rep_add_le s μ
        rw [abs_le] at h ⊢
        omega)
      (Γ := stepΓ) (fun μ A A' ↦ contDiffAt_relLogSecondAt h𝔤 _ μ A A') hw' hS
      (z := fun m ↦ P.chainLevelLogField n m i) (.of_forall fun m ↦
        ⟨P.chainLevelLogField_zero (by omega),
          (P.analyticAt_chainLevelLogField (by omega) (P.chainLandauConfig_zero n m)
            (P.analyticAt_chainLandauConfig n m)).contDiffAt, rfl⟩)
    have h1 := ((hQ' i (by omega)).adjoint.comp (hstep.comp (hQ' i (by omega)) le_rfl le_rfl
      (add_zero 0)) le_rfl le_rfl (add_zero 0)).const_smul ((L : ℝ) ^ (2 * i))⁻¹
    have h2 := h1.add ((ih (by omega)).const_smul ((L : ℝ) ^ 3)⁻¹)
    refine (h2.congr_of_eventuallyEq ?_).mono ?_
    · filter_upwards [hreal] with m hm _
      filter_upwards [(continuous_fst.tendsto (0 : _ × _)).eventually hm] with p hp
      exact P.pairingOperator_levelAverageSecondAt_succ_transpose hj hij hp (u m p)
    · rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      change ((L : ℝ) ^ (2 * i))⁻¹ * secondOrderJetConst G L M C b + _ ≤ _
      have h3 : ((L : ℝ) ^ 3)⁻¹ * (2 * (L : ℝ) ^ 2 * secondOrderJetConst G L M C b) =
          2 * (L : ℝ)⁻¹ * secondOrderJetConst G L M C b := by
        field_simp
      have h4 : ((L : ℝ) ^ (2 * (i + 1)))⁻¹ * (2 * (L : ℝ) ^ 2 * secondOrderJetConst G L M C b) =
          ((L : ℝ) ^ (2 * i))⁻¹ * (2 * secondOrderJetConst G L M C b) := by
        rw [mul_add, pow_add]
        field_simp
      have h5 : 2 * (L : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hL0]
        exact hL
      rw [h4, mul_left_comm (((L : ℝ) ^ 3)⁻¹), h3, ← mul_add]
      gcongr
      nlinarith

variable (G L) in
/-- **The second-order part of the averages along the background, paired with a field of the
current** (Supplement `S-prop:current-terms`(d)): if the field `u(x, y)` of the level `j` has the
linear part `r c_j(y)` and a mixed part bounded by `M₀`, the operator of the form
`(A, A') ↦ ⟨u(x, y), S_j(U(x))(A, A')⟩` has a one-loop mixed jet of degree `0` and cost `0` with a
bound `L^{-2j} C (M₀ + |r|)`. -/
theorem exists_eventually_isOneLoopMixedJet_pairingOperator_levelAverageSecondAt
    [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1)
      {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
          Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {r M₀ : ℝ},
      HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ u
        (fun m ↦ r • P.levelCurrentField n m hj) M₀ →
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        ((P.levelAverageSecondAt n m j
          (P.towerConfig n m (P.chainLandauConfig n m p.1))).pairingOperator
            (WithLp.toLp 2 (u m p)))) 0 0 (((L : ℝ) ^ (2 * j))⁻¹ * (C * (M₀ + |r|))) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField (G := G) (L := L)
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isOneLoopJet_levelAverageFamily (G := G) (L := L)
  have hK := slotJetConst_nonneg stepΓ (3 * L)
  have hT : 0 ≤ stepTransposeConst G L := stepTransposeConst_nonneg
  set k := 9 + 48 * (stepTransposeConst G L * C)
  refine ⟨2 * (L : ℝ) ^ 2 * secondOrderJetConst G L M C k, ?_, ?_⟩
  · unfold secondOrderJetConst
    positivity
  filter_upwards [hC, hM, eventually_forall_isRealStep_chainLevelConfig G L]
    with P hC hM hreal n j hj u r M₀ hu
  have h := P.isOneLoopMixedJet_pairingOperator_levelAverageSecondAt hj (hC n) (hreal n) (hM n) hu
    hM0 le_rfl
  simp only [seqCompFrom_self, Nat.sub_self, mul_zero, pow_zero, one_smul, LinearMap.adjoint_id]
    at h
  refine h.mono ?_
  have hM₀ := hu.nonneg
  have hb : M₀ + 48 * (stepTransposeConst G L * C) * |r| + 8 * |r| ≤ k * (M₀ + |r|) := by
    have : 0 ≤ 48 * (stepTransposeConst G L * C) * M₀ := by positivity
    simp only [k]
    nlinarith [abs_nonneg r]
  have e : secondOrderJetConst G L M C (k * (M₀ + |r|)) =
      secondOrderJetConst G L M C k * (M₀ + |r|) := by
    unfold secondOrderJetConst
    ring
  rw [mul_assoc (2 * (L : ℝ) ^ 2), ← e]
  unfold secondOrderJetConst
  gcongr

end CoreLean.WilsonLoop.ZeroCouplingSetting
