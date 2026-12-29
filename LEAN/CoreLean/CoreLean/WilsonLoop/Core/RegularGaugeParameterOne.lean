module

public import CoreLean.WilsonLoop.Core.GaugeInvariantHessianOne
public import CoreLean.WilsonLoop.Core.LevelInsertion
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.RegularGaugeParameter

/-!
# The regular gauge parameter at the trivial configuration

At `U = 1` on the torus the regular gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` is the gauge parameter
`φ = (D^*D)ᴰ D^*` on all the `1`-forms: the sum of `D^* A` over the sites is `0`, and `Σ` vanishes
on the `0`-forms of sum `0`, which `D^*D` and the compression preserve.  So the operators of the
step at `U = 1` built with the two gauge parameters are the same at every current, on all the star
bonds.

## Main statements

* `PairConcrete.Data.gaugeParameterReg_eq_gaugeParameter_of_U_eq_one`: `φ̃ = φ` at `U = 1`.
* `ZeroCouplingSetting.levelRegularGamma_eq_levelStepGamma`: `Γ̃^{(j)}(1, c) = Γ^{(j)}(1, c)`.

## References

Supplement `S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open ConcretePairing GaugeGroup SequenceAverages SequenceOperators

variable {N : ℕ}

/-- **The sum of `D^* A` over the sites is `0`** at the trivial configuration. -/
theorem SequenceOperators.sumConst_Ds1L_one {n : ℕ} [NeZero n] (a : ℂ) (A : Form1 N n) :
    sumConst (Ds1L a 1 A) = 0 := by
  refine funext fun _ ↦ ?_
  simp only [sumConst_apply, Ds1L_apply, Ds1, Dbw]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, sub_eq_zero.2, smul_zero]
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    (Equiv.sum_comp (Equiv.subRight (unit n μ)) (A μ))
  simp [Config.val]

namespace PairConcrete.Data

variable [NeZero N] {S : Lattices.SeqDom} {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}

/-- **The regular gauge parameter is the gauge parameter at `U = 1`** (Supplement
`S-prop:current-terms`(d)), on the torus: that `D^* A` has sum `0` over all the sites
(`sumConst_Ds1L_one`), where `Σ` vanishes, needs the operators on the whole torus,
`d.ΩD = Set.univ`.  On the `𝔤`-valued forms this is `WilsonLoop.regularGaugeParameter_one`. -/
theorem gaugeParameterReg_eq_gaugeParameter_of_U_eq_one (hU : d.U = 1) (hΩ : d.ΩD = Set.univ) :
    d.gaugeParameterReg hG = d.gaugeParameter hG := by
  refine LinearMap.ext fun A ↦ gaugeParameterReg_apply_eq_gaugeParameter_apply
    (W := LinearMap.ker sumConst) (fun l hl ↦ ?_) (fun l _ ↦ ?_) (fun l hl ↦ hl) ?_ ?_
  · rw [hΩ, SequenceOperators.piF0_univ_eq_piFun]
    have h : ∑ x, l x = 0 := congrFun hl (0 : Site _)
    refine funext fun y ↦ ?_
    have h₀ : ∑ x, (fun _ : Unit ↦ l x) = 0 :=
      funext fun _ ↦ (Finset.sum_apply _ _ _).trans h
    refine (Finset.sum_apply () Finset.univ fun x ↦ piFun hG Unit fun _ ↦ l x).symm.trans ?_
    rw [← map_sum, h₀, map_zero]
    rfl
  · rw [hU]
    exact sumConst_Ds1L_one _ _
  · rw [hU]
    exact isUnit_ckern_lap_add_sumConst_one hG (a0_pos S) _
  · rw [hU]
    exact sumConst_Ds1L_one _ _

end PairConcrete.Data

namespace WilsonLoop.ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

/-- **`Γ̃^{(j)}(1, c) = Γ^{(j)}(1, c)`** at every current, on all the star bonds (Supplement
`S-prop:current-terms`(b)): at `U = 1` the two gauge parameters are the same. -/
theorem levelRegularGamma_eq_levelStepGamma (hj : j ≤ n) (c : P.LevelCurrents n m j hj) :
    P.levelRegularGamma n m j hj c = P.levelStepGamma n m j hj 1 c := by
  have h := PairConcrete.Data.gaugeParameterReg_eq_gaugeParameter_of_U_eq_one
    G.lieInput_of_compactSpace (d := (P.levelUnitData n m j hj 1).pair)
    (P.levelUnitData_one_U n m j hj) rfl
  rw [levelRegularGamma, levelRegularForm, h]
  exact (UnitFormData.starGammaOf_eq_starFormOperator_of_isSymm
    (P.isRealUnitAverage_levelUnitData_one n m j hj)
    (isSymm_stepUnitForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      (P.levelCurrentForm n m j hj c))).symm

end WilsonLoop.ZeroCouplingSetting

end CoreLean
