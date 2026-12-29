module

public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast

/-!
# The operators of the levels under a change of units

Two torus sequences with the same half-width `h` of the blocks and the same fine lattice
(`m + k = m' + k'`) read the same lattices `T^{(j)}`, `j ≤ k, k'`, with sizes which are equal only
propositionally (`MultiscaleAverages.nn_eq_nn`): the torus `𝕋_m` of the chain of the step `n + 1`
and the torus `𝕋_{m+n-j}` of the chain of the step `j + 1` ([WL], the proof of
`lem:infinite-volume`, the change of units).  The operators of the levels (Supplement
`S-eq:linear-setting`, `S-sec:symbols`) are dimensionless: at the transported configuration, the
coarse gauge action `D̄_j` and the step `Q̃_j` are the transported ones, conjugated by the
transports of the `𝔤`-valued `ℓ²` forms (`GaugeGroup.LieSpace.castL2`, `castForm1L2`), and so is
the composite `Q_j = Q̃_{j-1} ⋯ Q̃_0` of the steps.

## Main statements

* `GaugeGroup.LieSpace.compressForm1L2_arrowCongr_castₗ`: the compression to `𝔤` of a map of
  upstream's `1`-forms transported along equalities of sizes is the transported compression.
* `levelGaugeAction_cast`, `levelStep_cast`: **`D̄_j` and `Q̃_j` at the transported configuration
  are the transported operators.**
* `seqComp_levelStep_comp_castForm1L2`: so is the composite `Q_j` of the steps.
* `isIntertwiningMap_castL2`, `isIntertwiningMap_castForm1L2`: the transports intertwine the
  translations of the lattice with their transports.

## Implementation notes

The averaged configurations are transported by `MultiscaleAverages.Mpow_cast`, the linear parts
of the relative averages by `MultiscaleAverages.Qstep_cast`, and the covariant derivative by
`covariantDerivative_cast`; the compression commutes with the transports by `subst`.

## References

* Supplement `S-eq:linear-setting`, `S-sec:symbols` ("The operators").
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

/-- **The compression to `𝔤` commutes with the transports along equalities of sizes**: the
compression of a map of upstream's `1`-forms conjugated by the transports `Form1.castₗ` is the
compression conjugated by the transports `castForm1L2` of the `𝔤`-valued `ℓ²` `1`-forms. -/
theorem compressForm1L2_arrowCongr_castₗ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] [NeZero n₁]
    [NeZero n₁'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁') (T : Form1 N n₀ →ₗ[ℂ] Form1 N n₁) :
    compressForm1L2 hG (((Form1.castₗ e₀).arrowCongr (Form1.castₗ e₁) T).restrictScalars ℝ) =
      (castForm1L2 hG e₀).toLinearEquiv.arrowCongr (castForm1L2 hG e₁).toLinearEquiv
        (compressForm1L2 hG (T.restrictScalars ℝ)) := by
  subst e₀ e₁
  rfl

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup LieSpace MultiscaleAverages

variable {h m k h' m' k' : ℕ} (hh : h = h') (hmk : m + k = m' + k')
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))

/-- **The coarse gauge action `D̄_j` at the transported configuration is the transported one**:
for two sequences with the same fine lattice, `D̄_j` at `U` read on the second is `T₁ D̄_j T₀⁻¹`,
with `T₀`, `T₁` the transports of the `𝔤`-valued `0`-forms and `1`-forms of `T^{(j)}`,
`j ≤ k, k'`: the averaged configuration is transported (`Mpow_cast`), and so is the covariant
derivative (`covariantDerivative_cast`). -/
theorem levelGaugeAction_cast {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k') :
    levelGaugeAction hG h' m' k' inN log
        (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))) j =
      (castL2 hG (nn_eq_nn hh hmk hj hj')).toLinearEquiv.arrowCongr
        (castForm1L2 hG (nn_eq_nn hh hmk hj hj')).toLinearEquiv
        (levelGaugeAction hG h m k inN log U j) := by
  subst hh
  rw [levelGaugeAction, levelGaugeAction, Mpow_cast rfl hmk inN log U hj hj',
    covariantDerivative_cast]

/-- **The step `Q̃_j` at the transported configuration is the transported one**: for two
sequences with the same fine lattice, `Q̃_j` at `U` read on the second is `T_{j+1} Q̃_j T_j⁻¹`,
with `T_j` the transport of the `𝔤`-valued `1`-forms of `T^{(j)}`, `j + 1 ≤ k, k'`: the averaged
configuration is transported (`Mpow_cast`), and so are the linear part of the relative average
(`Qstep_cast`) and its compression (`compressForm1L2_arrowCongr_castₗ`). -/
theorem levelStep_cast {j : ℕ} (hj : j + 1 ≤ k) (hj' : j + 1 ≤ k') :
    levelStep hG h' m' k' inN log (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))) j =
      (castForm1L2 hG (nn_eq_nn hh hmk (Nat.le_of_succ_le hj)
          (Nat.le_of_succ_le hj'))).toLinearEquiv.arrowCongr
        (castForm1L2 hG (nn_eq_nn hh hmk hj hj')).toLinearEquiv
        (levelStep hG h m k inN log U j) := by
  subst hh
  rw [levelStep, levelStep, levelStepAt, levelStepAt,
    Mpow_cast rfl hmk inN log U (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hj'),
    Qstep_cast rfl _ (nn_eq_nn rfl hmk hj hj'), ← map_smul, compressForm1L2_arrowCongr_castₗ]

/-- **The composite `Q_j = Q̃_{j-1} ⋯ Q̃_0` of the steps at the transported configuration is the
transported one**, `j ≤ k, k'`: `Q_j' T_0 = T_j Q_j` (`levelStep_cast`, step by step). -/
theorem seqComp_levelStep_comp_castForm1L2 [NeZero N] :
    ∀ {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k'),
      seqComp (levelStep hG h' m' k' inN log
          (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _)))) j ∘ₗ
        (castForm1L2 hG
          (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))).toLinearEquiv.toLinearMap =
      (castForm1L2 hG (nn_eq_nn hh hmk hj hj')).toLinearEquiv.toLinearMap ∘ₗ
        seqComp (levelStep hG h m k inN log U) j
  | 0, _, _ => rfl
  | j + 1, hj, hj' => by
    rw [seqComp_succ, seqComp_succ, LinearMap.comp_assoc,
      seqComp_levelStep_comp_castForm1L2 (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hj'),
      ← LinearMap.comp_assoc, levelStep_cast hG hh hmk inN log U hj hj']
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

section Translations

variable {H : Type*} [AddCommGroup H] {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
  {φ : H →+ Site n} {φ' : H →+ Site n'}

/-- **The transport of the `𝔤`-valued `0`-forms intertwines the translations** through `φ` and
through its transport `φ'`. -/
theorem isIntertwiningMap_castL2 (hφ : ∀ a, φ' a = (φ a).cast e) :
    (siteTranslationRep φ hG).IsIntertwiningMap (siteTranslationRep φ' hG)
      (castL2 hG e).toLinearEquiv.toLinearMap := by
  subst e
  obtain rfl : φ' = φ := AddMonoidHom.ext hφ
  rw [castL2_rfl]
  exact Representation.isIntertwiningMap_id _

/-- **The transport of the `𝔤`-valued `1`-forms intertwines the translations** through `φ` and
through its transport `φ'`. -/
theorem isIntertwiningMap_castForm1L2 (hφ : ∀ a, φ' a = (φ a).cast e) :
    (bondTranslationRep φ hG).IsIntertwiningMap (bondTranslationRep φ' hG)
      (castForm1L2 hG e).toLinearEquiv.toLinearMap := by
  subst e
  obtain rfl : φ' = φ := AddMonoidHom.ext hφ
  rw [castForm1L2_rfl]
  exact Representation.isIntertwiningMap_id _

end Translations

end WilsonLoop

end CoreLean
