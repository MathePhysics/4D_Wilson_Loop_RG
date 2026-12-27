module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.MeanTransportNearOne
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Star.UnitaryRange
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The holomorphic average of a unitary configuration is unitary

The holomorphic average `M^n(𝐔)` (`Scales.complexAverage`) is formed with the series of the
logarithm.  Where it is defined, the loops which enter it lie in the domain of the series.  For a
configuration with unitary values the logarithms are then skew-adjoint, and the average is unitary.
With `CoreLean.GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup` the averages at a real pair
are in `G`, without a condition on the plaquettes in terms of the radius of the logarithm of `G`.

## Main statements

* `CoreLean.RelativeAverage.avgM_mem_unitaryGroup`: one step of the average.
* `CoreLean.WilsonLoop.Scales.IsAverageDefined.mem_unitaryGroup`: the average `M^n(𝐔)`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:average`, `lem:average-domain`,
  `lem:logarithm`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open MultiscaleAverages SFCov AverageHolo LatticePaths BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **One step of the average of a unitary configuration is unitary** (Core `def:average`,
`lem:logarithm`(i)), where its loops are in the domain of the series of the logarithm. -/
theorem RelativeAverage.avgM_mem_unitaryGroup {m : ℕ} [NeZero m] {V : Config N m} {y : Site m}
    {μ : Fin 4} {h : ℕ} (hV : ∀ ν z, (V ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hL : LoopsGood V y μ h) : (avgM V y μ h : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hhol (γ) : (V.hol γ : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Unitary.mem_range_toUnits_iff.1 (Config.hol_mem_subgroup (S := fun _ ↦ True)
      (fun ν z _ _ ↦ Unitary.mem_range_toUnits_iff.2 (hV ν z)) fun _ _ ↦ ⟨trivial, trivial⟩)
  have hβ : IsSelfAdjoint (betaLog V y μ (2 * h + 1) (offP h) (ordG h)) := by
    refine isSelfAdjoint_sum _ fun x _ ↦ isSelfAdjoint_sum _ fun Γ _ ↦ isSelfAdjoint_sum _
      fun Γ' _ ↦ ?_
    have hw : IsSelfAdjoint
        (Average.wt (fun x : Pts h ↦ Ords (offP h x)) (fun x : Pts h ↦ Ords (offP h x)) x) := by
      simp [Average.wt, isSelfAdjoint_iff]
    rw [one_div, Complex.inv_I]
    exact hw.smul (isSelfAdjoint_neg_I_smul_logM (hhol _) (hL x Γ Γ'))
  change ((expU (Complex.I • _) * V.hol _ : GLN) : Mat) ∈ _
  rw [Units.val_mul]
  exact mul_mem (isU_expU_I_smul hβ) (hhol _)

namespace WilsonLoop

open RelativeAverage

/-- The iterated holomorphic averages of a unitary configuration are unitary where they are
defined. -/
theorem Mpow_mem_unitaryGroup {h m k : ℕ} {U : Config N (nn h m k 0)}
    (hU : ∀ μ z, (U μ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) :
    ∀ j ≤ k, ∀ κ y, QGood1 h m k U j κ y →
      (Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j κ y : Mat) ∈
        Matrix.unitaryGroup (Fin N) ℂ
  | 0, _ => fun κ y _ ↦ hU κ y
  | j + 1, hj => fun κ y hy ↦ by
    obtain ⟨-, -, hl, hrec⟩ := hy
    have h42 : 4 * h + 2 ≤ nn h m k j := le_trans (by omega) (hn j (Nat.lt_of_succ_le hj))
    set V := Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j
    have e : Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U (j + 1) κ y =
        avgM (SFAnalytic.boxCfg h V (up h m k j y) κ) (up h m k j y) κ h := by
      change Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j V κ y = _
      rw [Mcfg_LogM]
      exact avgM_local h42 (SFAnalytic.boxCfg_eq h V (up h m k j y) κ)
    rw [e]
    refine avgM_mem_unitaryGroup (fun ν z ↦ ?_)
      ((loopsGood_local h42 (SFAnalytic.boxCfg_eq h V (up h m k j y) κ)).1 hl)
    unfold SFAnalytic.boxCfg
    split_ifs with hb
    · exact Mpow_mem_unitaryGroup hU hn j (by omega) ν z (hrec ν z hb)
    · exact one_mem _

/-- **The average `M^n(𝐔)` of a configuration which is unitary on the two blocks of the bond is
unitary**, where it is defined (Core `def:average`, `lem:average-domain`). -/
theorem Scales.IsAverageDefined.mem_unitaryGroup {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {U : Config N S.size} {c : Fin 4 × Site (S.cellNum n)} (h : S.IsAverageDefined n hn U c)
    (hU : ∀ b ∈ bondsIn (S.bondCells hn c), (U b.1 b.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (S.complexAverage n hn U c.1 c.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hsize : ∀ l, l < S.k → 4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k l := fun l hl ↦ by
    have h := S.two_mul_L_add_two_le (i := l + 1) hl
    have := S.L_pos
    rw [cellNum_eq_nn hl, S.L_eq_two_mul_blockRadius_add_one] at h
    rw [nn_succ _ _ _ _ hl]
    nlinarith
  rw [← complexAverage_congr (Config.eqOnBondsIn_restrictOn _ U)]
  refine Mpow_mem_unitaryGroup (fun μ z ↦ ?_) hsize n hn _ _ h
  simp only [Config.cast_apply, Config.restrictOn]
  split_ifs with hb
  · exact hU _ hb
  · exact one_mem _

end WilsonLoop

end CoreLean
