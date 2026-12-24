module

public import CoreLean.RelativeAverageG
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsNearOne

@[expose] public section

/-!
# The configurations near `1` are regular at their steps

Core `prop:relative-average`, `def:average`, `lem:average-domain`: at the trivial configuration
the transports, the loops and the quotients of the paths are `1` and the exponents `0`, so every
condition of the regularity of a configuration at its step (`IsRegularStep`: transports in `G`,
the conditions `GoodAt`, `LoopsGood` of upstream's covariance of the relative average, the loops
in the domain of the average) holds with room.  They are strict inequalities on finitely many
continuous functions of the configuration (`RelativeAverage.continuous_quotG`,
`RelativeAverage.continuousOn_expsG_apply`, `RetainedUnit.continuous_hol`), except the
membership of the transports in `G`, which holds for the configurations with values in `G` whose
quotients are near `1` (`RelativeAverage.G_radius`).  Hence every configuration with values in
`G` near `1` is regular at its step (`MultiscaleAverages.eventually_isRegularStep_nhds_one`).

## Main statements

* `CoreLean.MultiscaleAverages.eventually_isRegularStep_nhds_one`: **the configurations with
  values in `G` near `1` are regular at their steps.**

## References

* Core `prop:relative-average`, `def:average`, `def:group-mean`, `lem:average-domain`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

open RelativeAverage BlockPaths AverageHolo

/-- **The configurations with values in `G` near `1` are regular at their steps** (Core
`prop:relative-average`, `def:average`, `lem:average-domain`): for every closed gauge group `G`,
every radius `r > 0` of the domain of the average and every level `j` of upstream's tower, every
configuration `V` of the level `j` near `1` with values in `G` is regular at its step
(`IsRegularStep G (Average.InBall r)`).  At `V = 1` the quotients of the paths and the loops are
`1` and the exponents `0`; the conditions are strict inequalities on continuous functions of `V`,
and the transports lie in `G` once the quotients are near `1` (`RelativeAverage.G_radius`). -/
theorem eventually_isRegularStep_nhds_one (G : GaugeGroup N) (hGc : IsClosed G.mats) {r : ℝ}
    (hr : 0 < r) (h m k j : ℕ) :
    ∀ᶠ V in 𝓝 (1 : Config N (nn h m k j)), LatticeKappa.IsGField G V →
      IsRegularStep G (Average.InBall r) h j V := by
  obtain ⟨rG, hrG, htrans, -⟩ := G_radius G hGc
  have hquot : ∀ (y : Site (nn h m k (j + 1))) (x : Pts h) (i : Fin (nG h x)),
      ∀ᶠ V in 𝓝 (1 : Config N (nn h m k j)),
        ‖((quotG V (up h m k j y) h x i : GLN) : Mat) - 1‖ < min rG 1 := fun y x i ↦
    (continuous_quotG _ h x i).continuousAt.eventually_norm_units_val_sub_one_lt
      (by simp [quotG, holG]) (lt_min hrG one_pos)
  have hexps : ∀ (y : Site (nn h m k (j + 1))) (x : Pts h),
      ∀ᶠ V in 𝓝 (1 : Config N (nn h m k j)), ‖expsG V (up h m k j y) h x‖ < 1 / 1024 :=
    fun y x ↦ by
      have hc : ContinuousAt (fun V : Config N (nn h m k j) ↦ expsG V (up h m k j y) h x) 1 :=
        continuousAt_pi.2 fun i ↦ (continuousOn_expsG_apply _ h x i).continuousAt <|
          (isOpen_lt ((Units.continuous_val.comp (continuous_quotG _ h x i)).sub
            continuous_const).norm continuous_const).mem_nhds <| by
              simp [quotG, holG]
      have hG1 : ∀ Γ, holG (1 : Config N (nn h m k j)) (up h m k j y) h x Γ = 1 := fun _ ↦
        hol_oneC _
      have e : expsG (1 : Config N (nn h m k j)) (up h m k j y) h x = 0 := funext fun i ↦ by
        simp [expsG, hG1, LogM_one]
      refine hc.norm.eventually (gt_mem_nhds ?_)
      simp only [e, norm_zero]
      norm_num
  have hloop : ∀ (y : Site (nn h m k (j + 1))) (κ : Fin 4) (x : Pts h) (Γ Γ' : Ords (offP h x)),
      ∀ᶠ V in 𝓝 (1 : Config N (nn h m k j)),
        ‖((V.hol (lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) (up h m k j y) κ (2 * h + 1)
          (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < min r 1 := fun y κ x Γ Γ' ↦
    (RetainedUnit.continuous_hol _).continuousAt.eventually_norm_units_val_sub_one_lt
      (hol_oneC _) (lt_min hr one_pos)
  filter_upwards [eventually_all.2 fun y ↦ eventually_all.2 fun x ↦ eventually_all.2 fun i ↦
      hquot y x i, eventually_all.2 fun y ↦ eventually_all.2 fun x ↦ hexps y x,
    eventually_all.2 fun y ↦ eventually_all.2 fun κ ↦ eventually_all.2 fun x ↦
      eventually_all.2 fun Γ ↦ eventually_all.2 fun Γ' ↦ hloop y κ x Γ Γ']
    with V hq he hl hV
  exact
    { isGField := hV
      trans_mem := fun y x ↦ htrans hV fun i ↦ (hq y x i).le.trans (min_le_left _ _)
      goodAt := fun y ↦ ⟨fun x i ↦ (hq y x i).trans_le (min_le_right _ _), he y⟩
      loopsGood := fun y κ x Γ Γ' ↦ (hl y κ x Γ Γ').trans_le (min_le_right _ _)
      loopsIn := fun y κ x Γ Γ' ↦ (hl y κ x Γ Γ').le.trans (min_le_left _ _) }

end MultiscaleAverages

end CoreLean
