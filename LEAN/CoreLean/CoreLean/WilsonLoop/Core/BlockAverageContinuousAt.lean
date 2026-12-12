import CoreLean.WilsonLoop.Core.BlockAverageLocality

/-!
# The average is continuous where the loops lie strictly inside the ball

At a configuration whose loops at a bond `c` lie strictly inside the ball of radius `r < 1`, the
average `M(U)(c)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`;
`Config.blockAverage`) takes the first branch of `eq:average` near `U`, and there it is
`e^{iβ_c(U)} U([c])` with `β_c` a weighted sum of logarithms of the loops, which lie in the ball
where the logarithm series is continuous.  So `M(U)(c)` is continuous along every family of
configurations whose values on the positive bonds are continuous
(`Config.continuousAt_blockAverage_apply`), for every `L`.  For odd `L` it is even analytic
(`Config.analyticAt_blockAverage_apply`); upstream's
`Average.continuousOn_avg_inBall` is the continuity on the closed set `⋂_c 𝒪_c` for families
continuous in the topology of the units.

## Main statements

* `CoreLean.Config.continuousAt_blockAverage_apply`.

## References

* Core `def:average`, `eq:average`, `lem:chart`(iv).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Config

open AverageHolo BlockPaths LatticePaths WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The average is continuous where the loops lie strictly inside the ball** (Core,
`def:average`): for `r < 1` and every `L`, along a family of configurations whose values on the
positive bonds are continuous at `p₀`, with the loops of the bond `c` strictly inside the ball of
radius `r` at `p₀`, `p ↦ M(U p)(c)` is continuous at `p₀`.  Near `p₀` the average takes the first
branch of `eq:average`, `e^{iβ_c} U([c])`, and the logarithms of the loops are continuous
(`analyticOnNhd_LogM`). -/
theorem continuousAt_blockAverage_apply {r : ℝ} (hr : r < 1) {L : ℕ} [NeZero (L * n)]
    {X : Type*} [TopologicalSpace X] {U : X → Config N (L * n)} {p₀ : X}
    (hU : ∀ σ w, ContinuousAt (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) {μ : Fin 4} {y : Site n}
    (h : (U p₀).AvgLoopsLtAt r L μ y) :
    ContinuousAt (fun p ↦ (((U p).blockAverage r L μ y : GLN) : Mat)) p₀ := by
  have hβ : ContinuousAt (fun p ↦ Average.beta Average.logU
      (fun x Γ ↦ (U p).hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
      (fun x ↦ (U p).hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
      (fun x Γ' ↦ (U p).hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
        (ordG (L / 2) x Γ') 0)) ((U p).hol (segZ μ (scaleSite L y) (L : ℤ)))) p₀ := by
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun Γ _ ↦
      tendsto_finsetSum _ fun Γ' _ ↦ ?_
    have hl : ContinuousAt (fun p ↦ LogM (((U p).hol (lpathZ (scaleSite L y) μ (L : ℤ)
        (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) : Mat)) p₀ :=
      (analyticOnNhd_LogM _ ((h x Γ Γ').trans hr)).continuousAt.comp
        (f := fun p ↦ (((U p).hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2))
          (ordG (L / 2)) x Γ Γ') : GLN) : Mat)) (continuousAt_hol hU _)
    simp only [loop_eq_holZ, Average.logU]
    exact (hl.const_smul (1 / Complex.I : ℂ)).const_smul
      (Average.wt (fun x ↦ Ords (offP (L / 2) x)) (fun x ↦ Ords (offP (L / 2) x)) x)
  have hk := continuousAt_hol hU (segZ μ (scaleSite L y) (L : ℤ))
  refine (((Units.continuous_val.comp continuous_expU).continuousAt.comp
    (hβ.const_smul Complex.I)).mul hk).congr ((eventually_avgLoopsLtAt hU h).mono fun p hp ↦ ?_)
  change _ = ((avgZ (Average.InBall r) Average.logU (U p) (scaleSite L y) μ (L : ℤ)
    (offP (L / 2)) (ordG (L / 2)) : GLN) : Mat)
  unfold avgZ Average.avg
  split_ifs with hc
  · rfl
  · exact absurd (fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact (hp x Γ Γ').le) hc

end Config

end CoreLean
