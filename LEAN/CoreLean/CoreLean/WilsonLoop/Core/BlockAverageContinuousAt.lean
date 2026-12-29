module

public import CoreLean.WilsonLoop.Core.BlockAverageLocality

/-!
# The average is continuous where the loops lie strictly inside the ball

At transports whose loops lie strictly inside the ball of radius `r ≤ 1` about `1`, the average
`M(U)(c)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) takes the first
branch of `eq:average` nearby, and there it is `e^{iβ_c} U([c])` with `β_c` a weighted sum of
logarithms of the loops, which lie in the ball `‖W - 1‖ < 1` where the logarithm series is
holomorphic (`lem:logarithm`(i)).  So the average depends continuously on transports which depend
continuously on a parameter (`Average.continuousAt_avg_of_lt`), and `M(U)(c)` is continuous along
every family of configurations whose values on the positive bonds are continuous
(`Config.continuousAt_blockAverage_apply`), for every `L`.  For odd `L` it is even analytic
(`Config.analyticAt_blockAverage_apply`); `WilsonLoop.Average.continuousOn_avg_inBall` is the
continuity on the closed set on which every loop lies in the closed ball, for `r < 1`.

## Main statements

* `CoreLean.Average.continuousAt_avg_of_lt`: the average is continuous at transports whose loops
  lie strictly inside the ball.
* `CoreLean.Config.continuousAt_blockAverage_apply`: the same for the block average along a family
  of configurations.

## References

* Core `def:average`, `eq:average`, `lem:logarithm`(i).
-/

@[expose] public section

open Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- **The average is continuous where the loops lie strictly inside the ball** (Core
`def:average`): for `r ≤ 1`, at a point `a₀` at which the transports depend continuously on the
parameter and every loop `ℓ_c(x, Γ, Γ')` lies strictly inside the ball of radius `r` about `1`,
the average `M(c)` of `eq:average` with the ball `‖W - 1‖ ≤ r` and the logarithm series is
continuous at `a₀`: near `a₀` it takes the first branch, `e^{iβ_c} U([c])`, and the logarithms of
the loops are continuous (`analyticOnNhd_LogM`, `lem:logarithm`(i)). -/
theorem continuousAt_avg_of_lt {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : r ≤ 1)
    {g : α → ∀ x, P x → GLN} {h : α → ι → GLN} {g' : α → ∀ x, P' x → GLN} {k : α → GLN} {a₀ : α}
    (hg : ∀ x Γ, ContinuousAt (fun a ↦ g a x Γ) a₀) (hh : ∀ x, ContinuousAt (fun a ↦ h a x) a₀)
    (hg' : ∀ x Γ', ContinuousAt (fun a ↦ g' a x Γ') a₀) (hk : ContinuousAt k a₀)
    (hlt : ∀ x Γ Γ', ‖(loop (g a₀) (h a₀) (g' a₀) (k a₀) x Γ Γ' : Mat) - 1‖ < r) :
    ContinuousAt (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a)) a₀ := by
  have hl : ∀ x Γ Γ', ContinuousAt
      (fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) a₀ :=
    fun x Γ Γ' ↦ Units.continuous_val.continuousAt.comp
      ((((hg x Γ).mul (hh x)).mul (hg' x Γ').inv).mul hk.inv)
  have hβ : ContinuousAt (fun a ↦ beta logU (g a) (h a) (g' a) (k a)) a₀ := by
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun Γ _ ↦
      tendsto_finsetSum _ fun Γ' _ ↦ ?_
    have hlog : ContinuousAt
        (fun a ↦ LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) a₀ :=
      (analyticOnNhd_LogM _ ((hlt x Γ Γ').trans_le hr)).continuousAt.comp
        (f := fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) (hl x Γ Γ')
    exact (hlog.const_smul (1 / Complex.I : ℂ)).const_smul (wt P P' x)
  have hin : ∀ᶠ a in 𝓝 a₀, ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ') :=
    eventually_all.2 fun x ↦ eventually_all.2 fun Γ ↦ eventually_all.2 fun Γ' ↦
      (((hl x Γ Γ').sub continuousAt_const).norm.eventually_lt continuousAt_const
        (hlt x Γ Γ')).mono fun _ ha ↦ ha.le
  refine ((continuous_expU.continuousAt.comp (hβ.const_smul Complex.I)).mul hk).congr
    (hin.mono fun a ha ↦ ?_)
  simp only [avg]
  split_ifs
  rfl

end Average

namespace Config

open AverageHolo BlockPaths LatticePaths WilsonLoop

variable {n : ℕ}

/-- **The block average is continuous where the loops lie strictly inside the ball** (Core,
`def:average`): for `r ≤ 1` and every `L`, along a family of configurations whose values on the
positive bonds are continuous at `p₀`, with the loops of the bond `c` strictly inside the ball of
radius `r` at `p₀`, `p ↦ M(U p)(c)` is continuous at `p₀` (`Average.continuousAt_avg_of_lt`). -/
theorem continuousAt_blockAverage_apply {r : ℝ} (hr : r ≤ 1) {L : ℕ} [NeZero (L * n)]
    {X : Type*} [TopologicalSpace X] {U : X → Config N (L * n)} {p₀ : X}
    (hU : ∀ σ w, ContinuousAt (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) {μ : Fin 4} {y : Site n}
    (h : (U p₀).AvgLoopsLtAt r L μ y) :
    ContinuousAt (fun p ↦ (((U p).blockAverage r L μ y : GLN) : Mat)) p₀ := by
  have hc : ∀ γ, ContinuousAt (fun p ↦ (U p).hol γ) p₀ := fun γ ↦
    Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.2 (continuousAt_hol hU γ)
  refine Units.continuous_val.continuousAt.comp (f := fun p ↦ (U p).blockAverage r L μ y)
    (Average.continuousAt_avg_of_lt hr (fun _ _ ↦ hc _) (fun _ ↦ hc _) (fun _ _ ↦ hc _) (hc _)
      fun x Γ Γ' ↦ ?_)
  rw [loop_eq_holZ]
  exact h x Γ Γ'

end Config

end CoreLean
