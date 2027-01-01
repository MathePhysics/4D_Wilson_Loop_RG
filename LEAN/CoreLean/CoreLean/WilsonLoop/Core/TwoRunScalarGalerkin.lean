module

public import CoreLean.WilsonLoop.Core.LocalCubeMargin
public import CoreLean.WilsonLoop.Core.ScalarGalerkin
import CoreLean.WilsonLoop.Core.LocalCubeScalar

/-!
# The scalar Galerkin estimate on the data-operator cubes

## Main statements

* `exists_scalarPropagator_bounds`: the shell norm of run B's scalar propagator and the lifted row
  of run A's, uniform in the local sequences, the cube and the field. It is open here.
* `exists_scalarGalerkin_bound`: the scalar Galerkin estimate on the cubes of the data operators,
  which follows from these two estimates.

## Implementation notes

The data operators use the local sequence of the cube itself, so the enlargement is `b = 0`. The
smallness threshold and the largest rate precede the Hölder exponent, as in Supplement
`def:two-local-sequences`. The constant of the two estimates depends on the exponent and not on the
rate, since a bound at the largest rate holds at every smaller one.

## References

Supplement `def:two-local-sequences`, `prop:scalar-defect`, `prop:data-operators`(i),
Core `thm:small-field`, `thm:propagators`(iv), (v), [WL] `eq:lift-tails`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SFBounds Real

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The one-run estimates for Supplement `prop:data-operators`(i) on the local sequence of a cube:
the shell norm of run B's scalar propagator and the lifted row of run A's. They are open here. The
first is expected from the walk bounds of Core `thm:small-field` and `thm:propagators`(iv), (v) on
the local sequences. The second applies run A's propagator to the cut average of a divergence and a
scaled value on run B's lattice. It is expected from the same bounds together with the lift argument
in the proof of `prop:data-operators`(i) ([WL] `eq:lift-tails`), which controls the transports
inside the blocks and across their faces. Invertibility and the mapping properties of the average
and the lift are not part of the statement:
`exists_scalarGalerkinEstimates_of_onLocalCubes` proves them. -/
theorem exists_scalarPropagator_bounds (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b = 0 →
        t.HasScalarPropagatorBounds hG U D β δ K := by
  sorry

/-- Supplement `eq:scalar-galerkin-bound` on the local sequences of a cube, at every rate up to a
common one and with the full output rate `δ / 3`. The defect sources are those of
`prop:scalar-defect` at unit penalty. The one-run estimates come from
`exists_scalarPropagator_bounds`, which is open. -/
theorem exists_scalarGalerkin_bound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ F : ℝ, 0 < F ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b = 0 →
        t.HasScalarGalerkinBound hG U D β δ F := by
  obtain ⟨m₀, e₀, d₀, α₁, δ₁, hα₁, hδ₁, hprop⟩ := exists_scalarPropagator_bounds hG L hodd hL
  obtain ⟨α₂, hα₂, hdefect⟩ := exists_scalarDefect_sources_of_onLocalCubes G L
  obtain ⟨α₃, hα₃, hunits⟩ := exists_scalarGalerkinEstimates_of_onLocalCubes hG L hL
  refine ⟨m₀, e₀, d₀, min α₁ (min α₂ α₃), δ₁, lt_min hα₁ (lt_min hα₂ hα₃), hδ₁, ?_⟩
  intro β hβ δ hδ
  obtain ⟨K, hK, hprop⟩ := hprop β hβ
  obtain ⟨C, hC, hdefect⟩ := hdefect 1 β one_pos hβ
  have hc := summationC1_pos (show 1 ≤ L by omega) (α := 1 / 3) (δ := δ)
    (by have := hδ.1; positivity)
  refine ⟨SeqDom.IsLocalShift.scalarGalerkinConst L β δ K C, ?_, ?_⟩
  · unfold SeqDom.IsLocalShift.scalarGalerkinConst formGalerkinConst
    positivity
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hlog hU hV hb
  have hest := (hunits m₀ e₀ d₀ δ).mono le_rfl le_rfl le_rfl
    ((min_le_right α₁ _).trans (min_le_right _ _)) S hSL s e m b hme heM j hj hj₀ c U hm he hd hT
    hw hlog hU hV (by omega) β δ K
    ((hprop δ hδ).mono le_rfl le_rfl le_rfl (min_le_left _ _) S hSL s e m b hme heM j hj hj₀ c U
      hm he hd hT hw hlog hU hV hb)
  have hsrc := (hdefect m₀ e₀ d₀ δ).mono le_rfl le_rfl le_rfl
    ((min_le_right α₁ _).trans (min_le_left _ _)) S hSL s e m b hme heM j hj hj₀ c U hm he hd hT
    hw hlog hU hV
  subst hSL
  have hRM := WalkLocal.cubeSpec_RM S hme heM hj c (b := b)
  have hl := log_nonneg (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos)
  have hδ₀ := hδ.1
  refine SeqDom.IsLocalShift.scalarGalerkin_of_scalarDefect_fullRate hβ
    ⟨hδ₀, hδ.2.trans hδ₁.2⟩ hK ?_ ?_ hest hsrc
  · refine ((summationR1_anti_of_mul_le S.Lpos (by positivity) (by linarith)).trans
      ((le_max_right _ _).trans hw)).trans_eq hRM.symm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hRM.symm.le (by positivity))
    change (2 + β) * log S.L ≤ _
    nlinarith [hβ.2, mul_nonneg (sub_nonneg.2 hβ.2.le) hl]

end CoreLean.WilsonLoop
