module

public import CoreLean.WilsonLoop.Core.LocalCubeMargin
public import CoreLean.WilsonLoop.Core.ScalarGalerkin
import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.WilsonLoop.Core.LocalCubeScalar
import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.WilsonLoop.Core.ScalarLiftRow
import CoreLean.WilsonLoop.Core.SmallFieldShellNorm

/-!
# The scalar Galerkin estimate on the data-operator cubes

## Main statements

* `exists_scalarPropagator_bounds_of_le_four`: the shell norm of run B's scalar propagator and the
  lifted row of run A's, uniform in the local sequences, the cube, its enlargement and the field.
* `exists_scalarGalerkin_bound_of_le_four`: the scalar Galerkin estimate on the same cubes, which
  follows from these two estimates.
* `exists_scalarPropagator_bounds`, `exists_scalarGalerkin_bound`: the two theorems on the cubes of
  the data operators.

## Implementation notes

The data operators use the local sequence of the cube itself, so the enlargement is `b = 0`. The
residual of the form defect uses the enlargements `b ≤ 4` of Core `def:walk-cubes`(ii). The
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

/-- The one-run estimates for Supplement `prop:data-operators`(i) on the local cubes with the
enlargements `b ≤ 4` of Core `def:walk-cubes`(ii): the shell norm of run B's scalar propagator
(Core `thm:propagators`(iv), (v)) and the lifted row of run A's. The second applies run A's
propagator to the cut average of a divergence and a scaled value on run B's lattice
([WL] `eq:lift-tails`). The average of a divergence is again a divergence up to the curvature, so
the value and divergence estimates of run A suffice. Invertibility and the mapping properties of the
average and the lift are not part of the statement:
`exists_scalarGalerkinEstimates_of_onLocalCubes` proves them. -/
theorem exists_scalarPropagator_bounds_of_le_four (hG : G.LieInput) (L : ℕ) (hodd : Odd L)
    (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasScalarPropagatorBounds hG U D β δ K := by
  obtain ⟨m₁, a₁, r₁, ha₁, hr₁, hshell⟩ := exists_shellNorm_Gp_le hG L hodd hL
  obtain ⟨m₂, a₂, r₂, C₂, ha₂, hr₂, hC₂, hrun⟩ := exists_hasScalarRunBounds hG L hodd hL
  obtain ⟨a₃, C₃, ha₃, hC₃, hlift⟩ :=
    SeqDom.IsLocalShift.exists_lift_bound (N := N) ((L - 1) / 2)
  obtain ⟨a₄, ha₄, htrans⟩ := exists_trans_mem_of_onLocalCubes hG L
  let α := min (min a₁ a₂) (min a₃ a₄)
  have hα₁ : α ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hα₂ : α ≤ a₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hα₃ : α ≤ a₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hα₄ : α ≤ a₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max m₁ m₂ + 1, 2, 0, α, min 1 (min r₁ r₂), by positivity,
    ⟨by positivity, min_le_left _ _⟩, fun β hβ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hshell⟩ := hshell β hβ
  refine ⟨C₁ + C₃ * C₂, by positivity, fun δ hδ ↦ ?_⟩
  have hδ₁ : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδr₁ : δ ≤ r₁ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr₂ : δ ≤ r₂ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hlog hU hV hb
  have hm₁ : m₁ ≤ m := by omega
  have hm₂ : m₂ ≤ m := by omega
  have cubes {P} {m' e' : ℕ} (hm' : m' ≤ m) (he' : e' ≤ e) (H : OnLocalCubes G L m' e' 0 α δ P) :=
    H S hSL s e m b hme heM j hj hj₀ c U hm' he' hd hT hw hlog hU hV
  obtain ⟨⟨Ω, hD, hB⟩, hE, hA⟩ :=
    cubes (Nat.zero_le _) he (onLocalCubes_isSmallNear G L (by omega) α δ)
  obtain ⟨-, j', hcut, hsc⟩ :=
    cubes (by omega) (Nat.zero_le _) (onLocalCubes_isSmallNearCut G L α δ) hb
  have ht := cubes (Nat.zero_le _) (Nat.zero_le _) ((htrans 0 0 0 δ).mono le_rfl le_rfl le_rfl hα₄)
  have hrunA := hrun _ (by exact hSL) (by exact hm₂) _ _ (hA.mono hα₂)
  rw [hE] at hrunA
  refine ⟨fun w f hf v ↦ ?_, ?_⟩
  · have h₁ := hshell _ (by exact hSL) (by exact hm₁) Ω U (hB.mono hα₁) w w.2 f hf v v.2
    rw [← hD] at h₁
    refine h₁.trans ?_
    have hℓ := SeqDom.sp_pos (k := S.k + 1) S.Lpos
      ((s.cubeShift b hme heM hj c hj₀).fine.toDomSeq.sc v)
    have hd := (s.cubeShift b hme heM hj c hj₀).fine.dF_nonneg v w
    have h₂ : 0 ≤ C₃ * C₂ := by positivity
    unfold SeqDom.IsLocalShift.formSpacing
    gcongr
    linarith
  · refine (hlift (WalkLocal.cubeSpec S e m b hme heM j hj c).toSeqDom (by subst hSL; rfl)
      (s.cubeShift b hme heM hj c hj₀) G hG j' U (hcut.mono hα₃) hsc ht r₂ C₂ δ hC₂.le
      ⟨hδ.1.le, hδ₁⟩ hδr₂ hrunA).mono fun y w ↦ ?_
    refine mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun v _ ↦ ?_)
    have hℓ (v) : 0 < (s.cubeShift b hme heM hj c hj₀).formSpacing v := SeqDom.sp_pos S.Lpos _
    have := hℓ y
    have := hℓ w
    positivity

/-- The one-run estimates for Supplement `prop:data-operators`(i) on the local sequence of the cube
itself. This is `exists_scalarPropagator_bounds_of_le_four` without enlargement. -/
theorem exists_scalarPropagator_bounds (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b = 0 →
        t.HasScalarPropagatorBounds hG U D β δ K := by
  obtain ⟨m₀, e₀, d₀, α, δ₁, hα, hδ₁, h⟩ := exists_scalarPropagator_bounds_of_le_four hG L hodd hL
  refine ⟨m₀, e₀, d₀, α, δ₁, hα, hδ₁, fun β hβ ↦ ?_⟩
  obtain ⟨K, hK, h⟩ := h β hβ
  exact ⟨K, hK, fun δ hδ ↦ (h δ hδ).imp fun _ _ _ _ hP hb ↦ hP (by omega)⟩

/-- Supplement `eq:scalar-galerkin-bound` on the local cubes with the enlargements `b ≤ 4`, at
every rate up to a common one and with the full output rate `δ / 3`. The defect sources are those of
`prop:scalar-defect` at unit penalty. The one-run estimates come from
`exists_scalarPropagator_bounds_of_le_four`. -/
theorem exists_scalarGalerkin_bound_of_le_four (hG : G.LieInput) (L : ℕ) (hodd : Odd L)
    (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ F : ℝ, 0 < F ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasScalarGalerkinBound hG U D β δ F := by
  obtain ⟨m₀, e₀, d₀, α₁, δ₁, hα₁, hδ₁, hprop⟩ :=
    exists_scalarPropagator_bounds_of_le_four hG L hodd hL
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
    hw hlog hU hV hb β δ K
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

/-- Supplement `eq:scalar-galerkin-bound` on the local sequence of the cube itself. This is
`exists_scalarGalerkin_bound_of_le_four` without enlargement. -/
theorem exists_scalarGalerkin_bound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ F : ℝ, 0 < F ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b = 0 →
        t.HasScalarGalerkinBound hG U D β δ F := by
  obtain ⟨m₀, e₀, d₀, α, δ₁, hα, hδ₁, h⟩ := exists_scalarGalerkin_bound_of_le_four hG L hodd hL
  refine ⟨m₀, e₀, d₀, α, δ₁, hα, hδ₁, fun β hβ δ hδ ↦ ?_⟩
  obtain ⟨F, hF, h⟩ := h β hβ δ hδ
  exact ⟨F, hF, h.imp fun _ _ _ _ hP hb ↦ hP (by omega)⟩

end CoreLean.WilsonLoop
