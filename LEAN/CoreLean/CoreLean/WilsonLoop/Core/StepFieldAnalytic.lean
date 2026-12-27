module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinatesAnalytic
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Proof.PlaquetteTestAnalytic

/-!
# The field of a step is real-analytic in the fluctuation

The field `eq:step-field` of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`) is `V_n(A; W) = Ψ(W, g_n A)` on `𝖻(Ω_{n+1})`, completed by `V^{out}_n`
(`HistoryTests.stepField`).  At a point `(W, V^{out}_n)` of the coordinate setting at `a_8`
(`HistoryTests.IsStepCoordinatePoint`), it is real-analytic in `A` at every fluctuation with
`‖g_n A‖_∞ ≤ a_8`, since the coordinates are (`IsCoordinateSetting.analyticAt_fluctCoord_apply`);
so are its plaquettes and their deviations `|V_n(A; W)(∂p) - 1|²` from `1`.  The domain
`g_n ‖A‖_∞ ≤ a` of the fluctuations is convex.

## Main statements

* `convex_fluctDomain`: the domain of the fluctuations is convex.
* `HistoryTests.IsStepCoordinatePoint.analyticAt_stepField_apply`: the values of `V_n(A; W)`.
* `HistoryTests.IsStepCoordinatePoint.analyticAt_sq_plaqDev_stepField`: `|V_n(A; W)(∂p) - 1|²`.

## References

* Core `thm:step-identity`, `eq:step-field`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The domain of the fluctuations is convex** (Core, `thm:step-identity`): for `g ≥ 0` the
fluctuations with `g ‖A(b)‖ ≤ a` at every bond form an intersection of sublevel sets of convex
functions. -/
theorem convex_fluctDomain {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {g : ℝ} (hg : 0 ≤ g)
    (a : ℝ) : Convex ℝ (fluctDomain hG (β := β) g a) := by
  have e : fluctDomain hG (β := β) g a = ⋂ b, {A | g * ‖val (A b)‖ ≤ a} := by
    ext A
    simp only [mem_fluctDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine convex_iInter fun b ↦ ?_
  have h := (((convexOn_norm convex_univ).comp_linearMap
    (val (hG := hG) ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : β ↦ LieSpace hG) b)).smul
      hg).convex_le a
  convert h using 1
  ext A
  simp [smul_eq_mul]

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} {ε a₈ : ℝ}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}

omit [CompactSpace G.carrier] in
variable (H ℓ hLR Ω) in
/-- The variable `B̃ = g_n A` of the coordinates is linear in `A`, hence real-analytic. -/
theorem analyticAt_stepScaledFluct (g : ℝ) (A₀ : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    AnalyticAt ℝ (H.stepScaledFluct ℓ hLR Ω g) A₀ :=
  (g • ContinuousLinearMap.pi fun b : (ℓ.stepCoordinateSets hLR Ω).starBonds ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℓ.regionUnitBonds Ω ↦ LieSpace H.cubeTest.hG)
      ⟨b.1, ℓ.starBonds_stepCoordinateSets hLR Ω ▸ b.2⟩).analyticAt A₀

namespace IsStepCoordinatePoint

variable (h : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a₈ w Vo) {g : ℝ}
  {A₀ : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
  (hA₀ : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A₀)‖ ≤ a₈)
include h hA₀

/-- **The field of a step is real-analytic in the fluctuation** (Core, `thm:step-identity`,
`thm:fluctuation-coordinates`): at a point in the coordinate setting at `a_8`, the value of
`V_n(A; W)` at every bond, as a matrix, is real-analytic in `A` at every `A₀` with
`‖g_n A₀‖_∞ ≤ a_8`: on `𝖻(Ω_{n+1})` it is a value of the coordinates `Ψ(W, g_n A)`
(`IsCoordinateSetting.analyticAt_glue_fluctCoord_apply`), and off it a value of `V^{out}_n`. -/
theorem analyticAt_stepField_apply (μ : Fin 4) (x : Site (C.cellNum n)) :
    AnalyticAt ℝ (fun A ↦ ((H.stepField ℓ hLR Ω W V g A w Vo μ x : GLN) : Mat)) A₀ := by
  have hm := C.three_le_cellNum_succ hk
  simp only [stepField, GField.cast_apply_eq]
  exact (h.isCoordinateSetting.analyticAt_glue_fluctCoord_apply H.cubeTest.hr C.odd_L (by omega)
    h.a₈_le hA₀ _ μ _).comp (analyticAt_stepScaledFluct H ℓ hLR Ω g A₀)

/-- **The deviations of the plaquettes of the field of a step are real-analytic in the
fluctuation**: `A ↦ |V_n(A; W)(∂p) - 1|²` at every `A₀` with `‖g_n A₀‖_∞ ≤ a_8`
(`analyticAt_stepField_apply`, `analyticAt_sq_plaqDev`). -/
theorem analyticAt_sq_plaqDev_stepField (p : Site (C.cellNum n) × Fin 4 × Fin 4) :
    AnalyticAt ℝ (fun A ↦ (plaqDev (H.stepField ℓ hLR Ω W V g A w Vo) p : ℝ) ^ 2) A₀ :=
  analyticAt_sq_plaqDev (fun μ x ↦ h.analyticAt_stepField_apply hA₀ μ x) p

end IsStepCoordinatePoint

end HistoryTests

end CoreLean.WilsonLoop
