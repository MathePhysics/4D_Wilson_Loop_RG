module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Star.UnitaryRange
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The rows of two families of data

For data `V`, `V₀` near each other the rows `(1/i) log(V V₀⁻¹)` (`layerRows`, `bondRows`) are
holomorphic in both arguments, and they are in `𝔤` where the two values are unitary and the rows are
in `𝔤^c`.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_layerRows_pair`: the rows of two holomorphic families.
* `CoreLean.WilsonLoop.layerRows_mem_lie`: the rows of unitary values.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:logarithm`, `lem:chart`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {ι : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The rows of two holomorphic families are holomorphic** where the logarithm is that of the
series about `1` (Core `lem:logarithm`). -/
theorem analyticAt_layerRows_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V V₀ : E → ι → GLN} {e₀ : E} {c : ι} (hV : AnalyticAt ℂ (fun e ↦ (V e c : Mat)) e₀)
    (hV₀ : AnalyticAt ℂ (fun e ↦ (V₀ e c : Mat)) e₀)
    (h : ‖((V e₀ c * (V₀ e₀ c)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun e ↦ layerRows (V e) (V₀ e) c) e₀ := by
  have h₁ : AnalyticAt ℂ (fun e ↦ ((V e c * (V₀ e c)⁻¹ : GLN) : Mat)) e₀ := by
    simp only [Units.val_mul]
    exact hV.fun_mul (RelativeAverage.inv_analyticAt hV₀)
  exact ((analyticOnNhd_LogM _ h).comp_of_eq h₁ rfl).fun_const_smul

/-- **The rows of unitary values are in `𝔤`**, if they are in `𝔤^c` (Core `lem:logarithm`(ii)). -/
theorem layerRows_mem_lie {G : GaugeGroup N} {V V₀ : ι → GLN} {c : ι}
    (hmem : layerRows V V₀ c ∈ G.lieC) (h : ‖((V c * (V₀ c)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hV : (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hV₀ : (V₀ c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : layerRows V V₀ c ∈ G.lie := by
  have hu : ((V c * (V₀ c)⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Unitary.mem_range_toUnits_iff.1 (mul_mem (Unitary.mem_range_toUnits_iff.2 hV)
      (inv_mem (Unitary.mem_range_toUnits_iff.2 hV₀)))
  refine GaugeGroup.mem_lie_of_mem_lieC_of_conjTranspose_eq hmem ?_
  rw [layerRows, Average.logU]
  exact isSelfAdjoint_neg_I_smul_logM hu h

/-- `analyticAt_layerRows_pair` for the rows at the bonds of a lattice. -/
theorem analyticAt_bondRows {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V V₀ : E → Config N m} {e₀ : E} {b : Fin 4 × Site m}
    (hV : AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀)
    (hV₀ : AnalyticAt ℂ (fun e ↦ (V₀ e b.1 b.2 : Mat)) e₀)
    (h : ‖((V e₀ b.1 b.2 * (V₀ e₀ b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun e ↦ bondRows (V e) (V₀ e) b) e₀ := by
  simp only [bondRows]
  exact analyticAt_layerRows_pair (V := fun e (b : Fin 4 × Site m) ↦ V e b.1 b.2)
    (V₀ := fun e (b : Fin 4 × Site m) ↦ V₀ e b.1 b.2) hV hV₀ h

/-- `layerRows_mem_lie` for the rows at the bonds of a lattice. -/
theorem bondRows_mem_lie {G : GaugeGroup N} {m : ℕ} {V V₀ : Config N m} {b : Fin 4 × Site m}
    (hmem : bondRows V V₀ b ∈ G.lieC)
    (h : ‖((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hV : (V b.1 b.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hV₀ : (V₀ b.1 b.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : bondRows V V₀ b ∈ G.lie := by
  rw [bondRows] at hmem ⊢
  exact layerRows_mem_lie (V := fun b : Fin 4 × Site m ↦ V b.1 b.2) (V₀ := fun b ↦ V₀ b.1 b.2)
    hmem h hV hV₀

end CoreLean.WilsonLoop
