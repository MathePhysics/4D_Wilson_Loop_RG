module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealDeriv

/-!
# The second derivative of a holomorphic map from an expansion along a real line

If `f(t v) = c + t a + t² b + O(|t|ⁿ)` for real `t → 0`, `n > 2`, and `f` is of class `C²` over `ℂ`
at `0`, then `D²f(0)(v, v) = 2 b`.

## Main statements

* `ContDiffAt.fderiv_fderiv_apply_self_of_isBigO`.
-/

@[expose] public section

open Asymptotics Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The second derivative from an expansion along a real line**: if `f` is of class `C²` over `ℂ`
at `0` and `f(t v) = c + t a + t² b + O(|t|ⁿ)` for real `t → 0`, `n > 2`, then
`D²f(0)(v, v) = 2 b`. -/
theorem ContDiffAt.fderiv_fderiv_apply_self_of_isBigO {f : E → F} (hf : ContDiffAt ℂ 2 f 0)
    {v : E} {a b c : F} {n : ℕ} (hn : 2 < n)
    (h : (fun t : ℝ ↦ f (t • v) - (c + (t : ℂ) • a + (t : ℂ) ^ 2 • b)) =O[𝓝 0] fun t ↦ ‖t‖ ^ n) :
    fderiv ℂ (fderiv ℂ f) 0 v v = (2 : ℂ) • b := by
  set P : ℂ → F := fun z ↦ c + z • a + z ^ 2 • b
  have hP : ContDiff ℂ 2 P := by fun_prop
  have hl : ContDiffAt ℂ 2 (fun z : ℂ ↦ f (0 + z • v)) 0 :=
    ContDiffAt.comp (g := f) 0 (by simpa using hf) (by fun_prop)
  set g : ℂ → F := fun z ↦ f (0 + z • v) - P z
  have hg : ContDiffAt ℂ 2 g ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact hl.sub hP.contDiffAt
  -- the second derivative of the remainder vanishes
  have hO : (fun t : ℝ ↦ g t) =O[𝓝 0] fun t ↦ ‖t - 0‖ ^ n := by
    simpa [g, P, Complex.coe_smul] using h
  have h₀ : iteratedDeriv 2 g 0 = 0 := by
    have h₁ := hO.fderiv_fderiv_eq_zero hn
      ((hg.restrict_scalars ℝ).comp 0 Complex.ofRealCLM.contDiff.contDiffAt)
    have h₂ := hg.iteratedDeriv_comp_ofReal (k := 2)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, h₁] at h₂
    simpa using h₂.symm
  have hP₂ : iteratedDeriv 2 P 0 = (2 : ℂ) • b := by
    have h₁ (z : ℂ) : HasDerivAt P (a + (2 * z) • b) z := by
      have := (((hasDerivAt_id z).smul_const a).const_add c).add
        ((hasDerivAt_pow 2 z).smul_const b)
      rwa [one_smul, show ((2 : ℕ) : ℂ) * z ^ (2 - 1) = 2 * z by norm_num] at this
    have h₂ : HasDerivAt (fun z : ℂ ↦ a + (2 * z) • b) ((2 : ℂ) • b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul 2).smul_const b).const_add a
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun z ↦ (h₁ z).deriv, h₂.deriv]
  have hs := iteratedDeriv_sub (n := 2) hl hP.contDiffAt
  change iteratedDeriv 2 g 0 = _ at hs
  rw [h₀, hP₂, hf.iteratedDeriv_comp_line v le_rfl, iteratedFDeriv_two_apply] at hs
  exact (sub_eq_zero.1 hs.symm)
