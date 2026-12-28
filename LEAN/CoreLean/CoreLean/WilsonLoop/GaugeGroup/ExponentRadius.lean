module

public import CoreLean.RelativeAverageAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The exponent of an element of the complexified group near the identity

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:logarithm`(ii) and the proof of
`prop:lumped-rotations`(i): a function `g` with values in `G^c` near `1` has the exponents
`σ(y) = (1/i) log g(y)⁻¹`, with values in `𝔤^c`, and in `𝔤` where `g` has its values in `G`, and
`e^{iσ(y)} = g(y)⁻¹`.

## Main definitions

* `GaugeGroup.IsExponentRadius r`: the elements of `G^c` and of `G` within `r ≤ 1/2` of `1` have
  their exponents in `𝔤^c` and in `𝔤`.
* `invExponent g`: the function `σ = (1/i) log g⁻¹`.

## Main statements

* `GaugeGroup.IsExponentRadius.of_mem_lie` recovers the logarithm chart from the two membership
  conditions on the same closed ball.
* `GaugeGroup.exists_isExponentRadius`: a compact group has such a number.
* `norm_invExponent_le`: `‖σ‖ ≤ 2ν` if `‖g⁻¹ - 1‖ ≤ ν ≤ 1/2`.
* `expU_invExponent`: `e^{iσ} = g⁻¹`.
* `analyticAt_invExponent_of_analyticAt`: `σ` is a holomorphic function of `g`.

## Implementation notes

The number `r` depends on `G` and on nothing else.  The proof of `prop:lumped-rotations`(i) takes
`σ(y) ∈ 𝔤^c` from `‖g(y)⁻¹ - 1‖ ≤ ν ≤ 1/2`, which is not enough: for the group of the pairs
`(z, z^k)`, `|z| = 1`, the element `(e^{2πi/k}, 1)` is near `1` for large `k`, and its logarithm is
not in `𝔤^c`.  The proposition is unaffected, since its `ν` is at most `c_a ρ_{2,n}`, which is
below any number chosen from `G` when the coupling is small.

## References

* Core `lem:logarithm`, `prop:lumped-rotations`.
-/

@[expose] public section

open Complex Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace GaugeGroup

/-- **A radius of the exponents of `G^c` and of `G`** (Core `lem:logarithm`(ii), for `G^c` too): a
number `r ∈ (0, 1/2]` such that `(1/i) log V` lies in `𝔤^c` for the elements `V` of `G^c` (and of
`G`, which may be disconnected here) with `‖V - 1‖ ≤ r`, and in `𝔤` for those of `G`. -/
structure IsExponentRadius (G : GaugeGroup N) (r : ℝ) : Prop extends G.IsLogRadius r where
  /-- The number is at most `1/2`. -/
  le_half : r ≤ 1 / 2
  /-- The exponents of the elements of `G^c`. -/
  mem_lieC : ∀ V ∈ G.complexified ⊔ G.carrier, ‖(V : Mat) - 1‖ ≤ r →
    (1 / I : ℂ) • LogM (V : Mat) ∈ G.lieC

/-- The exponents of the elements of `G` come from the logarithm chart of `lem:logarithm`(ii). -/
theorem IsExponentRadius.mem_lie {G : GaugeGroup N} {r : ℝ} (hr : G.IsExponentRadius r)
    (V : GLN) (hV : V ∈ G.carrier) (h : ‖(V : Mat) - 1‖ ≤ r) :
    (1 / I : ℂ) • LogM (V : Mat) ∈ G.lie :=
  hr.toIsLogRadius.smul_logM_mem_lie hV h

/-- On the closed ball of radius `r ≤ 1/2`, membership of the exponents suffices for
`IsExponentRadius` (Core `lem:logarithm`(ii)). The series gives a logarithm of norm less than
`π`, so the argument in the logarithm chart is unique. -/
theorem IsExponentRadius.of_mem_lie {G : GaugeGroup N} {r : ℝ} (h₀ : 0 < r) (hr : r ≤ 1 / 2)
    (hC : ∀ V ∈ G.complexified ⊔ G.carrier, ‖(V : Mat) - 1‖ ≤ r →
      (1 / I : ℂ) • LogM (V : Mat) ∈ G.lieC)
    (h : ∀ V ∈ G.carrier, ‖(V : Mat) - 1‖ ≤ r → (1 / I : ℂ) • LogM (V : Mat) ∈ G.lie) :
    G.IsExponentRadius r := by
  refine ⟨⟨h₀, by linarith, fun V hV hV₁ ↦ ?_⟩, hr, hC⟩
  have hlt : ‖(V : Mat) - 1‖ < 1 := by linarith
  have hA := h V hV hV₁
  have hπ : ‖(1 / I : ℂ) • LogM (V : Mat)‖ < Real.pi := by
    rw [norm_smul_logM]
    refine lt_of_le_of_lt ((norm_logM_le_div hlt).trans ?_) Real.pi_gt_three
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog : LogM (V : Mat) = I • ((1 / I : ℂ) • LogM (V : Mat)) := by
    rw [smul_smul, mul_one_div_cancel I_ne_zero, one_smul]
  have he := hlog ▸ exp_LogM hlt
  refine ⟨_, hA, hπ, he, hlog, fun A hA' hπ' he' ↦ ?_⟩
  exact (IsLogRadius.argSelfAdjoint_eq (W := ⟨V, hV⟩) hA' hπ' he').symm.trans
    (IsLogRadius.argSelfAdjoint_eq hA hπ he)

/-- A smaller positive number is a radius of the exponents. -/
theorem IsExponentRadius.mono {G : GaugeGroup N} {r r' : ℝ} (hr : G.IsExponentRadius r)
    (h₀ : 0 < r') (h : r' ≤ r) : G.IsExponentRadius r' :=
  ⟨hr.toIsLogRadius.mono h₀ h, h.trans hr.le_half, fun V hV hV' ↦ hr.mem_lieC V hV (hV'.trans h)⟩

/-- **A compact group has a radius of the exponents.** -/
theorem exists_isExponentRadius (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ r, G.IsExponentRadius r := by
  obtain ⟨rG, hrG⟩ := G.exists_isLogRadius
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 G.eventually_logM_mem_lieC_of_mem_sup
  refine ⟨min (ε / 2) (min (1 / 2) rG), hrG.mono
    (lt_min (by positivity) (lt_min (by norm_num) hrG.pos))
    ((min_le_right _ _).trans (min_le_right _ _)),
    (min_le_right _ _).trans (min_le_left _ _), fun V hV hV' ↦ ?_⟩
  refine (GaugeGroup.lieCSubmodule G.lieInput_of_compactSpace).smul_mem _ (h ?_ V hV rfl)
  rw [dist_eq_norm]
  linarith [hV'.trans (min_le_left _ _)]

end GaugeGroup

namespace WilsonLoop

/-- **The exponents of the inverse of a function with values near `1`** (Core
`prop:lumped-rotations`): `σ(y) = (1/i) log g(y)⁻¹`. -/
def invExponent {ι : Type*} (g : ι → GLN) (y : ι) : Mat :=
  (1 / I : ℂ) • LogM (((g y)⁻¹ : GLN) : Mat)

section InvExponent

variable {ι : Type*} {g : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y : ι} {ν r : ℝ}
  {G : GaugeGroup N}

@[simp]
theorem invExponent_one : invExponent (1 : ι → GLN) y = 0 := by
  have h : LogM (1 : Mat) = 0 := by
    simpa using LogM_exp (Z := (0 : Mat)) (by simpa using Real.log_pos one_lt_two)
  simp [invExponent, h]

/-- `‖σ(y)‖ ≤ 2ν` if `‖g(y)⁻¹ - 1‖ ≤ ν ≤ 1/2`. -/
theorem norm_invExponent_le (h : ‖(((g y)⁻¹ : GLN) : Mat) - 1‖ ≤ ν) (hν : ν ≤ 1 / 2) :
    ‖invExponent g y‖ ≤ 2 * ν := by
  have h0 := norm_nonneg ((((g y)⁻¹ : GLN) : Mat) - 1)
  rw [invExponent, norm_smul_logM]
  refine (norm_logM_le_div (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `e^{iσ(y)} = g(y)⁻¹`. -/
theorem expU_invExponent (h : ‖(((g y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    expU (I • invExponent g y) = (g y)⁻¹ := by
  ext1
  rw [expU_val, invExponent, smul_smul, mul_one_div_cancel I_ne_zero, one_smul, exp_LogM h]

/-- `σ(y) ∈ 𝔤^c` for `g(y)` in `G^c`. -/
theorem invExponent_mem_lieC (hr : G.IsExponentRadius r) (hg : g y ∈ G.complexified ⊔ G.carrier)
    (h : ‖(((g y)⁻¹ : GLN) : Mat) - 1‖ ≤ r) : invExponent g y ∈ G.lieC :=
  hr.mem_lieC _ (inv_mem hg) h

/-- `σ(y) ∈ 𝔤` for `g(y)` in `G`. -/
theorem invExponent_mem_lie (hr : G.IsExponentRadius r) (hg : g y ∈ G.carrier)
    (h : ‖(((g y)⁻¹ : GLN) : Mat) - 1‖ ≤ r) : invExponent g y ∈ G.lie :=
  hr.mem_lie _ (inv_mem hg) h

/-- **`σ` is a holomorphic function of `g`**: for a family `g_t` whose inverse at `y` is analytic at
`t₀`, with `‖g_{t₀}(y)⁻¹ - 1‖ < 1`. -/
theorem analyticAt_invExponent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ι → GLN} {t₀ : E} (hg : AnalyticAt ℂ (fun t ↦ (((g t y)⁻¹ : GLN) : Mat)) t₀)
    (h : ‖(((g t₀ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun t ↦ invExponent (g t) y) t₀ :=
  ((analyticOnNhd_LogM (N := N) _ h).comp (f := fun t ↦ (((g t y)⁻¹ : GLN) : Mat))
    hg).fun_const_smul

/-- The exponent `σ(y)` is holomorphic in the matrix `g(y)` (Core `prop:lumped-rotations`(i)). -/
theorem analyticAt_invExponent_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ι → GLN} {t₀ : E} (hg : AnalyticAt ℂ (fun t ↦ (g t y : Mat)) t₀)
    (h : ‖(((g t₀ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun t ↦ invExponent (g t) y) t₀ :=
  analyticAt_invExponent (RelativeAverage.inv_analyticAt hg) h

end InvExponent

end WilsonLoop

end CoreLean
