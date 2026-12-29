module

public import CoreLean.WilsonLoop.Core.Pairs
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The pairs of configurations with their current are analytic

The pair `(U, J(U))|_X` of a configuration with its current (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:current`) is a rational function of the values of
`U`; along an analytic family of configurations it is an analytic family of points of the ambient
space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`, and for a configuration with values in `G^c` it lies in the complex
manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs.  The moved pairs of the expansion of a word
(`Core/MovedPairAnalytic.lean`) and the pairs of the configurations `W^Z_m(B'')`
(`Core/SpacePairsNear.lean`) are such families.

## Main statements

* `CoreLean.WilsonLoop.PairOn.analyticAt_toAmbient_ofCurrent`: the pair `(U, J(U))|_X` of an
  analytic family of configurations is analytic in the ambient space.
* `CoreLean.WilsonLoop.PairOn.memComplexified_ofCurrent`: the pair of a configuration with values
  in `G^c` lies in `(G^c)^𝖻 × (𝔤^c)^𝖻`.

## References

* Core `def:current`, `def:pair-families`, the remark after `def:current`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace PairOn

variable (a : ℂ) (hG : G.LieInput) (X : Finset (Site n))

/-- **The pair of an analytic family of configurations with its current is analytic** in the
ambient space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻` (Core, `def:current`; `CoreLean.analyticAt_current`). -/
theorem analyticAt_toAmbient_ofCurrent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N n} {p₀ : E} (hU : ∀ μ x, AnalyticAt ℂ (fun p ↦ (U p μ x : Mat)) p₀) :
    AnalyticAt ℂ (fun p ↦ (ofCurrent a hG X (U p)).toAmbient) p₀ := by
  have hJ := analyticAt_current a hG hU
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun b ↦ hU b.1.1 b.1.2)
    (analyticAt_pi_iff.2 fun b ↦ ?_)
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ b.1.1) b.1.2

variable {X} in
/-- **The pair of a configuration with values in `G^c` lies in `(G^c)^𝖻 × (𝔤^c)^𝖻`** (Core, the
remark after `def:current`: the current has its values in `𝔤^c`). -/
theorem memComplexified_ofCurrent {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) :
    (ofCurrent a hG X U).MemComplexified G :=
  fun b ↦ ⟨hU b.1.1 b.1.2, current_mem_lieC a hG hU b.1.1 b.1.2⟩

end PairOn

end CoreLean.WilsonLoop
