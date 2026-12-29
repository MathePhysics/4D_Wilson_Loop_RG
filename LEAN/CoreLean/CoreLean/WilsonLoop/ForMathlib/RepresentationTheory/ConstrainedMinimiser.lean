module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance

/-!
# The constrained minimiser and the constrained covariance of intertwining maps

## Main statements

* `Representation.IsIntertwiningMap.constrainedMinimiser`: the minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of
  the form of `T` under the constraint `Q x = z` (`LinearMap.constrainedMinimiser`) intertwines
  two orthogonal representations if `T` and `Q` do.
* `Representation.IsIntertwiningMap.constrainedCovariance`: so does the covariance of the precision
  `T` under the constraint `Q x = 0` (`LinearMap.constrainedCovariance`).
-/

@[expose] public section

namespace Representation

variable {G V W : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ G V} {σ : Representation ℝ G W} {T : V →ₗ[ℝ] V} {Q : V →ₗ[ℝ] W}

/-- **The constrained minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of intertwining maps is intertwining**, for
orthogonal representations. -/
theorem IsIntertwiningMap.constrainedMinimiser (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap ρ (LinearMap.constrainedMinimiser T Q) :=
  hT.ringInverse.comp ((hQ.adjoint hρ hσ).comp (hT.averageCovariance hQ hρ hσ).ringInverse)

/-- **The constrained covariance `T⁻¹ - T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹ Q T⁻¹` of intertwining maps is
intertwining**, for orthogonal representations. -/
theorem IsIntertwiningMap.constrainedCovariance (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    ρ.IsIntertwiningMap ρ (LinearMap.constrainedCovariance T Q) :=
  hT.ringInverse.sub (hT.ringInverse.comp ((hQ.adjoint hρ hσ).comp
    ((hT.blockFormInverse hQ hρ hσ).comp (hQ.comp hT.ringInverse))))

end Representation
