/-
Entry point for one area of the formalisation: Matrix norms, the gauge group and its Lie algebra,
the lattice action, field differences, and curvature.

The modules of the area ("Matrix analysis and gauge calculus" in `LEAN_REFACTOR_INVENTORY.md`) in
the order of the default umbrella `CoreLean`, which is unchanged; build with `lake build
CoreLean.Entry.GaugeCalculus`.
-/
import CoreLean.Basic
import CoreLean.Norms
import CoreLean.OpNorm
import CoreLean.Lattice
import CoreLean.Differences
import CoreLean.Hadamard
import CoreLean.Algebra
import CoreLean.Projection
import CoreLean.ProductExp
import CoreLean.Psi
import CoreLean.Hessian
import CoreLean.HessianExpansion
import CoreLean.HessianOperator
import CoreLean.HessianBound
import CoreLean.CurrentExpansion
import CoreLean.CurvatureProduct
import CoreLean.CurrentRemainder
import CoreLean.ActionGradient
import CoreLean.VertexAlgebra
import CoreLean.LieAlgebra
import CoreLean.ChartLog
import CoreLean.ChartBounds
import CoreLean.ChartInjective
import CoreLean.ChartLocal
import CoreLean.ChartAverage
import CoreLean.RealPoints
import CoreLean.Logarithm
import CoreLean.ExpProducts
import CoreLean.CurrentPlaquettes
import CoreLean.SmallPlaquettes
import CoreLean.LinkProduct
import CoreLean.ComplexCurrent
import CoreLean.RealPreimage
