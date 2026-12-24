/-
Entry point for one area of the formalisation: Matrix norms, the gauge group and its Lie algebra,
the lattice action, field differences, and curvature.

The modules of the area ("Matrix analysis and gauge calculus" in `LEAN_REFACTOR_INVENTORY.md`) in
the order of the default umbrella `CoreLean`, which is unchanged; build with `lake build
CoreLean.Entry.GaugeCalculus`.
-/
module

public import CoreLean.Basic
public import CoreLean.Norms
public import CoreLean.OpNorm
public import CoreLean.Lattice
public import CoreLean.Differences
public import CoreLean.Hadamard
public import CoreLean.Algebra
public import CoreLean.Projection
public import CoreLean.ProductExp
public import CoreLean.Psi
public import CoreLean.Hessian
public import CoreLean.HessianExpansion
public import CoreLean.HessianOperator
public import CoreLean.HessianBound
public import CoreLean.CurrentExpansion
public import CoreLean.CurvatureProduct
public import CoreLean.CurrentRemainder
public import CoreLean.ActionGradient
public import CoreLean.VertexAlgebra
public import CoreLean.LieAlgebra
public import CoreLean.ChartLog
public import CoreLean.ChartBounds
public import CoreLean.ChartInjective
public import CoreLean.ChartLocal
public import CoreLean.ChartAverage
public import CoreLean.RealPoints
public import CoreLean.Logarithm
public import CoreLean.ExpProducts
public import CoreLean.CurrentPlaquettes
public import CoreLean.SmallPlaquettes
public import CoreLean.LinkProduct
public import CoreLean.ComplexCurrent
public import CoreLean.RealPreimage

@[expose] public section
