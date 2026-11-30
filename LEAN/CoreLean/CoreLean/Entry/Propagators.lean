/-
Entry point for one area of the formalisation: Fourier and heat kernels, inverse operators,
coercivity tools, and local estimates.

The modules of the area ("Propagators and analytic estimates" in `LEAN_REFACTOR_INVENTORY.md`) in
the order of the default umbrella `CoreLean`, which is unchanged; build with `lake build
CoreLean.Entry.Propagators`.
-/
import CoreLean.HeatKernel1D
import CoreLean.HeatSemigroup
import CoreLean.HeatKernelSums
import CoreLean.HeatOperator
import CoreLean.HeatHigher
import CoreLean.ResolventEquation
import CoreLean.KernelInverse
import CoreLean.ParameterExpansion
import CoreLean.Composition
import CoreLean.GlobalBounds
import CoreLean.Schur
import CoreLean.SchurII
import CoreLean.InteriorSetup
import CoreLean.InteriorCutoff
import CoreLean.InteriorRemainder
import CoreLean.InteriorSchauder
import CoreLean.SchwarzCauchy
import CoreLean.ParamDeriv
import CoreLean.MomentumSymbols
import CoreLean.MomentumPhi
import CoreLean.MomentumSums
import CoreLean.MomentumMinimal
import CoreLean.MomentumFibre
import CoreLean.TorusFourier
import CoreLean.MomentumTorus
import CoreLean.HeatExponential
import CoreLean.BumpProfile
import CoreLean.BumpField
import CoreLean.LocalInverse
import CoreLean.CauchyBanach
import CoreLean.BlockForm
import CoreLean.PairOperators
import CoreLean.UnitFormTrivial
import CoreLean.BlockFormDirichlet
import CoreLean.SchauderStep
import CoreLean.GlobalHolder
import CoreLean.LandauNeumann
import CoreLean.LandauConstraint
import CoreLean.UnitLocalField
import CoreLean.SecondOperators
import CoreLean.Parametrix
import CoreLean.PerturbedBlockInverse
import CoreLean.SquareRootIntegral
import CoreLean.SquareRootMatrix
import CoreLean.CollarKernels
import CoreLean.UnitPositivity
import CoreLean.ConcretePairing
import CoreLean.CompressedInverse
import CoreLean.SequenceOperators
import CoreLean.DiscretePoincare
import CoreLean.LocalCutoff
import CoreLean.LocalRepresentation
import CoreLean.LocalData
import CoreLean.LocalHolder
import CoreLean.LocalDerivative
import CoreLean.LocalSums
import CoreLean.LocalSecond
import CoreLean.LocalYoung
import CoreLean.LocalKernel
import CoreLean.LocalMinkowski
import CoreLean.LocalKernelNorms
import CoreLean.LocalConvolution
import CoreLean.LocalLp
import CoreLean.LocalIntegrability
import CoreLean.CochainPoincare
import CoreLean.CochainPair
