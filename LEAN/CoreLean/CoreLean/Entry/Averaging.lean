/-
Entry point for one area of the formalisation: block averages, gauge conditions, transports, their
derivatives, and kernel estimates.

The modules of the area ("Averaging and transports" in `LEAN_REFACTOR_INVENTORY.md`) in the order of
the default umbrella `CoreLean`, which is unchanged; build with `lake build
CoreLean.Entry.Averaging`.
-/
import CoreLean.Transports
import CoreLean.AverageAlgebra
import CoreLean.GroupMean
import CoreLean.BlockAverageTransports
import CoreLean.AxialGauge
import CoreLean.MovedTransports
import CoreLean.AxialStraight
import CoreLean.MovedTransportsII
import CoreLean.AxialSmallness
import CoreLean.MeanTransports
import CoreLean.AxialReference
import CoreLean.AxialStraightLattice
import CoreLean.RegularAverages
import CoreLean.RegularAveragesII
import CoreLean.AxialRegular
import CoreLean.MovedPlaquette
import CoreLean.GroupMeanII
import CoreLean.AxialGaugeII
import CoreLean.AverageDomain
import CoreLean.AverageLocality
import CoreLean.CloseTransports
import CoreLean.GroupMeanHolo
import CoreLean.AverageHolo
import CoreLean.AverageReverse
import CoreLean.AverageSymmetry
import CoreLean.AverageCanonical
import CoreLean.RelativeAverageDefs
import CoreLean.RelativeAverageHolo
import CoreLean.RelativeAverageLocal
import CoreLean.RelativeAverageCov
import CoreLean.RelativeAverageLinear
import CoreLean.RelativeAverageParts
import CoreLean.RelativeAverageGauge
import CoreLean.RelativeAverageGaugeDir
import CoreLean.RelativeAverageBox
import CoreLean.RelativeAverageTransfer
import CoreLean.RelativeAverageRef
import CoreLean.RelativeAverageBounds
import CoreLean.RelativeAverageUniform
import CoreLean.RelativeAverageBounds2
import CoreLean.RelativeAverageTrivial
import CoreLean.RelativeAverageStraight
import CoreLean.RelativeAverageReduce
import CoreLean.RelativeAverageG
import CoreLean.RelativeAverageOrder
import CoreLean.RelativeAverageLevels
import CoreLean.RelativeAverageKernels
import CoreLean.BlockHolonomies
import CoreLean.RelativeAverageGc
import CoreLean.RelativeAverageLevelsLocal
import CoreLean.RelativeAverageBackground
import CoreLean.RelativeAverageLevelsLieC
import CoreLean.RelativeAverageQuadratic
import CoreLean.BlockHolonomiesII
import CoreLean.RelativeAverageLevelsG
import CoreLean.AxialGaugeHolo
import CoreLean.AxialFamilies
import CoreLean.AxialBox
import CoreLean.AxialPoincare
import CoreLean.AverageWeighted
import CoreLean.InteriorAverages
import CoreLean.UnitAverageBond
import CoreLean.UnitRemainder
import CoreLean.UnitAverageAssembly
import CoreLean.UnitAverageQ
import CoreLean.MultiscaleAverages
import CoreLean.SequenceAverages
import CoreLean.QLieC
import CoreLean.RemainderLink
import CoreLean.GroupMeanAnalytic
import CoreLean.RelativeAverageAnalytic
import CoreLean.RemainderAnalytic
import CoreLean.RelativeAverageCoreAnalytic
import CoreLean.AverageKernelsDiff
import CoreLean.QTrivialBridge
import CoreLean.BlockTransportsClose
import CoreLean.RelAvgLie
import CoreLean.QLie
