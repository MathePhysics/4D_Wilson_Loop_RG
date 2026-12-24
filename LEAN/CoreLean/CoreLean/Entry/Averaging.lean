/-
Entry point for one area of the formalisation: block averages, gauge conditions, transports, their
derivatives, and kernel estimates.

The modules of the area ("Averaging and transports" in `LEAN_REFACTOR_INVENTORY.md`) in the order of
the default umbrella `CoreLean`, which is unchanged; build with `lake build
CoreLean.Entry.Averaging`.
-/
module

public import CoreLean.Transports
public import CoreLean.AverageAlgebra
public import CoreLean.GroupMean
public import CoreLean.BlockAverageTransports
public import CoreLean.AxialGauge
public import CoreLean.MovedTransports
public import CoreLean.AxialStraight
public import CoreLean.MovedTransportsII
public import CoreLean.AxialSmallness
public import CoreLean.MeanTransports
public import CoreLean.AxialReference
public import CoreLean.AxialStraightLattice
public import CoreLean.RegularAverages
public import CoreLean.RegularAveragesII
public import CoreLean.AxialRegular
public import CoreLean.MovedPlaquette
public import CoreLean.GroupMeanII
public import CoreLean.AxialGaugeII
public import CoreLean.AverageDomain
public import CoreLean.AverageLocality
public import CoreLean.CloseTransports
public import CoreLean.GroupMeanHolo
public import CoreLean.AverageHolo
public import CoreLean.AverageReverse
public import CoreLean.AverageSymmetry
public import CoreLean.AverageCanonical
public import CoreLean.RelativeAverageDefs
public import CoreLean.RelativeAverageHolo
public import CoreLean.RelativeAverageLocal
public import CoreLean.RelativeAverageCov
public import CoreLean.RelativeAverageLinear
public import CoreLean.RelativeAverageParts
public import CoreLean.RelativeAverageGauge
public import CoreLean.RelativeAverageGaugeDir
public import CoreLean.RelativeAverageBox
public import CoreLean.RelativeAverageTransfer
public import CoreLean.RelativeAverageRef
public import CoreLean.RelativeAverageBounds
public import CoreLean.RelativeAverageUniform
public import CoreLean.RelativeAverageBounds2
public import CoreLean.RelativeAverageTrivial
public import CoreLean.RelativeAverageStraight
public import CoreLean.RelativeAverageReduce
public import CoreLean.RelativeAverageG
public import CoreLean.RelativeAverageOrder
public import CoreLean.RelativeAverageLevels
public import CoreLean.RelativeAverageKernels
public import CoreLean.BlockHolonomies
public import CoreLean.RelativeAverageGc
public import CoreLean.RelativeAverageLevelsLocal
public import CoreLean.RelativeAverageBackground
public import CoreLean.RelativeAverageLevelsLieC
public import CoreLean.RelativeAverageQuadratic
public import CoreLean.BlockHolonomiesII
public import CoreLean.RelativeAverageLevelsG
public import CoreLean.AxialGaugeHolo
public import CoreLean.AxialFamilies
public import CoreLean.AxialBox
public import CoreLean.AxialPoincare
public import CoreLean.AverageWeighted
public import CoreLean.InteriorAverages
public import CoreLean.UnitAverageBond
public import CoreLean.UnitRemainder
public import CoreLean.UnitAverageAssembly
public import CoreLean.UnitAverageQ
public import CoreLean.MultiscaleAverages
public import CoreLean.SequenceAverages
public import CoreLean.QLieC
public import CoreLean.RemainderLink
public import CoreLean.GroupMeanAnalytic
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.RemainderAnalytic
public import CoreLean.RelativeAverageCoreAnalytic
public import CoreLean.AverageKernelsDiff
public import CoreLean.QTrivialBridge
public import CoreLean.BlockTransportsClose
public import CoreLean.RelAvgLie
public import CoreLean.QLie

@[expose] public section
