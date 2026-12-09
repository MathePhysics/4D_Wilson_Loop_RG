import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAlgebra
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAnalysis
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibAnalysisNormed
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibMeasure
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibMeasurePolar
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibTopology
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibLinearAlgebra
import CoreLean.WilsonLoop.Proof.Axioms.Lattice
import CoreLean.WilsonLoop.Proof.Axioms.LatticeForms
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroup
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroupLie
import CoreLean.WilsonLoop.Proof.Axioms.GaugeGroupHaar
import CoreLean.WilsonLoop.Proof.Axioms.Loops
import CoreLean.WilsonLoop.Proof.Axioms.CoreGeometry
import CoreLean.WilsonLoop.Proof.Axioms.CoreSequences
import CoreLean.WilsonLoop.Proof.Axioms.CoreAverages
import CoreLean.WilsonLoop.Proof.Axioms.CoreVariational
import CoreLean.WilsonLoop.Proof.Axioms.CoreBridges
import CoreLean.WilsonLoop.Proof.Axioms.CoreSupportBridges
import CoreLean.WilsonLoop.Proof.Axioms.CoreProblems
import CoreLean.WilsonLoop.Proof.Axioms.Proof
import CoreLean.WilsonLoop.Proof.Axioms.CoreDensities
import CoreLean.WilsonLoop.Proof.Axioms.CoreMinimiser
import CoreLean.WilsonLoop.Proof.Axioms.CoreAxial
import CoreLean.WilsonLoop.Proof.Axioms.CoreMeanTransport
import CoreLean.WilsonLoop.Proof.Axioms.CoreDerived
import CoreLean.WilsonLoop.Proof.Axioms.CorePairs
import CoreLean.WilsonLoop.Proof.Axioms.CoreRegularFields
import CoreLean.WilsonLoop.Proof.Axioms.CoreCollections
import CoreLean.WilsonLoop.Proof.Axioms.CoreClasses
import CoreLean.WilsonLoop.Proof.Axioms.CoreLabels
import CoreLean.WilsonLoop.Proof.Axioms.CoreStep
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverage
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverageEstimates
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitAverageReal
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitFixedPoint
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitBondBridge
import CoreLean.WilsonLoop.Proof.Axioms.CoreBoundary
import CoreLean.WilsonLoop.Proof.Axioms.CoreFluctuation
import CoreLean.WilsonLoop.Proof.Axioms.CoreGaussian
import CoreLean.WilsonLoop.Proof.Axioms.CorePolymers
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitForm
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepPoints
import CoreLean.WilsonLoop.Proof.Axioms.Cluster
import CoreLean.WilsonLoop.Proof.Axioms.CoreRetainedOperators
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepUnitForm
import CoreLean.WilsonLoop.Proof.Axioms.CorePairCongr
import CoreLean.WilsonLoop.Proof.Axioms.CoreUnitCovariance
import CoreLean.WilsonLoop.Proof.Axioms.CoreStepLandauOperators
import CoreLean.WilsonLoop.Proof.Axioms.ForMathlibRepresentation

/-!
# Axioms used by the proof files

The statements which remain to be proved are `CoreLean.WilsonLoop.exists_flowData_stepCoefficients`
and, off the path of the roots of the minimiser branch,
`CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant` (the covariance of
criticality of `lem:problem-covariance` in the Core's form).  The roots of the minimiser branch
(Core, `thm:minimiser` with `thm:support`), `CoreLean.WilsonLoop.exists_isCriticalOrbit` and
`CoreLean.WilsonLoop.exists_isMinimalOrbit`, the minimiser in the axial gauge, and the covariance of
the boundary field of a step (Core, `lem:boundary-covariance`(i),
`CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge` and
`CoreLean.WilsonLoop.Label.stepBoundaryField_gauge`) are proved.  The results guarded in the files
imported here are proved from the three standard axioms of Lean and Mathlib, except those which rest
on these statements (`CoreLean.WilsonLoop.exists_rgConstruction` and the consequences of the open
statements), whose guards record `sorryAx`.  Each `#guard_msgs` fails
the build if the list of axioms of the declaration changes.

The guards are split by layer, each file grouping them by the module which declares the result:

* `Proof/Axioms/ForMathlibAlgebra.lean`, `ForMathlibAnalysis.lean`, `ForMathlibMeasure.lean`,
  `ForMathlibTopology.lean`: general lemmas (`ForMathlib/`), by Mathlib's top-level area;
* `Proof/Axioms/Lattice.lean`: lattice gauge fields (`Lattice/`);
* `Proof/Axioms/LatticeForms.lean`: forms on the lattice (`Lattice/Form1*`);
* `Proof/Axioms/GaugeGroup.lean`: the gauge group and its representations (`GaugeGroup/`);
* `Proof/Axioms/GaugeGroupHaar.lean`: the density of the Haar measure in exponential
  coordinates (`lem:haar-density`, `GaugeGroup/HaarDensity.lean`);
* `Proof/Axioms/Loops.lean`: the geometry of loops (`Proof/`, [WL] §2–§3);
* `Proof/Axioms/CoreGeometry.lean`: the multiscale geometry of the Core (`Core/`);
* `Proof/Axioms/CoreSequences.lean`: the sequences of domains of the Core, the minimal sequences
  and their depth, and the supports;
* `Proof/Axioms/CoreAverages.lean`: the averages of the Core, their domains, locality and
  covariance;
* `Proof/Axioms/CoreVariational.lean`: the variational problems of the Core;
* `Proof/Axioms/CoreMinimiser.lean`: the minimal orbit of the Core (`thm:minimiser`,
  `thm:support`) and the nodes of its proof;
* `Proof/Axioms/CoreAxial.lean`: the axial gauge of the Core (`def:transports`,
  `def:axial-gauge`, `lem:axial-representative`) and the minimiser in the axial gauge;
* `Proof/Axioms/CoreMeanTransport.lean`: the mean transport rule of the Core (`def:group-mean`,
  `lem:group-mean`, `def:transports`);
* `Proof/Axioms/CoreBridges.lean`: bridges to upstream's multiscale lattices;
* `Proof/Axioms/CoreSupportBridges.lean`: bridges to upstream's supports, regular data and theorems
  on a support;
* `Proof/Axioms/CoreProblems.lean`: bridges to upstream's variational problems;
* `Proof/Axioms/CoreDensities.lean`: the densities of the Core and their expansions into terms;
* `Proof/Axioms/CoreClasses.lean`: the classes of the terms of an effective action and their
  covariance under the symmetries of the lattice;
* `Proof/Axioms/CoreLabels.lean`: the labels of the Core and their formation: sets which a gap
  cannot split, the new label of the operation `𝐑`, the deviation tests of a step and the data
  with a history (`def:history`);
* `Proof/Axioms/CoreStep.lean`: the setting of a step of the Core and the average on the unit
  lattice (`def:step-setting`, `def:unit-average`);
* `Proof/Axioms/CoreUnitAverage.lean`: the average on the unit lattice at one bond
  (`lem:unit-average-bond`);
* `Proof/Axioms/CoreUnitAverageEstimates.lean`: the numbers, the hypothesis and the estimates (i),
  (ii), (iv) of `lem:unit-average-bond` near the trivial field;
* `Proof/Axioms/CoreUnitAverageReal.lean`: the closed real subspaces which the average on the unit
  lattice preserves, its reality and its statements on `𝔤^c` (`lem:unit-average-bond`(iv));
* `Proof/Axioms/CoreUnitFixedPoint.lean`: the fixed point `D̃` of the average on the unit lattice
  (`lem:unit-average-bond`(iii), (iv));
* `Proof/Axioms/CoreUnitBondBridge.lean`: upstream's objects of `lem:unit-average-bond`
  (`BondHyp`, `Ct`, `qc`, `Dt`, …) and ours on the unit lattice;
* `Proof/Axioms/CoreFluctuation.lean`: the fluctuation field of a step: the setting of the
  coordinates, the linearising transformation and the coordinates of the fluctuation
  (`def:coordinate-setting`, `prop:unit-linearising`, `lem:haar-density`,
  `thm:fluctuation-coordinates`), and the gauge fixing in the blocks (`def:gauge-fixing`,
  `lem:gauge-fixing`, `def:step-weights`);
* `Proof/Axioms/CoreBoundary.lean`: the localised sequences and the boundary fields of a step, of
  a label and of a formation (`def:localised-sequence`, `def:boundary-field`,
  `lem:boundary-covariance`, `def:other-terms`(ii));
* `Proof/Axioms/CoreRetainedOperators.lean`: upstream's retained layer inverse and Dirichlet
  operators on the torus as its concrete operators (`def:landau-operators`), and its form of the
  unit lattice on the torus in the concrete operators (`def:unit-form`);
* `Proof/Axioms/CoreUnitCovariance.lean`: our covariance of the unit lattice and its Gaussian
  measure as upstream's matrices `GamC`, `GamR`, `covU` and measure `gaussU` (`def:unit-form`(iii));
* `Proof/Axioms/CoreStepLandauOperators.lean`: upstream's `thm:landau-operators` at the fields of
  `𝔘(α)` of a step, on the old sequence regarded with the block size `M₁` (the proof of
  `thm:unit-lattice`), and the invariance of upstream's Landau-gauge operators and of the
  conclusion of `thm:landau-operators` under the block size;
* `Proof/Axioms/Cluster.lean`: hard-core gases, clusters, the cluster expansion and the densities
  of gases of weighted clusters (`Cluster/`);
* `Proof/Axioms/Proof.lean`: the construction and the main theorem (`Proof/`).

This module is the root of the proof folder: building it builds every file of the folder which
carries a guarded result.
-/
