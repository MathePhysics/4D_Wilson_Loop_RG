module

public import CoreLean.RetainedAdmissibleTransformation
public import CoreLean.RetainedMeanTransportCovariance

@[expose] public section

/-! The defining transport charts for the admissible transformation. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The actual source, transformed, reference and normalized transports
at a centre are defined. An ordered-path transport is always defined. -/
def AdmissibleTransportCharts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (j : ℕ) (y : Level[S,j + 1]) : Prop :=
  let z := embedSite[S] j y
  let h := hS S
  match t with
  | .axial => True
  | .mean => MeanTransportChartAt (averaged S U₀ j) z h ∧
    MeanTransportChartAt (averaged S W j) z h ∧
    MeanTransportChartAt (averaged S (W.gauge u) j) z h ∧
    MeanTransportChartAt (admissibleFactorData S .mean U₀ W j).1 z h

theorem admissibleTransportCovariant_of_charts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (hCharts : AdmissibleTransportCharts S t U₀ W u j y) :
    AdmissibleTransportCovariant S t U₀ W u j y := by
  cases t with
  | axial => exact admissibleTransportCovariant_of_domain S .axial U₀ W u j y ⟨trivial, trivial⟩
  | mean =>
    let z := embedSite[S] j y
    let h := hS S
    let F := admissibleFactorData S .mean U₀ W j
    let g := u ∘ liftSite[S] j
    obtain ⟨_, hW, hMoved, hF⟩ := hCharts
    have he : averaged S (W.gauge u) j = (averaged S W j).gauge g :=
      SFCov.Mpow_gauge _ _ _ W u j hj.le
    have hMoved' : MeanTransportChartAt ((averaged S W j).gauge g) z h := he ▸ hMoved
    have hGaugeF : MeanTransportChartAt (F.1.gauge F.2) z h :=
      averaged_eq_gauge_factorData S .mean U₀ W j hj.le ▸ hW
    exact ⟨trans_gauge_on_chart _ _ _ _ hW hMoved', trans_gauge_on_chart _ _ _ _ hF hGaugeF⟩

/-- The defining charts at the centres used by the chains of every
determining block. -/
def AdmissibleTransformationTransportCharts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    AdmissibleTransportCharts S t U₀ W u j y

theorem admissibleTransformationCovariant_of_charts
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (hCharts : AdmissibleTransformationTransportCharts S t U₀ W u) :
    AdmissibleTransformationCovariant S t U₀ W u := fun p j hj y hy =>
  admissibleTransportCovariant_of_charts S t U₀ W u (hj.trans_le p.property.1) y (hCharts p j hj y hy)

/-- The averaged admissibility identity on a determining block on the
defining mean charts. -/
theorem averagedGauge_eq_siteFactor_on_charts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (p : BPt S) (hAx : InAxialGauge S t U₀ (W.gauge u))
    (hCharts : ∀ j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
      AdmissibleTransportCharts S t U₀ W u j y) :
    averagedGauge S t U₀ u p.val.1 (crd S p.val.1 p.val.2) =
      u (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) *
        (admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2) :=
  averagedGauge_eq_siteFactor_onBlock_of_covariant S t U₀ W u p (hAx p) fun _ hj y hy =>
    admissibleTransportCovariant_of_charts S t U₀ W u (hj.trans_le p.property.1) y (hCharts _ hj y hy)

/-- The equations characterizing the admissible transformation hold on
its defining transport charts. -/
theorem admissibleTransformation_spec_on_charts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hCharts : AdmissibleTransformationTransportCharts S t U₀ W (admissibleTransformation S t U₀ W)) :
    InAxialGauge S t U₀ (W.gauge (admissibleTransformation S t U₀ W)) ∧
      Admissible S t U₀ (admissibleTransformation S t U₀ W) :=
  admissibleTransformation_spec_of_covariant S t U₀ W
    (admissibleTransformationCovariant_of_charts S t U₀ W _ hCharts)

/-- A transformation satisfying the two defining equations on the
transport charts is the canonical admissible transformation. -/
theorem admissibleTransformation_unique_on_charts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (hAx : InAxialGauge S t U₀ (W.gauge u)) (hAdm : Admissible S t U₀ u)
    (hCharts : AdmissibleTransformationTransportCharts S t U₀ W u) :
    u = admissibleTransformation S t U₀ W :=
  admissibleTransformation_unique_of_covariant S t U₀ W u hAx hAdm
    (admissibleTransformationCovariant_of_charts S t U₀ W u hCharts)

/-- Existence and uniqueness on the defining transport charts for either
transport rule. -/
theorem existsUnique_admissibleTransformation_on_charts (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S])
    (hCharts : AdmissibleTransformationTransportCharts S t U₀ W (admissibleTransformation S t U₀ W)) :
    ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ Admissible S t U₀ u ∧
      AdmissibleTransformationTransportCharts S t U₀ W u := by
  obtain ⟨hAx, hAdm⟩ := admissibleTransformation_spec_on_charts S t U₀ W hCharts
  exact ⟨_, ⟨hAx, hAdm, hCharts⟩, fun u hu =>
    admissibleTransformation_unique_on_charts S t U₀ W u hu.1 hu.2.1 hu.2.2⟩

/-- The Landau transformation coincides with the admissible transformation
of its physical form on the defining transport charts. -/
theorem admissibleTransformation_eq_of_landau_representation_on_charts
    (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S]) (A : Forms[S]) (u : Fine[S] → GLN)
    (hMove : U = (AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge u)
    (hAxial : InAxialGauge S t U₀ U) (hAdmissible : Admissible S t U₀ u)
    (hCharts : AdmissibleTransformationTransportCharts S t U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) u) :
    u = admissibleTransformation S t U₀ (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) :=
  admissibleTransformation_unique_on_charts S t U₀ _ u (hMove ▸ hAxial) hAdmissible hCharts

end

end CoreLean.RetainedGauge
