module

public import CoreLean.RetainedAdmissibleMeanCharts
public import CoreLean.PrincipalMatrixLogarithmAnalytic

@[expose] public section

/-! The principal logarithm in the site factors and the averaged transformation. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage Logarithm
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "seriesLog" => (fun W : GLN => LogM (W : Mat))
local notation "slitLog" => (fun W : GLN => principalLog (W : Mat))

section Local

/-- Exponential of the mean logarithm with the chosen matrix logarithm. -/
def expMeanLogWith (S : SeqDom) (log : GLN → Mat) (W : Pts (hS S) → GLN) : GLN :=
  expU (((S.L : ℂ) ^ 4)⁻¹ • ∑ x, log (W x))

@[simp] theorem expMeanLogWith_series (S : SeqDom) (W : Pts (hS S) → GLN) :
    expMeanLogWith S seriesLog W = expMeanLog S W := rfl

/-- The exact site factor agrees with the checked series formula when
all transport ratios lie in the series chart. -/
theorem expMeanLogWith_principal_eq_series [NeZero N] (S : SeqDom) (W : Pts (hS S) → GLN)
    (hW : ∀ x, ‖(W x : Mat) - 1‖ < 1) : expMeanLogWith S slitLog W = expMeanLog S W := by
  unfold expMeanLogWith expMeanLog
  rw [Finset.sum_congr rfl (fun x _ => principalLog_eq_LogM (hW x))]

/-- The principal-log mean factor is holomorphic throughout the
slit-plane domains of its transport ratios. -/
theorem expMeanLogWith_principal_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : SeqDom) (W : E → Pts (hS S) → GLN) (e₀ : E)
    (hW : ∀ x, AnalyticAt ℂ (fun e => (W e x : Mat)) e₀)
    (hDomain : ∀ x, spectrum ℂ (W e₀ x : Mat) ⊆ Complex.slitPlane) :
    AnalyticAt ℂ (fun e => (expMeanLogWith S slitLog (W e) : Mat)) e₀ := by
  have h : AnalyticAt ℂ (fun e => ∑ x, principalLog (W e x : Mat)) e₀ :=
    Finset.analyticAt_fun_sum _ fun x _ =>
      (principalLog_analyticAt (hDomain x)).comp_of_eq (hW x) rfl
  simp only [expMeanLogWith, expU_val]
  exact (NormedSpace.exp_analytic _).comp_of_eq
    (h.fun_const_smul (c := (((S.L : ℂ) ^ 4)⁻¹))) rfl

/-- The principal log used in a transport ratio exponentiates to that
ratio everywhere in its defining domain. -/
theorem expU_principalLog_eq (W : GLN) (hW : spectrum ℂ (W : Mat) ⊆ Complex.slitPlane) :
    expU (principalLog (W : Mat)) = W := Units.ext (exp_principalLog hW)

end Local

/-- The one-step site factor, using a chosen log for the transport ratios.
The level averages use the active loop chart of the manuscript. -/
def admissibleStepFactorWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ : Cfg[S]) (j : ℕ) (V : Config N (nn (hS S) S.mT S.k j))
    (y : Level[S,j + 1]) : GLN :=
  let z := embedSite[S] j y
  expMeanLogWith S log (fun x => blockTransport t V z (hS S) x *
    (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹)

/-- This is the manuscript's one-step site factor on the full domain
of the relative transport logarithms. -/
abbrev principalAdmissibleStepFactor (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S])
    (j : ℕ) (V : Config N (nn (hS S) S.mT S.k j)) (y : Level[S,j + 1]) : GLN :=
  admissibleStepFactorWith S t slitLog U₀ j V y

theorem principalAdmissibleStepFactor_eq_series [NeZero N] (S : SeqDom) (t : TransportRule)
    (U₀ : Cfg[S]) (j : ℕ) (V : Config N (nn (hS S) S.mT S.k j)) (y : Level[S,j + 1])
    (hNear : ∀ x : Pts (hS S),
      ‖((blockTransport t V (embedSite[S] j y) (hS S) x *
        (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ : GLN) :
        Mat) - 1‖ < 1) :
    principalAdmissibleStepFactor S t U₀ j V y = admissibleStepFactor S t U₀ j V y :=
  expMeanLogWith_principal_eq_series S _ hNear

/-- The normalized configuration and accumulated site factor with a
specified logarithm for the transport ratios. -/
def admissibleFactorDataWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) : ∀ j, Config N (nn (hS S) S.mT S.k j) × (Level[S,j] → GLN)
  | 0 => (W, fun _ => 1)
  | j + 1 =>
    let prev := admissibleFactorDataWith S t log U₀ W j
    let step := admissibleStepFactorWith S t log U₀ j prev.1
    ((Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j prev.1).gauge (fun y => (step y)⁻¹),
      fun y => prev.2 (embedSite[S] j y) * step y)

abbrev principalAdmissibleFactorData (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) :=
  admissibleFactorDataWith S t slitLog U₀ W

@[simp] theorem admissibleFactorDataWith_series (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (j : ℕ) : admissibleFactorDataWith S t seriesLog U₀ W j = admissibleFactorData S t U₀ W j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [admissibleFactorDataWith, admissibleFactorData, ih]
    rfl

/-- The exact gauge decomposition holds for either logarithm in the
site factors. -/
theorem averaged_eq_gauge_factorDataWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) (j : ℕ) (hj : j ≤ S.k) :
    averaged S W j = (admissibleFactorDataWith S t log U₀ W j).1.gauge
      (admissibleFactorDataWith S t log U₀ W j).2 := by
  induction j with
  | zero =>
    funext μ x
    simp [averaged, Mpow, admissibleFactorDataWith, Config.gauge]
  | succ j ih =>
    have hlt := Nat.lt_of_succ_le hj
    change Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j (averaged S W j) = _
    rw [ih hlt.le, SFCov.Mcfg_gauge _ _ _ _ hlt]
    funext μ x
    simp only [admissibleFactorDataWith, Config.gauge, Function.comp_apply]
    group

/-- The averaged transformation with the chosen log in all determining
block ratios. -/
def averagedGaugeWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ : Cfg[S]) (u : Fine[S] → GLN) : ∀ j, Level[S,j] → GLN
  | 0 => u
  | j + 1 => fun y =>
    let v := averagedGaugeWith S t log U₀ u j
    let z := embedSite[S] j y
    v z * expMeanLogWith S log (fun x =>
      let T := blockTransport t (averaged S U₀ j) z (hS S) x
      (v z)⁻¹ * T * v (ofs z (offP (hS S) x)) * T⁻¹)

abbrev principalAveragedGauge (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S]) (u : Fine[S] → GLN) :=
  averagedGaugeWith S t slitLog U₀ u

@[simp] theorem averagedGaugeWith_series (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S])
    (u : Fine[S] → GLN) (j : ℕ) :
    averagedGaugeWith S t seriesLog U₀ u j = averagedGauge S t U₀ u j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [averagedGaugeWith, averagedGauge, ih, expMeanLogWith_series]

def AdmissibleWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ : Cfg[S]) (u : Fine[S] → GLN) : Prop :=
  ∀ p : BPt S, averagedGaugeWith S t log U₀ u p.val.1 (crd S p.val.1 p.val.2) = 1

abbrev PrincipalAdmissible (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S]) (u : Fine[S] → GLN) :=
  AdmissibleWith S t slitLog U₀ u

def admissibleBlockRepresentativeWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) (p : BPt S) : ∀ j, Level[S,j] → GLN :=
  Axial.rep p.val.1 (RetainedInteriorParentChain.parent S)
    (fun _ _ => ((admissibleFactorDataWith S t log U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
    (transportFromParent S t U₀) (transportFromParent S t W)

def admissibleTransformationWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) (x : Fine[S]) : GLN :=
  admissibleBlockRepresentativeWith S t log U₀ W (determiningBlockOfFine S x) 0 x

/-- The canonical fine transformation with the actual principal site
factors at the determining points. -/
abbrev principalAdmissibleTransformation (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) :=
  admissibleTransformationWith S t slitLog U₀ W

@[simp] theorem admissibleTransformationWith_series
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (x : Fine[S]) :
    admissibleTransformationWith S t seriesLog U₀ W x = admissibleTransformation S t U₀ W x := by
  simp only [admissibleTransformationWith, admissibleBlockRepresentativeWith, admissibleTransformation,
    admissibleBlockRepresentative, admissibleFactorDataWith_series]

end

end CoreLean.RetainedGauge
