module

public import CoreLean.RetainedAdmissiblePrincipalLog
public import CoreLean.RetainedAdmissibleTransformationReal

@[expose] public section

/-! Agreement of the two representative formulas on the quantitative charts. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage PairConcrete RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "slitLog" => (fun W : GLN => Logarithm.principalLog (W : Mat))
local notation "seriesLog" => (fun W : GLN => LogM (W : Mat))

/-- The principal and power-series representatives coincide on a block when
the relative transport ratios lie in the ball of convergence. -/
theorem principalAdmissibleTransformation_eq_series_on_block (S : SeqDom) (t : TransportRule)
    (U W : Cfg[S]) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {r : ℝ} (hr : r < 1) (hChart : AdmissibleTransformationGroupChart S t U W p r)
    (x : Level[S,0]) (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    principalAdmissibleTransformation S t U W x = admissibleTransformation S t U W x := by
  let F := principalAdmissibleFactorData S t U W
  let F' := admissibleFactorData S t U W
  have hGauge (log : GLN → Mat) (j : ℕ) (hj : j ≤ S.k) :
      (admissibleFactorDataWith S t log U W j).1 =
        (averaged S W j).gauge (fun z => ((admissibleFactorDataWith S t log U W j).2 z)⁻¹) := by
    rw [averaged_eq_gauge_factorDataWith S t log U W j hj]
    funext μ z
    simp only [Config.gauge, _root_.inv_inv]
    group
  have hFactor : ∀ j ≤ p.val.1, ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
      (F j).2 y = (F' j).2 y := by
    intro j
    induction j with
    | zero => intro _ y _; rfl
    | succ j ih =>
      intro hj y hy
      have hjp := Nat.lt_of_succ_le hj
      have hjk := hjp.le.trans p.property.1
      have hField : AgreesOnDeterminingBlock S p j (F j).1 (F' j).1 := by
        intro μ z hz hz'
        have h₁ := hGauge slitLog j hjk
        have h₂ := hGauge seriesLog j hjk
        rw [admissibleFactorDataWith_series] at h₂
        change (principalAdmissibleFactorData S t U W j).1 μ z = (admissibleFactorData S t U W j).1 μ z
        rw [h₁, h₂]
        simp only [Config.gauge]
        rw [show (principalAdmissibleFactorData S t U W j).2 z = (admissibleFactorData S t U W j).2 z
          from ih hjp.le z hz,
          show (principalAdmissibleFactorData S t U W j).2 (z + unit _ μ) =
            (admissibleFactorData S t U W j).2 (z + unit _ μ) from ih hjp.le _ hz']
      let z := up (hS S) S.mT S.k j y
      have hz : levelPoint S j z ∈ S.Δy p.val := by
        change levelPoint S j (up (hS S) S.mT S.k j y) ∈ _
        rwa [levelPoint_up S (hjp.trans_le p.property.1)]
      have hT := blockTransport_congr_on_block t (hSize j hjp) (fun μ w hw hw' =>
        hField μ w (bm_mem_determining_block S p hjp y hy w hw)
          (bm_mem_determining_block S p hjp y hy _ hw'))
      change (F j).2 z * principalAdmissibleStepFactor S t U j (F j).1 y =
        (F' j).2 z * admissibleStepFactor S t U j (F' j).1 y
      rw [ih hjp.le z hz]
      congr 1
      calc
        principalAdmissibleStepFactor S t U j (F j).1 y =
            principalAdmissibleStepFactor S t U j (F' j).1 y := by
          simp only [admissibleStepFactorWith, hT]
        _ = admissibleStepFactor S t U j (F' j).1 y :=
          principalAdmissibleStepFactor_eq_series S t U j (F' j).1 y
            (fun q => ((hChart j hjp).2.2.2.2.2.2 y hy q).trans_lt hr)
  rw [← admissibleTransformationWith_series]
  unfold principalAdmissibleTransformation admissibleTransformationWith admissibleBlockRepresentativeWith
  rw [determiningBlockOfFine_eq S x p hx]
  simp only [admissibleFactorDataWith_series]
  rw [show (principalAdmissibleFactorData S t U W p.val.1).2 (crd S p.val.1 p.val.2) =
    (admissibleFactorData S t U W p.val.1).2 (crd S p.val.1 p.val.2) from
      hFactor p.val.1 le_rfl _ (determining_centre_mem S p)]

end

end CoreLean.RetainedGauge
