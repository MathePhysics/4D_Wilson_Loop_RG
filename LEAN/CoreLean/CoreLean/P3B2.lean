module

public import CoreLean.P3B1
public import CoreLean.RetainedAdmissibleTransformationReal
public import CoreLean.RelativeAverageTrivial

@[expose] public section

/-! # `lem:layer-pair`(i), P3B2: the axial representative with values in `G`

`retained_axial_representative_unique` with the trivial reference `1`, whose mean transports are `id`: on the group
chart of the averages of a `G`-valued configuration `U` (`retained_mean_transports_on_group_chart`), there is a
transformation `u` with values in `G`, equal to `id` at the determining points, with `U^u` in the axial gauge.
* `expsG_oneC`, `axialTransportData_oneC`, `isAxialGauge_of_inAxialGauge_oneC`, `exists_axial_rep`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths LatticeKappa RelativeAverage
  RegularAverages BlockPaths RetainedGauge RetainedInteriorParentChain RetainedChainTransport RetainedCloseTransports
  RetainedInteriorAveragesStep SFAnalytic AxialReference RetainedAxialRepresentative AverageHolo MeanTransports GroupMean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

lemma expsG_oneC {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : Pts h) :
    expsG (oneC (N := N)) y h x = 0 := by
  have e : (oneC : Config N n) = moveC (oneC (N := N)) 0 := by
    funext μ z; simp [moveC]
  rw [e]
  funext i; simp [expsG, holG_oneC_zero, LogM_one]

lemma axialTransportData_oneC (G : GaugeGroup N) (S : SeqDom) :
    AxialTransportData G S .mean (oneC : Cfg[S]) where
  real := fun p j _ x _ => by rw [transportFromParent_oneC]; exact G.carrier.one_mem
  mean := fun p j _ x _ _ i => by
    rw [averaged_oneC, expsG_oneC]
    simp

lemma isAxialGauge_of_inAxialGauge_oneC (S : SeqDom) {X : Cfg[S]}
    (h : InAxialGauge S .mean (oneC : Cfg[S]) X) : RetainedSmallField.IsAxialGauge S X := by
  intro p j hj z hz x
  rw [h p j hj z hz x, averaged_oneC]
  exact trans_oneC _ _ _

/-- **The axial representative with values in `G`** on the group chart of the averages. -/
theorem exists_axial_rep (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (U : Cfg[S]), IsGField G U →
      (∀ (p : BPt S) j, j < p.val.1 → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) →
      (∀ (p : BPt S) j, j < p.val.1 → BlockAveragingGroupChart S p j r (averaged S U j)) →
      (∀ (p : BPt S) j, j < p.val.1 → BlockTransportGroupChart S .mean p j r (averaged S U j)) →
      ∃ u : Fine[S] → GLN, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
        RetainedSmallField.IsAxialGauge S (U.gauge u) := by
  obtain ⟨r, hr, hT⟩ := retained_mean_transports_on_group_chart G hGc
  refine ⟨r, hr, fun S U hU hSize hAv hTr => ?_⟩
  have hData : AxialTransportData G S .mean U := by
    refine ⟨fun p j hj x hx => ?_, fun p j hj x hx _ i => ?_⟩
    · have hp := parent_mem_determining_block S p hj x hx
      exact (hT S U p hU (fun j' hj' => hSize p j' hj') (fun j' hj' => hAv p j' hj')
        (fun j' hj' => hTr p j' hj') j hj (parent S j x) hp (parentCoordinate S j x)).1
    · have hp := parent_mem_determining_block S p hj x hx
      exact ((hT S U p hU (fun j' hj' => hSize p j' hj') (fun j' hj' => hAv p j' hj')
        (fun j' hj' => hTr p j' hj') j hj (parent S j x) hp (parentCoordinate S j x)).2 i).trans (by norm_num)
  obtain ⟨u, ⟨hu, hfix, hax⟩, -⟩ :=
    retained_axial_representative_unique S .mean (oneC : Cfg[S]) U (axialTransportData_oneC G S) hData
  exact ⟨u, hu, hfix, isAxialGauge_of_inAxialGauge_oneC S hax⟩

end CoreLean.WalkFamilies

end
