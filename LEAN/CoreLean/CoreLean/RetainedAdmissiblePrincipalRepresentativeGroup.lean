module

public import CoreLean.RetainedAdmissiblePrincipalRepresentative
public import CoreLean.RetainedAdmissiblePrincipalGroup

@[expose] public section

/-! Real and complexified group membership of the principal-log representative. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths Logarithm RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "slitLog" => (fun W : GLN => principalLog (W : Mat))

/-- The principal logarithms entering the normalized site factors belong
to the specified Lie algebra after multiplication by 1/i. -/
def PrincipalSiteFactorLieLogs (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (lie : Set Mat) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    let z := embedSite[S] j y
    let F := principalAdmissibleFactorData S t U₀ W j
    ∀ x : Pts (hS S), (1 / Complex.I : ℂ) • principalLog
      ((blockTransport t F.1 z (hS S) x *
        (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ : GLN) : Mat) ∈ lie

/-- The two transports entering the downward recursion take values in
the specified subgroup. -/
def AdmissibleChainTransportsMem (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (H : Subgroup GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    transportFromParent S t U₀ j y ∈ H ∧ transportFromParent S t W j y ∈ H

private theorem admissibleTransformationWith_mem_of_stepFactors
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S]) (H : Subgroup GLN)
    (hTrans : AdmissibleChainTransportsMem S t U₀ W H)
    (hStep : ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1],
      levelPoint S (j + 1) y ∈ S.Δy p.val →
      admissibleStepFactorWith S t log U₀ j (admissibleFactorDataWith S t log U₀ W j).1 y ∈ H)
    (x : Fine[S]) : admissibleTransformationWith S t log U₀ W x ∈ H := by
  let p := determiningBlockOfFine S x
  have hFactors (j : ℕ) (hj : j ≤ p.val.1) (z : Level[S,j])
      (hz : levelPoint S j z ∈ S.Δy p.val) :
      (admissibleFactorDataWith S t log U₀ W j).2 z ∈ H := by
    induction j with
    | zero => exact H.one_mem
    | succ j ih =>
      have hlt := Nat.lt_of_succ_le hj
      have hEmbed : levelPoint S j (embedSite[S] j z) ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hlt.trans_le p.property.1)]
      exact H.mul_mem (ih hlt.le _ hEmbed) (hStep p j hlt z hz)
  let P := fun j => ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    admissibleBlockRepresentativeWith S t log U₀ W p j y ∈ H
  have hRep : P 0 := by
    refine Nat.decreasingInduction' (motive := P) ?_ (Nat.zero_le p.val.1) ?_
    · intro j hj _ ih y hy
      unfold admissibleBlockRepresentativeWith
      rw [Axial.rep_of_lt hj]
      exact H.mul_mem (H.mul_mem (H.inv_mem (hTrans p j hj y hy).1)
        (ih _ (parent_mem_determining_block S p hj y hy))) (hTrans p j hj y hy).2
    · intro y hy
      unfold admissibleBlockRepresentativeWith
      rw [Axial.rep_of_ge (le_refl p.val.1)]
      exact H.inv_mem (hFactors p.val.1 le_rfl _ (determining_centre_mem S p))
  exact hRep x (mem_determiningBlockOfFine S x)

/-- The principal representative is real when its chain transports
are real and its site-factor logs are in the real gauge Lie algebra. -/
theorem principalAdmissibleTransformation_mem_carrier
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hTrans : AdmissibleChainTransportsMem S t U₀ W G.carrier)
    (hLie : PrincipalSiteFactorLieLogs S t U₀ W G.lie) (x : Fine[S]) :
    principalAdmissibleTransformation S t U₀ W x ∈ G.carrier :=
  admissibleTransformationWith_mem_of_stepFactors S t slitLog U₀ W G.carrier hTrans
    (fun p j hj y hy => expMeanLogWith_principal_mem_carrier S G hGc _ (hLie p j hj y hy)) x

/-- The principal representative is complexified group-valued when
the chain transports and site-factor logs satisfy the corresponding
complexified group and Lie algebra conditions. -/
theorem principalAdmissibleTransformation_mem_complexified
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (G : GaugeGroup N)
    (hG : G.LieInput) (hTrans : AdmissibleChainTransportsMem S t U₀ W G.complexified)
    (hLie : PrincipalSiteFactorLieLogs S t U₀ W G.lieC) (x : Fine[S]) :
    principalAdmissibleTransformation S t U₀ W x ∈ G.complexified :=
  admissibleTransformationWith_mem_of_stepFactors S t slitLog U₀ W G.complexified hTrans
    (fun p j hj y hy => expMeanLogWith_principal_mem_complexified S G hG _ (hLie p j hj y hy)) x

private theorem existsUnique_principalAdmissibleTransformation_in
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (H : Subgroup GLN)
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W
      (principalAdmissibleTransformation S t U₀ W))
    (hMem : ∀ x, principalAdmissibleTransformation S t U₀ W x ∈ H) :
    ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ PrincipalAdmissible S t U₀ u ∧
      PrincipalAdmissibleTransformationCharts S t U₀ W u ∧ ∀ x, u x ∈ H := by
  obtain ⟨hAx, hAd⟩ := admissibleTransformationWith_spec_of_covariant S t slitLog U₀ W
    (principalAdmissibleTransformationCovariant_of_charts S t U₀ W _ hChart)
  exact ⟨_, ⟨hAx, hAd, hChart, hMem⟩, fun u hu =>
    admissibleTransformationWith_unique_of_covariant S t slitLog U₀ W u hu.1 hu.2.1
      (principalAdmissibleTransformationCovariant_of_charts S t U₀ W u hu.2.2.1)⟩

/-- There is exactly one real admissible transformation under the
defining charts and the real Lie-log hypothesis. -/
theorem existsUnique_principalAdmissibleTransformation_real
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hTrans : AdmissibleChainTransportsMem S t U₀ W G.carrier)
    (hLie : PrincipalSiteFactorLieLogs S t U₀ W G.lie)
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W
      (principalAdmissibleTransformation S t U₀ W)) :
    ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ PrincipalAdmissible S t U₀ u ∧
      PrincipalAdmissibleTransformationCharts S t U₀ W u ∧ ∀ x, u x ∈ G.carrier :=
  existsUnique_principalAdmissibleTransformation_in S t U₀ W G.carrier hChart
    (principalAdmissibleTransformation_mem_carrier S t U₀ W G hGc hTrans hLie)

/-- There is exactly one complexified-group admissible transformation
under the defining charts and the complexified Lie-log hypothesis. -/
theorem existsUnique_principalAdmissibleTransformation_complexified
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (G : GaugeGroup N)
    (hG : G.LieInput) (hTrans : AdmissibleChainTransportsMem S t U₀ W G.complexified)
    (hLie : PrincipalSiteFactorLieLogs S t U₀ W G.lieC)
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W
      (principalAdmissibleTransformation S t U₀ W)) :
    ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ PrincipalAdmissible S t U₀ u ∧
      PrincipalAdmissibleTransformationCharts S t U₀ W u ∧ ∀ x, u x ∈ G.complexified :=
  existsUnique_principalAdmissibleTransformation_in S t U₀ W G.complexified hChart
    (principalAdmissibleTransformation_mem_complexified S t U₀ W G hG hTrans hLie)

end

end CoreLean.RetainedGauge
