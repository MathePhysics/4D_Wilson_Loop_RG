module

public import CoreLean.RetainedAdmissiblePair
public import CoreLean.RetainedAxialRepresentative
public import CoreLean.RetainedLandauBoxAverages
public import CoreLean.RetainedDerivedMinimiser

@[expose] public section

/-! # `lem:layer-pair`(i), P3B1: the representative in the axial gauge

`lem:axial-representative` for the mean transports with the reference `id`: for a configuration `U` whose
representative `u = axialRepresentative S .mean 1 U` (the recursion `u(x_m) = u(x_{m+1})M^m(U)_m(x_{m+1}, x_m)` along
the chains of the blocks, `u = id` at the determining points) is unitary, and whose averages are in the domain of the
group mean on the blocks, `U^u` is in the axial gauge (`IsAxialGauge`): its mean transports along the chains are `id`.
* `averaged_blockTransport_gauge`, `transportFromParent_oneC`, `isAxialGauge_rep`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths LatticeKappa RelativeAverage
  RegularAverages BlockPaths RetainedGauge RetainedInteriorParentChain RetainedChainTransport RetainedCloseTransports
  RetainedInteriorAveragesStep SFAnalytic AxialReference RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The mean transports of the averages of a gauge transform (the private lemma of RetainedAdmissiblePair). -/
theorem averaged_blockTransport_gauge (S : SeqDom) (U : Cfg[S]) (g : Fine[S] → GLN) (hg : ∀ x, IsU (g x))
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (hChart : BlockTransportChart S .mean p j (averaged S U j)) (q : Pts (hS S)) :
    blockTransport .mean (averaged S (U.gauge g) j) (embedSite[S] j y) (hS S) q =
      g (liftSite[S] (j + 1) y) * blockTransport .mean (averaged S U j) (embedSite[S] j y) (hS S) q *
        (g (liftSite[S] j (ofs (embedSite[S] j y) (offP (hS S) q))))⁻¹ := by
  have hEq : averaged S (U.gauge g) j = (averaged S U j).gauge (g ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ U g j (hj.trans_le p.property.1).le
  rw [hEq]
  exact blockTransport_unitary_covariant .mean (averaged S U j) (g ∘ liftSite[S] j) _ (hS S) q
    (hg (liftSite[S] j _)) (fun _ i => ((hChart y hy).expsG_le q i).trans (by norm_num))

/-- The transports of the trivial configuration are `id`. -/
theorem transportFromParent_oneC (S : SeqDom) (j : ℕ) (x : Level[S,j]) :
    transportFromParent S .mean (oneC : Cfg[S]) j x = 1 := by
  unfold transportFromParent
  rw [averaged_oneC]
  exact trans_oneC _ _ _

/-- **`lem:axial-representative` with the reference `id`**: `U^u` is in the axial gauge for the representative
`u = axialRepresentative S .mean 1 U`, if `u` is unitary and the averages of `U` are in the domain of the mean. -/
theorem isAxialGauge_rep (S : SeqDom) (U : Cfg[S])
    (hg : ∀ x, IsU (axialRepresentative S .mean oneC U x))
    (hChart : ∀ (p : BPt S) (j : ℕ), j < p.val.1 → BlockTransportChart S .mean p j (averaged S U j)) :
    RetainedSmallField.IsAxialGauge S (U.gauge (axialRepresentative S .mean oneC U)) := by
  intro p j hj z hz x
  rw [averaged_blockTransport_gauge S U _ hg p hj z hz (hChart p j hj) x]
  have hrec := retained_axial_representative_recursion S .mean oneC U p hj z hz x
  simp only at hrec
  rw [hrec]
  have h1 : blockTransport .mean (averaged S (oneC : Cfg[S]) j) (embedSite[S] j z) (hS S) x = 1 := by
    rw [averaged_oneC]; exact trans_oneC _ _ _
  rw [h1]
  group

end CoreLean.WalkFamilies

end
