module

public import CoreLean.CubeCovData
public import CoreLean.RetainedMeanTransportCovariance
public import CoreLean.LP3c

@[expose] public section

/-! # `prop:cube-gauge`, CG9a: the characterisation of the axial normalisation for complex transformations

Proof of `prop:cube-gauge`, "A characterisation of `ĝ`": "if `a` and `b` agree on `𝐁` and `𝐕^a` and `𝐕^b` are in the axial
gauge, then `ba^{−1} ∈ 𝒢_𝐁` maps `𝐕^a` to `𝐕^b`, and the recursion `eq:axial-transformation` for the configuration `𝐕^a`,
whose transports along the chains are `id`, and the reference `id` gives `ba^{−1} = id`, the recursion determining the
transformation uniquely wherever the mean transports are defined." For a complex transformation `u` the averages of `F^u`
are those of `F` transformed by the restrictions of `u` (`SFCov.Mpow_gauge`, for every `u`), and the mean transport of a
transformed configuration is the transformed mean transport wherever both lie in the chart of the mean
(`trans_gauge_on_chart`, `lem:average`(iii) for complex transformations): `block_gauge_child_C`. If the transports of
`F` and of `F^u` along the chains of a determining block are `id`, then along a chain
`id = u(x_{m+1}) · id · u(x_m)^{−1}`, so that `u` is constant on the block, equal to its value at the centre
(`gauge_const_on_block_C`, `gauge_const_on_block_fine_C`).
* `block_gauge_child_C`, `gauge_const_on_block_C`, `gauge_const_on_block_fine_C`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths
  RetainedGauge RetainedInteriorParentChain RetainedChainTransport
  RetainedCloseTransports RetainedInteriorAveragesStep SFAnalytic AxialReference RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **The mean transport of the averages of `U^u`, for a complex `u`**, where both lie in the chart of the mean. -/
theorem block_gauge_child_C (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN) {j : ℕ} (hjk : j < S.k)
    (y : Level[S,j + 1])
    (hV : MeanTransportChartAt (averaged S U j) (embedSite[S] j y) (hS S))
    (hV' : MeanTransportChartAt (averaged S (U.gauge u) j) (embedSite[S] j y) (hS S)) (x : Pts (hS S)) :
    blockTransport .mean (averaged S (U.gauge u) j) (embedSite[S] j y) (hS S) x =
      u (liftSite[S] (j + 1) y) * blockTransport .mean (averaged S U j) (embedSite[S] j y) (hS S) x *
        (u (liftSite[S] j (ofs (embedSite[S] j y) (offP (hS S) x))))⁻¹ := by
  have hAvg : averaged S (U.gauge u) j = (averaged S U j).gauge (u ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ U u j hjk.le
  rw [hAvg] at hV' ⊢
  exact trans_gauge_on_chart (averaged S U j) (u ∘ liftSite[S] j) (embedSite[S] j y) (hS S) hV hV' x

/-- **`u` is constant on a block on which `F` and `F^u` are in the axial gauge.** -/
theorem gauge_const_on_block_C (S : SeqDom) (F : Cfg[S]) (u : Fine[S] → GLN) (p : BPt S)
    (hCh : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S F j) (embedSite[S] j z) (hS S))
    (hChu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S))
    (hAx : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S F j) (embedSite[S] j z) (hS S) x = 1)
    (hAxu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S) x = 1) :
    ∀ r j, j + r = p.val.1 → ∀ z : Level[S,j], levelPoint S j z ∈ S.Δy p.val →
      u (liftSite[S] j z) = u (crd S 0 p.val.2) := by
  intro r
  induction r with
  | zero =>
    intro j hj z hz
    rw [Nat.add_zero] at hj
    rw [lift_top S p j hj z hz]
  | succ r ih =>
    intro j hj z hz
    have hlt : j < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hup : u (liftSite[S] (j + 1) (parent S j z)) = u (crd S 0 p.val.2) := ih (j + 1) (by omega) _ hpar
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := block_gauge_child_C S F u hjk (parent S j z) (hCh j hlt _ hpar) (hChu j hlt _ hpar)
      (parentCoordinate S j z)
    rw [hAxu j hlt _ hpar, hAx j hlt _ hpar, hup, mul_one, ← hz'] at H
    -- `1 = c · u(z)^{−1}` gives `u(z) = c`
    have H' := congrArg (fun g : GLN => g * u (liftSite[S] j z)) H
    simp only [one_mul, inv_mul_cancel_right] at H'
    exact H'

/-- `u` equals its value at the centre at the fine sites of the block. -/
theorem gauge_const_on_block_fine_C (S : SeqDom) (F : Cfg[S]) (u : Fine[S] → GLN) (p : BPt S)
    (hCh : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S F j) (embedSite[S] j z) (hS S))
    (hChu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S))
    (hAx : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S F j) (embedSite[S] j z) (hS S) x = 1)
    (hAxu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S) x = 1)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) : u x = u (crd S 0 p.val.2) :=
  gauge_const_on_block_C S F u p hCh hChu hAx hAxu p.val.1 0 (Nat.zero_add _) x hx

end RetainedSmallField
end CoreLean

end
