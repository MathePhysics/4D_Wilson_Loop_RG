module

public import CoreLean.CubeAxialChar
public import CoreLean.CubeMeanCharts

@[expose] public section

/-! # `prop:cube-gauge`, CG9c-1: the block characterisation from the charts

Proof of `prop:cube-gauge`, "A characterisation of `ĝ`", with the step (1) of the re-derivation in `FINDINGS.md`
("prop:cube-gauge(iii) — two unverified steps"), on one determining block `Δ(p)`.

* `block_const_of_axial_charts`: if `F` and `F'` are in the axial gauge, `F'` agrees with `F^ū` on the bonds of `Δ(p)`,
  and the averages of `F` and `F'` lie in the charts of the mean at the points of `Δ(p)`, then `ū` is constant on
  `Δ(p)`. The transports and the charts of the averages of `F^ū` at the points of `Δ(p)` are those of `F'`
  (`averaged_transport_congr_on_determining_block`, `meanChart_block_congr`), and `gauge_const_on_block_fine_C`
  applies.
* `charts_of_gauge_Z`: a configuration which agrees on the bonds of `Δ(p)` with `Z^g`, `Z = e^{ia₀𝔥}`, has its averages
  in the charts of the mean at the points of `Δ(p)` if those of `Z` are `GoodAt` and `Ad_{g(x)}` at most doubles norms
  at the sites of `Δ(p)`: the averages of `Z^g` are those of `Z` transformed by the restrictions of `g`
  (`SFCov.Mpow_gauge`), `meanChart_gauge_of_goodAt` at the site `L^{j+1}y` of `Δ(p)` (`levelPoint_ups`), and
  `meanChart_block_congr`.
* `block_const_of_axial_charts`, `charts_of_gauge_Z`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths AxialReference RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The averages of a configuration lie in the charts of the mean at the points of a determining block. -/
def BlockCharts (T : SeqDom) (p : BPt T) (F : Cfg[T]) : Prop :=
  ∀ j < p.val.1, ∀ y : Level[T,j + 1], levelPoint T (j + 1) y ∈ T.Δy p.val →
    MeanTransportChartAt (averaged T F j) (embedSite[T] j y) (hS T)

/-- **`ū` is constant on a determining block on which `F` and `F' = F^ū` are axial, given the charts.** -/
theorem block_const_of_axial_charts (T : SeqDom) (p : BPt T) {F F' : Cfg[T]} (ub : Fine[T] → GLN)
    (hAx : IsAxialGauge T F) (hAx' : IsAxialGauge T F')
    (hag : AgreesOnDeterminingBlock T p 0 F' (F.gauge ub))
    (hCh : BlockCharts T p F) (hCh' : BlockCharts T p F')
    (x : Fine[T]) (hx : T.ef x ∈ T.Δy p.val) : ub x = ub (crd T 0 p.val.2) := by
  have hSize : ∀ i < p.val.1, 4 * hS T + 2 ≤ nn (hS T) T.mT T.k i := fun i hi =>
    (by omega : 4 * hS T + 2 ≤ 4 * hS T + 4).trans
      (RetainedInteriorAveragesStep.level_size T (hi.trans_le p.property.1))
  have hag' : AgreesOnDeterminingBlock T p 0 (F.gauge ub) F' := fun μ z h1 h2 => (hag μ z h1 h2).symm
  refine gauge_const_on_block_fine_C T F ub p hCh (fun j hj z hz => meanChart_block_congr T p hag hj z hz
    (hCh' j hj z hz)) (fun j hj z hz y => hAx p j hj z hz y) (fun j hj z hz y => ?_) x hx
  rw [averaged_transport_congr_on_determining_block T .mean p hSize hag' hj z hz y]
  exact hAx' p j hj z hz y

/-- **The charts of a configuration which agrees with `Z^g` on a determining block.** -/
theorem charts_of_gauge_Z (T : SeqDom) (p : BPt T) (Z : Cfg[T]) (g : Fine[T] → GLN) {V : Cfg[T]}
    (hV : AgreesOnDeterminingBlock T p 0 (Z.gauge g) V)
    (hGood : ∀ j < p.val.1, ∀ y : Level[T,j + 1], levelPoint T (j + 1) y ∈ T.Δy p.val →
      GoodAt (averaged T Z j) (embedSite[T] j y) (hS T))
    (hAd : ∀ x : Fine[T], T.ef x ∈ T.Δy p.val → ∀ X : Mat, ‖Ad (g x) X‖ ≤ 2 * ‖X‖) :
    BlockCharts T p V := by
  intro j hj y hy
  have hjk := hj.trans_le p.property.1
  have hAvg : averaged T (Z.gauge g) j = (averaged T Z j).gauge (g ∘ liftSite[T] j) :=
    SFCov.Mpow_gauge _ _ _ Z g j hjk.le
  refine meanChart_block_congr T p hV hj y hy ?_
  rw [hAvg]
  refine meanChart_gauge_of_goodAt (g ∘ liftSite[T] j) (hGood j hj y hy) fun X => hAd _ ?_ X
  -- the site `L^{j+1}y` lies in `Δ(p)`
  show levelPoint T 0 (liftSite[T] (j + 1) y) ∈ T.Δy p.val
  rw [levelPoint_ups T (Nat.succ_le_of_lt hjk) y]
  exact hy

end RetainedSmallField
end CoreLean

end
