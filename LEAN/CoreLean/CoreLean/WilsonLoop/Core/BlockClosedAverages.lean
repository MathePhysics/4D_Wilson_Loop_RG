module

public import CoreLean.WilsonLoop.Core.ConeAveragesInBall
public import CoreLean.WilsonLoop.Core.MovedAverageLoops
public import CoreLean.WilsonLoop.Core.SitesWithBlocksIn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSubOne

/-!
# Averages of moved fields on families closed under blocks

The regional hypotheses of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`prop:relative-average-order`) control the loops of the averages of a move on a family of
sites. If the family is closed under blocks, this control gives agreement of the holomorphic
averages and those of `def:average` on the family.

## Main definitions

* `CoreLean.MultiscaleAverages.RegionBoundsOn` collects the plaquette and form bounds
  on the regions of the bonds.

## Main statements

* `CoreLean.MultiscaleAverages.exists_loopsIn_moveC_of_regionBoundsOn` bounds the loops
  independently of the log radius.
* `CoreLean.MultiscaleAverages.exists_agreeCone_moveC_of_regionBoundsOn` gives agreement on
  a block-closed family.

## Implementation notes

Both the blocks of a bond and the cube of `lem:unit-local-field` give sets `Q` of fine sites.
In both cases `isBlockClosed_sitesWithBlocksIn` gives closure. The loop estimate applies on each
bond separately. Closure enters only when passing to agreement by `agreeCone_inBall_of_loopsIn`.

## References

* Core, `def:lattices`, `def:bonds`, `def:average`, `lem:average-domain`(ii),
  `prop:relative-average-order`(i), `lem:unit-local-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MultiscaleAverages

open Lattices SeqDom SequenceAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice AxialReference RetainedGauge RetainedUnit BlockHolonomies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Regional bounds on a family of sites -/

/-- The hypotheses of `lem:average-domain`(ii) through order `n` (`prop:relative-average-order`).
On the region of each bond of `Y` of order `j = l + 1 ≤ n`, the plaquettes of `U` are at most
`α L^{-2j}` and the form `X` is at most `t L^{-j}`. -/
def RegionBoundsOn (S : SeqDom) (n : ℕ) (Y : ∀ l, Set (Site (nn (hS S) S.mT S.k l)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)) (α t : ℝ) : Prop :=
  ∀ l < n, ∀ b ∈ Form1.bondsIn (· ∈ Y (l + 1)),
    PlaqLeOnRegion (hS S) S.mT S.k (cOf _ _ _ b.2) (l + 1) b.1 U
        (α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1)) ∧
      NormLeOnRegion (hS S) S.mT S.k (cOf _ _ _ b.2) (l + 1) b.1 X
        (t * (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹)

namespace RegionBoundsOn

variable {S : SeqDom} {n : ℕ} {Y Z : ∀ l, Set (Site (nn (hS S) S.mT S.k l))}
  {U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)} {α t : ℝ}

/-- The regional bounds hold with larger plaquette and form parameters
(Core, `prop:relative-average-order`). -/
theorem mono (hR : RegionBoundsOn S n Y U X α t) {α' t' : ℝ} (hα : α ≤ α') (ht : t ≤ t') :
    RegionBoundsOn S n Y U X α' t' := by
  intro l hl b hb
  obtain ⟨hp, hx⟩ := hR l hl b hb
  exact ⟨hp.mono (by gcongr), hx.mono (by gcongr)⟩

/-- The regional bounds through order `n` hold through every lower order
(Core, `prop:relative-average-order`). -/
theorem of_le (hR : RegionBoundsOn S n Y U X α t) {j : ℕ} (hj : j ≤ n) :
    RegionBoundsOn S j Y U X α t :=
  fun l hl ↦ hR l (hl.trans_le hj)

/-- The regional bounds restrict to smaller sets of sites at the relevant levels
(Core, `prop:relative-average-order`). -/
theorem of_subset (hR : RegionBoundsOn S n Y U X α t) (hZY : ∀ l < n, Z (l + 1) ⊆ Y (l + 1)) :
    RegionBoundsOn S n Z U X α t :=
  fun l hl b hb ↦ hR l hl b (Form1.bondsIn_mono (fun _ hz ↦ hZY l hl hz) hb)

end RegionBoundsOn

/-! ### Loops and agreement of averages -/

/-- On the bonds of a family with the regional bounds, the loops of the holomorphic averages
of a small move lie in the ball of radius `exp (K * (α + t)) - 1` (Core, `lem:average-domain`(ii),
`prop:relative-average-order`(i)). The constants depend only on `G` and `h`. -/
theorem exists_loopsIn_moveC_of_regionBoundsOn [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {n : ℕ}, n ≤ S.k →
      ∀ {Y : ∀ l, Set (Site (nn (hS S) S.mT S.k l))} {U : Config N (SequenceAverages.N0 S)}
        {X : Form1 N (SequenceAverages.N0 S)} {α t : ℝ},
      LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      RegionBoundsOn S n Y U X α t →
      ∀ l < n, ∀ b ∈ Form1.bondsIn (· ∈ Y (l + 1)),
        LoopsIn (Average.InBall (Real.exp (K * (α + t)) - 1))
          (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (AverageHolo.moveC U X) l)
          (up (hS S) S.mT S.k l b.2) b.1 (hS S) := by
  obtain ⟨c, hc, K, hK, hloops⟩ := exists_loopsIn_inBall_Mpow_moveC G hG hh
  refine ⟨c, hc, K, hK, ?_⟩
  intro S hSh n hn Y U X α t hU hα hαc ht htc hR l hl b hb
  obtain ⟨hp, hx⟩ := hR l hl b hb
  have key := hloops hSh b.1 (hl.trans_le hn) _ hU hα hαc ht htc hp hx
  rwa [← LevelsBridge.base_up _ _ _ _ _ _ l.lt_succ_self (hl.trans_le hn), baseOf_top] at key

/-- On a block-closed family, the two averages of a sufficiently small move agree through
order `n` (Core, `def:average`, `lem:average-domain`(ii), `lem:unit-local-field`). The threshold
depends only on `G`, `h` and the radius `r` of the ball. -/
theorem exists_agreeCone_moveC_of_regionBoundsOn [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) {h : ℕ} (hh : 1 ≤ h) {r : ℝ} (hr : 0 < r) :
    ∃ c > (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {n : ℕ}, n ≤ S.k →
      ∀ {Y : ∀ l, Set (Site (nn (hS S) S.mT S.k l))}, IsBlockClosed (n + 1) Y →
      ∀ {U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)} {α t : ℝ},
      LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      RegionBoundsOn S n Y U X α t →
      AgreeCone (hS S) S.mT S.k (fun _ ↦ True) (Average.InBall r) (fun W ↦ LogM (W : Mat))
        Average.logU (AverageHolo.moveC U X) (n + 1) Y := by
  obtain ⟨δ, hδ, K, hK, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G hG hh
  obtain ⟨c, hc, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK hr
  refine ⟨min δ (c / 2), lt_min hδ (half_pos hc), ?_⟩
  intro S hSh n hn Y hY U X α t hU hα hαc ht htc hR
  have he := hrad (α + t) (by linarith [le_min_iff.mp hαc, le_min_iff.mp htc])
  have hL := hloops hSh hn hU hα (le_min_iff.mp hαc).1 ht (le_min_iff.mp htc).1 hR
  exact agreeCone_inBall_of_loopsIn (Nat.succ_le_succ hn) hY fun l hl κ y hy hy' ↦
    (hL l (Nat.lt_of_succ_lt_succ hl) (κ, y) ⟨hy, hy'⟩).mono fun _ hw ↦ hw.trans he

end CoreLean.MultiscaleAverages
