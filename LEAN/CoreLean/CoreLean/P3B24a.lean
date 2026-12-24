module

public import CoreLean.P3B23
public import CoreLean.RetainedChainTransport
public import CoreLean.RelativeAverageKernelsTransports

@[expose] public section

/-! # `lem:layer-pair`(i), P3B24a: the chain transports of a sequence are the composite transports of the levels

`chainTransport` (the transport `W(y, x)` of `lem:block-average-transports` along the chain of a site, from the
finer site up) is the composite transport `WB` of the abstract levels, with the levels `m + l`, the base points of the
top site, and the chain points listed from the top (`chainPts`). Both peel the factor of the top level; the sites
agree by `chainPoint_site` and `up` of the images (`up_img_shift`).
* `chainPts`, `up_img_shift`, `chainTransport_eq_WB`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedChainTransport

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice AxialReference AxialRegular BoxGeometry
  Lattices SeqDom SequenceAverages RetainedInteriorParentChain MeanTransports
  RetainedGauge

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The chain points of a site, listed from the top. -/
def chainPts (S : SeqDom) (m : ℕ) (x : Level[S,m]) : ∀ r, m + r ≤ S.k → Fin r → Pts (hS S)
  | 0, _ => Fin.elim0
  | r + 1, hr => Fin.cons (chainPoint S (show m + r < S.k by omega) (chainSite S m x r))
      (chainPts S m x r (by omega))

/-- `up` of an image, with the level of `up` shifted by `M`. -/
theorem up_img_shift (h mT k M r : ℕ) (hr : M + r < k) (b1 : Site (nn h mT k (M + r + 1)))
    (b0 : Site (nn h mT k (M + r))) (hb : up h mT k (M + r) b1 = b0) (y : Fin 4 → ℤ)
    (hy : Lat (Lz h) (r + 1) y) : up h mT k (M + r) (img h b1 (r + 1) y) = img h b0 r y := by
  unfold img
  rw [up_ofs h mT k (M + r) hr, hb]
  congr 1
  funext σ
  obtain ⟨q, hq⟩ := hy σ
  have hL : Lz h ≠ 0 := (Lz_pos h).ne'
  simp only [qt, hq]
  rw [Int.mul_ediv_cancel_left _ (pow_ne_zero _ hL), pow_succ, mul_comm (Lz h ^ r) (Lz h), mul_assoc,
    mul_left_comm, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hL)]

/-- **The chain transport is the composite transport of the levels.** -/
theorem chainTransport_eq_WB [NeZero N] (S : SeqDom) (V : Cfg[S]) (m : ℕ) (x : Level[S,m]) (n : ℕ)
    (hn : m + n ≤ S.k) (c : Fin 4 → ℤ)
    (hc : baseOf (hS S) S.mT S.k c (m + n) (m + n) = chainSite S m x n) :
    chainTransport S .mean V m x n hn =
      WB (hS S) (fun l => nn (hS S) S.mT S.k (m + l)) (fun l => baseOf (hS S) S.mT S.k c (m + n) (m + l))
        (fun l => averaged S V (m + l)) n 0 (chainPts S m x n hn) := by
  let h := hS S
  let base : ∀ l, Site (nn h S.mT S.k (m + l)) := fun l => baseOf h S.mT S.k c (m + n) (m + l)
  -- the invariant
  have key : ∀ r (hr : r ≤ n) (y : Fin 4 → ℤ), Lat (Lz h) r y →
      img h (base r) r y = chainSite S m x r →
      chainTransport S .mean V m x r (by omega) =
        WB h (fun l => nn h S.mT S.k (m + l)) base (fun l => averaged S V (m + l)) r y
          (chainPts S m x r (by omega)) := by
    intro r
    induction r with
    | zero => intro _ _ _ _; rfl
    | succ r ih =>
      intro hr y hy himg
      have hrk : m + r < S.k := by omega
      have hy0 : Lat (Lz h) r y := fun σ => by
        obtain ⟨q, hq⟩ := hy σ
        exact ⟨Lz h * q, by rw [hq, pow_succ]; ring⟩
      -- the centre of the block at the level `m + r`
      have hcen : img h (base r) r y = up h S.mT S.k (m + r) (parent S (m + r) (chainSite S m x r)) := by
        have hb : up h S.mT S.k (m + r) (base (r + 1)) = base r :=
          base_up h S.mT S.k c (m + n) (m + r) (by omega) hrk
        rw [← up_img_shift h S.mT S.k m r hrk (base (r + 1)) (base r) hb y hy, himg]
        rfl
      -- the next site
      have hnext : img h (base r) r (y + Lz h ^ r • offP h (chainPoint S hrk (chainSite S m x r))) =
          chainSite S m x r := by
        rw [← img_add (base r) hy0, hcen]
        exact (chainPoint_site S hrk (chainSite S m x r)).symm
      have IH := ih (by omega) _ (lat_add_smul hy0 _) hnext
      simp only [chainTransport, WB, chainPts, Fin.cons_zero, Fin.tail_cons, blockTransport]
      rw [hcen, ← IH]
  refine key n le_rfl 0 (fun σ => dvd_zero _) ?_
  have hz0 : qt h n 0 = 0 := by funext σ; simp [qt]
  rw [img, hz0, ofs_zero]
  exact hc

end CoreLean.RetainedChainTransport

end
