module

public import CoreLean.WilsonLoop.Core.BlockClosedAverages
public import CoreLean.WilsonLoop.Core.BondBlocks
public import CoreLean.WilsonLoop.Core.BondRegion

/-!
# The averages of moved fields at a bond of the lattices of a run

Core `prop:relative-average-order` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the average
`M^n` of `e^{ia_iA}𝐔` with that of `𝐔 = e^{ia_iA'}U` at a bond `c` of `T^{(j)}`, `n = j - i`, for a
gauge field `U` with small plaquettes and forms `A'`, `A` which are small on the blocks `B^n(c)`
only.  Upstream proves the induction over the order for the pair `(A', A)`
(`RetainedAdmissiblePair.admissiblePair_order_levels`).  This file reads it at the bond, and
transfers the domain part of `lem:average-domain`(ii) to the lattices of `Scales`: at the average of
a small move of a gauge field the loops of the bonds below `c` lie in the ball of `def:average`, so
that the Core's average `fieldAverage` at `c` is upstream's holomorphic one (`Mpow` with the domain
`True` and the series `LogM`).

The hypotheses are on the blocks of the bond only (`Scales.bondCells`), and the constants depend on
`G`, `L` and the radius, but not on the order.

## Main statements

* `CoreLean.MultiscaleAverages.exists_Mpow_moveC_moveC_eq`: the averages of `e^{iX'}U` and of
  `e^{iX}e^{iX'}U` at a bond differ by exponentials of the size of `X`.
* `CoreLean.WilsonLoop.exists_loopsIn_Mpow_of_move`: the loops of the averages of a small move.
* `CoreLean.WilsonLoop.exists_Mpow_eq_of_move_move`: the averages of two moves, on the lattices of a
  run.
* `Scales.PlaqLeOnBlocks.regionBoundsOn` supplies the bounds on the family of sites with blocks
  in the cells of the bond.
* `fieldAverage_apply_eq_Mpow_LogM_of_agreeCone` gives equality at the top bond of that family.
* `CoreLean.WilsonLoop.exists_fieldAverage_eq_Mpow_LogM_of_move`: the Core's average of a small
  move of a gauge field with small plaquettes is the holomorphic one.

## Implementation notes

Upstream's induction uses the lattices of a sequence of domains (`SeqDom`). It applies to
`Scales.torusSeqDom`, whose lattices are those of the run by definition.
The loop estimate and agreement theorem of `BlockClosedAverages` apply to
`MultiscaleAverages.sitesWithBlocksIn` both here and in `lem:unit-local-field`. We take the set
of fine sites to be the two cells of the bond, using the geometry in `BondBlocks`.

## References

* Core, `prop:relative-average-order`, `lem:average-domain`, `def:average`,
  `prop:regular-averages`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-! ### The averages of two moves at a bond -/

namespace MultiscaleAverages

open LatticeKappa RegularAverages RelativeAverage LevelsBridge AxialStraightLattice BoxGeometry
  AverageHolo SequenceAverages Lattices RetainedAdmissiblePair RetainedGauge

/-- **The averages of two moves at a bond** (Core, `prop:relative-average-order`(vi) with
`eq:average-of-product-order`): for a gauge group `G` with `G.mats` closed and `L = 2h + 1 ≥ 3`
there are numbers `c > 0` and `K ≥ 0`, depending on `G` and `h`, such that for a bond of `T^{(n)}`,
`n ≤ k`, in the direction `μ` with the first end `c₀`, a gauge field `U` with plaquettes at most
`α L^{-2n}` and matrix forms `X'`, `X` at most `t' L^{-n}` and `t L^{-n}` on the region of the bond,
`0 ≤ α, t', t ≤ c`, the holomorphic averages at the bond satisfy
`M^n(e^{iX}e^{iX'}U) = e^{iY}e^{iB} M^n(e^{iX'}U) e^{-iZ}` with `‖Y‖, ‖B‖, ‖Z‖ ≤ K t`.  The bound
does not contain the size `t'` of the first move.

This is the level `n` of upstream's induction for the pair `(X', X)`,
`RetainedAdmissiblePair.admissiblePair_order_levels`. -/
theorem exists_Mpow_moveC_moveC_eq [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {n : ℕ} (μ : Fin 4), n ≤ S.k →
      ∀ (c₀ : Fin 4 → ℤ) {U : Config N (nn (hS S) S.mT S.k 0)}
        {X' X : Form1 N (nn (hS S) S.mT S.k 0)} {α t' t : ℝ},
      IsGField G U → 0 ≤ α → α ≤ c → 0 ≤ t' → t' ≤ c → 0 ≤ t → t ≤ c →
      PlaqLeOnRegion (hS S) S.mT S.k c₀ n μ U (α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ n) →
      NormLeOnRegion (hS S) S.mT S.k c₀ n μ X' (t' * (((2 * hS S + 1 : ℕ) : ℝ) ^ n)⁻¹) →
      NormLeOnRegion (hS S) S.mT S.k c₀ n μ X (t * (((2 * hS S + 1 : ℕ) : ℝ) ^ n)⁻¹) →
      ∃ Y B Z : Mat, ‖Y‖ ≤ K * t ∧ ‖B‖ ≤ K * t ∧ ‖Z‖ ≤ K * t ∧
        Mpow (hS S) S.mT S.k (fun _ ↦ True) loga (moveC (moveC U X') X) n μ
            (baseOf (hS S) S.mT S.k c₀ n n) =
          expU (Complex.I • Y) * (expU (Complex.I • B) *
            Mpow (hS S) S.mT S.k (fun _ ↦ True) loga (moveC U X') n μ
              (baseOf (hS S) S.mT S.k c₀ n n)) *
            (expU (Complex.I • Z))⁻¹ := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := admissiblePair_order_levels G hG h hh
  refine ⟨δ, hδ, C₂ + 2, by positivity, ?_⟩
  intro S hSh n μ hn c₀ U X' X α t' t hU hα hαc ht' ht'c ht htc hpl hX' hX
  obtain ⟨-, -, hB, hZ⟩ := hOrd S hSh U hU n hn μ c₀ α t' t
    (fun l hl ↦ RetainedUnit.four_h_le_nn S (hl.trans_le hn)) hα hαc ht' ht'c ht htc
    (fun ν κ x _ ↦ hpl ν κ x) X' X (fun _ _ ↦ hX'.le_of_rb) (fun _ _ ↦ hX.le_of_rb)
  -- the two ends `0` and `L^n e_μ` of the bond in the region of the level `n`
  have hlat : Lat (Lz (hS S)) n (0 : Fin 4 → ℤ) := fun _ ↦ dvd_zero _
  have h₀ := RetainedUnit.rg_top0 (hS S) n μ
  have h₁ := RetainedUnit.rg_top1 (hS S) n μ
  obtain ⟨-, -, hF, hBn⟩ := hB n le_rfl μ 0 ⟨hlat, h₀, h₁⟩
  obtain ⟨Y, hY, hYn⟩ := hZ n le_rfl 0 hlat h₀
  obtain ⟨Z, hZ', hZn⟩ := hZ n le_rfl _ (lat_add_smul hlat _) h₁
  rw [← img_unit _ hlat μ] at hZ'
  rw [RetainedUnit.img_zero'] at hF hBn hY hZ'
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hBn hYn hZn
  refine ⟨Y, _, Z, hYn.trans (by gcongr; linarith), hBn.trans (by gcongr; linarith),
    hZn.trans (by gcongr; linarith), ?_⟩
  have e := congrFun (congrFun (averaged_eq_gauge_factorData S .mean (moveC U X')
    (moveC (moveC U X') X) n hn) μ) (baseOf (hS S) S.mT S.k c₀ n n)
  simp only [Config.gauge, hY, hZ', hF] at e
  exact e

end MultiscaleAverages

/-! ### The averages of a small move on the lattices of a run -/

namespace WilsonLoop

open MultiscaleAverages LevelsBridge RelativeAverage AverageHolo RetainedUnit

variable {G : GaugeGroup N} {r : ℝ}

namespace Scales

variable {S : Scales} {n : ℕ}

/-- The two bounds on the blocks of a bond give the regional bounds on its backward cone
(Core, `prop:relative-average-order`, `lem:average-domain`(ii)). -/
theorem PlaqLeOnBlocks.regionBoundsOn {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
    {U : GField G S.size} {X : Form1 N S.size} {α t : ℝ} (hpl : S.PlaqLeOnBlocks hn b U α)
    (hX : S.NormLeOnBlocks hn b X t) :
    RegionBoundsOn S.torusSeqDom n
      (sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑(S.bondCells hn b)))
      (U.cast S.size_eq_nn).toConfig (Form1.cast S.size_eq_nn X) α t := by
  rintro l hl ⟨κ, z⟩ hz
  have hlk : l + 1 ≤ S.k := hl.trans_le hn
  obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn hlk) z
  have hsub := (cast_mem_bondsIn_sitesWithBlocksIn_iff hlk (κ, y)).mp hz
  change PlaqLeOnRegion S.blockRadius S.mT S.k (cOf S.blockRadius S.mT S.k _) _ _ _ _ ∧
    NormLeOnRegion S.blockRadius S.mT S.k (cOf S.blockRadius S.mT S.k _) _ _ _ _
  rw [S.cOf_cast hlk]
  exact ⟨(hpl.of_subset hl hsub).plaqLeOnRegion, (hX.of_subset hl hsub).normLeOnRegion⟩

end Scales

/-- A gauge field which is a move of a gauge field is the move of it on every lattice of the same
size. -/
theorem GField.toConfig_cast_of_eq_moveC {n n' : ℕ} (h : n = n') {U V : GField G n} {X : Form1 N n}
    (hV : V.toConfig = moveC U.toConfig X) :
    (V.cast h).toConfig = moveC (U.cast h).toConfig (Form1.cast h X) := by
  subst h
  exact hV

/-- **The loops of the averages of a small move of a regular gauge field lie in a ball** (Core, the
domain part of `lem:average-domain`(ii), at the order `l`): for a gauge group `G` with `G.mats`
closed there are numbers `c > 0` and `K ≥ 0`, depending on `G` and `h = (L - 1)/2`, such that for a
bond `(κ, y)` of `T^{(l+1)}`, a gauge field `U` of the fine lattice with plaquettes at most
`α L^{-2(l+1)}` on the blocks of the bond, and a gauge field `V = e^{iX}U` with `L^{l+1} ‖X‖ ≤ t` on
the bonds of these blocks, `0 ≤ α, t ≤ c`, the loops of the bond at the holomorphic average `M^l(V)`
lie in the ball of radius `e^{K(α + t)} - 1`.

This is the top level of `exists_loopsIn_moveC_of_regionBoundsOn` for the cells of the bond. -/
theorem exists_loopsIn_Mpow_of_move [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {l : ℕ} (hl : l + 1 ≤ S.k)
      {U V : GField G S.size} {X : Form1 N S.size} (κ : Fin 4) (y : Site (S.cellNum (l + 1)))
      {α t : ℝ}, V.toConfig = moveC U.toConfig X → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      S.PlaqLeOnBlocks hl (κ, y) U α → S.NormLeOnBlocks hl (κ, y) X t →
      LoopsIn (Average.InBall (Real.exp (K * (α + t)) - 1))
        (Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (V.cast S.size_eq_nn).toConfig l)
        (up S.blockRadius S.mT S.k l (y.cast (Scales.cellNum_eq_nn hl))) κ S.blockRadius := by
  obtain ⟨c, hc, K, hK, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G hG hh
  refine ⟨c, hc, K, hK, ?_⟩
  intro S hSh l hl U V X κ y α t hV hα hαc ht htc hpl hX
  have hL := hloops (S := S.torusSeqDom) hSh hl (GField.isGField_toConfig (U.cast S.size_eq_nn))
    hα hαc ht htc (hpl.regionBoundsOn hX)
  rw [GField.toConfig_cast_of_eq_moveC _ hV]
  have hb := (Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hl (κ, y)).2 (Finset.Subset.refl _)
  exact hL l l.lt_succ_self (κ, y.cast (Scales.cellNum_eq_nn hl)) hb

/-- If the holomorphic and ball averages agree on the family of sites with blocks in the
cells of `b`, the Core's `fieldAverage` at `b` equals the holomorphic average there
(Core, `def:average`, `lem:average`(ii)). -/
theorem fieldAverage_apply_eq_Mpow_LogM_of_agreeCone [CompactSpace G.carrier] {S : Scales}
    (hr : G.IsLogRadius r) {n : ℕ} (hn : n ≤ S.k) {V : GField G S.size}
    (b : Fin 4 × Site (S.cellNum n))
    (hV : AgreeCone S.blockRadius S.mT S.k (fun _ ↦ True) (Average.InBall r) loga Average.logU
      (V.cast S.size_eq_nn).toConfig (n + 1)
      (sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑(S.bondCells hn b)))) :
    ((fieldAverage S hr n hn V b.1 b.2 : G.carrier) : GLN) =
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (V.cast S.size_eq_nn).toConfig n b.1
        (b.2.cast (Scales.cellNum_eq_nn hn)) := by
  have hb := hV.Mpow_eq n n.lt_succ_self _
    ((Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hn b).2 (Finset.Subset.refl _))
  rw [hb, ← toConfig_fieldAverage_cast hr S hn, GField.toConfig_cast, Config.cast_apply_cast,
    GField.toConfig_apply]

/-- **The Core's average of a small move of a regular gauge field is the holomorphic one** (Core,
the domain part of `lem:average-domain`(ii) through the orders, `prop:relative-average-order`(i)):
for a gauge group `G`, a radius `r` of the logarithm and `h = (L - 1)/2 ≥ 1` there is `c > 0` such
that for a bond `b` of `T^{(n)}`, a gauge field `U` of the fine lattice with plaquettes at most
`α L^{-2n}` on the blocks of `b`, and a gauge field `V = e^{iX}U` with `L^n ‖X‖ ≤ t` on the bonds of
these blocks, `0 ≤ α, t ≤ c`, the average `M^n(V)(b)` of `def:average` is upstream's holomorphic
one.  The number `c` does not depend on `n`, and nothing is asked off the blocks of `b`. -/
theorem exists_fieldAverage_eq_Mpow_LogM_of_move [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {n : ℕ} (hn : n ≤ S.k)
      {U V : GField G S.size} {X : Form1 N S.size} (b : Fin 4 × Site (S.cellNum n)) {α t : ℝ},
      V.toConfig = moveC U.toConfig X → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      S.PlaqLeOnBlocks hn b U α → S.NormLeOnBlocks hn b X t →
      ((fieldAverage S hr n hn V b.1 b.2 : G.carrier) : GLN) =
        Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (V.cast S.size_eq_nn).toConfig n b.1
          (b.2.cast (Scales.cellNum_eq_nn hn)) := by
  obtain ⟨c, hc, hcone⟩ := exists_agreeCone_moveC_of_regionBoundsOn G G.isClosed_mats hh hr.pos
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn U V X b α t hV hα hαc ht htc hpl hX
  apply fieldAverage_apply_eq_Mpow_LogM_of_agreeCone hr hn b
  rw [GField.toConfig_cast_of_eq_moveC _ hV]
  exact hcone (S := S.torusSeqDom) hSh hn (isBlockClosed_sitesWithBlocksIn _ _ _)
    (GField.isGField_toConfig (U.cast S.size_eq_nn)) hα hαc ht htc (hpl.regionBoundsOn hX)

/-- **The averages of two moves of a gauge field at a bond** (Core,
`prop:relative-average-order`(vi) with `eq:average-of-product-order`):
`MultiscaleAverages.exists_Mpow_moveC_moveC_eq` on the lattices of a run, for a gauge group
with `G.mats` closed.  For gauge fields `V = e^{iX'}U` and `W = e^{iX}V` with `U`, `X'`, `X` small
on the blocks of a bond `b` of `T^{(n)}` (`PlaqLeOnBlocks`, `NormLeOnBlocks`), with the numbers
`0 ≤ α, t', t ≤ c`, the holomorphic averages satisfy
`M^n(W)(b) = e^{iY}e^{iB} M^n(V)(b) e^{-iZ}` with `‖Y‖, ‖B‖, ‖Z‖ ≤ K t`. -/
theorem exists_Mpow_eq_of_move_move [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {n : ℕ} (hn : n ≤ S.k)
      {U V W : GField G S.size} {X' X : Form1 N S.size} (b : Fin 4 × Site (S.cellNum n))
      {α t' t : ℝ}, V.toConfig = moveC U.toConfig X' → W.toConfig = moveC V.toConfig X →
      0 ≤ α → α ≤ c → 0 ≤ t' → t' ≤ c → 0 ≤ t → t ≤ c → S.PlaqLeOnBlocks hn b U α →
      S.NormLeOnBlocks hn b X' t' → S.NormLeOnBlocks hn b X t →
      ∃ Y B Z : Mat, ‖Y‖ ≤ K * t ∧ ‖B‖ ≤ K * t ∧ ‖Z‖ ≤ K * t ∧
        Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (W.cast S.size_eq_nn).toConfig n b.1
            (b.2.cast (Scales.cellNum_eq_nn hn)) =
          expU (Complex.I • Y) * (expU (Complex.I • B) *
            Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (V.cast S.size_eq_nn).toConfig n b.1
              (b.2.cast (Scales.cellNum_eq_nn hn))) * (expU (Complex.I • Z))⁻¹ := by
  obtain ⟨c, hc, K, hK, hlev⟩ := exists_Mpow_moveC_moveC_eq G hG hh
  refine ⟨c, hc, K, hK, ?_⟩
  intro S hSh n hn U V W X' X b α t' t hV hW hα hαc ht' ht'c ht htc hpl hX' hX
  have key := hlev (S := S.torusSeqDom) hSh b.1 hn (fun σ ↦ ((b.2 σ).val : ℤ))
    (GField.isGField_toConfig (U.cast S.size_eq_nn)) hα hαc ht' ht'c ht htc
    hpl.plaqLeOnRegion hX'.normLeOnRegion hX.normLeOnRegion
  rw [GField.toConfig_cast_of_eq_moveC _ hW, GField.toConfig_cast_of_eq_moveC _ hV,
    ← S.baseOf_val_self hn]
  exact key

end WilsonLoop

end CoreLean
