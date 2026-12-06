import CoreLean.SFCovariance
import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.SequenceMeanTransports

/-!
# The cone conditions from the blocks: mean transports below a set of sites

The operators `Q_j`, `Q'_j` of a sequence of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:operators`) read the transports of the averages `M^l(𝐔)`, `l < j`, on a cone below each bond
and each point of `T^{(j)}`: the blocks of the bond or the point, the blocks of the bonds and
points of these blocks, and so on down to `T^{(0)}` (`MeanTransportsConeBond`,
`MeanTransportsConeSite`).  This file reduces the cone conditions to conditions at one scale at a
time: if a family of sets `X_l` of sites of the lattices `T^{(l)}` is closed under passing to the
blocks (`B(y) ⊆ X_l` for `y ∈ X_{l+1}`) and the transports of `M^l(𝐔)` at the blocks of the points
of `X_{l+1}` are means (`GoodAt`, `LoopsGood`), then the cone conditions hold at every bond and
every point of `X_j`.  The conditions at one scale follow from small plaquettes
(`lem:block-holonomies`, `lem:moved-transports`(iii)).

## Main statements

* `CoreLean.BlockHolonomies.mem_regB_of_bm`, `mem_regB_cPlus_of_bp`: the points of the two blocks
  `B(c₋)`, `B(c₊)` of a bond, in the form of `AxialReference.Bm`, `Bp`, are points of the blocks
  `RegB` of its two ends.
* `CoreLean.MultiscaleAverages.cPlus_up`: the second end of the bond `(L y, κ)` of `T^{(j)}` is
  `L (y + e_κ)`.
* `CoreLean.WilsonLoop.meanTransportsConeBond_of_goodAt`,
  `CoreLean.WilsonLoop.meanTransportsConeSite_of_goodAt`: the cone conditions below a family of
  sets closed under the blocks, from `GoodAt` and `LoopsGood` at each scale.
* `CoreLean.WilsonLoop.meanTransportsConeBond_of_plaqBoundHS`,
  `CoreLean.WilsonLoop.meanTransportsConeSite_of_plaqBoundHS`: the same from bounds
  `2^{12} √N L² α_l ≤ 1` on the plaquettes of the averages on the sets
  (`RelativeAverage.goodAt_of_plaqBoundHS`, `RelativeAverage.loopsGood_of_plaqBoundHS`).

## Main definitions

* `CoreLean.MultiscaleAverages.IsBlockClosed J X`: the family of sets `X_l` of sites of `T^{(l)}`
  is closed under passing to the blocks below the scale `J`.

## Implementation notes

* The statements are on upstream's lattices `nn h m k l`, with `L = 2h + 1` points on a side of a
  block and the blocks `RegB (L y) h` of half-width `h`, for the averages `Mpow`, with the domain
  and the logarithm of the averages as parameters, as in `Core/SequenceMeanTransports.lean`; the
  sets `X_l` are arbitrary.  The family used for the pairs of a sequence of the Core (the sites
  whose cells lie in a union of cells of a coarser scale) is in `Core/PairMeanTransports.lean`.
* The family `X` is a family of sets of sites; the unions of backward cones of the iterated
  average (`MultiscaleAverages.IsBlockCone`, `Core/LocalAverages.lean`) are families of sets of
  bonds, closed under the blocks of the two ends of a bond.  A bridge between the two notions is
  not stated here.
* Upstream proves the cone conditions for the averages `(True, LogM)` along its own geometry of
  regions (`SFAnalytic.QGood1_of_averagingBoxesGood`, `SFAnalytic.QGood_of_boxes`); the statements
  here take any family of sets and any domain and logarithm.

## References

* Core, `def:operators`, `def:landau-operators`, `def:group-mean`, `lem:group-mean`,
  `lem:block-holonomies`, `lem:moved-transports`(iii).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The two blocks of a bond -/

namespace BlockHolonomies

open LatticePaths AxialReference

variable {n : ℕ} [NeZero n] {y z : Site n} {h : ℕ}

/-- A point of the block `B(c₋)` of `c₋ = y` (`AxialReference.Bm`) is a point of `RegB y h`. -/
theorem mem_regB_of_bm (hz : Bm y h z) : z ∈ RegB y h :=
  ⟨rep y h z, hz, (StraightExtension.ofs_rep y h z).symm⟩

/-- A point of the block `B(c₊)` of `c₊ = y + (2h + 1) e_μ` (`AxialReference.Bp`) is a point of
`RegB (cPlus y μ h) h`. -/
theorem mem_regB_cPlus_of_bp {μ : Fin 4} (hz : Bp y h μ z) :
    z ∈ RegB (RelativeAverage.cPlus y μ h) h := by
  refine ⟨rep y h z - Pi.single μ ((2 * h + 1 : ℕ) : ℤ), fun σ ↦ ?_, ?_⟩
  · by_cases hσ : σ = μ
    · subst hσ
      have := (hz σ).2 rfl
      simp only [Pi.sub_apply, Pi.single_eq_same]
      push_cast
      constructor <;> omega
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero] using (hz σ).1 hσ
  · rw [RelativeAverage.cPlus, ofs_ofs, add_sub_cancel, StraightExtension.ofs_rep]

end BlockHolonomies

/-! ### The loops of a bond with small plaquettes -/

namespace RelativeAverage

open LatticePaths BlockHolonomies

variable {n : ℕ} [NeZero n]

/-- **The loops of a bond of a gauge field with small plaquettes lie in the domain of the
logarithm series** (a variant of Core, `lem:average-domain`(i), with `lem:block-holonomies`(ii),
(i)): if the plaquettes of a gauge field with corners in the two blocks
`RegB y h ∪ RegB (cPlus y μ h) h` of the bond from `y` in the direction `μ` are at most `α` in the
Hilbert–Schmidt norm, and `4 √N (2h + 1)² α < 1`, then the loops of the bond lie in the domain
`‖W - 1‖ < 1` of upstream's series `LogM` (`LoopsGood`): each is reduced to the trivial path by at
most `4 (2h + 1)²` moves across such plaquettes (`BlockHolonomies.loop_close`).  The Core's
`lem:average-domain`(i) concludes instead that the loops lie in the ball of radius `r_G`, the
domain `𝒪_c` of the average (`avgLoopsIn_bond_of_plaqBound`); the two conclusions differ only in
the radius. -/
theorem loopsGood_of_plaqBoundHS {U : Config N n} (hU : U.IsGaugeField) {y : Site n}
    {μ : Fin 4} {h : ℕ} {α : ℝ} (hP : PlaqBoundHS U (RegB y h ∪ RegB (cPlus y μ h) h) α)
    (hα : 4 * Real.sqrt N * (2 * h + 1) ^ 2 * α < 1) : LoopsGood U y μ h := by
  intro x Γ Γ'
  refine (loop_close hU (le_max_right α 0) y μ (hP.mono subset_rfl (le_max_left α 0))
    x Γ Γ').2.trans_lt ?_
  rcases le_total α 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero, mul_zero]
    exact one_pos
  · rw [max_eq_left h0]
    linarith

end RelativeAverage

/-! ### Families of sets closed under the blocks -/

namespace MultiscaleAverages

open RelativeAverage BlockHolonomies

variable {h m k : ℕ}

/-- The second end `L y + L e_κ` of the bond `(L y, κ)` of `T^{(j)}`, `j < k`, is `L (y + e_κ)`
(upstream's `SFCov.ofs_up_single`). -/
theorem cPlus_up {j : ℕ} (hj : j < k) (y : Site (nn h m k (j + 1))) (κ : Fin 4) :
    cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
  SFCov.ofs_up_single h m k j hj y κ

/-- **A family of sets of sites closed under the blocks below the scale `J`**: for every `l < J`
the block `B(L y) = RegB (L y) h` of every site `y ∈ X_{l+1}` of `T^{(l+1)}` lies in `X_l`.  The
cones below the bonds and the points of `X_J` (`WilsonLoop.MeanTransportsConeBond`,
`WilsonLoop.MeanTransportsConeSite`) then lie in the family. -/
def IsBlockClosed (J : ℕ) (X : ∀ l, Set (Site (nn h m k l))) : Prop :=
  ∀ l < J, ∀ y ∈ X (l + 1), RegB (up h m k l y) h ⊆ X l

/-- A family closed under the blocks below `J` is closed under the blocks below every `J' ≤ J`. -/
theorem IsBlockClosed.mono {J J' : ℕ} (hJ : J' ≤ J) {X : ∀ l, Set (Site (nn h m k l))}
    (hX : IsBlockClosed J X) : IsBlockClosed J' X :=
  fun l hl ↦ hX l (by omega)

/-- **The box of a bond lies in every set containing the blocks of its ends**: the points of the
box `B(c₋) ∪ B(c₊)` (`RelativeAverage.InBoxB`) of the bond `c = (L y, κ)` of `T^{(j)}`, `j < k`,
lie in every set `X` which contains the blocks `RegB` of `L y` and of `L (y + e_κ)`. -/
theorem mem_of_inBoxB_up {j : ℕ} (hj : j < k) {X : Set (Site (nn h m k j))}
    {y : Site (nn h m k (j + 1))} {κ : Fin 4} (hy : RegB (up h m k j y) h ⊆ X)
    (hy' : RegB (up h m k j (y + unit _ κ)) h ⊆ X) {z : Site (nn h m k j)}
    (hz : InBoxB (up h m k j y) h κ z) : z ∈ X := by
  rcases hz with hz | hz
  · exact hy (mem_regB_of_bm hz)
  · exact hy' (cPlus_up hj y κ ▸ mem_regB_cPlus_of_bp hz)

end MultiscaleAverages

/-! ### The cone conditions below a family of sets -/

namespace WilsonLoop

open MultiscaleAverages RelativeAverage BlockHolonomies BlockPaths LatticePaths AxialReference

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}

variable (inN log U)

/-- **The cone condition of `Q_j` below a family of sets closed under the blocks** (Core,
`def:operators`: the transports read by `Q_j(𝐔)` at a bond are those of the averages on the cone
below it): let `X_l`, `l ≤ J ≤ k`, be sets of sites of `T^{(l)}` closed under the blocks
(`IsBlockClosed`).  If for every `l < J` the transports of `M^l(𝐔)` from `L y`, `y ∈ X_{l+1}`, are
means (`GoodAt`), and the loops of the bonds `(L y, κ)` with both ends in `X_{l+1}` lie in the
domain of the logarithm (`LoopsGood`), then the cone condition holds at every bond of `T^{(j)}`,
`j ≤ J`, with both ends in `X_j`. -/
theorem meanTransportsConeBond_of_goodAt {J : ℕ} (hJ : J ≤ k)
    (X : ∀ l, Set (Site (nn h m k l))) (hX : IsBlockClosed J X)
    (hgood : ∀ l < J, ∀ y ∈ X (l + 1), GoodAt (Mpow h m k inN log U l) (up h m k l y) h)
    (hloops : ∀ l < J, ∀ κ y, y ∈ X (l + 1) → y + unit _ κ ∈ X (l + 1) →
      LoopsGood (Mpow h m k inN log U l) (up h m k l y) κ h) :
    ∀ j ≤ J, ∀ κ y, y ∈ X j → y + unit _ κ ∈ X j → MeanTransportsConeBond h m k inN log U j κ y
  | 0, _, κ, y, _, _ => meanTransportsConeBond_zero inN log κ y
  | j + 1, hj, κ, y, hy, hy' => by
    refine ⟨hgood j hj y hy, cPlus_up (by omega) y κ ▸ hgood j hj _ hy', hloops j hj κ y hy hy',
      fun ρ z hz ↦ ?_⟩
    have hmem : ∀ w, Bm (up h m k j y) h w ∨ Bp (up h m k j y) h κ w → w ∈ X j :=
      fun _ hw ↦ mem_of_inBoxB_up (by omega) (hX j hj y hy) (hX j hj _ hy') hw
    exact meanTransportsConeBond_of_goodAt hJ X hX hgood hloops j (by omega) ρ z
      (hmem _ hz.1) (hmem _ hz.2)

/-- **The cone condition of `Q'_j` below a family of sets closed under the blocks** (Core,
`def:landau-operators`: the transports read by `Q'_j(𝐔)` at a point are those of the averages on
the cone below it): let `X_l`, `l ≤ J`, be sets of sites of `T^{(l)}` closed under the blocks
(`IsBlockClosed`).  If for every `l < J` the transports of `M^l(𝐔)` from `L y`, `y ∈ X_{l+1}`, are
means (`GoodAt`), then the cone condition holds at every point of `X_j`, `j ≤ J`. -/
theorem meanTransportsConeSite_of_goodAt {J : ℕ} (X : ∀ l, Set (Site (nn h m k l)))
    (hX : IsBlockClosed J X)
    (hgood : ∀ l < J, ∀ y ∈ X (l + 1), GoodAt (Mpow h m k inN log U l) (up h m k l y) h) :
    ∀ j ≤ J, ∀ y ∈ X j, MeanTransportsConeSite h m k inN log U j y
  | 0, _, y, _ => meanTransportsConeSite_zero inN log y
  | j + 1, hj, y, hy => ⟨fun x i ↦ (hgood j hj y hy).expsG_le x i, fun x ↦
      meanTransportsConeSite_of_goodAt X hX hgood j (by omega) _
        (hX j hj y hy ⟨offP h x, offP_inM h x, rfl⟩)⟩

/-- **The cone condition of `Q_j` from small plaquettes** (Core, `lem:moved-transports`(iii) and
`lem:average-domain`(i) at every scale of the cone): let `X_l`, `l ≤ J ≤ k`, be sets of sites of
`T^{(l)}` closed under the blocks (`IsBlockClosed`).  If for every `l < J` the average `M^l(𝐔)` is
a gauge field whose plaquettes with corners in `X_l` are at most `α_l`, with
`2^{12} √N (2h + 1)² α_l ≤ 1`, then the cone condition holds at every bond of `T^{(j)}`, `j ≤ J`,
with both ends in `X_j`. -/
theorem meanTransportsConeBond_of_plaqBoundHS {J : ℕ} (hJ : J ≤ k)
    (X : ∀ l, Set (Site (nn h m k l))) (hX : IsBlockClosed J X)
    (hU : ∀ l < J, (Mpow h m k inN log U l).IsGaugeField) {α : ℕ → ℝ}
    (hP : ∀ l < J, PlaqBoundHS (Mpow h m k inN log U l) (X l) (α l))
    (hα : ∀ l < J, 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * α l ≤ 1) :
    ∀ j ≤ J, ∀ κ y, y ∈ X j → y + unit _ κ ∈ X j →
      MeanTransportsConeBond h m k inN log U j κ y := by
  refine meanTransportsConeBond_of_goodAt inN log U hJ X hX
    (fun l hl y hy ↦
      goodAt_of_plaqBoundHS (hU l hl) ((hP l hl).mono (hX l hl y hy) le_rfl) (hα l hl))
    fun l hl κ y hy hy' ↦ loopsGood_of_plaqBoundHS (hU l hl) ((hP l hl).mono ?_ le_rfl) ?_
  · rw [cPlus_up (by omega)]
    exact Set.union_subset (hX l hl y hy) (hX l hl _ hy')
  · have := hα l hl
    rcases le_total (α l) 0 with h0 | h0
    · nlinarith [Real.sqrt_nonneg (N : ℝ), sq_nonneg (2 * (h : ℝ) + 1)]
    · nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (sq_nonneg (2 * (h : ℝ) + 1)))
        h0]

/-- **The cone condition of `Q'_j` from small plaquettes** (Core, `lem:moved-transports`(iii) at
every scale of the cone): let `X_l`, `l ≤ J`, be sets of sites of `T^{(l)}` closed under the
blocks (`IsBlockClosed`).  If for every `l < J` the average `M^l(𝐔)` is a gauge field whose
plaquettes with corners in `X_l` are at most `α_l`, with `2^{12} √N (2h + 1)² α_l ≤ 1`, then the
cone condition holds at every point of `X_j`, `j ≤ J`. -/
theorem meanTransportsConeSite_of_plaqBoundHS {J : ℕ} (X : ∀ l, Set (Site (nn h m k l)))
    (hX : IsBlockClosed J X) (hU : ∀ l < J, (Mpow h m k inN log U l).IsGaugeField)
    {α : ℕ → ℝ} (hP : ∀ l < J, PlaqBoundHS (Mpow h m k inN log U l) (X l) (α l))
    (hα : ∀ l < J, 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * α l ≤ 1) :
    ∀ j ≤ J, ∀ y ∈ X j, MeanTransportsConeSite h m k inN log U j y :=
  meanTransportsConeSite_of_goodAt inN log U X hX fun l hl y hy ↦
    goodAt_of_plaqBoundHS (hU l hl) ((hP l hl).mono (hX l hl y hy) le_rfl) (hα l hl)

end WilsonLoop

end CoreLean
