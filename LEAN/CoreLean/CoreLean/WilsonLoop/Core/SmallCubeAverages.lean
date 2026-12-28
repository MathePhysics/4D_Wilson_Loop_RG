module

public import CoreLean.UnitLocalFieldProof
public import CoreLean.WilsonLoop.Core.BlockClosedAverages

/-!
# The averages of a configuration small on a cube take the first branch

`lem:unit-local-field` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asserts, for a
configuration `𝐔 = e^{i a₀ A''} U` small on a cube `□̃⁹` with numbers `(α, α₁)`,
`α + α₁ ≤ c_av`, that "the average `M^n(𝐔)(c)` is defined" at the bonds `c` of `T^{(n)}` whose
blocks of order `n` lie in the cube: the loops of the averages of the orders `i < n` on the
backward cone of `c` lie in the ball of radius `r_G` of `def:average`, so that every average of
the cone takes the first branch of `eq:average`.  Upstream proves the decomposition of the lemma
(`RetainedUnit.unitLocalField`) for its holomorphic average `Vq` (the domain `True` and the series
`LogM`), which takes the first branch everywhere.  This file proves the missing assertion: for
`α + α₁` small, depending on `G`, `L` and the radius `r`, the iterated average with the domain
`‖W - 1‖ ≤ r` (the Core's `M^n`) is upstream's holomorphic average at these bonds.

The sites whose blocks lie in the cube form the block-closed family
`MultiscaleAverages.sitesWithBlocksIn`. We apply the loop estimate and agreement theorem of
`BlockClosedAverages` to this family with plaquette parameter `10α` and form parameter `α₁`.

## Main statements

* `CoreLean.RetainedUnit.PlaqWith.plaqBoundHS` gives the plaquette bound on the cube.
* `CoreLean.RetainedUnit.PlaqWith.regionBoundsOn` supplies the regional bounds through order `n`.
* `CoreLean.RetainedUnit.loopsIn_inBall_Mpow_moveC_of_plaqWith`: the loops of the holomorphic
  averages at its bonds lie in a ball of radius `e^{K(α + α₁)} - 1`.
* `CoreLean.RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith`: the Core's average of order `n` of
  `e^{iA''} U₀` is upstream's holomorphic average at the bonds of `T^{(n)}` whose blocks lie in
  the cube, for `α + α₁` small.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`, `lem:unit-local-field`,
  `def:walk-cubes`(iv), `prop:regular-averages`, `prop:relative-average-order`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage
  RegularAverages AxialStraightLattice AxialReference RetainedGauge BlockHolonomies SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The bounds of a small configuration at a lower scale -/

section PlaqWith

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
  {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}

/-- **The bounds of a small configuration hold at every lower scale**: the bounds `PlaqWith` of
a configuration small on `Q` at the scale `n` (the plaquettes at most `10α (a₀/a_n)²`,
`a_n ‖A''‖ ≤ α₁`, `a_n ‖A''‖ + a_n² ‖∇A''‖ ≤ α₁`) hold at every scale `j ≤ n`. -/
theorem PlaqWith.of_le (hP : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) {j : ℕ} (hj : j ≤ n) :
    PlaqWith G S j Q U0 A'' α α₁ := by
  obtain ⟨hp, hl, hv, hd⟩ := hP
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL hj
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
  refine ⟨fun μ ν x h0 h1 h2 h3 ↦ (hp μ ν x h0 h1 h2 h3).trans ?_, hl, fun μ x h0 h1 ↦
    (mul_le_mul_of_nonneg_right hLj (norm_nonneg _)).trans (hv μ x h0 h1),
    fun μ μ' ν x h0 h1 h2 h3 h4 ↦ (add_le_add (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLj0 hLj 2) (norm_nonneg _))).trans
      (hd μ μ' ν x h0 h1 h2 h3 h4)⟩
  have hq : (((S.L : ℝ) ^ 2)⁻¹) ^ n ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ j :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hj
  exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- **The configuration `U₀` itself is small** with the bounds of `e^{iA''} U₀`: `PlaqWith` at
the form `0`. -/
theorem PlaqWith.zero (hP : PlaqWith G S n Q U0 A'' α α₁) (hα₁ : 0 ≤ α₁) :
    PlaqWith G S n Q U0 0 α α₁ :=
  ⟨hP.1, fun _ _ ↦ ⟨0, GaugeGroup.zero_mem_lie G, 0, GaugeGroup.zero_mem_lie G, by simp⟩,
    fun _ _ _ _ ↦ by simpa using hα₁,
    fun _ _ _ _ _ _ _ _ _ ↦ by simpa [Ad] using hα₁⟩

/-- The plaquettes of a small configuration on `Q` are at most `10α L^{-2n}`
(Core, `lem:unit-local-field`, `def:walk-cubes`(iv)). -/
theorem PlaqWith.plaqBoundHS (hP : PlaqWith G S n Q U0 A'' α α₁) :
    PlaqBoundHS U0 Q (10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) :=
  fun ν ρ x hx ↦ hP.1 ν ρ x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

/-- The plaquettes of a small configuration on the region of a bond whose two blocks lie in `Q`
are at most `10α L^{-2n}`. -/
theorem PlaqWith.plaqLeOnRegion (hP : PlaqWith G S n Q U0 A'' α α₁) (hn : n ≤ S.k)
    {y : Site (nn (hS S) S.mT S.k n)} {μ : Fin 4} (hy : blockN S n y ⊆ Q)
    (hy' : blockN S n (y + unit _ μ) ⊆ Q) :
    PlaqLeOnRegion (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n μ U0
      (10 * α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ n) := by
  rw [← L_eq S]
  exact hP.plaqBoundHS.plaqLeOnRegion (img_mem_of_blocks S hn hy hy')

/-- The form of a small configuration is at most `α₁ L^{-n}` on the region of a bond whose two
blocks lie in `Q`. -/
theorem PlaqWith.normLeOnRegion (hP : PlaqWith G S n Q U0 A'' α α₁) (hn : n ≤ S.k)
    {y : Site (nn (hS S) S.mT S.k n)} {μ : Fin 4} (hy : blockN S n y ⊆ Q)
    (hy' : blockN S n (y + unit _ μ) ⊆ Q) :
    NormLeOnRegion (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n μ A''
      (α₁ * (((2 * hS S + 1 : ℕ) : ℝ) ^ n)⁻¹) := by
  rw [← L_eq S]
  exact NormLeOnRegion.of_mul_norm_le (pow_pos (by exact_mod_cast S.Lpos) n) hP.2.2.1
    (img_mem_of_blocks S hn hy hy')

/-- The regional hypotheses of `lem:average-domain`(ii) on all bonds below the scale of a
small configuration (`lem:unit-local-field`). -/
theorem PlaqWith.regionBoundsOn (hP : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) :
    RegionBoundsOn S n (sitesWithBlocksIn S Q) U0 A'' (10 * α) α₁ := by
  intro l hl b hb
  have hp := hP.of_le hα (Nat.succ_le_of_lt hl)
  exact ⟨hp.plaqLeOnRegion hb.1.1 hb.1.2 hb.2.2, hp.normLeOnRegion hb.1.1 hb.1.2 hb.2.2⟩

end PlaqWith

/-! ### The loops of the averages on the cone -/

/-- **The loops of the holomorphic averages of a small configuration lie in a ball** (Core, the
proof of `lem:unit-local-field`, `lem:average-domain`): there are `δ > 0` and `K ≥ 0`, depending
on `G` and `h`, such that for `𝐔 = e^{iA''} U₀` with the bounds `PlaqWith` on `Q` at the scale `n`
and `α + α₁ ≤ δ`, the loops of every bond of `T^{(l+1)}`, `l < n`, whose two ends have their
blocks of order `l + 1` in `Q`, lie in the ball of radius `e^{K(α + α₁)} - 1` at the holomorphic
average `M^l(𝐔)` (upstream's `Mpow` with the domain `True` and the series `LogM`). We apply
`exists_loopsIn_moveC_of_regionBoundsOn` with plaquette parameter `10α` and form parameter `α₁`.
The covariant differences do not enter. -/
theorem loopsIn_inBall_Mpow_moveC_of_plaqWith [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ δ →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ l < n, ∀ (κ : Fin 4) (y : Site (nn (hS S) S.mT S.k (l + 1))), blockN S (l + 1) y ⊆ Q →
        blockN S (l + 1) (y + unit _ κ) ⊆ Q →
        LoopsIn (Average.InBall (Real.exp (K * (α + α₁)) - 1))
          (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') l) (up (hS S) S.mT S.k l y) κ (hS S) := by
  obtain ⟨c, hc, K, hK, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G G.isClosed_mats hh
  refine ⟨c / 10, 10 * K, by positivity, by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW l hl κ y hy hy'
  have hL := hloops hSh hn hU0 (by positivity) (show 10 * α ≤ c by linarith) hα₁
    (by linarith) (hSW.regionBoundsOn hα)
  have hlk := hl.trans_le hn
  exact (hL l hl (κ, y) ⟨⟨hlk, hy⟩, ⟨hlk, hy'⟩⟩).mono fun _ hw ↦
    hw.trans (sub_le_sub_right (Real.exp_le_exp.2 (by nlinarith)) 1)

/-! ### The Core's averages of a small configuration -/

/-- **The averages of a configuration small on a cube take the first branch** (Core,
`lem:unit-local-field`: "the average `M^n(𝐔)(c)` is defined", with `def:average`): for a radius
`r > 0` there is `c > 0`, depending on `G`, `h` and `r`, such that for `𝐔 = e^{iA''} U₀` with the
bounds `PlaqWith` on a set `Q` at the scale `n` (which follow from `SmallWith`,
`smallWith_plaqWith`) and `α + α₁ < c`, at every bond of `T^{(n)}` whose two ends have their blocks
of order `n` in `Q` the iterated average with the domain `‖W - 1‖ ≤ r` and the logarithm `LogM`
(the Core's `M^n` for `r = r_G`) is upstream's holomorphic average (`Vq`): the loops of the
holomorphic averages on the backward cone lie in the ball of radius `e^{K(α + α₁)} - 1 ≤ r`
and the two averages agree there (`exists_agreeCone_moveC_of_regionBoundsOn`). At the form `A'' = 0`
(`PlaqWith.zero`) it is the statement for `U₀`. -/
theorem Mpow_inBall_moveC_eq_of_plaqWith [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q →
        Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU (AverageHolo.moveC U0 A'') n μ y =
          Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') n μ y := by
  obtain ⟨c, hc, hcone⟩ := exists_agreeCone_moveC_of_regionBoundsOn G G.isClosed_mats hh hr
  refine ⟨c / 10, by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have hagree := hcone hSh hn (isBlockClosed_sitesWithBlocksIn S Q _) hU0 (by positivity)
    (show 10 * α ≤ c by linarith) hα₁ (by linarith) (hSW.regionBoundsOn hα)
  exact (hagree.Mpow_eq n n.lt_succ_self (μ, y) ⟨⟨hn, hy⟩, ⟨hn, hy'⟩⟩).symm

end RetainedUnit

end CoreLean
