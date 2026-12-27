module

public import CoreLean.RemBoxLocal
public import CoreLean.RemJacQuad

/-!
# The locality of the gauge-fixing terms in the `ℓ^∞`-distance

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
"The gauge fixing and the Jacobian") uses that the function `G_y` of a point `y` of `T^{(n+1)}`
depends on the fluctuation near `y` only.  For upstream's maps of the coordinates at a
configuration `W` of `T^{(n)}` (`RemChartW.lean`) this holds with no smallness and no walk, jointly
in `W` and the fluctuation: `G_y` reads `W` and `B'` on the bonds of the block `B(L y)`
(`RelativeAverage.gaugeTerm_local`); at a bond which is not central `B'` is the restriction of its
argument to `𝖻'^*` (`RetainedUnit.BprimeW_apply_not_central`); at the central bond `b₀(c₀)` of
`c₀ ∈ 𝖼'` it reads `W` and its argument on the bonds of `B¹(c₀)` and of the blocks `B¹(c')` of
the bonds `c' ∈ 𝖼'` whose central bonds lie in `B¹(c₀)` (`RetainedUnit.BprimeW_local_central`).
The sites of `B¹(c)` lie within the `ℓ^∞`-distance `3h + 1` of `c₋` (`RetainedUnit.inBc_deltaP`),
so that `G_y` reads `W` and its argument on the bonds with both ends within `5 (3h + 1)` of `L y`
only.

Upstream's `WalkFamilies.gaugeYW_local` (`RemTermLocal.lean`) proves the locality in the cube `□̃⁹`
of a walk, at the averages `V^{(n)} = Mⁿ(U)` of two configurations; the statements here are its
metric form, for any two configurations of `T^{(n)}`, and need no walk.

## Main statements

* `CoreLean.RetainedUnit.BprimeW_apply_congr_of_dinf_le`: `B'` at a bond within `R` of a site `y`
  reads the configuration and its argument on the bonds with both ends within `R + 4 (3h + 1)` of
  `y` only.
* `CoreLean.RetainedUnit.gaugeYW_congr_of_dinf_le`: `G_y` reads the configuration and its argument
  on the bonds with both ends within `5 (3h + 1)` of `L y` only.

## Implementation notes

The radii are cruder than the Core's (`2L a_n` for `𝔟`, `4L a_n` for `G_y`): `4 (3h + 1)` and
`5 (3h + 1)` lattice units of `T^{(n)}`, about `6L` and `7.5L`.  The users absorb them in the
block size, which is existential (`M ≥ 15 L` in `DomainSeq.dependsOn_stepGaugeFixingPointTerm`).

## References

* Core, the proof of `lem:remainder-local`, `def:unit-average`, `def:coordinate-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open MultiscaleAverages LatticePaths AxialReference RelativeAverage Blocks SequenceAverages

variable {N : ℕ} [NeZero N] {h m k j : ℕ}

/-- **`B'` at a bond near a site reads its argument and its configuration near the site** (Core,
the proof of `lem:remainder-local`: "the value of `𝔟` at a bond depends on `A` within the distance
`2La_n` of the bond only"): the values of `B' = CB̃ − hD̃(CB̃)` at a bond whose first end lies
within the `ℓ^∞`-distance `R` of a site `y` agree at two configurations `W₁, W₂` and two arguments
which agree at the bonds with both ends within `R + 4 (3h + 1)` of `y`.  The radius
`4 (3h + 1) ≈ 6L` is cruder than the Core's `2L`; the users absorb it in the block size.  Off the
central bonds `B'` is the restriction of its argument (`BprimeW_apply_not_central`); at the
central bond of `c₀ ∈ 𝖼'` it reads the configuration and its argument on `B¹(c₀)` and on the
blocks `B¹(c')` of the neighbours `c'` (`BprimeW_local_central`), whose sites lie within `3h + 1`
of their first ends (`inBc_deltaP`). -/
theorem BprimeW_apply_congr_of_dinf_le (hroom : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    {y : Site (nn h m k j)} {R : ℕ} {W₁ W₂ : Config N (nn h m k j)}
    {B₁ B₂ : Form1 N (nn h m k j)}
    (hW : ∀ ν z, dinf z y ≤ R + 4 * (3 * h + 1) → dinf (z + unit _ ν) y ≤ R + 4 * (3 * h + 1) →
      W₁ ν z = W₂ ν z)
    (hB : ∀ ν z, dinf z y ≤ R + 4 * (3 * h + 1) → dinf (z + unit _ ν) y ≤ R + 4 * (3 * h + 1) →
      B₁ ν z = B₂ ν z)
    {ν : Fin 4} {z : Site (nn h m k j)} (hz : dinf z y ≤ R) :
    BprimeW cset bset rM W₁ B₁ ν z = BprimeW cset bset rM W₂ B₂ ν z := by
  classical
  set R₄ := R + 4 * (3 * h + 1)
  -- the sites of `B¹(c)` lie within `3h + 1` of `c₋`
  have hd : ∀ {c x : Site (nn h m k j)} {μ : Fin 4}, InBc c h μ x → dinf x c ≤ 3 * h + 1 :=
    fun hx ↦ inBc_deltaP hx
  have hd' : ∀ {c x : Site (nn h m k j)} {μ : Fin 4}, InBc c h μ x → dinf c x ≤ 3 * h + 1 :=
    fun hx ↦ (dinf_comm _ _).trans_le (hd hx)
  -- the central bond of `c` is a bond of `B¹(c)`
  have hcb (c : Fin 4 × CoarseL h m k j) : BondBc (cm h m k j c) h c.1 (cb h m k j c).1
      (cb h m k j c).2 := bondBc_bZero hroom (cm h m k j c) c.1
  -- the restrictions to `𝖻'^*` agree at the bonds near `y`
  have hR : ∀ ν z, dinf z y ≤ R₄ → dinf (z + unit _ ν) y ≤ R₄ →
      restrictStarW cset bset B₁ ν z = restrictStarW cset bset B₂ ν z := fun ν z h₁ h₂ ↦ by
    simp only [restrictStarW, hB ν z h₁ h₂]
  -- the bonds of `B¹(c)` for `c` within `R'` of `y` have their ends within `R' + 3h + 1`
  have hbond : ∀ {c : Site (nn h m k j)} {μ : Fin 4} {R' : ℕ}, dinf c y ≤ R' →
      R' + (3 * h + 1) ≤ R₄ → ∀ ν z, BondBc c h μ ν z →
        dinf z y ≤ R₄ ∧ dinf (z + unit _ ν) y ≤ R₄ :=
    fun {c μ R'} hc hR' ν z hz ↦
      ⟨by have := hd hz.1; have := dinf_triangle z c y; omega,
        by have := hd hz.2; have := dinf_triangle (z + unit _ ν) c y; omega⟩
  by_cases hc : (ν, z) ∈ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))
  · obtain ⟨c₀, hc₀, e⟩ := hc
    have hν : (cb h m k j c₀).1 = ν := congrArg Prod.fst e
    have hz' : (cb h m k j c₀).2 = z := congrArg Prod.snd e
    subst hν hz'
    -- `c₀₋` lies within `R + 3h + 1` of `y`
    have h₀ : dinf (cm h m k j c₀) y ≤ R + (3 * h + 1) := by
      have := hd' (hcb c₀).1
      have := dinf_triangle (cm h m k j c₀) (cb h m k j c₀).2 y
      omega
    have h₀' := hbond h₀ (by omega) _ _ (hcb c₀)
    refine BprimeW_local_central hroom hj cset bset rM hc₀
      (fun ν z hz ↦ hW ν z (hbond h₀ (by omega) ν z hz).1 (hbond h₀ (by omega) ν z hz).2)
      (fun ν z hz ↦ hR ν z (hbond h₀ (by omega) ν z hz).1 (hbond h₀ (by omega) ν z hz).2)
      (hR _ _ h₀'.1 h₀'.2) fun c' _ hb ↦ ?_
    -- `c'₋` lies within `R + 3 (3h + 1)` of `y`
    have h₁ : dinf (cm h m k j c') y ≤ R + 3 * (3 * h + 1) := by
      have := hd hb.1
      have := hd' (hcb c').1
      have := dinf_triangle (cm h m k j c') (cb h m k j c').2 (cm h m k j c₀)
      have := dinf_triangle (cm h m k j c') (cm h m k j c₀) y
      omega
    exact ⟨fun ν z hz ↦ hW ν z (hbond h₁ (by omega) ν z hz).1 (hbond h₁ (by omega) ν z hz).2,
      fun ν z hz ↦ hR ν z (hbond h₁ (by omega) ν z hz).1 (hbond h₁ (by omega) ν z hz).2⟩
  · rw [BprimeW_apply_not_central cset bset rM W₁ B₁ hc,
      BprimeW_apply_not_central cset bset rM W₂ B₂ hc]
    exact hR ν z (by omega)
      (by have := dinf_triangle (z + unit _ ν) z y; have := dinf_add_unit z ν; omega)

/-- **The function of a point reads its configuration and its argument near the point** (Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` depends on `A` within
`4La_n` of `y` only): for `n < k`, the function `G_y` of a point `y` of `T^{(n+1)}` (`gaugeYW`)
takes the same value at two configurations `W₁, W₂` of `T^{(n)}` and two forms which agree at the
bonds with both ends within the `ℓ^∞`-distance `5 (3h + 1)` of `L y`.  The radius
`5 (3h + 1) ≈ 7.5 L` is cruder than the Core's `4 L`; the users absorb it in the block size
(`M ≥ 15 L` in `DomainSeq.dependsOn_stepGaugeFixingPointTerm`).  `G_y` reads the configuration
and `B'` on the bonds of the block `B(L y)` (`RelativeAverage.gaugeTerm_local`), whose sites lie
within `3h + 1` of `L y`, and `BprimeW_apply_congr_of_dinf_le` applies.

This is the metric form of upstream's `WalkFamilies.gaugeYW_local`, which takes the averages
`V^{(n)} = Mⁿ(U)` of two configurations agreeing on the cube `□̃⁹` of a walk. -/
theorem gaugeYW_congr_of_dinf_le (S : Lattices.SeqDom) {n : ℕ} (hn : n < S.k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ)
    {W₁ W₂ : Config N (nn (hS S) S.mT S.k n)} (g : ℝ) (y : Site (nn (hS S) S.mT S.k (n + 1)))
    {X₁ X₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hW : ∀ ν z, dinf z (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) →
      dinf (z + unit _ ν) (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) → W₁ ν z = W₂ ν z)
    (hX : ∀ ν z, dinf z (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) →
      dinf (z + unit _ ν) (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) → X₁ ν z = X₂ ν z) :
    gaugeYW S n cset bset rM W₁ g y X₁ = gaugeYW S n cset bset rM W₂ g y X₂ := by
  classical
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := four_mul_add_two_le_nn _ _ _ _ hn
  -- the sites of the block `B(L y)` lie within `3h + 1` of `L y`
  have hbl : ∀ {z}, Bm (up (hS S) S.mT S.k n y) (hS S) z →
      dinf z (up (hS S) S.mT S.k n y) ≤ 3 * hS S + 1 := fun hz ↦ inBc_deltaP (μ := 0) (Or.inl hz)
  unfold gaugeYW
  split_ifs
  · refine gaugeTerm_local hroom (fun μ z h₁ h₂ ↦ hW μ z (by have := hbl h₁; omega)
      (by have := hbl h₂; omega)) fun μ z hz _ ↦
      BprimeW_apply_congr_of_dinf_le hroom hn cset bset rM (R := 3 * hS S + 1)
        (fun ν z h₁ h₂ ↦ hW ν z (by omega) (by omega)) (fun ν z h₁ h₂ ↦ ?_) (hbl hz)
    simp only [Pi.smul_apply, hX ν z (by omega) (by omega)]
  · rfl

end RetainedUnit

end CoreLean
