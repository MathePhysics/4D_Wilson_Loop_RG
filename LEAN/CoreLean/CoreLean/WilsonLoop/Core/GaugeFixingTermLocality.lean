module

public import CoreLean.RemBoxLocal
public import CoreLean.RemJacQuad

/-!
# The locality of the gauge-fixing terms at a fixed configuration

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
"The gauge fixing and the Jacobian") uses that the function `G_y` of a point `y` of `T^{(n+1)}`
depends on the fluctuation near `y` only.  At a fixed configuration `W` of `T^{(n)}` this is a
statement about upstream's maps of the coordinates at a configuration (`RemChartW.lean`), with no
smallness and no walk: `G_y` reads `B'` on the bonds of the block `B(L y)`
(`RelativeAverage.gaugeTerm_local`); at a bond which is not central `B'` is the restriction of its
argument to `𝖻'^*` (`WalkFamilies.Bprime_not_central_local`); at the central bond `b₀(c₀)` of
`c₀ ∈ 𝖼'` it reads its argument on the bonds of `B¹(c₀)` and of the blocks `B¹(c')` of the bonds
`c' ∈ 𝖼'` whose central bonds lie in `B¹(c₀)` (`RetainedUnit.BprimeW_local_central`).  The sites
of `B¹(c)` lie within the `ℓ^∞`-distance `3h + 1` of `c₋` (`RetainedUnit.inBc_deltaP`), so that
`G_y` reads its argument on the bonds with both ends within `5 (3h + 1)` of `L y` only.

Upstream's `WalkFamilies.gaugeYW_local` (`RemTermLocal.lean`) proves the locality in the cube `□̃⁹`
of a walk, at the averages `V^{(n)} = Mⁿ(U)` of two configurations; the statements here fix the
configuration of `T^{(n)}` and need no walk.

## Main statements

* `CoreLean.RetainedUnit.BprimeW_apply_congr_of_dinf_le`: `B'` at a bond within `R` of a site `y`
  reads its argument on the bonds with both ends within `R + 4 (3h + 1)` of `y` only.
* `CoreLean.RetainedUnit.gaugeYW_congr_of_dinf_le`: `G_y` at a configuration reads its argument on
  the bonds with both ends within `5 (3h + 1)` of `L y` only.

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

/-- **`B'` at a bond near a site reads its argument near the site** (Core, the proof of
`lem:remainder-local`: "the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of
the bond only"): at a fixed configuration `W`, the values of `B' = CB̃ − hD̃(CB̃)` at a bond whose
first end lies within the `ℓ^∞`-distance `R` of a site `y` agree at two arguments which agree at
the bonds with both ends within `R + 4 (3h + 1)` of `y`.  Off the central bonds `B'` is the
restriction of its argument (`WalkFamilies.Bprime_not_central_local`); at the central bond of
`c₀ ∈ 𝖼'` it reads its argument on `B¹(c₀)` and on the blocks `B¹(c')` of the neighbours `c'`
(`BprimeW_local_central`), whose sites lie within `3h + 1` of their first ends
(`inBc_deltaP`). -/
theorem BprimeW_apply_congr_of_dinf_le (hroom : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    (W : Config N (nn h m k j)) {y : Site (nn h m k j)} {R : ℕ} {B₁ B₂ : Form1 N (nn h m k j)}
    (hB : ∀ ν z, dinf z y ≤ R + 4 * (3 * h + 1) → dinf (z + unit _ ν) y ≤ R + 4 * (3 * h + 1) →
      B₁ ν z = B₂ ν z)
    {ν : Fin 4} {z : Site (nn h m k j)} (hz : dinf z y ≤ R) :
    BprimeW cset bset rM W B₁ ν z = BprimeW cset bset rM W B₂ ν z := by
  classical
  -- the sites of `B¹(c)` lie within `3h + 1` of `c₋`
  have hd : ∀ {c x : Site (nn h m k j)} {μ : Fin 4}, InBc c h μ x → dinf x c ≤ 3 * h + 1 :=
    fun hx ↦ inBc_deltaP hx
  have hd' : ∀ {c x : Site (nn h m k j)} {μ : Fin 4}, InBc c h μ x → dinf c x ≤ 3 * h + 1 :=
    fun hx ↦ (dinf_comm _ _).trans_le (hd hx)
  -- the central bond of `c` is a bond of `B¹(c)`
  have hcb (c : Fin 4 × CoarseL h m k j) : BondBc (cm h m k j c) h c.1 (cb h m k j c).1
      (cb h m k j c).2 := bondBc_bZero hroom (cm h m k j c) c.1
  -- the restrictions to `𝖻'^*` agree at the bonds near `y`
  have hR : ∀ ν z, dinf z y ≤ R + 4 * (3 * h + 1) → dinf (z + unit _ ν) y ≤ R + 4 * (3 * h + 1) →
      restrictStarW cset bset B₁ ν z = restrictStarW cset bset B₂ ν z := fun ν z h₁ h₂ ↦ by
    simp only [restrictStarW, hB ν z h₁ h₂]
  -- the bonds of `B¹(c)` for `c` within `R'` of `y` have their ends within `R' + 3h + 1`
  have hbond : ∀ {c : Site (nn h m k j)} {μ : Fin 4} {R' : ℕ}, dinf c y ≤ R' →
      R' + (3 * h + 1) ≤ R + 4 * (3 * h + 1) → ∀ ν z, BondBc c h μ ν z →
        restrictStarW cset bset B₁ ν z = restrictStarW cset bset B₂ ν z :=
    fun {c μ R'} hc hR' ν z hz ↦ hR ν z
      (by have := hd hz.1; have := dinf_triangle z c y; omega)
      (by have := hd hz.2; have := dinf_triangle (z + unit _ ν) c y; omega)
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
    refine BprimeW_local_central hroom hj cset bset rM hc₀ (fun _ _ _ ↦ rfl)
      (hbond h₀ (by omega)) (hR _ _ (by omega) ?_) fun c' _ hb ↦ ⟨fun _ _ _ ↦ rfl, ?_⟩
    · have := hd (hcb c₀).2
      have := dinf_triangle ((cb h m k j c₀).2 + unit _ (cb h m k j c₀).1) (cm h m k j c₀) y
      omega
    · -- `c'₋` lies within `R + 3 (3h + 1)` of `y`
      have h₁ : dinf (cm h m k j c') y ≤ R + 3 * (3 * h + 1) := by
        have := hd hb.1
        have := hd' (hcb c').1
        have := dinf_triangle (cm h m k j c') (cb h m k j c').2 (cm h m k j c₀)
        have := dinf_triangle (cm h m k j c') (cm h m k j c₀) y
        omega
      exact hbond h₁ (by omega)
  · rw [BprimeW_apply_not_central cset bset rM W B₁ hc,
      BprimeW_apply_not_central cset bset rM W B₂ hc]
    exact hR ν z (by omega)
      (by have := dinf_triangle (z + unit _ ν) z y; have := dinf_add_unit z ν; omega)

/-- **The function of a point reads its argument near the point** (Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` depends on `A` near `y` only): at
a fixed configuration `W` of `T^{(n)}`, `n < k`, the function `G_y` of a point `y` of `T^{(n+1)}`
(`gaugeYW`) takes the same value at two forms which agree at the bonds with both ends within the
`ℓ^∞`-distance `5 (3h + 1)` of `L y`.  It reads `B'` on the bonds of the block `B(L y)`
(`RelativeAverage.gaugeTerm_local`), whose sites lie within `3h + 1` of `L y`, and
`BprimeW_apply_congr_of_dinf_le` applies.  Unlike `WalkFamilies.gaugeYW_local` this needs no walk
and fixes the configuration. -/
theorem gaugeYW_congr_of_dinf_le (S : Lattices.SeqDom) {n : ℕ} (hn : n < S.k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ)
    (W : Config N (nn (hS S) S.mT S.k n)) (g : ℝ) (y : Site (nn (hS S) S.mT S.k (n + 1)))
    {X₁ X₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hX : ∀ ν z, dinf z (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) →
      dinf (z + unit _ ν) (up (hS S) S.mT S.k n y) ≤ 5 * (3 * hS S + 1) → X₁ ν z = X₂ ν z) :
    gaugeYW S n cset bset rM W g y X₁ = gaugeYW S n cset bset rM W g y X₂ := by
  classical
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := four_mul_add_two_le_nn _ _ _ _ hn
  unfold gaugeYW
  split_ifs
  · refine gaugeTerm_local hroom (fun _ _ _ _ ↦ rfl) fun μ z hz _ ↦
      BprimeW_apply_congr_of_dinf_le hroom hn cset bset rM W (R := 3 * hS S + 1)
        (fun ν z h₁ h₂ ↦ ?_) (inBc_deltaP (μ := 0) (Or.inl hz))
    simp only [Pi.smul_apply, hX ν z (by omega) (by omega)]
  · rfl

end RetainedUnit

end CoreLean
