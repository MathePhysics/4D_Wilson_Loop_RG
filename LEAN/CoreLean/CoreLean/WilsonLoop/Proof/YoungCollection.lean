module

public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Proof.ComparisonStrip
public import CoreLean.WilsonLoop.Proof.StoppedLayers
import CoreLean.WilsonLoop.ForMathlib.Analysis.PSeries

/-!
# Collection at early orders of a young term

## Main statements

* `CollectionRadii.collectScale_eq` gives the collection scale `m_j = j + D_j`.
* `TermAction.rDomains_eq_empty_of_Ω_eq_univ` rules out surviving operation domains at
  order `j` when `Ω` is the whole torus at the collection scale `m_j`.
* `ComparisonScales.eventually_rDomains_eq_empty` applies this to young terms through
  `l = K - H` in run A and through `l + 1` in run B, assuming a logarithmic depth bound.

## Implementation notes

Use the same cutoff `K` for both runs. For a fixed offset `q = j_q`, both stopping orders
`n = K - q` and `n = K - q + 1` satisfy `K ≤ n + q`. Eventually a quarter of `H` covers
the depth and another quarter covers the offset and the extra order. This places `m_j`
strictly below the birth threshold `n - ⌊H/2⌋`, where the label still has full domains.

The logarithmic bound on the collection depth is assumed here (expected from Core
`lem:collection-depth` with admissible radii and the reference coupling bound).

## References

Supplement `def:close-densities`, `eq:comparison-scales`, `prop:two-run-stopping`,
`eq:stopped-density`, [WL] `eq:young-old`, Core `def:collection`, `lem:collection-depth`.
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop

/-- The collection scale `m_j = j + D_j` of Core `def:collection`. -/
theorem CollectionRadii.collectScale_eq (R : CollectionRadii) (C : CubeSystem) (j : ℕ) :
    R.collectScale C j = j + R.depth C j := rfl

/-- In Core `def:collection`, every operation domain is collected if `Ω` at the collection
scale is the whole torus. This already implies that the run reaches that scale. -/
theorem TermAction.rDomains_eq_empty_of_Ω_eq_univ
    {C : CubeSystem} {N n : ℕ} {P : Type*} {T : TermAction N C P}
    {ℓ : Label C n} {R : CollectionRadii} (h : T.IsCollection ℓ R)
    (i : Fin n) (hΩ : ℓ.Ω (R.collectScale C (i + 1)) = univ) :
    T.rDomains ℓ i = ∅ := by
  classical
  have hm : R.collectScale C (i + 1) ≤ n := by
    by_contra! hlt
    exact univ_nonempty.ne_empty (hΩ.symm.trans (ℓ.Ω_of_lt _ hlt))
  rw [T.rDomains_eq h i]
  refine filter_eq_empty_iff.2 fun X hX hsurv ↦ hsurv.2 ⟨hm, ?_⟩
  obtain ⟨x, hx⟩ := ℓ.collectSites_nonempty hm (Cubes.mem_domains.mp hX).nonempty
  rw [hΩ]
  exact not_disjoint_iff.mpr ⟨x, hx, mem_univ x⟩

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The length `H` of [WL] `eq:young-old` eventually dominates any fixed multiple of
any fixed power of the logarithm in Supplement `eq:comparison-scales`. -/
theorem eventually_mul_log_rpow_le_intervalLength (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, B * (1 + Real.log (K + 2)) ^ p ≤ S.intervalLength K := by
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le p (half_pos S.α_pos)
  have hpow := (tendsto_rpow_atTop (half_pos S.α_pos)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (16 * |B| * A),
    S.tendsto_intervalLength.eventually_ge_atTop 1, eventually_ge_atTop 1] with K hK hH hK₁
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
  change 16 * |B| * A ≤ (K : ℝ) ^ (S.α / 2) at hK
  -- One half-power absorbs the logarithm, the other the constant.
  calc
    _ ≤ |B| * (A * (K : ℝ) ^ (S.α / 2)) :=
      mul_le_mul (le_abs_self _) (hA K hK₁') (by positivity) (abs_nonneg _)
    _ ≤ (K : ℝ) ^ (S.α / 2) * (K : ℝ) ^ (S.α / 2) / 16 := by
      linarith only [mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg K.cast_nonneg (S.α / 2))]
    _ = (K : ℝ) ^ S.α / 16 := by rw [← Real.rpow_add (one_pos.trans_le hK₁'), add_halves]
    _ ≤ S.intervalLength K := S.rpow_div_le_intervalLength hH

/-- The collection scale of a positive order through `K + 1 - H` lies strictly below
the young birth threshold of [WL] `eq:young-old` for large `K`. The logarithmic depth
bound in Supplement `prop:two-run-stopping` is assumed here (expected from Core
`lem:collection-depth`). -/
theorem eventually_collectScale_lt_sub_youngDepth (q : ℕ) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {n j : ℕ} {C : CubeSystem} {R : CollectionRadii},
      K ≤ n + q → 0 < j → j ≤ K + 1 - S.intervalLength K →
      (R.depth C j : ℝ) ≤ B * (1 + Real.log (K + 2)) →
      R.collectScale C j < n - S.youngDepth K := by
  filter_upwards [S.tendsto_intervalLength.eventually_ge_atTop (4 * (q + 2)),
    S.eventually_mul_log_rpow_le_intervalLength (4 * B) 1] with K hH hlog
  intro n j C R hn hj hjH hd
  rw [Real.rpow_one, mul_assoc] at hlog
  have hd' : 4 * R.depth C j ≤ S.intervalLength K := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4)).trans hlog
  rw [R.collectScale_eq, S.youngDepth_eq]
  omega

/-- For the operation terms of Supplement `eq:stopped-density`, a young term has no
uncollected domains through order `K + 1 - H` for large `K`, uniformly over the run
data. The logarithmic depth bound used in `prop:two-run-stopping` is assumed here
(expected from Core `lem:collection-depth`). The extra order covers run B at the
same cutoff. -/
theorem eventually_rDomains_eq_empty (q : ℕ) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {n L N : ℕ} {P : Type*} {W : ℂ}
      {T : StoppingTerms W L n} (H : T.ComponentHistory) (k : T.expansion.Index)
      {A : TermAction N T.cubeSystem P} {R : CollectionRadii}, K ≤ n + q →
      H.IsYoung (n - S.youngDepth K) k → A.IsCollection (T.label k) R →
      ∀ i : Fin n, i.val + 1 ≤ K + 1 - S.intervalLength K →
        (R.depth T.cubeSystem (i + 1) : ℝ) ≤ B * (1 + Real.log (K + 2)) →
        A.rDomains (T.label k) i = ∅ := by
  filter_upwards [S.eventually_collectScale_lt_sub_youngDepth q B] with K hK
  intro n L N P W T H k A R hn hy hA i hi hd
  have hm := hK hn (Nat.succ_pos i.val) hi hd
  have hmn := hm.le.trans (Nat.sub_le n _)
  exact A.rDomains_eq_empty_of_Ω_eq_univ hA i (hy.Ω_eq_univ hm hmn)

end ComparisonScales

end CoreLean.WilsonLoop
