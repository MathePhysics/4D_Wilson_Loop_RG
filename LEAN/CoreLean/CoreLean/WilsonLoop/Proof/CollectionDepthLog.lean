module

public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
public import CoreLean.WilsonLoop.Proof.YoungCollection
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Base
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.OneAddLog

/-!
# Logarithmic collection depths at the couplings of a tube

Core `lem:collection-depth` bounds the depths of the collection by `L^{D_j} ≤ C_D / ĝ_j`, with
`C_D` depending only on the constants of the construction. Along a tube of [WL] `def:tube`,
`ĝ_j⁻²` grows at most linearly in the cutoff `K`, so the depths are `O(1 + log K)`: this is the
bound `D_j = O(1 + log K)` used in the proof of Supplement `prop:two-run-stopping` and the bound
`d_K = C (1 + log K)` on the lag `n + 1 - j` of `j ∈ I_n` in the proof of Supplement
`lem:young-constants`.

## Main statements

* `ParameterConstants.exists_le_log_of_pow_le_div_ref`: `L^d ≤ K_D / ĝ_j` at the reference
  coupling of a tube gives `d ≤ B (1 + log (K + 2))`, with `B` fixed before the tube.
* `ParameterConstants.exists_collection_lag_le_log_of_pow_le`: the lag `n + 1 - j` of an order
  `j` not yet collected at `n` is at most `B (1 + log K)`.
* `ParameterConstants.exists_depth_le_log`: Core `lem:collection-depth` at the reference
  couplings of a tube, with `C_D ≤ K_D`.
* `ComparisonScales.eventually_rDomains_eq_empty_of_pow_depth_le`:
  `ComparisonScales.eventually_rDomains_eq_empty` with the depth bound in the form
  `L^{D_j} ≤ K_D / ĝ_j` of Core `lem:collection-depth`.

## Implementation notes

The constant `K_D` is quantified before the cutoff `K`, as the source's `C_D`, which depends on
`L, M, r, ρ̄, f, θ, c, C^α` only. For the frames of a threshold stage, `ThresholdStage.pow_depth_le`
gives the depth bound with `C_D = T.KD`, uniform in the torus.

## References

Core `lem:collection-depth`, `def:admissible-params`. Supplement `lem:young-constants`,
`prop:two-run-stopping`. [WL] `def:tube`, `eq:tube-couplings`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

variable {L : ℕ}

/-- **A number below the logarithm of `K_D / ĝ_j`** along a tube ([WL] `eq:tube-couplings`):
if `L^d ≤ K_D / ĝ_j` at the reference coupling `ĝ_j` of a tube with `t ≤ K`, then
`d ≤ B (1 + log (K + 2))`, with `B` depending only on `K_D` and the constants. This is the
numerical part of the bound `D_j = O(1 + log K)` of Core `lem:collection-depth`. -/
theorem ParameterConstants.exists_le_log_of_pow_le_div_ref (P : ParameterConstants L) (KD : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : P.TubeSetting, T.tube.t ≤ T.K → ∀ j d : ℕ,
      (L : ℝ) ^ d ≤ KD / T.ref j → (d : ℝ) ≤ B * (1 + Real.log (T.K + 2)) := by
  have hL := Real.log_pos P.one_lt_cast_L
  have hb := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two P.bUpp_pos.le)
  refine ⟨(|Real.log KD| + (1 + Real.log (2 + P.bUpp))) / Real.log L, by positivity, ?_⟩
  intro T ht j d hd
  have hr := T.ref_pos j
  -- `K_D ≤ 0` would give `L^d ≤ 0`.
  have hKD : 0 < KD := by
    by_contra h
    exact (pow_pos (one_pos.trans P.one_lt_cast_L) d).not_ge
      (hd.trans (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hr.le))
  -- `d ≤ log_L K_D - log_L ĝ_j`.
  have hdlog := Real.natCast_le_logb_add_mul_logb P.one_lt_cast_L hKD (inv_pos.2 hr) (v := 1)
    (by rwa [Real.rpow_one, ← div_eq_mul_inv])
  rw [one_mul, Real.logb, Real.logb, Real.log_inv, ← add_div] at hdlog
  -- `-2 log ĝ_j ≤ A (1 + log (K + 2))` along the tube.
  have href := T.log_ref_le_log_cutoff ht j
  rw [Real.log_zpow] at href
  have hK : 1 ≤ 1 + Real.log (T.K + 2) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith [(T.K.cast_nonneg : (0 : ℝ) ≤ T.K)]))
  have hKD' : Real.log KD ≤ |Real.log KD| * (1 + Real.log (T.K + 2)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hK)
  have hA := mul_nonneg (add_nonneg zero_le_one hb) (zero_le_one.trans hK)
  refine hdlog.trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hL.le
  push_cast at href
  linarith

/-- **The lag of an uncollected order** (Supplement `lem:young-constants`, the bound
`n + 1 - j ≤ d_K = C (1 + log K)` for `j ∈ I_n`). If `n - j < d` and `L^d ≤ K_D / ĝ_j` at the
reference coupling of a tube with `t ≤ K`, then `n + 1 - j ≤ B (1 + log K)`, with `B` depending
only on `K_D` and the constants. With `d = D_j` the hypotheses say that `j` is not yet collected
at `n` (`n < m_j = j + D_j`) and the first conclusion of Core `lem:collection-depth`; compare
`ParameterConstants.exists_collection_lag_le_log`, which assumes its second conclusion at every
`j ≤ n`. -/
theorem ParameterConstants.exists_collection_lag_le_log_of_pow_le (P : ParameterConstants L)
    (KD : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ T : P.TubeSetting, T.tube.t ≤ T.K → ∀ n j d : ℕ, n - j < d →
      (L : ℝ) ^ d ≤ KD / T.ref j → ((n + 1 - j : ℕ) : ℝ) ≤ B * (1 + Real.log T.K) := by
  obtain ⟨B, hB, h⟩ := P.exists_le_log_of_pow_le_div_ref KD
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨1 + B * (1 + Real.log 3), le_add_of_nonneg_right (by positivity), ?_⟩
  intro T ht n j d hlt hd
  have hK : (1 : ℝ) ≤ T.K := Nat.one_le_cast.mpr (Nat.cast_pos.mp (T.tube.t_pos.trans_le ht))
  have hlogK := Real.log_nonneg hK
  -- `1 + log (K + 2) ≤ (1 + log 3) (1 + log K)`, since `K + 2 ≤ 3 K`.
  have hcut : 1 + Real.log (T.K + 2) ≤ (1 + Real.log 3) * (1 + Real.log T.K) :=
    Real.one_add_log_le_mul (by positivity) (by norm_num) hK (by linarith)
  have hdB := (h T ht j d hd).trans (mul_le_mul_of_nonneg_left hcut hB)
  have hlag : ((n + 1 - j : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : n + 1 - j ≤ d)
  linarith

/-- **Core `lem:collection-depth` along a tube**: for the radii `ρ_{0,j} = α_{0,j}/f`,
`ρ_{1,j} = α_{1,j}/f`, `ρ_{2,j} = c ρ_{0,j}` of the lemma and `C_D ≤ K_D`, the depths at the
reference couplings `ĝ_j` of a tube with `t ≤ K` are at most `B (1 + log (K + 2))`, with `B`
depending only on `K_D` and the constants. The bound `L^{D_j} ≤ C_D / ĝ_j` is
`CollectionRadii.pow_depth_le`; for the frames of a threshold stage, `ThresholdStage.pow_depth_le`
gives it with `C_D = T.KD`. -/
theorem ParameterConstants.exists_depth_le_log (P : ParameterConstants L) (KD : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : P.TubeSetting, T.tube.t ≤ T.K →
      ∀ {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {R : CollectionRadii},
      C.L = L → s.IsAdmissible D C → D.γ ≤ Real.exp (-(1 / 2)) → 0 ≤ D.q₀ → 0 ≤ D.q₁ →
      ∀ {f c : ℝ}, 0 < f → 0 < c → R.depthConstant D C f c ≤ KD →
      ∀ {j : ℕ}, j ≤ C.k → R.ρ₀ j = s.α₀ j / f → R.ρ₁ j = s.α₁ j / f →
      R.ρ₂ j = c * R.ρ₀ j → s.ĝ j = T.ref j →
      (R.depth C j : ℝ) ≤ B * (1 + Real.log (T.K + 2)) := by
  obtain ⟨B, hB, h⟩ := P.exists_le_log_of_pow_le_div_ref KD
  refine ⟨B, hB, fun T ht s D C R hCL hs hγ hq₀ hq₁ f c hf hc hKD j hj hρ₀ hρ₁ hρ₂ hg ↦
    h T ht j _ ?_⟩
  have hpow := R.pow_depth_le hs hγ hq₀ hq₁ hf hc hj hρ₀ hρ₁ hρ₂
  rw [hCL, hg] at hpow
  exact hpow.trans (div_le_div_of_nonneg_right hKD (T.ref_pos j).le)

/-- **No early operation domains of a young collected term** (Supplement
`prop:two-run-stopping`), with the depth bound in the form of Core `lem:collection-depth`:
`ComparisonScales.eventually_rDomains_eq_empty`, where the logarithmic bound on `D_{i+1}` is
replaced by `L^{D_{i+1}} ≤ K_D / ĝ_{i+1}` at the reference couplings of a tube with cutoff `K`
and `t ≤ K`. The constant `K_D` is fixed before `K`. -/
theorem ComparisonScales.eventually_rDomains_eq_empty_of_pow_depth_le (S : ComparisonScales)
    (P : ParameterConstants L) (q : ℕ) (KD : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ T : P.TubeSetting, T.K = K → T.tube.t ≤ K →
      ∀ {n N : ℕ} {Pt : Type*} {W : ℂ} {Tm : StoppingTerms W L n} (H : Tm.ComponentHistory)
      (k : Tm.expansion.Index) {A : TermAction N Tm.cubeSystem Pt} {R : CollectionRadii},
      K ≤ n + q → H.IsYoung (n - S.youngDepth K) k → A.IsCollection (Tm.label k) R →
      ∀ i : Fin n, i.val + 1 ≤ K + 1 - S.intervalLength K →
        (L : ℝ) ^ R.depth Tm.cubeSystem (i + 1) ≤ KD / T.ref (i + 1) →
        A.rDomains (Tm.label k) i = ∅ := by
  obtain ⟨B, -, hB⟩ := P.exists_le_log_of_pow_le_div_ref KD
  filter_upwards [S.eventually_rDomains_eq_empty q B] with K hK
  intro T hTK ht n N Pt W Tm H k A R hn hy hA i hi hd
  subst hTK
  exact hK H k hn hy hA i hi (hB T ht _ _ hd)

end CoreLean.WilsonLoop
