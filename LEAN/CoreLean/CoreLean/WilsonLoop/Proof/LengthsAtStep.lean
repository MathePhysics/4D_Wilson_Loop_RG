module

public import CoreLean.WilsonLoop.Proof.EnsembleDistance
public import CoreLean.WilsonLoop.Proof.StoppingIndex

@[expose] public section

/-!
# The lengths of a loop at a step of the construction

This file combines the parts of [WL] `lem:stopping-index` into its second assertion.  A loop `C`
at level `q` is read on the lattice of the step `k ≤ K'` of the run at the cutoff `K`, where
`K' = K - j_q` is the stopping step.  One bond of `𝕋_q` consists of

`a_k = L^{j_q - q} L^{K' - k}`

bonds of that lattice, and, with `d = K' - k`,

`P_k(C) = P_q(C) a_k`, `s_k(C) ≥ a_k`, `δ_k(C) ≥ a_k`, `a_k ≥ L³ M R_{K'} L^{K'-k} ≥ L² M R_k`

([WL] `eq:lengths-at-step`), and two loops of an ensemble at level `q` are at `ℓ^∞`-distance at
least `a_k` on that lattice.

## Main definitions

* `CoreLean.WilsonLoop.StoppingData.stepScale`: the number `a_k`.

## Main results

* `CoreLean.WilsonLoop.StoppingData.lengths_at_step`: [WL] `eq:lengths-at-step`.
* `CoreLean.WilsonLoop.StoppingData.le_dist_at_step`: the distance between two loops of an
  ensemble.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n L : ℕ}

namespace StoppingData

variable (D : StoppingData L) (gbar : ℝ)

/-- The number `a_k = L^{j_q - q} L^{K' - k}` of bonds of the lattice of the step `k ≤ K'` in one
bond of `𝕋_q`, in terms of `d = K' - k` ([WL] `lem:stopping-index`). -/
def stepScale (q d : ℕ) : ℕ := L ^ (D.stoppingIndex gbar q - q) * L ^ d

/-- The number `a_k` is positive. -/
theorem stepScale_pos (q d : ℕ) : 0 < D.stepScale gbar q d :=
  Nat.mul_pos (Nat.pow_pos (by have := D.two_le_L; omega))
    (Nat.pow_pos (by have := D.two_le_L; omega))

variable {D gbar}

/-- `a_k L^q = L^{j_q + (K' - k)}`: since `q ≤ j_q`, the number `a_k` is the ratio
`L^{j_q - q + (K' - k)}` of the spacing of `𝕋_q` to that of the lattice of the step `k`
([WL] `lem:stopping-index`). -/
theorem stepScale_mul_pow (hg : 0 < gbar) (hg1 : gbar ≤ 1) (q d : ℕ) :
    D.stepScale gbar q d * L ^ q = L ^ (D.stoppingIndex gbar q + d) := by
  rw [stepScale, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel (level_le_stoppingIndex hg hg1 q), ← pow_add]

/-- **[WL] `eq:lengths-at-step`**: a loop at level `q`, read on the lattice of the step `k ≤ K'`
with `d = K' - k`, has `P_q(C) a_k` bonds, its shortest segment and its separation are `a_k`
times those on `𝕋_q` and so at least `a_k`, and `a_k ≥ L³ M R_{K'} L^{K'-k}` and
`a_k ≥ L² M R_k`: every segment of the loop, and every gap between two of its segments, is at
least `L²` cubes of the step `k` long. -/
theorem lengths_at_step [NeZero n] (hg : 0 < gbar) (hg1 : gbar < 1)
    (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ)) (q d : ℕ)
    (C : Loop n) :
    (C.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).perimeter =
        D.stepScale gbar q d * C.perimeter ∧
      (C.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).shortestSegment =
        D.stepScale gbar q d * C.shortestSegment ∧
      (C.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).separation =
        D.stepScale gbar q d * C.separation ∧
      D.stepScale gbar q d ≤
        (C.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).shortestSegment ∧
      (D.stepScale gbar q d : ℝ) ≤
        (C.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).separation ∧
      L ^ 3 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q) * L ^ d ≤
        D.stepScale gbar q d ∧
      L ^ 2 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q + d) ≤ D.stepScale gbar q d :=
  ⟨C.perimeter_refine _ _, C.shortestSegment_refine _ _, C.separation_refine _ _,
    C.le_shortestSegment_refine _ _, C.le_separation_refine _ _,
    cube_mul_cubeSize_stoppingIndex_le hg hg1.le q d,
    sq_mul_cubeSize_stoppingIndex_add_le hg hg1 hstep q d⟩

/-- **[WL] `lem:stopping-index`, last assertion**: two distinct loops of an ensemble at level
`q`, read on the lattice of the step `k ≤ K'`, on which one bond of `𝕋_q` consists of
`a_k = L^{j_q - q + (K' - k)}` bonds, are at `ℓ^∞`-distance at least `a_k` on the torus.  The
hypotheses on `ḡ` are those under which `q ≤ j_q`, so that `a_k` is this number. -/
theorem le_dist_at_step {N : ℕ} {G : GaugeGroup N} [NeZero n] (hg : 0 < gbar) (hg1 : gbar ≤ 1)
    (q d : ℕ) (E : Ensemble n G) {p p' : Loop n × Irrep G} (hp : p ∈ E.loops)
    (hp' : p' ∈ E.loops) (hne : p ≠ p') {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (k k' : Fin 4 → ℤ) :
    D.stepScale gbar q d * L ^ q = L ^ (D.stoppingIndex gbar q + d) ∧
      (D.stepScale gbar q d : ℝ) ≤
        dist ((p.1.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).point t +
            periodShift (D.stepScale gbar q d * n) k)
          ((p'.1.refine (D.stepScale gbar q d) (D.stepScale_pos gbar q d)).point t' +
            periodShift (D.stepScale gbar q d * n) k') :=
  ⟨stepScale_mul_pow hg hg1 q d, E.le_dist_refine _ _ hp hp' hne ht ht' k k'⟩

end StoppingData

end WilsonLoop

end CoreLean
