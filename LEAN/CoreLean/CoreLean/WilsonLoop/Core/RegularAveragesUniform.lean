module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor

/-!
# The averages of a regular field, uniformly in `L` — `prop:regular-averages`(ii)

Core `prop:regular-averages`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`): if the plaquettes
of a field on `T^{(i)}` with corners in the blocks of the order `n` of a plaquette `p'` of
`T^{(i+n)}` are at most `α (a_i/a_{i+n})²`, `α ≤ c₂`, then the plaquette of `M^n` at `p'` is at most
`α + 2C₀ α² ≤ 2α`.  The Core's constant is `c₂ = min {α_M, c_*/2, 1/(4C₀)}`, with the constant
`α_M = r_G/(8√N L²)` of `lem:average-domain`, which depends on `L`.

The induction of the proof needs less: at the step from the order `l` to `l + 1` the plaquettes of
`M^l` are at most `2α L^{-2(n-l)} ≤ 2α L⁻²`, and the loops of the averages of the next order, of
`4L²` plaquettes each, lie in the ball of radius `r_G` as soon as `8√N α ≤ r_G`.  So (ii) holds
with the constant `min {r_G/(8√N), c_*/2, 1/(4C₀)}`, which depends on `G` and `r_G` only
(`regAvgUniformConst`).  The dependence on `L` of the Core's `c₂ ≤ α_M` is that of
`lem:average-domain` read at the order of the given plaquettes, which (ii) does not use.

## Main definitions

* `CoreLean.WilsonLoop.regAvgUniformConst`: the constant `min {r_G/(8√N), c_*/2, 1/(4C₀)}`; it is
  at least the Core's `c₂` (`regAvgSmallConst_le_regAvgUniformConst`).

## Main statements

* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_le_pow_uniform`: the induction of the proof of
  (ii), `ε_m (1 + 2C₀ ε_m)` at the order `m ≤ n` for `ε L^{2n} ≤ regAvgUniformConst G r`.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_le_uniform`: **`prop:regular-averages`(ii)
  uniformly in `L`**, the bound `2α` at every order up to `n`.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells_uniform`: the sharper bound `α + 2C₀ α²`
  at the order `n`.
* All are for fields of the fine lattice (`i = 0` in the Core's (ii)).

## Implementation notes

* **The place of the lemmas.**  They belong in `Core/AveragePlaquettes.lean`, next to their
  `L`-dependent forms `plaqDev_fieldAverage_le_of_le_pow`, `plaqDev_fieldAverage_le_of_cells` and
  `plaqDev_fieldAverage_le_two_mul_of_le`, which are their cases
  `α ≤ c₂ ≤ regAvgUniformConst G r`.  That file has about two thousand
  dependents, most of them upstream's, and the forms there should be derived from these when it is
  next rebuilt.

## References

* Core `prop:regular-averages`, `lem:average-domain`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-! ### The constant -/

section Constant

variable (G)

/-- **The constant of `prop:regular-averages`(ii), uniformly in `L`**:
`min {r_G/(8√N), c_*/2, 1/(4C₀)}`, with the constant `c_* = regAvgConst G` of
`prop:regular-averages`(i) and `C₀ = 2²⁷ N`, for a number `r` in the role of `r_G`.  It is the
Core's `c₂ = min {α_M, c_*/2, 1/(4C₀)}` (`regAvgSmallConst`) with `α_M = r_G/(8√N L²)` replaced by
`r_G/(8√N)`, and depends on `G` and `r_G` only.  We write `c₂ᵘ` for it in prose.

The term `r_G/(8√N)` is there because `regAvgConst G` is the unspecified witness of upstream's
`regular_averages_i_G`, not the Core's `c_* = r_G/(2¹⁴√N)`; with the Core's `c_*` it would be
redundant. -/
def regAvgUniformConst (r : ℝ) : ℝ :=
  min (r / (8 * Real.sqrt N)) (min (regAvgConst G / 2) (1 / (4 * (2 ^ 27 * N))))

theorem regAvgUniformConst_pos (hr : 0 < r) : 0 < regAvgUniformConst G r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact lt_min (by positivity) (lt_min (half_pos (regAvgConst_pos G)) (by positivity))

/-- The loops: `√N · 8 c ≤ r_G` for `c = regAvgUniformConst G r`. -/
theorem sqrt_mul_regAvgUniformConst_le : Real.sqrt N * (8 * regAvgUniformConst G r) ≤ r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h : regAvgUniformConst G r ≤ r / (8 * Real.sqrt N) := min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- `2c ≤ c_*` for `c = regAvgUniformConst G r`. -/
theorem two_mul_regAvgUniformConst_le : 2 * regAvgUniformConst G r ≤ regAvgConst G := by
  have h : regAvgUniformConst G r ≤ regAvgConst G / 2 := (min_le_right _ _).trans (min_le_left _ _)
  linarith

/-- `4C₀ c ≤ 1` for `c = regAvgUniformConst G r`. -/
theorem mul_regAvgUniformConst_le_one : 4 * (2 ^ 27 * N) * regAvgUniformConst G r ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h : regAvgUniformConst G r ≤ 1 / (4 * (2 ^ 27 * N)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- **The Core's `c₂` is at most the uniform constant**: `α_M = r_G/(8√N L²) ≤ r_G/(8√N)` for
`L ≥ 1`. -/
theorem regAvgSmallConst_le_regAvgUniformConst (hr : 0 ≤ r) {L : ℕ} (hL : 0 < L) :
    regAvgSmallConst G r L ≤ regAvgUniformConst G r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL' : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  refine min_le_min (div_le_div_of_nonneg_left hr (by positivity) ?_) le_rfl
  exact le_mul_of_one_le_right (by positivity) hL'

end Constant

/-! ### `prop:regular-averages`(ii) -/

variable (S : Scales) (hr : G.IsLogRadius r)

/-- **The induction of `prop:regular-averages`(ii), uniformly in `L`** (Core, the proof of (ii)):
let `W` be a union of cells of `T^{(j)}`, `n ≤ j`, and let the plaquettes of a fine field `V` with
corners in `W` be at most `ε ≥ 0`, with `ε L^{2n} ≤ regAvgUniformConst G r`.  Then for every
`m ≤ n` the plaquettes of `M^m(V)` whose corners are centres in `W` are at most
`ε_m (1 + 2C₀ ε_m)`, `ε_m = ε L^{2m}`, `C₀ = 2²⁷ N`.

At the step from `m` to `m + 1` the plaquettes of `M^m(V)` are at most `β ≤ 2ε_m`, and
`ε_m L² ≤ ε L^{2n}` gives the conditions `β L² ≤ c_*` and `√N · 4L² β ≤ r_G` of the step
(`plaqDev_fieldAverage_succ_le`). -/
theorem plaqDev_fieldAverage_le_of_le_pow_uniform {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size}
    {ε : ℝ} (hε : 0 ≤ ε) (hεn : ε * ((S.L : ℝ) ^ 2) ^ n ≤ regAvgUniformConst G r)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev V (x, ν, ρ) : ℝ) ≤ ε) :
    ∀ m (hm : m ≤ n) (p : Site (S.cellNum m) × Fin 4 × Fin 4),
      DomainSeq.plaqCornerSites m (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr m (by omega) V) p : ℝ) ≤
          ε * ((S.L : ℝ) ^ 2) ^ m * (1 + 2 * (2 ^ 27 * N) * (ε * ((S.L : ℝ) ^ 2) ^ m))
  | 0, _ => fun p hp ↦ (plaqDev_fieldAverage_zero_le S hr hV p hp).trans (by
      have h0 : 0 ≤ 2 * (2 ^ 27 * (N : ℝ)) * ε := by positivity
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right hε (by linarith))
  | m + 1, hm => fun p hp ↦ by
    have ih := plaqDev_fieldAverage_le_of_le_pow_uniform hj hW hn hε hεn hV m (by omega)
    set t := (S.L : ℝ) ^ 2 with ht_def
    set C₀ : ℝ := 2 ^ 27 * N with hC₀
    set c := regAvgUniformConst G r
    set e := ε * t ^ m with he_def
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have ht : 9 ≤ t := by nlinarith
    have hC0 : 0 < C₀ := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
      positivity
    have he0 : 0 ≤ e := by positivity
    have het : e * t ≤ c := by
      refine le_trans ?_ hεn
      rw [he_def, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hm) hε
    have hc := mul_regAvgUniformConst_le_one G (r := r)
    have hCe0 : 0 ≤ C₀ * e := by positivity
    have hu : C₀ * e ≤ 1 / 36 := by
      have h1 : C₀ * (e * t) ≤ C₀ * c := mul_le_mul_of_nonneg_left het hC0.le
      nlinarith [mul_nonneg hCe0 (by linarith : (0 : ℝ) ≤ t - 9)]
    set β := e * (1 + 2 * C₀ * e) with hβ_def
    have hβ0 : 0 ≤ β := by positivity
    have hβ : β ≤ 2 * e := by nlinarith [mul_le_mul_of_nonneg_left hu he0]
    have hβt : β * t ≤ 2 * c := by
      nlinarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ t)]
    have h4 : 4 * t * β ≤ 8 * c := by
      nlinarith [mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ t)]
    have hstep := plaqDev_fieldAverage_succ_le S hr hj hW (by omega : m + 1 ≤ j) hβ0
      (hβt.trans (two_mul_regAvgUniformConst_le G))
      ((mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans
        (sqrt_mul_regAvgUniformConst_le G))
      ih p hp
    refine hstep.trans ?_
    have e1 : (S.L : ℝ) ^ 2 * β + 2 ^ 27 * N * (S.L : ℝ) ^ 4 * β ^ 2 =
        e * t + C₀ * e ^ 2 * t * (2 + t * (1 + 2 * (C₀ * e)) ^ 2) := by
      rw [hβ_def, hC₀, ht_def]
      ring
    have e2 : ε * t ^ (m + 1) = e * t := by rw [he_def, pow_succ, mul_assoc]
    rw [e1, e2]
    have hsq : (1 + 2 * (C₀ * e)) ^ 2 ≤ 6 / 5 := by nlinarith
    have key : 2 + t * (1 + 2 * (C₀ * e)) ^ 2 ≤ 2 * t := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ t)]
    have h0 : 0 ≤ C₀ * e ^ 2 * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key h0]

/-- **`prop:regular-averages`(ii) uniformly in `L`, the bound `α + 2C₀ α²`** (Core, (ii)): let
`W` be a union of cells of `T^{(j)}` and `n ≤ j`.  If the plaquettes of a fine field `V` with
corners in `W` are at most `α (a₀/a_n)²` with `0 ≤ α ≤ regAvgUniformConst G r`, then the
plaquettes of `M^n(V)` whose corners are centres in `W` are at most `α + 2C₀ α²`, `C₀ = 2²⁷ N`.
This is `plaqDev_fieldAverage_le_of_cells` with the `L`-free constant.  The Core states (ii) for a
field on any `T^{(i)}`, `i ≤ n`; here `i = 0`, the fields of the fine lattice. -/
theorem plaqDev_fieldAverage_le_of_cells_uniform {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size}
    {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgUniformConst G r)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    (p : Site (S.cellNum n) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites n (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr n (by omega) V) p : ℝ) ≤ α + 2 * (2 ^ 27 * N) * α ^ 2 := by
  have e := S.mul_spacing_zero_div_sq_mul_pow α n
  have h := plaqDev_fieldAverage_le_of_le_pow_uniform S hr hj hW hn (by positivity)
    (e.trans_le hc) hV n le_rfl p hp
  rw [e] at h
  linarith

/-- **`prop:regular-averages`(ii) uniformly in `L`, the bound `2α` at every order up to `n`**
(Core, the proof of (ii)): let `W` be a union of cells of `T^{(j)}` and `n ≤ j`.  If the
plaquettes of a fine field `V` with corners in `W` are at most `α (a₀/a_n)²` with
`0 ≤ α ≤ regAvgUniformConst G r`, then for every `l ≤ n` the plaquettes of `M^l(V)` whose corners
are centres in `W` are at most `2α`: the bound `ε_l (1 + 2C₀ ε_l)` of
`plaqDev_fieldAverage_le_of_le_pow_uniform`, `ε_l = α (a₀/a_n)² L^{2l} ≤ α`.  The Core's
hypothesis `α ≤ c₂` implies this one (`regAvgSmallConst_le_regAvgUniformConst`).  The Core states
(ii) for a field on any `T^{(i)}`, `i ≤ n`; here `i = 0`, the fields of the fine lattice. -/
theorem plaqDev_fieldAverage_le_two_mul_of_le_uniform {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size}
    {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgUniformConst G r)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    {l : ℕ} (hl : l ≤ n) (p : Site (S.cellNum l) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites l (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr l (by omega) V) p : ℝ) ≤ 2 * α := by
  set ε := α * (S.spacing 0 / S.spacing n) ^ 2 with hε_def
  have hεn : ε * ((S.L : ℝ) ^ 2) ^ n = α := S.mul_spacing_zero_div_sq_mul_pow α n
  have h := plaqDev_fieldAverage_le_of_le_pow_uniform S hr hj hW hn (by positivity)
    (hεn.trans_le hc) hV l hl p hp
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith
  have hpow : ε * ((S.L : ℝ) ^ 2) ^ l ≤ α := by
    rw [← hεn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hl) (by positivity)
  have hC : 0 ≤ (2 : ℝ) ^ 27 * N := by positivity
  have hx1 : 2 * (2 ^ 27 * N) * (ε * ((S.L : ℝ) ^ 2) ^ l) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hpow.trans hc) hC,
      mul_regAvgUniformConst_le_one G (r := r)]
  have h0 : 0 ≤ ε * ((S.L : ℝ) ^ 2) ^ l := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx1 h0]

end WilsonLoop

end CoreLean
