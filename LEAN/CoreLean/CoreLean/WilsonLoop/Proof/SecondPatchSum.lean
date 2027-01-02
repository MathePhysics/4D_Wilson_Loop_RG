module

public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Proof.ComparisonStrip
import CoreLean.SchwarzCauchy
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial
import CoreLean.WilsonLoop.Proof.BoundaryFirstRate
import CoreLean.WilsonLoop.Proof.BoundarySecondSum

/-!
# The second family on small patches — Supplement `lem:young-constants`

Let `h = a_j / a_i` be the ratio of the unit of a term to that of its layer. On a small patch
the centred reading of a term of the second family vanishes to first order at the constant field,
and its argument has size `C (1 + d) h²` relative to the fixed radius of `eq:fixed-second-disc`,
where `d = d_j(X)`. Its two zeros give the factor `(1 + d)² h⁴`, which cancels the number
`h⁻⁴` of cells. Domains leaving the patch have `1 + d ≥ c / h`, and a part of the domain
exponential pays for the same factor `h⁴`.

## Main statements

* `norm_le_mul_sq_of_fderiv_eq_zero`: the two zeros, with no restriction on the radius.
* `exists_patch_bound`: both kinds of domains cost `C M h⁴ e^{-κ d / 2}`.
* `sum_patch_le`: the sum over the cells and the domains, with the count cancelled.
* `ComparisonScales.exists_sum_patch_second_le_of_map_of_card_le`: the sum over the layers and the
  orders, with the base points themselves as the cells and at most `A L^{4(n - j)}` of them;
  `ComparisonScales.exists_sum_patch_second_le_of_map` is the case `A = 1`.
* `ComparisonScales.exists_sum_patch_second_le`: the sum over the layers and the orders is at
  most a constant times the sum of the bounds `E_j` of the terms.
* `ComparisonScales.eventually_sum_patch_second_le`: this sum is at most `B (1 + V) w`.

## Implementation notes

The patch sums are stated for real numbers `y`. They apply to the norm of the reading on either
run, by `norm_le_mul_sq_of_fderiv_eq_zero` with `S = M e^{-κ d}` and `σ = c₀ (1 + d) h²`, and
to the seminorm of the difference of two runs: for `σ ≤ 1 / 2`,
`apply_sub_apply_zero_sub_smul_deriv_le_interpDist` has the same factor `σ²`.

The vanishing of the first derivative, the size of the argument and the lower bound of `1 + d`
for the domains leaving the patch are hypotheses. The bounds of the terms `E_j` are data.

## References

Supplement `eq:fixed-second-disc`, `eq:comparison-scales`, `lem:young-constants` and
`prop:two-run-stopping`; Core `prop:finer-second-order`, `lem:finer-sum` and `eq:domain-sum`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset Filter

/-- **Two zeros** (Supplement, the proof of `lem:young-constants`, "Schwarz twice"): a holomorphic
map on the ball of radius `R` which is bounded by `S` and vanishes to first order at `0` is at
most `S σ²` at a point of norm at most `σ R`. For `σ ≥ 1` the point may lie outside the ball,
and the bound `S` at this point is a hypothesis; it suffices, as in the source. -/
theorem norm_le_mul_sq_of_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {R S σ : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (h0 : f 0 = 0) (h1 : fderiv ℂ f 0 = 0)
    (hS : ∀ X ∈ Metric.ball (0 : E) R, ‖f X‖ ≤ S) {X : E} (hX : ‖X‖ ≤ σ * R)
    (hX' : ‖f X‖ ≤ S) : ‖f X‖ ≤ S * σ ^ 2 := by
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans hX'
  rcases lt_or_ge σ 1 with hσ | hσ
  · have hd : HasFDerivAt f (0 : E →L[ℂ] F) 0 :=
      h1 ▸ (hf.differentiableAt (Metric.ball_mem_nhds 0 hR)).hasFDerivAt
    have hXR : X ∈ Metric.ball (0 : E) R :=
      mem_ball_zero_iff.2 (hX.trans_lt (mul_lt_of_lt_one_left hR hσ))
    have h := SchwarzCauchy.schwarz_two hf (by simpa [h0] using hS) hd hXR
    rw [h0, sub_zero, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hS₀)
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).2 hX) 2
  · exact hX'.trans (le_mul_of_one_le_right hS₀ (one_le_pow₀ hσ))

/-- **The cost of one domain** (Supplement, the proof of `lem:young-constants`): a reading with the
factor `(c₀ (1 + d) h²)²` of the two zeros, or the individual bound of a domain with
`1 + d ≥ c / h`, costs at most `C M h⁴` and half of the domain exponential. The alternative is
assumed here (expected from `prop:finer-second-order` and `lem:young-constants`). -/
theorem exists_patch_bound {κ c₀ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M d y : ℝ}, 0 < h → 0 ≤ d → 0 ≤ M →
      (y ≤ M * (c₀ * (1 + d) * h ^ 2) ^ 2 * Real.exp (-(κ * d)) ∨
        c ≤ (1 + d) * h ∧ y ≤ M * Real.exp (-(κ * d))) →
      y ≤ C * M * h ^ 4 * Real.exp (-(κ / 2 * d)) := by
  -- Half of the exponential absorbs the power `p` of `1 + d`.
  let A (p : ℕ) : ℝ := p.factorial / (κ / 2) ^ p * Real.exp (κ / 2)
  have hA (p : ℕ) : 0 ≤ A p := by positivity
  have hpow (p : ℕ) {d : ℝ} (hd : 0 ≤ d) :
      (1 + d) ^ p * Real.exp (-(κ * d)) ≤ A p * Real.exp (-(κ / 2 * d)) := by
    have hsplit : Real.exp (-(κ * d)) = Real.exp (-(κ / 2 * d)) * Real.exp (-(κ / 2 * d)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.one_add_pow_mul_exp_neg_le p (by positivity) hd)
      (Real.exp_pos _).le
  have hC₁ : 0 ≤ c₀ ^ 2 * A 2 := mul_nonneg (sq_nonneg _) (hA 2)
  have hC₂ : 0 ≤ c⁻¹ ^ 4 * A 4 := mul_nonneg (by positivity) (hA 4)
  refine ⟨c₀ ^ 2 * A 2 + c⁻¹ ^ 4 * A 4, add_nonneg hC₁ hC₂, fun {h M d y} hh hd hM hy ↦ ?_⟩
  have hMh : 0 ≤ M * h ^ 4 := by positivity
  have hexp := (Real.exp_pos (-(κ / 2 * d))).le
  rcases hy with hy | ⟨hcd, hy⟩
  · calc
      y ≤ c₀ ^ 2 * (M * h ^ 4) * ((1 + d) ^ 2 * Real.exp (-(κ * d))) := hy.trans_eq (by ring)
      _ ≤ c₀ ^ 2 * (M * h ^ 4) * (A 2 * Real.exp (-(κ / 2 * d))) :=
        mul_le_mul_of_nonneg_left (hpow 2 hd) (by positivity)
      _ = c₀ ^ 2 * A 2 * (M * h ^ 4 * Real.exp (-(κ / 2 * d))) := by ring
      _ ≤ (c₀ ^ 2 * A 2 + c⁻¹ ^ 4 * A 4) * (M * h ^ 4 * Real.exp (-(κ / 2 * d))) := by
        gcongr; exact le_add_of_nonneg_right hC₂
      _ = _ := by ring
  · have hone : 1 ≤ (c⁻¹ * ((1 + d) * h)) ^ 4 :=
      one_le_pow₀ (by rwa [← div_eq_inv_mul, one_le_div hc])
    calc
      y ≤ M * Real.exp (-(κ * d)) * (c⁻¹ * ((1 + d) * h)) ^ 4 :=
        hy.trans (le_mul_of_one_le_right (by positivity) hone)
      _ = c⁻¹ ^ 4 * (M * h ^ 4) * ((1 + d) ^ 4 * Real.exp (-(κ * d))) := by ring
      _ ≤ c⁻¹ ^ 4 * (M * h ^ 4) * (A 4 * Real.exp (-(κ / 2 * d))) :=
        mul_le_mul_of_nonneg_left (hpow 4 hd) (by positivity)
      _ = c⁻¹ ^ 4 * A 4 * (M * h ^ 4 * Real.exp (-(κ / 2 * d))) := by ring
      _ ≤ (c₀ ^ 2 * A 2 + c⁻¹ ^ 4 * A 4) * (M * h ^ 4 * Real.exp (-(κ / 2 * d))) := by
        gcongr; exact le_add_of_nonneg_left hC₁
      _ = _ := by ring

/-- **The two zeros cancel the cell count** (Supplement, the proofs of `lem:young-constants` and
`prop:two-run-stopping`): if there are at most `A h⁻⁴` cells, the domains of each cell are
summable with half of the exponential, and each domain costs `C M h⁴`, then the sum has no factor
`h`. The cost is the conclusion of `exists_patch_bound`, the domain sum is `eq:domain-sum`. -/
theorem sum_patch_le {ι τ : Type*} (cells : Finset ι) (doms : ι → Finset τ)
    {y d : ι → τ → ℝ} {C M h κ A S : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hcard : (#cells : ℝ) ≤ A * (h ^ 4)⁻¹)
    (hsum : ∀ i ∈ cells, ∑ X ∈ doms i, Real.exp (-(κ / 2 * d i X)) ≤ S)
    (hy : ∀ i ∈ cells, ∀ X ∈ doms i, y i X ≤ C * M * h ^ 4 * Real.exp (-(κ / 2 * d i X))) :
    ∑ i ∈ cells, ∑ X ∈ doms i, y i X ≤ C * M * A * S := by
  have hcell : ∀ i ∈ cells, ∑ X ∈ doms i, y i X ≤ C * M * h ^ 4 * S := fun i hi ↦ by
    refine (sum_le_sum (hy i hi)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum i hi) (by positivity)
  calc
    _ ≤ #cells * (C * M * h ^ 4 * S) := by simpa using sum_le_card_nsmul _ _ _ hcell
    _ ≤ A * (h ^ 4)⁻¹ * (C * M * h ^ 4 * S) := by gcongr
    _ = C * M * A * S := by field_simp

namespace ComparisonScales

/-- The patch sum of Supplement `lem:young-constants` indexed by base points, with at most
`A L^{4(n - j)}` points of order `j`; the bound is proportional to `A`. The map `loc`
assigns a cube to each point and need not be injective. Core `eq:domain-sum` applies once per
point, as in `lem:finer-sum`. The point count and the alternative for each reading are assumed
here (expected from `lem:young-constants`, Core `prop:finer-second-order` and
`eq:fixed-second-disc`). In a cube of side `M a_n`, the points of spacing `a_j` number
`M⁴ L^{4(n - j)}`, so there `A = M⁴`. -/
theorem exists_sum_patch_second_le_of_map_of_card_le {L κ c₀ c₁ : ℝ} (hL : 1 < L)
    (hκ : kappaC ≤ κ / 2) (hc₁ : 0 < c₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) (n : ℕ) {θ A : ℝ} {E : ℕ → ℝ},
      θ ≤ 1 / 4 → 0 ≤ A → (∀ j ≤ n, 0 ≤ E j) →
      ∀ {ι : ℕ → Type*} (s : ℕ → ∀ j, Finset (ι j)) (loc : ∀ j, ι j → (g j).Idx)
        (y : ℕ → ∀ j, ι j → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ A * L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, loc j q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X,
            y i j q X ≤
        B * A * ∑ j ∈ range (n + 1), E j := by
  have hL₀ := one_pos.trans hL
  have hκ₀ : 0 < κ := by linarith [kappaC_pos]
  have hD := PolymerGrid.D7_pos.le
  have hu₁ : Real.exp (-9 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 0 < 1 - Real.exp (-9 / 2) := sub_pos.mpr hu₁
  obtain ⟨C, hC, hpatch⟩ := exists_patch_bound (c₀ := c₀) hκ₀ hc₁
  refine ⟨(1 - Real.exp (-9 / 2))⁻¹ * (C * PolymerGrid.D7), by positivity, ?_⟩
  intro N _ g n θ A E hθ hA hE ι s loc y hcard hy
  have hE' : ∀ j ∈ range (n + 1), 0 ≤ E j := fun j hj ↦ hE j (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨T, hTE⟩ : ∃ T, T = A * ∑ j ∈ range (n + 1), E j := ⟨_, rfl⟩
  have hT : 0 ≤ T := hTE ▸ mul_nonneg hA (sum_nonneg hE')
  -- One layer: the sum over the points of each order has lost the factor `L^{4(i - j)}`.
  have hlayer : ∀ i ≤ n, ∑ j ∈ range (i + 1), ∑ q ∈ s i j,
      ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X, y i j q X ≤
        L ^ (4 * (n - i)) * (C * PolymerGrid.D7 * T) := fun i hi ↦ by
    have horder : ∀ j ∈ range (i + 1), ∑ q ∈ s i j,
        ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X, y i j q X ≤
          C * E j * (A * L ^ (4 * (n - i))) * PolymerGrid.D7 := fun j hj ↦ by
      have hji := Nat.le_of_lt_succ (mem_range.mp hj)
      have hEj := hE j (hji.trans hi)
      have hcount : A * L ^ (4 * (n - j)) =
          A * L ^ (4 * (n - i)) * ((L⁻¹ ^ (i - j)) ^ 4)⁻¹ := by
        rw [mul_assoc, inv_pow, inv_pow, inv_inv, ← pow_mul, ← pow_add]
        congr 2
        omega
      refine sum_patch_le (s i j) _ (d := fun _ X ↦ (g j).linSize X) (κ := κ)
        (h := L⁻¹ ^ (i - j)) (by positivity) hC hEj hD ((hcard i hi j hji).trans_eq hcount)
        (fun q _ ↦ (g j).sum_exp_neg_linSize_le_D7 hκ (loc j q)) fun q hq X hX ↦ ?_
      obtain ⟨hX, hqX⟩ := mem_filter.mp hX
      exact hpatch (by positivity) ((g j).linSize_nonneg X) hEj (hy i hi j hji q hq X hX hqX)
    have hsub : A * ∑ j ∈ range (i + 1), E j ≤ T := hTE ▸ mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j hj _ ↦ hE' j hj) hA
    calc
      _ ≤ ∑ j ∈ range (i + 1), C * E j * (A * L ^ (4 * (n - i))) * PolymerGrid.D7 :=
        sum_le_sum horder
      _ = L ^ (4 * (n - i)) * (C * PolymerGrid.D7 * (A * ∑ j ∈ range (i + 1), E j)) := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := by gcongr
  -- The exterior exponential absorbs the remaining volume of the layer.
  have hratio := boundary_first_ratio_le hL hθ
  have hgeom := sum_pow_lag_mul_le (n := n) (J := 0) (r := 1) (B := 0)
    (A := C * PolymerGrid.D7 * T) (f := fun _ ↦ C * PolymerGrid.D7 * T)
    (Real.exp_pos (-9 / 2)).le hu₁ le_rfl (by positivity) le_rfl fun _ _ ↦ by simp
  rw [div_one, zero_mul, add_zero, ← mul_assoc (_⁻¹)] at hgeom
  refine le_trans (sum_le_sum fun i hi ↦ ?_) (hgeom.trans_eq (by rw [hTE]; ring))
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ ≤ Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
        (L ^ (4 * (n - i)) * (C * PolymerGrid.D7 * T)) := by gcongr; exact hlayer i hin
    _ = (L ^ 4 * Real.exp (-(1 - θ) * (6 * (1 + Real.log L)))) ^ (n - i) *
        (C * PolymerGrid.D7 * T) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_comm ((n - i : ℕ) : ℝ)]
      ring
    _ ≤ _ := by gcongr

/-- The patch sum of Supplement `lem:young-constants` indexed by base points, with at most
`L^{4(n - j)}` points of order `j`: the case `A = 1` of
`exists_sum_patch_second_le_of_map_of_card_le`. The point count and the alternative for each
reading are assumed here as there. -/
theorem exists_sum_patch_second_le_of_map {L κ c₀ c₁ : ℝ} (hL : 1 < L) (hκ : kappaC ≤ κ / 2)
    (hc₁ : 0 < c₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) (n : ℕ) {θ : ℝ} {E : ℕ → ℝ},
      θ ≤ 1 / 4 → (∀ j ≤ n, 0 ≤ E j) →
      ∀ {ι : ℕ → Type*} (s : ℕ → ∀ j, Finset (ι j)) (loc : ∀ j, ι j → (g j).Idx)
        (y : ℕ → ∀ j, ι j → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, loc j q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X,
            y i j q X ≤
        B * ∑ j ∈ range (n + 1), E j := by
  refine (exists_sum_patch_second_le_of_map_of_card_le (c₀ := c₀) hL hκ hc₁).imp fun B hB ↦
    ⟨hB.1, fun g n θ E hθ hE ι s loc y hcard hy ↦ ?_⟩
  simpa only [mul_one] using
    hB.2 g n hθ zero_le_one hE s loc y (by simpa only [one_mul] using hcard) hy

/-- **The second family on small patches, summed over the layers and the orders** (Supplement, the
proof of `lem:young-constants`). The layer `i ≤ n` has at most `L^{4(n - j)}` cells of order
`j ≤ i`. The cells are cubes `q` of the grid `g j` of the domains: where the readings belong to the
base points of a cube, `y i j q X` is their sum over the cube, at a fixed factor at most `M⁴` in
`E j`; `exists_sum_patch_second_le_of_map` takes the base points themselves.
The exterior exponential of the layer absorbs `L^{4(n - i)}` and the two zeros absorb
`L^{4(i - j)}`, so that the sum is at most `B ∑_{j ≤ n} E_j`.

The cell count and the alternative for each domain are assumed here (expected from
`lem:young-constants` and Core `prop:finer-second-order`); `y` is zero at domains without a term.
The constant precedes the grids, the exponent `θ ≤ 1 / 4` and the readings. -/
theorem exists_sum_patch_second_le {L κ c₀ c₁ : ℝ} (hL : 1 < L) (hκ : kappaC ≤ κ / 2)
    (hc₁ : 0 < c₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) (n : ℕ) {θ : ℝ} {E : ℕ → ℝ},
      θ ≤ 1 / 4 → (∀ j ≤ n, 0 ≤ E j) →
      ∀ (s : ℕ → ∀ j, Finset (g j).Idx) (y : ℕ → ∀ j, (g j).Idx → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with q ∈ X,
            y i j q X ≤
        B * ∑ j ∈ range (n + 1), E j := by
  obtain ⟨B, hB, h⟩ := exists_sum_patch_second_le_of_map.{0} (c₀ := c₀) hL hκ hc₁
  refine ⟨B, hB, ?_⟩
  intro N _ g n θ E hθ hE s
  exact h g n hθ hE s (fun _ ↦ id)

/-- The three order sums for the second family in Supplement `lem:young-constants`, restricted
to orders through `n`. The first two indicators may overlap. The error from failure of the
fixed chart is counted separately. -/
theorem eventually_sum_patch_orders_le (S : ComparisonScales) {c : ℝ} (hc : 0 < c)
    (hΛ : 0 ≤ S.logPower) (D p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ n J b m : ℕ, n ≤ K → 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ V : ℝ, 0 ≤ V →
      ∑ j ∈ range (n + 1), ((if j < J then G j ^ (2 * S.aStar) else 0) +
        (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
        (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0)) ≤
        B * (1 + V) * S.comparisonRate K := by
  obtain ⟨B, hB, hsecond⟩ := S.eventually_sum_boundary_second_le hc hΛ D p
  refine ⟨B, hB, ?_⟩
  filter_upwards [hsecond] with K hsecond G gbar hG n J b m hn hJ hb hm V hV
  have hw := S.comparisonRate_nonneg K
  have hpos {j : ℕ} (hj : j ≤ K) (a : ℝ) : 0 ≤ G j ^ a := Real.rpow_nonneg (hG.pos j hj).le a
  -- Each indicator restricts the orders `j ≤ n` to one range of the boundary estimate.
  have hindicator (P : ℕ → Prop) [DecidablePred P] (t : Finset ℕ) (f : ℕ → ℝ)
      (hP : ∀ j ≤ n, P j → j ∈ t) (hf : ∀ j ∈ t, 0 ≤ f j) :
      ∑ j ∈ range (n + 1), (if P j then f j else 0) ≤ ∑ j ∈ t, f j := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦ hf j hj
    obtain ⟨hj, hPj⟩ := mem_filter.mp hj
    exact hP j (Nat.le_of_lt_succ (mem_range.mp hj)) hPj
  have hearly := hindicator (· < J) (range J) (fun j ↦ G j ^ (2 * S.aStar))
    (fun j _ hj ↦ mem_range.mpr hj) fun j hj ↦ hpos (by have := mem_range.mp hj; omega) _
  have hstrip := hindicator (· ∈ Ico (b - m) b) (Ico (b - m) b) (fun j ↦ G j ^ (2 * S.aStar))
    (fun j _ hj ↦ hj) fun j hj ↦ hpos (by have := mem_Ico.mp hj; omega) _
  have hlate := hindicator (J ≤ ·) (Icc J K) (fun j ↦ G j ^ S.aStar * (V * S.comparisonRate K))
    (fun j hj hJj ↦ mem_Icc.mpr ⟨hJj, hj.trans hn⟩)
    fun j hj ↦ mul_nonneg (hpos (mem_Icc.mp hj).2 _) (by positivity)
  -- The two sums of the operation terms are not needed here.
  have hop : 0 ≤ ∑ j ∈ range b, G j ^ (2 * S.aStar + 2) :=
    sum_nonneg fun j hj ↦ hpos (by have := mem_range.mp hj; omega) _
  have hop' : 0 ≤ ∑ j ∈ Icc b K, (G j ^ (S.aStar + 2) + G j ^ S.aStar) *
      (V * S.comparisonRate K) := sum_nonneg fun j hj ↦
    mul_nonneg (add_nonneg (hpos (mem_Icc.mp hj).2 _) (hpos (mem_Icc.mp hj).2 _)) (by positivity)
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [hsecond hG J b m hJ hb hm V hV, hearly, hstrip, hlate, hop, hop']

/-- **The second family at the boundary** (Supplement, the proof of `lem:young-constants`): with
the readings of `exists_sum_patch_second_le`, the second family costs at most `B (1 + V) w`.

The bound `E_j` of the terms of order `j` is assumed here (expected from `lem:young-constants`): a
constant times `ĝ_j^{2 a_*}` below `J` and in the strip of `m` orders below `b`, where the
individual bounds are used, and the inherited bound `ĝ_j^{a_*} V w` from `J` on. It is asked
uniformly in the layer `i`. For `J ≤ j` below the strip the source proves it for `n - i < H / 2`
only. The layers `n - i ≥ H / 2` are to be treated separately by `exists_sum_patch_second_le`,
with `y = 0` on the other layers, `θ = 1 / 4` and `E_j = ĝ_j^{2 a_*}`. The source's `θ ≤ 1 / 8`
leaves a further factor `e^{-A H / 16}`, which makes them small.

As there, the cells are cubes of the grid of the domains, and `y i j q X` is the sum of the readings
at the base points of the cube `q`, at a fixed factor at most `M⁴`. The choices of
`def:close-densities` are `J = K / 2` and `b = K - 4 H`, with `p = 1` for the strip. For the
orders from `J` to the strip the source has a further error `O(K^{-p})`, not included in this
hypothesis. `eventually_sum_patch_second_le_of_layer` includes the far layers and this error. -/
theorem eventually_sum_patch_second_le (S : ComparisonScales) {L κ c c₀ c₁ C₀ : ℝ} (hL : 1 < L)
    (hκ : kappaC ≤ κ / 2) (hc : 0 < c) (hc₁ : 0 < c₁) (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ S.logPower)
    (D p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ n J b m : ℕ, n ≤ K → 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ {θ V : ℝ} {E : ℕ → ℝ}, θ ≤ 1 / 4 → 0 ≤ V → (∀ j ≤ n, 0 ≤ E j) →
      (∀ j ≤ n, E j ≤ C₀ * ((if j < J then G j ^ (2 * S.aStar) else 0) +
        (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
        (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0))) →
      ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N)
        (s : ℕ → ∀ j, Finset (g j).Idx) (y : ℕ → ∀ j, (g j).Idx → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with q ∈ X,
            y i j q X ≤
        B * (1 + V) * S.comparisonRate K := by
  obtain ⟨B₁, hB₁, hpatch⟩ := exists_sum_patch_second_le (c₀ := c₀) hL hκ hc₁
  obtain ⟨B₂, hB₂, hsecond⟩ := S.eventually_sum_patch_orders_le hc hΛ D p
  refine ⟨B₁ * (C₀ * B₂), by positivity, ?_⟩
  filter_upwards [hsecond] with K hsecond G gbar hG n J b m hn hJ hb hm θ V E hθ hV hE hE'
    N _ g s y hcard hy
  have hEsum : ∑ j ∈ range (n + 1), E j ≤ C₀ * (B₂ * (1 + V) * S.comparisonRate K) := by
    refine (sum_le_sum fun j hj ↦ hE' j (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsecond hG n J b m hn hJ hb hm V hV) hC₀
  calc
    _ ≤ B₁ * ∑ j ∈ range (n + 1), E j := hpatch g n hθ hE s y hcard hy
    _ ≤ B₁ * (C₀ * (B₂ * (1 + V) * S.comparisonRate K)) := by gcongr
    _ = _ := by ring

end ComparisonScales

end CoreLean.WilsonLoop
