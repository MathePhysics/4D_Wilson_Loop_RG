module

public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.Core.MomentumDist

/-!
# The inner and the outer region of the pairs of momenta

Supplement `S-prop:bare-polarisation`, Step 3 splits the pairs `(ℓ, ξ)` of a loop momentum `ℓ` in
the Brillouin zone and an external momentum `ξ` into "the inner region `|ℓ| < 2|ξ|`" and "the
outer region `|ℓ| ≥ 2|ξ|`".  On the inner region `ℓ = O(|ξ|)` and the integrand is bounded after
the substitution `ℓ = |ξ|λ`; on the outer region the distances `d(ℓ + kξ)`, `|k| ≤ 1`, to the
singular points are all comparable to `|ℓ|`, "`a' ≥ a/2`".

## Main definitions

* `innerRegularPairs K c`: the pairs `(ℓ, ξ)` with `ξ ≠ 0`, `ℓ` in the cube `[-c|ξ|, c|ξ|]^ι`, and
  `ℓ + kξ ≢ 0` modulo `2π` for `k ∈ K`.
* `outerPairs c`: the pairs `(ℓ, ξ)` with `ℓ` in the Brillouin zone `[-π, π]^ι` and `c |ξ| < |ℓ|`.

## Main statements

* `norm_fst_le_of_mem_innerRegularPairs`, `isBigO_fst_innerRegularPairs`: `ℓ = O(|ξ|)` on the
  inner regular pairs.
* `momentumDist_add_zsmul_pos_of_mem_outerPairs`, `momentumDist_pos_of_mem_outerPairs`: for
  `c ≥ 1`, the outer pairs are regular: `d(ℓ + kξ) > 0` for `|k| ≤ 1`.
* `isBigO_fst_outerPairs`, `eventually_fst_ne_zero_outerPairs`,
  `eventually_norm_fst_ne_zero_outerPairs`, `isBigO_snd_outerPairs`: on the outer pairs `ℓ` is
  bounded and does not vanish, and `ξ = O(ℓ)` for `c ≥ 1`.
* `isBigO_norm_fst_momentumDist_outerPairs`: for `c > 1` and `|k| ≤ 1`, `|ℓ| = O(d(ℓ + kξ))`.

## References

* Supplement `S-prop:bare-polarisation` (Step 3).
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Real Topology

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-! ### The inner region -/

section InnerRegularPairs

variable {K : Finset ℤ}

/-- **The inner regular pairs** (Supplement `S-prop:bare-polarisation`, Step 3, "the inner region
`|ℓ| < 2|ξ|`"): the pairs `(ℓ, ξ)` with `ξ ≠ 0` and `ℓ + kξ ≢ 0` modulo `2π` for `k ∈ K`
(`regularPairs`), and `ℓ` in the cube `[-c|ξ|, c|ξ|]^ι`, of size comparable to `|ξ|`.  The inner
region of `QuadraticInfraredSplitting` is the cube with `c = 2`. -/
def innerRegularPairs (K : Finset ℤ) (c : ℝ) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  regularPairs K {0}ᶜ ∩ {x | x.1 ∈ EuclideanSpace.cube ι (c * ‖x.2‖)}

@[simp]
theorem mem_innerRegularPairs {c : ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ innerRegularPairs K c ↔ x.2 ≠ 0 ∧ (∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)) ∧
      x.1 ∈ EuclideanSpace.cube ι (c * ‖x.2‖) := by
  simp [innerRegularPairs, regularPairs, and_assoc]

/-- On the inner regular pairs, the pairs are off the singular points. -/
theorem eventually_momentumDist_pos_innerRegularPairs (c : ℝ) :
    ∀ᶠ x in 𝓝[innerRegularPairs (ι := ι) K c] 0, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2) :=
  eventually_nhdsWithin_of_forall fun _ hx ↦ (mem_innerRegularPairs.1 hx).2.1

/-- On the inner regular pairs, `|ℓ| ≤ |c| √|ι| |ξ|`: the cube `[-c|ξ|, c|ξ|]^ι` lies in the ball
of radius `|c| |ξ| √|ι|` (`EuclideanSpace.cube_subset_closedBall`). -/
theorem norm_fst_le_of_mem_innerRegularPairs {c : ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ innerRegularPairs K c) : ‖x.1‖ ≤ |c| * √(Fintype.card ι) * ‖x.2‖ := by
  have h := mem_closedBall_zero_iff.1
    (EuclideanSpace.cube_subset_closedBall (mem_innerRegularPairs.1 hx).2.2)
  calc ‖x.1‖ ≤ c * ‖x.2‖ * √(Fintype.card ι) := h
    _ ≤ |c| * ‖x.2‖ * √(Fintype.card ι) := by gcongr; exact le_abs_self c
    _ = _ := by ring

/-- On the inner regular pairs, `ℓ = O(|ξ|)`. -/
theorem isBigO_fst_innerRegularPairs (c : ℝ) :
    (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      =O[𝓟 (innerRegularPairs K c)] fun x ↦ ‖x.2‖ :=
  IsBigO.of_bound _ <| eventually_principal.2 fun _ hx ↦ by
    simpa only [norm_norm] using norm_fst_le_of_mem_innerRegularPairs hx

end InnerRegularPairs

/-! ### The outer region -/

section OuterPairs

variable {c : ℝ}

/-- **The outer region** (Supplement `S-prop:bare-polarisation`, Step 3, "the outer region
`|ℓ| ≥ 2|ξ|`"): the pairs `(ℓ, ξ)` with `ℓ` in the Brillouin zone `[-π, π]^ι` and `c |ξ| < |ℓ|`. -/
def outerPairs (c : ℝ) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | x.1 ∈ EuclideanSpace.cube ι π ∧ c * ‖x.2‖ < ‖x.1‖}

@[simp]
theorem mem_outerPairs {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ outerPairs c ↔ x.1 ∈ EuclideanSpace.cube ι π ∧ c * ‖x.2‖ < ‖x.1‖ :=
  Iff.rfl

/-- **The outer pairs are regular**: for `c ≥ 1` and `|k| ≤ 1`,
`d(ℓ + kξ) ≥ |ℓ| - |ξ| > 0`, as `d(ℓ) = |ℓ|` on the Brillouin zone. -/
theorem momentumDist_add_zsmul_pos_of_mem_outerPairs (hc : 1 ≤ c)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ outerPairs c) {k : ℤ}
    (hk : |k| ≤ 1) : 0 < momentumDist (x.1 + k • x.2) := by
  have hk' : ‖k • x.2‖ ≤ ‖x.2‖ := by
    rw [norm_zsmul ℝ]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact_mod_cast hk)
  have h := momentumDist_sub_norm_le x.1 (k • x.2)
  rw [momentumDist_of_mem_cube hx.1] at h
  nlinarith [hx.2, norm_nonneg x.2]

/-- On the outer pairs, `c ≥ 1`, the momenta `ℓ`, `ℓ + ξ` and `ℓ - ξ` are regular
(`momentumDist_add_zsmul_pos_of_mem_outerPairs`). -/
theorem momentumDist_pos_of_mem_outerPairs (hc : 1 ≤ c)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ outerPairs c) :
    0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist (x.1 - x.2) := by
  have h := fun (k : ℤ) (hk : |k| ≤ 1) ↦ momentumDist_add_zsmul_pos_of_mem_outerPairs hc hx hk
  refine ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num), ?_⟩
  simpa [← sub_eq_add_neg] using h (-1) (by norm_num)

/-- On the outer pairs the loop momentum is bounded: it lies in the Brillouin zone. -/
theorem isBigO_fst_outerPairs (c : ℝ) :
    (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      =O[𝓟 (outerPairs c)] fun _ ↦ (1 : ℝ) :=
  IsBigO.of_bound (π * √(Fintype.card ι)) <| eventually_principal.2 fun x hx ↦ by
    rw [norm_one, mul_one, ← momentumDist_of_mem_cube hx.1]
    exact momentumDist_le x.1

/-- On the outer pairs, `c ≥ 0`, the loop momentum does not vanish. -/
theorem eventually_fst_ne_zero_outerPairs (hc : 0 ≤ c) :
    ∀ᶠ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι in 𝓟 (outerPairs c), x.1 ≠ 0 :=
  eventually_principal.2 fun x hx h ↦ by
    have := hx.2
    rw [h, norm_zero] at this
    exact this.not_ge (mul_nonneg hc (norm_nonneg _))

/-- On the outer pairs, `c ≥ 0`, the norm of the loop momentum does not vanish. -/
theorem eventually_norm_fst_ne_zero_outerPairs (hc : 0 ≤ c) :
    ∀ᶠ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι in 𝓟 (outerPairs c), ‖x.1‖ ≠ 0 :=
  (eventually_fst_ne_zero_outerPairs hc).mono fun _ h ↦ norm_ne_zero_iff.2 h

/-- On the outer pairs, `c ≥ 1`, the external momentum is at most the loop momentum. -/
theorem isBigO_snd_outerPairs (hc : 1 ≤ c) :
    (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      =O[𝓟 (outerPairs c)] Prod.fst :=
  IsBigO.of_bound 1 <| eventually_principal.2 fun x hx ↦ by
    nlinarith [hx.2, norm_nonneg x.2]

/-- **On the outer pairs the distances are comparable to `|ℓ|`** (Supplement
`S-prop:bare-polarisation`, Step 3: "In the outer region `a' ≥ a/2`"): for `c > 1` and `|k| ≤ 1`,
`|ℓ| ≤ (1 - c⁻¹)⁻¹ d(ℓ + kξ)`. -/
theorem isBigO_norm_fst_momentumDist_outerPairs (hc : 1 < c) {k : ℤ} (hk : |k| ≤ 1) :
    (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖x.1‖) =O[𝓟 (outerPairs c)]
      fun x ↦ momentumDist (x.1 + k • x.2) := by
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hc' : 0 < 1 - c⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hc)
  refine IsBigO.of_bound (1 - c⁻¹)⁻¹ <| eventually_principal.2 fun x hx ↦ ?_
  have hk' : ‖k • x.2‖ ≤ ‖x.2‖ := by
    rw [norm_zsmul ℝ]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact_mod_cast hk)
  have h := momentumDist_sub_norm_le x.1 (k • x.2)
  rw [momentumDist_of_mem_cube hx.1] at h
  have hξ : ‖x.2‖ ≤ c⁻¹ * ‖x.1‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]
    exact hx.2.le
  rw [norm_norm, Real.norm_of_nonneg (momentumDist_nonneg _), inv_mul_eq_div, le_div_iff₀ hc']
  nlinarith

end OuterPairs

end CoreLean.WilsonLoop
