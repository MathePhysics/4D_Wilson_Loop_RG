module

public import CoreLean.CollarGeometry
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial

/-!
# The spacings, the units and the weighted distance of a localised sequence

`lem:collar-geometry` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), for the setting of
the estimates for the minimisers of localised sequences (`LocalisedSetting`): the given sequence of
domains with the units `a(x)`, and the localised one with the spacings `b(x) ≤ a(x)`, the
determining set `𝐁'` and the weighted distance `d'`.  The number `δ` is the rate `δ_⋆` of
`def:minimal-sequence`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.weightedSum`: `𝖲_κ[s](y) = ∑_{y' ∈ 𝐁} e^{-κδd(y, y')} s(y')`
  (`eq:weighted-sum`).
* `CoreLean.WilsonLoop.polyExpSup`: `sup_{s ≥ 0} (1 + s)^p e^{-εs}`.
* `CoreLean.WilsonLoop.collarSum`: the number `N_⋆`.
* `CoreLean.WilsonLoop.collarConst`: the number `C_γ = L e^δ + 4`.
* `CoreLean.WilsonLoop.LocalisedSetting.pathBound`: `r(d) = C_γ b(x) (1 + d) e^{δd/8}`
  (`eq:path-length`).

## Main statements

* `LocalisedSetting.spacingAt_le_mul_exp`, `LocalisedSetting.unitAt_le_mul_exp`:
  `lem:collar-geometry`(i).
* `DomainSeq.sum_one_add_siteDist_pow_mul_exp_le` and `DomainSeq.weightedSum_weightedSum_le`:
  `lem:collar-geometry`(ii), the bound of the sum and `eq:sum-composition`.
* `LocalisedSetting.spacing_zero_mul_d1_le_pathBound`: `|z - x|₁ ≤ r(d)`, the consequence of
  `lem:collar-geometry`(iii) which (iv) uses.
* `LocalisedSetting.exp_neg_siteDist_le`: `lem:collar-geometry`(iv).

## Implementation notes

* The Core takes the sites in `Y'^+`; the statements here hold for all sites.
* The conditions on the numbers are the second and the third one of `eq:layer-condition`, for the
  separation `R'` and the block size `L^{e'}` of the localised sequence in the place of `27` and
  `M_c`.  The bound of the units has the second one for `R` and `L^e` of the given sequence, whose
  block size is at least `M_c` and whose separation is at least `27` in the Core.
* `|z - x|₁ ≤ r(d)` does not need the path of bonds of (iii): it follows from the Lipschitz paths of
  the weighted distance (`DomainSeq.spacing_zero_mul_d1_le`).  The path of bonds is in
  `Core/WeightedDistancePaths.lean`.

## References

* Core, `lem:collar-geometry`, `eq:weighted-sum`, `eq:sum-composition`, `eq:path-length`,
  `eq:layer-condition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The numbers -/

/-- **`sup_{s ≥ 0} (1 + s)^p e^{-εs}`**, a finite number for `ε > 0`
(`one_add_pow_mul_exp_le_polyExpSup`). -/
def polyExpSup (p : ℕ) (ε : ℝ) : ℝ :=
  ⨆ s : Set.Ici (0 : ℝ), (1 + (s : ℝ)) ^ p * Real.exp (-(ε * s))

/-- `(1 + s)^p e^{-εs}` is bounded on `s ≥ 0` for `ε > 0`. -/
theorem bddAbove_one_add_pow_mul_exp (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦ (1 + (s : ℝ)) ^ p * Real.exp (-(ε * s))) := by
  refine ⟨p.factorial / ε ^ p * Real.exp ε, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact Real.one_add_pow_mul_exp_neg_le p hε s.2

/-- `(1 + s)^p e^{-εs} ≤ sup_{s ≥ 0} (1 + s)^p e^{-εs}`. -/
theorem one_add_pow_mul_exp_le_polyExpSup (p : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    (1 + s) ^ p * Real.exp (-(ε * s)) ≤ polyExpSup p ε :=
  le_ciSup (bddAbove_one_add_pow_mul_exp p hε) (⟨s, hs⟩ : Set.Ici (0 : ℝ))

/-- `1 ≤ sup_{s ≥ 0} (1 + s)^p e^{-εs}`, the value at `s = 0`. -/
theorem one_le_polyExpSup (p : ℕ) {ε : ℝ} (hε : 0 < ε) : 1 ≤ polyExpSup p ε := by
  simpa using one_add_pow_mul_exp_le_polyExpSup p hε le_rfl

/-- **The number `N_⋆ = c₁(½, ⅛δ) sup_{s ≥ 0} (1 + s)⁸ e^{-δs/16}`** of `lem:collar-geometry`, with
the number `c₁` of `lem:summation` (`summationC1`). -/
def collarSum (L : ℕ) (δ : ℝ) : ℝ :=
  summationC1 L (1 / 2) (δ / 8) * polyExpSup 8 (δ / 16)

/-- **The number `C_γ = L e^δ + 4`** of `lem:collar-geometry`. -/
def collarConst (L : ℕ) (δ : ℝ) : ℝ := L * Real.exp δ + 4

/-- `L ≤ C_γ` for `δ ≥ 0`. -/
theorem le_collarConst (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (L : ℝ) ≤ collarConst L δ := by
  have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) L) (Real.one_le_exp hδ)
  rw [collarConst]
  linarith

/-! ### The weighted sums of a sequence of domains -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **`∑_{y' ∈ 𝐁} (1 + d(y, y'))^p e^{-ε d(y, y')} ≤ c₁(½, ε) sup_{s ≥ 0} (1 + s)^p e^{-εs/2}`** for
`y ∈ 𝐁` and `r₁(½, ε) ≤ R L^e` (Core, `lem:collar-geometry`(ii), there with `p = 8` and `ε = ⅛δ_⋆`,
where the right side is `N_⋆`, `collarSum`). -/
theorem sum_one_add_siteDist_pow_mul_exp_le (p : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hr : summationR1 S.L (1 / 2) ε ≤ R * (S.L : ℝ) ^ e) {y : Site S.size}
    (hy : y ∈ SmallFieldBlocks.detB D.toDomSeq) :
    ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq,
        (1 + D.siteDist y y') ^ p * Real.exp (-(ε * D.siteDist y y')) ≤
      summationC1 S.L (1 / 2) ε * polyExpSup p (ε / 2) := by
  have hsup := zero_le_one.trans (one_le_polyExpSup p (half_pos hε))
  calc ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq,
        (1 + D.siteDist y y') ^ p * Real.exp (-(ε * D.siteDist y y'))
      ≤ ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq,
          Real.exp (-(1 / 2 * ε * D.siteDist y y')) * polyExpSup p (ε / 2) := by
        refine sum_le_sum fun y' _ ↦ ?_
        have h := one_add_pow_mul_exp_le_polyExpSup p (half_pos hε) (D.siteDist_nonneg y y')
        calc (1 + D.siteDist y y') ^ p * Real.exp (-(ε * D.siteDist y y'))
            = Real.exp (-(1 / 2 * ε * D.siteDist y y')) *
                ((1 + D.siteDist y y') ^ p * Real.exp (-(ε / 2 * D.siteDist y y'))) := by
              rw [mul_left_comm, ← Real.exp_add]
              ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = (∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq,
          Real.exp (-(1 / 2 * ε * D.siteDist y y'))) * polyExpSup p (ε / 2) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_exp_siteDist_le (by norm_num) hε hr hy) hsup

variable (D) in
/-- **The weighted sum `𝖲_κ[s](y) = ∑_{y' ∈ 𝐁} e^{-κδ d(y, y')} s(y')`** of a function `s` on the
determining set `𝐁` of a sequence of domains (Core, `eq:weighted-sum`), with the rate `δ`, the
number `δ_⋆` of `def:minimal-sequence` in the text. -/
def weightedSum (δ κ : ℝ) (s : Site S.size → ℝ) (y : Site S.size) : ℝ :=
  ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, Real.exp (-(κ * δ * D.siteDist y y')) * s y'

variable {δ κ κ' : ℝ} {s t : Site S.size → ℝ}

/-- `𝖲_κ[s] ≥ 0` for a nonnegative `s`. -/
theorem weightedSum_nonneg (hs : ∀ y ∈ SmallFieldBlocks.detB D.toDomSeq, 0 ≤ s y)
    (y : Site S.size) : 0 ≤ D.weightedSum δ κ s y :=
  sum_nonneg fun y' hy' ↦ mul_nonneg (Real.exp_pos _).le (hs y' hy')

/-- `𝖲_κ[s]` increases in `s`. -/
theorem weightedSum_mono (h : ∀ y ∈ SmallFieldBlocks.detB D.toDomSeq, s y ≤ t y)
    (y : Site S.size) : D.weightedSum δ κ s y ≤ D.weightedSum δ κ t y :=
  sum_le_sum fun y' hy' ↦ mul_le_mul_of_nonneg_left (h y' hy') (Real.exp_pos _).le

/-- **The composition of two weighted sums** (Core, `eq:sum-composition` of
`lem:collar-geometry`(ii)): for `y ∈ 𝐁`, `κ ≥ ⅛(m + 1)`, `κ' > 0`,
`κ'' = min{κ - ⅛(m + 1), κ'}` and a nonnegative `s`,
`𝖲_κ[b^m 𝖲_κ'[s]](y) ≤ L^m N_⋆ b(y)^m 𝖲_κ''[s](y)`, `b` the spacing of the sequence.  The Core has
`m ≤ 2`; the proof is the same for every `m`. -/
theorem weightedSum_weightedSum_le (hδ : 0 < δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hr : summationR1 S.L (1 / 2) (δ / 8) ≤ R * (S.L : ℝ) ^ e) (m : ℕ)
    (hκ : ((m : ℝ) + 1) / 8 ≤ κ) (hκ' : 0 < κ')
    (hs : ∀ y ∈ SmallFieldBlocks.detB D.toDomSeq, 0 ≤ s y) {y : Site S.size}
    (hy : y ∈ SmallFieldBlocks.detB D.toDomSeq) :
    D.weightedSum δ κ (fun y' ↦ D.spacingAt y' ^ m * D.weightedSum δ κ' s y') y ≤
      (S.L : ℝ) ^ m * collarSum S.L δ * D.spacingAt y ^ m *
        D.weightedSum δ (min (κ - ((m : ℝ) + 1) / 8) κ') s y := by
  set κ'' := min (κ - ((m : ℝ) + 1) / 8) κ' with hκ''
  have hb := (D.spacingAt_pos y).le
  -- the sum over `y'` for a fixed last point `y''`
  have hterm : ∀ y' y'' : Site S.size,
      Real.exp (-(κ * δ * D.siteDist y y')) *
          (D.spacingAt y' ^ m * Real.exp (-(κ' * δ * D.siteDist y' y''))) ≤
        (S.L : ℝ) ^ m * D.spacingAt y ^ m * Real.exp (-(κ'' * δ * D.siteDist y y'')) *
          Real.exp (-(δ / 8 * D.siteDist y y')) := fun y' y'' ↦ by
    have h₁ := pow_le_pow_left₀ (D.spacingAt_pos y').le
      (spacingAt_le_mul_exp (D := D) (ε := δ / 8) (by linarith) y y') m
    have h₂ := mul_le_mul_of_nonneg_left (CollarGeometry.exponent_split hκ hκ'
      (D.siteDist_nonneg y y') (D.siteDist_nonneg y' y'') (D.siteDist_triangle y y' y'')) hδ.le
    rw [← hκ''] at h₂
    calc Real.exp (-(κ * δ * D.siteDist y y')) *
          (D.spacingAt y' ^ m * Real.exp (-(κ' * δ * D.siteDist y' y'')))
        ≤ Real.exp (-(κ * δ * D.siteDist y y')) *
          ((S.L * Real.exp (δ / 8 * D.siteDist y y') * D.spacingAt y) ^ m *
            Real.exp (-(κ' * δ * D.siteDist y' y''))) := by gcongr
      _ = (S.L : ℝ) ^ m * D.spacingAt y ^ m * Real.exp (-(κ * δ * D.siteDist y y') +
            m * (δ / 8 * D.siteDist y y') + -(κ' * δ * D.siteDist y' y'')) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
          ring
      _ ≤ (S.L : ℝ) ^ m * D.spacingAt y ^ m * Real.exp (-(κ'' * δ * D.siteDist y y'') +
            -(δ / 8 * D.siteDist y y')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  -- `N_⋆` bounds the sum of `e^{-⅛δd}`
  have hN : ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, Real.exp (-(δ / 8 * D.siteDist y y')) ≤
      collarSum S.L δ := by
    have h := sum_one_add_siteDist_pow_mul_exp_le (D := D) 8 (by positivity : 0 < δ / 8) hr hy
    rw [show δ / 8 / 2 = δ / 16 by ring] at h
    refine (sum_le_sum fun y' _ ↦ le_mul_of_one_le_left (Real.exp_pos _).le
      (one_le_pow₀ ?_)).trans h
    linarith [D.siteDist_nonneg y y']
  simp only [weightedSum, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y'' hy'' ↦ ?_
  calc ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, Real.exp (-(κ * δ * D.siteDist y y')) *
        (D.spacingAt y' ^ m * (Real.exp (-(κ' * δ * D.siteDist y' y'')) * s y''))
      = (∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, Real.exp (-(κ * δ * D.siteDist y y')) *
          (D.spacingAt y' ^ m * Real.exp (-(κ' * δ * D.siteDist y' y'')))) * s y'' := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, (S.L : ℝ) ^ m * D.spacingAt y ^ m *
          Real.exp (-(κ'' * δ * D.siteDist y y'')) *
            Real.exp (-(δ / 8 * D.siteDist y y'))) * s y'' :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun y' _ ↦ hterm y' y'') (hs y'' hy'')
    _ ≤ (S.L : ℝ) ^ m * D.spacingAt y ^ m * Real.exp (-(κ'' * δ * D.siteDist y y'')) *
          collarSum S.L δ * s y'' := by
        rw [← mul_sum]
        have := hs y'' hy''
        gcongr
    _ = _ := by ring

end DomainSeq

/-! ### The lemma in the setting of the localised sequences -/

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ}

/-- **`b(z) ≤ L e^{⅛δ d'(x, z)} b(x)`** (Core, `lem:collar-geometry`(i)), under the second condition
of `eq:layer-condition`, `8 log L ≤ δ R' L^{e'}`. -/
theorem spacingAt_le_mul_exp (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (x z : Site S.size) :
    𝔖.D'.spacingAt z ≤ S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x z) * 𝔖.D'.spacingAt x :=
  DomainSeq.spacingAt_le_mul_exp (by linarith) x z

/-- **`a(z) ≤ L e^{⅛δ d'(x, z)} a(x)`** (Core, `lem:collar-geometry`(i)), for the units of the given
sequence and the weighted distance of the localised one, which is the larger one.  The condition
`8 log L ≤ δ R L^e` is that of `eq:layer-condition` for the separation and the block size of the
given sequence, which are at least `27` and `M_c` in the text. -/
theorem unitAt_le_mul_exp [NeZero R] (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (x z : Site S.size) :
    𝔖.D.spacingAt z ≤ S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x z) * 𝔖.D.spacingAt x := by
  have hx := (𝔖.D.spacingAt_pos x).le
  have hd := DomainSeq.siteDist_le_of_Ω_subset 𝔖.Ω_subset x z
  exact (DomainSeq.spacingAt_le_mul_exp (D := 𝔖.D) (ε := δ / 8) (by linarith) x z).trans
    (by gcongr)

variable (𝔖) in
/-- **`r(d) = C_γ b(x) (1 + d) e^{⅛δd}`** (Core, `eq:path-length`), for the site `x`. -/
def pathBound (δ : ℝ) (x : Site S.size) (d : ℝ) : ℝ :=
  collarConst S.L δ * 𝔖.D'.spacingAt x * (1 + d) * Real.exp (δ / 8 * d)

/-- **`|z - x|₁ ≤ r(d'(x, z))`** (Core, `lem:collar-geometry`(iii), "in particular"). -/
theorem spacing_zero_mul_d1_le_pathBound (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (x z : Site S.size) :
    S.spacing 0 * d1 x z ≤ 𝔖.pathBound δ x (𝔖.D'.siteDist x z) := by
  have hb := (𝔖.D'.spacingAt_pos x).le
  have hd := 𝔖.D'.siteDist_nonneg x z
  have hC := le_collarConst S.L hδ
  have hC₀ : 0 ≤ collarConst S.L δ := (Nat.cast_nonneg _).trans hC
  calc S.spacing 0 * d1 x z ≤ S.L * 𝔖.D'.spacingAt x *
        (𝔖.D'.siteDist x z * Real.exp (δ / 8 * 𝔖.D'.siteDist x z)) :=
        DomainSeq.spacing_zero_mul_d1_le (by linarith) x z
    _ ≤ collarConst S.L δ * 𝔖.D'.spacingAt x *
        ((1 + 𝔖.D'.siteDist x z) * Real.exp (δ / 8 * 𝔖.D'.siteDist x z)) := by
        gcongr
        linarith
    _ = _ := by rw [pathBound]; ring

/-- **`e^{-⅛δ d} ≤ 8 C_γ (1 + d) b(x) / a(x)`, `d = d'(x, z)`, if `|z - x|_∞ ≥ ⅛ a(x)`** (Core,
`lem:collar-geometry`(iv)): the weighted distance to the sites outside the cube of the side `¼ a(x)`
around `x` pays for the ratio of the spacing and the unit. -/
theorem exp_neg_siteDist_le (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) {x z : Site S.size}
    (hxz : 𝔖.D.spacingAt x / 8 ≤ S.spacing 0 * dinf z x) :
    Real.exp (-(δ / 8 * 𝔖.D'.siteDist x z)) ≤
      8 * collarConst S.L δ * (1 + 𝔖.D'.siteDist x z) *
        (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) := by
  have ha := 𝔖.D.spacingAt_pos x
  have h₁ : S.spacing 0 * dinf z x ≤ S.spacing 0 * d1 x z := by
    have : (dinf z x : ℝ) ≤ d1 x z := by
      rw [dinf_comm]
      exact_mod_cast dinf_le_d1 x z
    exact mul_le_mul_of_nonneg_left this (S.spacing_pos 0).le
  have h₂ := (hxz.trans h₁).trans (𝔖.spacing_zero_mul_d1_le_pathBound hδ hlog x z)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (Real.exp_pos (-(δ / 8 * 𝔖.D'.siteDist x z))).le
  rw [pathBound, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at h₃
  rw [mul_div_assoc', le_div_iff₀ ha]
  linarith

end LocalisedSetting

end WilsonLoop

end CoreLean

end
