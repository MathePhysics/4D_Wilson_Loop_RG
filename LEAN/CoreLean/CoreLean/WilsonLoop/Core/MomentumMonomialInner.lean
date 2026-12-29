module

public import CoreLean.WilsonLoop.Core.MomentumMonomial
public import CoreLean.WilsonLoop.Core.MomentumRegions

/-!
# Monomials in the distances to the singular points on the inner region

Supplement `S-prop:bare-polarisation`, Step 3: "In the inner region `|ℓ| < 2|ξ|`, where
`a + a' ≤ 5|ξ|`, the bounds of Step 2 apply … for `p, q ≤ 3` with `p + q = 4` the substitution
`ℓ = |ξ|λ` gives `|ξ|² ∫ a^{-p} a'^{-q} = … ≤ C |ξ|²`".  On a region around `0` of size
comparable to `|ξ|`, the distances `d(ℓ + kξ)` to the singular points `ℓ ≡ -kξ`, `k ∈ K`, are at
most a multiple of `|ξ|`, and any two of them add up to at least `|ξ|`: at most one singular
point is close to `ℓ`.  So a monomial `∏_k d(ℓ + kξ)^{e_k}` whose singular exponents are at least
`-s` is, by scaling, at most `C |ξ|^{Σ_k e_k + s} Σ_k d(ℓ + kξ)^{-s}`: the factor of the closest
point keeps the degree `s`, and the others are comparable to `|ξ|`.  This is the inner bound of
`QuadraticInfraredSplitting`, with `|ξ|^{s + 2 - d}` for the monomials of total degree
`Σ_k e_k = 2 - d`.

The inner regular pairs `innerRegularPairs K c` (the pairs `(ℓ, ξ)` with `ξ ≠ 0`, `ℓ` in the cube
`[-c|ξ|, c|ξ|]^ι`, and `ℓ + kξ ≢ 0` modulo `2π` for `k ∈ K`) are defined in
`Core/MomentumRegions.lean`.

## Main statements

* `exists_prod_rpow_le_mul_rpow_mul_sum`: the scaling bound for positive numbers `d_k ≤ A t`, any
  two of which add up to at least `t / B`.
* `isBigO_momentumMonomial_innerRegularPairs`: a monomial with the singular exponents at least
  `-s` is `O(|ξ|^{Σ_k e_k + s} Σ_k d(ℓ + kξ)^{-s})` on the inner regular pairs near `0`;
  `isBigO_pow_mul_momentumMonomial_innerRegularPairs`: with a power `|ξ|^j` in front, it is
  `O(|ξ|^t Σ_k d(ℓ + kξ)^{-s})` for every `t ≤ j + Σ_k e_k + s`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Real Topology

namespace CoreLean.WilsonLoop

/-- **Scaling of a product of powers of numbers at one scale**: if the positive numbers `d_k`,
`k ∈ K`, are at most `A t`, and any two of them add up to at least `t / B`, then at most one of
them is smaller than `t / (2B)`, and `∏_k d_k^{e_k} ≤ C t^{Σ_k e_k + s} Σ_k d_k^{-s}` as soon as
every exponent `e_k` is at least `-s`, with `C` depending on `A`, `B`, `e` and `s` only. -/
theorem exists_prod_rpow_le_mul_rpow_mul_sum {β : Type*} {K : Finset β} (hK : K.Nonempty)
    {e : β → ℝ} {s : ℝ} (he : ∀ k ∈ K, -s ≤ e k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C, ∀ t > 0, ∀ d : β → ℝ, (∀ k ∈ K, 0 < d k) → (∀ k ∈ K, d k ≤ A * t) →
      (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → t ≤ B * (d k + d k')) →
        ∏ k ∈ K, d k ^ e k ≤ C * (t ^ (∑ k ∈ K, e k + s) * ∑ k ∈ K, d k ^ (-s)) := by
  classical
  set M : β → ℝ := fun k ↦ max 1 (max (max ((2 * B) ^ (-e k)) (A ^ e k)) (A ^ (e k + s)))
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ zero_le_one.trans (le_max_left _ _)
  refine ⟨∏ k ∈ K, M k, fun t ht d hd hdA hdB ↦ ?_⟩
  obtain ⟨k₀, hk₀, hmin⟩ := K.exists_min_image d hK
  have hd₀ := hd k₀ hk₀
  -- the factors off the closest point are comparable to `t`
  have hfar : ∀ k ∈ K.erase k₀, d k ^ e k ≤ M k * t ^ e k := by
    intro k hk
    obtain ⟨hkk₀, hkK⟩ := Finset.mem_erase.1 hk
    have hlow : t / (2 * B) ≤ d k := by
      have h₁ := hdB k hkK k₀ hk₀ hkk₀
      have h₂ := hmin k hkK
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h := Real.rpow_le_max_of_mem_Icc (by positivity) ⟨hlow, hdA k hkK⟩ (e k)
    rw [Real.div_rpow ht.le (by positivity), Real.mul_rpow hA.le ht.le, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), mul_comm] at h
    refine h.trans (max_le (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _))
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)))
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  -- the factor of the closest point keeps the degree `s`
  have hnear : d k₀ ^ e k₀ ≤ M k₀ * t ^ (e k₀ + s) * d k₀ ^ (-s) := by
    rw [show e k₀ = (e k₀ + s) + -s by ring, Real.rpow_add hd₀, add_neg_cancel_right]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd₀.le _)
    calc d k₀ ^ (e k₀ + s) ≤ (A * t) ^ (e k₀ + s) :=
          Real.rpow_le_rpow hd₀.le (hdA k₀ hk₀) (by linarith [he k₀ hk₀])
      _ = A ^ (e k₀ + s) * t ^ (e k₀ + s) := Real.mul_rpow hA.le ht.le
      _ ≤ M k₀ * t ^ (e k₀ + s) := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg ht.le _)
  have hprod : ∏ k ∈ K.erase k₀, d k ^ e k ≤
      (∏ k ∈ K.erase k₀, M k) * t ^ (∑ k ∈ K.erase k₀, e k) := by
    rw [Real.rpow_sum_of_pos ht, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun k hk ↦ Real.rpow_nonneg (hd k (Finset.mem_of_mem_erase hk)).le _) hfar
  rw [← Finset.mul_prod_erase K _ hk₀, ← Finset.mul_prod_erase K M hk₀,
    ← Finset.add_sum_erase K e hk₀]
  have hsum : d k₀ ^ (-s) ≤ ∑ k ∈ K, d k ^ (-s) :=
    Finset.single_le_sum (fun k hk ↦ Real.rpow_nonneg (hd k hk).le _) hk₀
  have ht' : t ^ (e k₀ + ∑ k ∈ K.erase k₀, e k + s) =
      t ^ (e k₀ + s) * t ^ (∑ k ∈ K.erase k₀, e k) := by
    rw [← Real.rpow_add ht]
    ring_nf
  calc d k₀ ^ e k₀ * ∏ k ∈ K.erase k₀, d k ^ e k
      ≤ (M k₀ * t ^ (e k₀ + s) * d k₀ ^ (-s)) *
          ((∏ k ∈ K.erase k₀, M k) * t ^ (∑ k ∈ K.erase k₀, e k)) :=
        mul_le_mul hnear hprod (Finset.prod_nonneg fun k hk ↦
          Real.rpow_nonneg (hd k (Finset.mem_of_mem_erase hk)).le _) (by positivity)
    _ = M k₀ * (∏ k ∈ K.erase k₀, M k) *
          (t ^ (e k₀ + ∑ k ∈ K.erase k₀, e k + s) * d k₀ ^ (-s)) := by
        rw [ht']
        ring
    _ ≤ _ := by gcongr

variable {ι : Type*} [Fintype ι] {K : Finset ℤ}

/-- **A monomial on the inner regular pairs** (Supplement `S-prop:bare-polarisation`, Step 3: "the
substitution `ℓ = |ξ|λ`"): near `0`, a monomial `∏_{k ∈ K} d(ℓ + kξ)^{e_k}` whose exponents are
at least `-s` is `O(|ξ|^{Σ_k e_k + s} Σ_k d(ℓ + kξ)^{-s})` on the pairs `ξ ≠ 0`,
`ℓ ∈ [-c|ξ|, c|ξ|]^ι` off the singular points: the distances are at most `(c √|ι| + |k|) |ξ|`, and
any two of them add up to at least `d((k - k')ξ) = |k - k'| |ξ| ≥ |ξ|` for small `ξ`
(`exists_prod_rpow_le_mul_rpow_mul_sum`). -/
theorem isBigO_momentumMonomial_innerRegularPairs (hK : K.Nonempty) {e : ℤ → ℝ} {s : ℝ}
    (he : ∀ k ∈ K, -s ≤ e k) (c : ℝ) :
    momentumMonomial K e =O[𝓝[innerRegularPairs (ι := ι) K c] 0]
      fun x ↦ ‖x.2‖ ^ (∑ k ∈ K, e k + s) * ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  set R : ℝ := ∑ k ∈ K, |(k : ℝ)|
  have hR : ∀ k ∈ K, |(k : ℝ)| ≤ R := fun k hk ↦
    Finset.single_le_sum (f := fun k : ℤ ↦ |(k : ℝ)|) (fun _ _ ↦ abs_nonneg _) hk
  have hR₀ : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set A : ℝ := |c| * √(Fintype.card ι) + R + 1
  have hA : 0 < A := by positivity
  obtain ⟨C, hC⟩ := exists_prod_rpow_le_mul_rpow_mul_sum hK he hA one_pos
  -- near `0`, the multiples `(k - k') ξ` lie in the Brillouin zone
  have hsmall : ∀ᶠ x in 𝓝[innerRegularPairs (ι := ι) K c] 0, ‖x.2‖ * (2 * R + 1) ≤ π := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have hc : Continuous fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖x.2‖ * (2 * R + 1) := (continuous_norm.comp continuous_snd).mul continuous_const
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using Real.pi_pos)).mono
      fun _ h ↦ h.le
  refine IsBigO.of_bound C ((eventually_mem_nhdsWithin.and hsmall).mono fun x ⟨hx, hxπ⟩ ↦ ?_)
  obtain ⟨hξ, hreg, -⟩ := mem_innerRegularPairs.1 hx
  have hξ₀ : 0 < ‖x.2‖ := norm_pos_iff.2 hξ
  have hℓ := norm_fst_le_of_mem_innerRegularPairs hx
  have hle : ∀ k ∈ K, momentumDist (x.1 + k • x.2) ≤ A * ‖x.2‖ := by
    intro k hk
    calc momentumDist (x.1 + k • x.2) ≤ ‖x.1 + k • x.2‖ := momentumDist_le_norm _
      _ ≤ ‖x.1‖ + |(k : ℝ)| * ‖x.2‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * √(Fintype.card ι) * ‖x.2‖ + R * ‖x.2‖ := by gcongr; exact hR k hk
      _ ≤ A * ‖x.2‖ := by nlinarith
  have hsep : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' →
      ‖x.2‖ ≤ 1 * (momentumDist (x.1 + k • x.2) + momentumDist (x.1 + k' • x.2)) := by
    intro k hk k' hk' hkk'
    have hkk : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs (sub_ne_zero.2 hkk')
    have hnorm : ‖(k - k') • x.2‖ = |((k - k' : ℤ) : ℝ)| * ‖x.2‖ := by
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    have hcube' : (k - k') • x.2 ∈ EuclideanSpace.cube ι π := by
      refine EuclideanSpace.mem_cube_of_norm_le ?_
      rw [hnorm]
      have : |((k - k' : ℤ) : ℝ)| ≤ 2 * R + 1 := by
        push_cast
        linarith [abs_sub (k : ℝ) k', hR k hk, hR k' hk']
      nlinarith
    have h := momentumDist_add_le (x.1 + k • x.2) (-(x.1 + k' • x.2))
    rw [momentumDist_neg, show x.1 + k • x.2 + -(x.1 + k' • x.2) = (k - k') • x.2 by
      rw [sub_smul]; abel, momentumDist_of_mem_cube hcube', hnorm] at h
    nlinarith
  have hmain := hC ‖x.2‖ hξ₀ (fun k ↦ momentumDist (x.1 + k • x.2)) hreg hle hsep
  rw [Real.norm_of_nonneg (momentumMonomial_nonneg _ _), Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg hξ₀.le _) (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (momentumDist_nonneg _) _))]
  exact hmain

/-- **A weighted monomial on the inner regular pairs**: near `0`,
`|ξ|^j ∏_{k ∈ K} d(ℓ + kξ)^{e_k}`, with the exponents at least `-s`, is
`O(|ξ|^t Σ_k d(ℓ + kξ)^{-s})` on the inner regular pairs for every `t ≤ j + Σ_k e_k + s`
(`isBigO_momentumMonomial_innerRegularPairs`), as `|ξ| ≤ 1` near `0`. -/
theorem isBigO_pow_mul_momentumMonomial_innerRegularPairs (hK : K.Nonempty) {e : ℤ → ℝ} {s : ℝ}
    (he : ∀ k ∈ K, -s ≤ e k) (c : ℝ) (j : ℕ) {t : ℝ} (ht : t ≤ j + (∑ k ∈ K, e k + s)) :
    (fun x ↦ ‖x.2‖ ^ j * momentumMonomial K e x) =O[𝓝[innerRegularPairs (ι := ι) K c] 0]
      fun x ↦ ‖x.2‖ ^ t * ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  refine ((isBigO_refl (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖x.2‖ ^ j) _).mul
    (isBigO_momentumMonomial_innerRegularPairs hK he c)).trans
    (IsBigO.of_bound 1 ?_)
  have hsmall : ∀ᶠ x in 𝓝[innerRegularPairs (ι := ι) K c] 0, ‖x.2‖ ≤ 1 := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by simp)).mono fun _ h ↦ h.le
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with x hx hx₁
  have hξ₀ : 0 < ‖x.2‖ := norm_pos_iff.2 (mem_innerRegularPairs.1 hx).1
  have hsum : 0 ≤ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hξ₀.le _) hsum)),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hξ₀.le _) hsum),
    ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hξ₀]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hξ₀ hx₁ ht) hsum

end CoreLean.WilsonLoop
