module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.ShellComposition
import Mathlib.Tactic.FieldSimp

/-!
# Kernel bounds for the data operators of two runs

## Main definitions and statements

* `DataShell` records a symmetric shell distance and the squared lengths `r x = ℓ_{m x}²`.
* `DataShell.delta_le` estimates the three contributions to the difference of the compressed
  squares, including the weight of the transposed term.
* `DataShell.first_term_le` and `DataShell.extra_term_le` sum the two terms in the block
  inverse identity. `DataShell.data_defect_sum_le` combines them given `DataShell.KernelBounds`.

## Implementation notes

The kernels are nonnegative majorants. A common majorant can be used for several blocks
with the same estimate, by taking their maximum and extending by zero. The finite sets
`a`, `b`, `e` index the shared data, the intermediate blocks of run B and the extra data.
Here `E` and `T` bound the scalar defect and its transpose after the outer averages.
`G` bounds each single propagator with its adjacent averages or lifts. In the inverse
identity `C` bounds the first block row of run B, `A` the inverse of run A, and `Δ` and
`K` the kernels of `Δ_K` and `K₂₁`. The number `v` is the norm of the difference at `(y, y')`.

The exponential sums are numerical inputs, including any multiplicity for run B.
The width `W` can be `R₀ M₀` since `27 (β + 6) ≤ 2¹⁰` for `β ≤ 1`.

## References

* Supplement, `prop:data-operators`(iii), `eq:delta-k-core-bound`, `eq:data-defect-core`,
  `lem:shell-composition`.
-/

public section

open Real Set

namespace CoreLean.WilsonLoop

variable {X : Type*}

/-- Shell geometry for Supplement `prop:data-operators`. The scale `r` is the square root of
the pairing weight. Only ratios of scales enter the estimates. Crossing to index `-1`
requires the full width of shell zero, including the collar inside the Dirichlet domain. -/
structure DataShell (d : X → X → ℝ) (m : X → ℤ) (r : X → ℝ) (W L : ℝ) : Prop
    extends IsShellDist d m W where
  /-- The two orientations in the transpose estimate have the same distance. -/
  symm (x y : X) : d x y = d y x
  /-- The blocking factor. -/
  one_le : 1 ≤ L
  /-- The squared lengths are positive, also on the extra shell. -/
  pos (x : X) : 0 < r x
  /-- The lengths increase by a factor of `L` per shell. -/
  ratio (x y : X) : r x / r y = L ^ (2 * ((m x : ℝ) - m y))

namespace DataShell

variable {d : X → X → ℝ} {m : X → ℤ} {r : X → ℝ} {W L δ β B N F c κ ν : ℝ}
  {a b e : Finset X} {z z' y y' : X} {G E T Δ K C A : X → X → ℝ}
  (h : DataShell d m r W L)

include h

private theorem ratio_le (x y : X) : r x / r y ≤ L ^ (2 * |(m x : ℝ) - m y|) := by
  rw [h.ratio]
  exact rpow_le_rpow_of_exponent_le h.one_le (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)

/-- The two-link estimate of `lem:shell-composition` with the second scale transferred
to the endpoint. It applies to both terms involving `𝔈` and to the product defining `K₂₁`. -/
private theorem sum_pair_le {f g : X → ℝ} (hκ : 0 < κ) (hδ : κ ≤ δ) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hw : 2 * log L ≤ κ / 3 * W) (hs : ∑ w ∈ b, exp (-(κ / 3 * d z w)) ≤ c)
    (hf : ∀ w ∈ b, f w ∈ Icc 0 (F * exp (-(κ * d z w))))
    (hg : ∀ w ∈ b, g w ∈ Icc 0 (B * r w * exp (-(δ * d w z')))) :
    ∑ w ∈ b, f w * g w ≤ L ^ 2 * c * F * B * r z' * exp (-(κ / 3 * d z z')) := by
  have hr := h.pos z'
  rw [show κ / 3 = 1 / 3 * κ by ring] at hw hs ⊢
  refine (h.sum_le (C := F * B * r z') (k := fun w ↦ |(m w : ℝ) - m z'|)
    h.one_le two_pos.le hκ (by positivity) hw hs (fun _ _ ↦ le_max_right _ _) ?_).trans_eq ?_
  · intro w hwb
    have hrw := (div_le_iff₀ hr).mp (h.ratio_le w z')
    have hd := h.nonneg w z'
    refine (mul_le_mul (hf w hwb).2 (hg w hwb).2 (hg w hwb).1 (by positivity)).trans ?_
    calc
      _ ≤ F * exp (-(κ * d z w)) *
          (B * (L ^ (2 * |(m w : ℝ) - m z'|) * r z') * exp (-(κ * d w z'))) := by
        have := h.pos w
        have := h.one_le
        gcongr
      _ = _ := by rw [mul_add κ, neg_add, exp_add]; ring
  · rw [rpow_two]
    ring

variable (hδ : 0 < δ) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hF : 0 ≤ F) (hN : 1 ≤ N)
  (hG : ∀ x y, G x y ∈ Icc 0 (B * r x * exp (-(δ * d x y))))
  (hE : ∀ x ∈ a, ∀ w ∈ b, E x w ∈ Icc 0
    (F * L ^ (-β * m x) * r x * exp (-(δ / 3 * d x w))))
  (hT : ∀ w ∈ b, ∀ x ∈ a, T w x ∈ Icc 0 (2 * B * r w * exp (-(δ * d w x))))
  (hΔ : ∀ x ∈ a, ∀ u ∈ a, Δ x u ∈ Icc 0
    ((∑ w ∈ b, E x w * G w u) + N * (r u / r x) ^ 2 * (∑ w ∈ b, E u w * G w x) +
      ∑ w ∈ b, E x w * T w u))

include hδ hβ hB hF hN hG hE hT hΔ in
/-- Supplement `eq:delta-k-core-bound`. Here `F = C_𝔈`, `T` bounds the transposed defect
and `c = 2 L⁴ c₁(⅓, δ/3)` in the paper, giving the coefficient `8 N L⁶ c₁ B F`. -/
theorem delta_le (hw : 2 * log L ≤ δ / 9 * W)
    (hs : ∀ x ∈ a, ∑ w ∈ b, exp (-(δ / 9 * d x w)) ≤ c)
    (hz : z ∈ a) (hz' : z' ∈ a) :
    Δ z z' ≤ 4 * N * L ^ 2 * c * F * B * L ^ (-β * min (m z : ℝ) (m z' : ℝ)) *
      L ^ (4 * |(m z : ℝ) - m z'|) * r z * r z' * exp (-(δ / 9 * d z z')) := by
  have hL := h.one_le
  have hL' : 0 < L := by linarith
  have hN' : 0 ≤ N := by linarith
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans (hs z hz)
  let i := min (m z : ℝ) (m z' : ℝ)
  let U := L ^ 2 * c * F * B * L ^ (-β * i) * r z * r z' * exp (-(δ / 9 * d z z'))
  -- Use the lesser shell index in either orientation and allow the factor two for T.
  have pair (x u : X) (hx : x ∈ a) (hi : i ≤ m x) {g : X → ℝ} {p : ℝ} (hp : 0 ≤ p)
      (hg : ∀ w ∈ b, g w ∈ Icc 0 (p * B * r w * exp (-(δ * d w u)))) :
      ∑ w ∈ b, E x w * g w ≤
        p * (L ^ 2 * c * F * B * L ^ (-β * i) * r x * r u * exp (-(δ / 9 * d x u))) := by
    have rx := h.pos x
    have ru := h.pos u
    have heq : δ / 3 / 3 = δ / 9 := by ring
    have he := h.sum_pair_le (κ := δ / 3) (c := c) (by positivity) (by linarith)
      (F := F * L ^ (-β * m x) * r x) (by positivity) (by positivity)
      (by rwa [heq]) (by rw [heq]; exact hs x hx) (hE x hx) hg
    rw [heq] at he
    refine he.trans ?_
    calc
      _ ≤ L ^ 2 * c * (F * L ^ (-β * i) * r x) * (p * B) * r u *
          exp (-(δ / 9 * d x u)) := by
        have hi' := rpow_le_rpow_of_exponent_le hL
          (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hβ))
        gcongr L ^ 2 * c * (F * ?_ * r x) * (p * B) * r u * _
      _ = _ := by ring
  have h₁ : ∑ w ∈ b, E z w * G w z' ≤ U := by
    simpa [U] using pair z z' hz (min_le_left _ _) (g := fun w ↦ G w z') zero_le_one
      (fun w _ ↦ by simpa using hG w z')
  have h₂ : ∑ w ∈ b, E z' w * G w z ≤ U := by
    have ht := pair z' z hz' (min_le_right _ _) (g := fun w ↦ G w z) zero_le_one
      (fun w _ ↦ by simpa using hG w z)
    rw [h.symm z' z, mul_right_comm _ (r z') (r z), one_mul] at ht
    exact ht
  have h₃ : ∑ w ∈ b, E z w * T w z' ≤ 2 * U :=
    pair z z' hz (min_le_left _ _) two_pos.le (fun w hw' ↦ hT w hw' z' hz')
  let V := L ^ (4 * |(m z : ℝ) - m z'|)
  have hV : 1 ≤ V := one_le_rpow hL (by positivity)
  have hu : 0 ≤ U := by
    have := h.pos z
    have := h.pos z'
    unfold U
    positivity
  have hv : (r z' / r z) ^ 2 ≤ V := by
    have := h.pos z
    have := h.pos z'
    refine (pow_le_pow_left₀ (by positivity) (h.ratio_le z' z) 2).trans_eq ?_
    rw [abs_sub_comm, sq, ← rpow_add hL']
    unfold V
    congr 1
    ring
  refine (hΔ z hz z' hz').2.trans ?_
  calc
    _ ≤ U + N * V * U + 2 * U := by
      exact add_le_add (add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hv hN') h₂
        (Finset.sum_nonneg fun w hwb ↦ mul_nonneg (hE z' hz' w hwb).1 (hG w z).1)
        (by positivity))) h₃
    _ ≤ 4 * N * V * U := by
      linarith [le_mul_of_one_le_left hu (one_le_mul_of_one_le_of_one_le hN hV)]
    _ = _ := by unfold V U i; ring

variable (hC : ∀ x, C y x ∈ Icc 0 (B / r y ^ 2 * exp (-(δ * d y x))))
  (hA : ∀ u ∈ a, A u y' ∈ Icc 0 (B / r u ^ 2 * exp (-(δ * d u y'))))

include hC hA hB in
/-- The common summation in `eq:data-defect-core`. One third of the rate pays for the
scale ratio and the coefficient `M`, leaving one third each for distance and summation. -/
private theorem sum_triple_le {M : X → X → ℝ} {H c' : ℝ} (hν : 0 ≤ ν) (hκ : κ ≤ δ)
    (hrate : 3 * ν = κ) (hH : 0 ≤ H)
    (hs : ∑ z ∈ b, exp (-(ν * d y z)) ≤ c) (ht : ∑ u ∈ a, exp (-(ν * d u y')) ≤ c')
    (hk : ∀ z ∈ b, ∀ u ∈ a, K z u ∈ Icc 0 (M z u * r z * r u * exp (-(κ * d z u))))
    (hp : ∀ z ∈ b, ∀ u ∈ a, r z / r u * M z u *
      exp (-(ν * (d y z + d z u + d u y'))) ≤ H) :
    ∑ z ∈ b, ∑ u ∈ a, C y z * K z u * A u y' ≤
      B ^ 2 * H * c * c' / r y ^ 2 * exp (-(ν * d y y')) := by
  subst κ
  let U := B ^ 2 * H / r y ^ 2 * exp (-(ν * d y y'))
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans hs
  have hu : 0 ≤ U := by unfold U; positivity
  calc
    _ ≤ ∑ z ∈ b, ∑ u ∈ a, U * exp (-(ν * d y z)) * exp (-(ν * d u y')) := by
      refine Finset.sum_le_sum fun z hz ↦ Finset.sum_le_sum fun u hu' ↦ ?_
      have hleft := hC z
      have hzu := hk z hz u hu'
      have hright := hA u hu'
      refine (mul_le_mul (mul_le_mul hleft.2 hzu.2 hzu.1 (by positivity)) hright.2 hright.1
        (mul_nonneg (by positivity) (hzu.1.trans hzu.2))).trans ?_
      let D := d y z + d z u + d u y'
      have hd : d y y' ≤ D :=
        (h.triangle y u y').trans (add_le_add_left (h.triangle y z u) _)
      -- Remove the third already spent in hp. Keep the two outer links for summation.
      have he : exp (-(δ * d y z) + -(3 * ν * d z u) + -(δ * d u y') + ν * D) ≤
          exp (-(ν * d y y')) * exp (-(ν * d y z)) * exp (-(ν * d u y')) := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        unfold D at hd ⊢
        linarith only [mul_le_mul_of_nonneg_left hd hν, mul_nonneg hν (h.nonneg z u),
          mul_le_mul_of_nonneg_right hκ (h.nonneg y z),
          mul_le_mul_of_nonneg_right hκ (h.nonneg u y')]
      have hp' := mul_le_mul_of_nonneg_left
        (mul_le_mul (hp z hz u hu') he (exp_pos _).le hH)
        (by positivity : 0 ≤ B ^ 2 / r y ^ 2)
      refine le_trans (le_of_eq ?_) (hp'.trans_eq ?_)
      · have := h.pos u
        unfold D
        rw [exp_add, exp_add, exp_add, exp_neg (ν * _)]
        field_simp
      · unfold U
        ring
    _ = U * (∑ z ∈ b, exp (-(ν * d y z))) * ∑ u ∈ a, exp (-(ν * d u y')) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ U * c * c' := by
      gcongr
      exact Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le
    _ = _ := by unfold U; ring

omit h in
private theorem min_sub_abs_le (i j k l : ℤ) :
    min (i : ℝ) (l : ℝ) - |(i : ℝ) - j| - |(j : ℝ) - k| - |(k : ℝ) - l| ≤
      min (j : ℝ) (k : ℝ) := by
  have : min i l - |i - j| - |j - k| - |k - l| ≤ min j k := by
    have := le_abs_self (i - j)
    have := neg_le_abs (k - l)
    have := abs_nonneg (i - j)
    have := abs_nonneg (j - k)
    have := abs_nonneg (k - l)
    omega
  exact_mod_cast this

include hβ in
/-- The powers on the three links of the first term of `eq:data-defect-core`. -/
private theorem first_cost_le (hν : 0 ≤ ν) (hw : (β + 6) * log L ≤ ν * W)
    (y z u y' : X) :
    r z / r u * (L ^ (-β * min (m z : ℝ) (m u : ℝ)) * L ^ (4 * |(m z : ℝ) - m u|)) *
        exp (-(ν * (d y z + d z u + d u y'))) ≤
      L ^ (3 * β + 6) * L ^ (-β * min (m y : ℝ) (m y' : ℝ)) := by
  have hL := h.one_le
  have hL' : 0 < L := by linarith
  have link (x v : X) {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ β + 6) :
      L ^ (p * |(m x : ℝ) - m v|) * exp (-(ν * d x v)) ≤ L ^ p := by
    have hl := (mul_le_mul_of_nonneg_right hle (log_nonneg hL)).trans hw
    simpa using rpow_mul_exp_neg_le_of_crossing (κ := 0) hL hp hν (h.nonneg x v) hl
      (h.crossing x v)
  have h₁ := link y z hβ (by linarith)
  have h₂ := link z u (by positivity : 0 ≤ β + 6) le_rfl
  have h₃ := link u y' hβ (by linarith)
  -- Combine the three paid links, then transfer the minimum to the outer endpoints.
  have hprod := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    h₃ (by positivity) (by positivity)
  rw [mul_mul_mul_comm _ (exp _) _ (exp _), ← exp_add, mul_mul_mul_comm _ (exp _) _ (exp _),
    ← exp_add] at hprod
  simp only [← rpow_add hL'] at hprod
  rw [h.ratio]
  simp only [← rpow_add hL']
  have hm := mul_le_mul_of_nonneg_left (min_sub_abs_le (m y) (m z) (m u) (m y')) hβ
  have ha := mul_le_mul_of_nonneg_left hprod
    (rpow_pos_of_pos hL' (-β * min (m y : ℝ) (m y' : ℝ))).le
  rw [← mul_assoc, ← rpow_add hL', ← rpow_add hL'] at ha
  refine le_trans ?_ (ha.trans_eq ?_)
  · gcongr L ^ ?_ * exp ?_
    · linarith [le_abs_self ((m z : ℝ) - m u)]
    · exact le_of_eq (by ring)
  · congr 1
    ring

variable (hw : (β + 6) * log L ≤ δ / 27 * W)

include hC hA hδ hB hβ hw in
/-- The first term of Supplement `eq:data-identity-core` with the bound
`eq:delta-k-core-bound` of coefficient `D`. -/
theorem first_term_le {D : ℝ} (hD : 0 ≤ D)
    (hs : ∑ z ∈ a, exp (-(δ / 27 * d y z)) ≤ c)
    (ht : ∑ z ∈ a, exp (-(δ / 27 * d z y')) ≤ c)
    (hk : ∀ z ∈ a, ∀ u ∈ a, Δ z u ∈ Icc 0 (D * L ^ (-β * min (m z : ℝ) (m u : ℝ)) *
      L ^ (4 * |(m z : ℝ) - m u|) * r z * r u * exp (-(δ / 9 * d z u)))) :
    ∑ z ∈ a, ∑ u ∈ a, C y z * Δ z u * A u y' ≤
      L ^ (3 * β + 6) * c ^ 2 * B ^ 2 * D / r y ^ 2 *
        L ^ (-β * min (m y : ℝ) (m y' : ℝ)) * exp (-(δ / 27 * d y y')) := by
  have := h.one_le
  refine (h.sum_triple_le hB hC hA
    (M := fun z u ↦ D * L ^ (-β * min (m z : ℝ) (m u : ℝ)) * L ^ (4 * |(m z : ℝ) - m u|))
    (H := D * (L ^ (3 * β + 6) * L ^ (-β * min (m y : ℝ) (m y' : ℝ))))
    (κ := δ / 9) (by positivity) (by linarith) (by ring) (by positivity)
    hs ht hk ?_).trans_eq (by ring)
  intro z _ u _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (h.first_cost_le hβ (by positivity) hw y z u y') hD)
  ring

variable (he : ∀ w ∈ e, m w = -1) (ha : ∀ z ∈ a, 0 ≤ m z) (hy : 0 ≤ m y)
  (hK : ∀ w ∈ e, ∀ z ∈ a, K w z ∈ Icc 0 (∑ u ∈ b, G w u * G u z))

include hC hA hδ hB hβ he ha hy hG hK in
/-- The second term of Supplement `eq:data-identity-core`. Crossing from shell `m y`
to shell `-1` gives all of `L^{-β m y}`, with no loss of a power. -/
theorem extra_term_le {p q : ℝ} (hp : 0 ≤ p)
    (hw' : (β + 2) * log L ≤ δ / 9 * W)
    (hb : ∀ w ∈ e, ∑ u ∈ b, exp (-(δ / 3 * d w u)) ≤ p)
    (hs : ∑ w ∈ e, exp (-(δ / 9 * d y w)) ≤ q)
    (ht : ∑ z ∈ a, exp (-(δ / 9 * d z y')) ≤ c) :
    ∑ w ∈ e, ∑ z ∈ a, C y w * K w z * A z y' ≤
      L ^ 2 * p * q * c * B ^ 4 / r y ^ 2 * L ^ (-β * m y) * exp (-(δ / 9 * d y y')) := by
  have hL := h.one_le
  have hlog := log_nonneg hL
  have hwB : 2 * log L ≤ δ / 3 * W := by linarith [mul_nonneg hβ hlog]
  let D := L ^ 2 * p * B ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  refine (h.sum_triple_le hB hC hA (M := fun _ _ ↦ D) (K := K)
    (H := D * L ^ (-β * m y)) (κ := δ / 3) (by positivity) (by linarith)
    (by ring) (by positivity) hs ht ?_ ?_).trans_eq (by unfold D; ring)
  · intro w hw z hz
    have := h.pos w
    refine ⟨(hK w hw z hz).1, (hK w hw z hz).2.trans ?_⟩
    exact (h.sum_pair_le hδ le_rfl (F := B * r w) (by positivity) hB hwB (hb w hw)
      (fun u _ ↦ hG w u) (fun u _ ↦ hG u z)).trans_eq (by unfold D; ring)
  · intro w hw z hz
    have hr : r w / r z ≤ 1 := by
      rw [h.ratio, he w hw]
      have hz' : 0 ≤ (m z : ℝ) := by exact_mod_cast ha z hz
      exact rpow_le_one_of_one_le_of_nonpos hL (by push_cast; linarith)
    have hj : 0 ≤ (m y : ℝ) := by exact_mod_cast hy
    have hcross := h.crossing y w
    rw [he w hw, Int.cast_neg, Int.cast_one, abs_of_nonneg (by linarith)] at hcross
    have hpow : exp (-(δ / 9 * (d y w + d w z + d z y'))) ≤ L ^ (-β * m y) := by
      rw [rpow_def_of_pos (by linarith : 0 < L), exp_le_exp]
      have hwidth : β * log L ≤ δ / 9 * W := by linarith
      linarith only [mul_le_mul_of_nonneg_right hwidth hj,
        mul_le_mul_of_nonneg_left hcross hδ.le, mul_nonneg hδ.le (h.nonneg w z),
        mul_nonneg hδ.le (h.nonneg z y')]
    exact mul_le_mul (mul_le_of_le_one_left hD hr) hpow (exp_pos _).le hD

/-- Local numerical inputs to Supplement `eq:data-defect-core` at the two endpoints.
The row of run B and column of run A are only needed at these endpoints. -/
structure KernelBounds (d : X → X → ℝ) (m : X → ℤ) (r : X → ℝ)
    (L δ β B N F : ℝ) (a b e : Finset X) (y y' : X)
    (G E T Δ K C A : X → X → ℝ) : Prop where
  /-- One-run propagator bound. -/
  propagator : ∀ x y, G x y ∈ Icc 0 (B * r x * exp (-(δ * d x y)))
  /-- Scalar Galerkin estimate after the outer average. -/
  defect : ∀ x ∈ a, ∀ w ∈ b, E x w ∈ Icc 0
    (F * L ^ (-β * m x) * r x * exp (-(δ / 3 * d x w)))
  /-- Difference of the two lifted propagators. -/
  transpose : ∀ w ∈ b, ∀ x ∈ a, T w x ∈ Icc 0 (2 * B * r w * exp (-(δ * d w x)))
  /-- The three terms in `eq:delta-k-core`. -/
  delta : ∀ x ∈ a, ∀ u ∈ a, Δ x u ∈ Icc 0
    ((∑ w ∈ b, E x w * G w u) + N * (r u / r x) ^ 2 * (∑ w ∈ b, E u w * G w x) +
      ∑ w ∈ b, E x w * T w u)
  /-- The block from shared to extra data. -/
  extra : ∀ w ∈ e, ∀ z ∈ a, K w z ∈ Icc 0 (∑ u ∈ b, G w u * G u z)
  /-- The row of the inverse of run B. -/
  row : ∀ x, C y x ∈ Icc 0 (B / r y ^ 2 * exp (-(δ * d y x)))
  /-- The column of the inverse of run A. -/
  column : ∀ u ∈ a, A u y' ∈ Icc 0 (B / r u ^ 2 * exp (-(δ * d u y')))

include hδ hβ hB hF hN hw he ha hy in
/-- Supplement `eq:data-defect-core`, from the one-run bounds, the scalar Galërkin
bound and the kernel inequalities of the two algebraic identities. The three sums with
constants `c₁, c₃, c₉` are those of `lem:shell-composition` at rates `δ, δ/3, δ/9`. -/
theorem data_defect_sum_le {c₁ c₃ c₉ : ℝ}
    (bounds : KernelBounds d m r L δ β B N F a b e y y' G E T Δ K C A) (hc₁ : 0 ≤ c₁)
    (hb : ∀ w ∈ e, ∑ u ∈ b, exp (-(δ / 3 * d w u)) ≤ 2 * L ^ 4 * c₁)
    (hs : ∀ x ∈ a, ∑ u ∈ b, exp (-(δ / 9 * d x u)) ≤ 2 * L ^ 4 * c₃)
    (ht : ∑ w ∈ e, exp (-(δ / 9 * d y w)) ≤ 2 * L ^ 4 * c₃)
    (hu : ∑ z ∈ a, exp (-(δ / 9 * d z y')) ≤ c₃)
    (hv : ∑ z ∈ a, exp (-(δ / 27 * d y z)) ≤ c₉)
    (hv' : ∑ z ∈ a, exp (-(δ / 27 * d z y')) ≤ c₉) :
    (∑ z ∈ a, ∑ u ∈ a, C y z * Δ z u * A u y') +
      ∑ w ∈ e, ∑ z ∈ a, C y w * K w z * A z y' ≤
      (L ^ (3 * β + 6) * c₉ ^ 2 * B ^ 2 * (8 * N * L ^ 6 * c₃ * B * F) +
      4 * L ^ 10 * c₁ * c₃ ^ 2 * B ^ 4) / r y ^ 2 *
        L ^ (-β * min (m y : ℝ) (m y' : ℝ)) * exp (-(δ / 27 * d y y')) := by
  obtain ⟨hG, hE, hT, hΔ, hK, hC, hA⟩ := bounds
  have hL := h.one_le
  have hlog := log_nonneg hL
  have hc₃ : 0 ≤ c₃ := (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans hu
  have hw' : (β + 2) * log L ≤ δ / 9 * W := by linarith [mul_nonneg hβ hlog]
  have hw₂ : 2 * log L ≤ δ / 9 * W := by linarith [mul_nonneg hβ hlog]
  have h₁ := h.first_term_le hδ hβ hB hC hA hw
    (D := 4 * N * L ^ 2 * (2 * L ^ 4 * c₃) * F * B) (by positivity) hv hv'
    (fun z hz u hu ↦ ⟨(hΔ z hz u hu).1,
      h.delta_le hδ hβ hB hF hN hG hE hT hΔ hw₂ hs hz hu⟩)
  have h₂ := h.extra_term_le hδ hβ hB hG hC hA he ha hy hK
    (p := 2 * L ^ 4 * c₁) (by positivity) hw' hb ht hu
  have hpow := rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonpos_left
    (min_le_left (m y : ℝ) (m y' : ℝ)) (neg_nonpos.mpr hβ))
  have hexp : exp (-(δ / 9 * d y y')) ≤ exp (-(δ / 27 * d y y')) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (h.nonneg y y')))
  refine (add_le_add h₁ (h₂.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hpow (by positivity)) hexp (exp_pos _).le
      (by positivity)))).trans_eq ?_
  ring

include hδ hβ hB hF hN hG hE hT hΔ hC hA hw he ha hy hK in
/-- Supplement `eq:data-defect-core` with separate kernel hypotheses and
an arbitrary quantity dominated by the sum in `data_defect_sum_le`. -/
theorem data_defect_le {c₁ c₃ c₉ v : ℝ} (hc₁ : 0 ≤ c₁)
    (hb : ∀ w ∈ e, ∑ u ∈ b, exp (-(δ / 3 * d w u)) ≤ 2 * L ^ 4 * c₁)
    (hs : ∀ x ∈ a, ∑ u ∈ b, exp (-(δ / 9 * d x u)) ≤ 2 * L ^ 4 * c₃)
    (ht : ∑ w ∈ e, exp (-(δ / 9 * d y w)) ≤ 2 * L ^ 4 * c₃)
    (hu : ∑ z ∈ a, exp (-(δ / 9 * d z y')) ≤ c₃)
    (hv : ∑ z ∈ a, exp (-(δ / 27 * d y z)) ≤ c₉)
    (hv' : ∑ z ∈ a, exp (-(δ / 27 * d z y')) ≤ c₉)
    (hdef : v ≤ (∑ z ∈ a, ∑ u ∈ a, C y z * Δ z u * A u y') +
      ∑ w ∈ e, ∑ z ∈ a, C y w * K w z * A z y') :
    v ≤ (L ^ (3 * β + 6) * c₉ ^ 2 * B ^ 2 * (8 * N * L ^ 6 * c₃ * B * F) +
      4 * L ^ 10 * c₁ * c₃ ^ 2 * B ^ 4) / r y ^ 2 *
        L ^ (-β * min (m y : ℝ) (m y' : ℝ)) * exp (-(δ / 27 * d y y')) := by
  exact hdef.trans (h.data_defect_sum_le hδ hβ hB hF hN hw he ha hy
    { propagator := hG, defect := hE, transpose := hT, delta := hΔ,
      extra := hK, row := hC, column := hA } hc₁ hb hs ht hu hv hv')

end DataShell

end CoreLean.WilsonLoop
