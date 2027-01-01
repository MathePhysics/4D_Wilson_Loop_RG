module

public import CoreLean.WilsonLoop.Cluster.ClusterGas
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd

/-!
# Contact sums of a cluster gas and their exponentials — the interaction of a fixed family

The interaction of a compatible family `I` of groups is `Q(I) = exp(-∑_Γ φ(Γ))`, the sum over the
set `D` of the clusters incompatible with a member of `I`. Every such cluster has a position in a
finite set `s`, the possible contact cubes of the family. The sum over `D` is therefore at most
the sum over `s` of the rooted sums `∑_{Γ : i ∈ J_Γ} |φ(Γ)|`, and it converges absolutely as soon
as these do. A cluster with several contacts is counted once on the left and several times on the
right.

For two weights `x`, `y` with the same positions this bounds both exponents and their difference,
hence the difference of the two interactions. The exponentials are compared directly: no logarithm
of an interaction is taken.

## Main statements

* `ClusterGas.summable_norm_indicator_weight`, `ClusterGas.tsum_norm_indicator_weight_le_sum`:
  absolute convergence of the contact sum, and its bound by the rooted sums.
* `ClusterGas.norm_tsum_indicator_weight_le`: the contact sum is at most `#s B`.
* `ClusterGas.norm_contact_sub_le`: the contact sums of two weights differ by at most `#s B`, if
  the rooted sums of the difference of the weights are at most `B`.
* `ClusterGas.norm_exp_contact_le`: `|Q(I)| ≤ e^{ν t/16}`.
* `ClusterGas.norm_exp_contact_sub_le`: `|Q_x(I) - Q_y(I)| ≤ δ e^{ν t/16}`.

## References

* Supplement, `prop:dressed-loops-two-runs`, the fixed compatible list in the proof;
  `eq:production-distance`.
* [WL] `def:dressed-loop`(d), the interaction (`DressedLoopForm.interaction`).
-/

public section

open Finset

namespace CoreLean.WilsonLoop.ClusterGas

variable {K ι E : Type*} [NormedAddCommGroup E]

/-! ### Contact sums -/

section ContactSum

variable (g : ClusterGas K ι E) {s : Finset ι} {D : Set K}

private lemma summable_and_tsum_norm_indicator_weight_le
    (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ g.positions Γ) (hs : ∀ i ∈ s, Summable (g.rootNorm i)) :
    Summable (fun Γ ↦ ‖D.indicator g.weight Γ‖) ∧
      ∑' Γ, ‖D.indicator g.weight Γ‖ ≤ ∑ i ∈ s, ∑' Γ, g.rootNorm i Γ := by
  simp only [norm_indicator_eq_indicator_norm]
  exact summable_and_tsum_indicator_le_sum_indicator (u := g.clustersAt)
    (fun _ _ _ _ ↦ norm_nonneg _) hD hs

/-- **Absolute convergence of a contact sum**: if every cluster of `D` has a position in the finite
set `s`, and the rooted sums at the positions of `s` converge, then the weights of the clusters of
`D` are absolutely summable. -/
theorem summable_norm_indicator_weight (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ g.positions Γ)
    (hs : ∀ i ∈ s, Summable (g.rootNorm i)) : Summable fun Γ ↦ ‖D.indicator g.weight Γ‖ :=
  (g.summable_and_tsum_norm_indicator_weight_le hD hs).1

/-- **A contact sum is bounded by the rooted sums** (Supplement, proof of
`prop:dressed-loops-two-runs`): `∑_{Γ ∈ D} |Φ(Γ)| ≤ ∑_{i ∈ s} ∑_{Γ : i ∈ J_Γ} |Φ(Γ)|` if every
cluster of `D` has a position in `s`. -/
theorem tsum_norm_indicator_weight_le_sum (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ g.positions Γ)
    (hs : ∀ i ∈ s, Summable (g.rootNorm i)) :
    ∑' Γ, ‖D.indicator g.weight Γ‖ ≤ ∑ i ∈ s, ∑' Γ, g.rootNorm i Γ :=
  (g.summable_and_tsum_norm_indicator_weight_le hD hs).2

/-- **The contact sum with a uniform rooted bound** (Supplement, proof of
`prop:dressed-loops-two-runs`): `|∑_{Γ ∈ D} Φ(Γ)| ≤ #s B` if the rooted sums at the contact
positions `s` are at most `B`. -/
theorem norm_tsum_indicator_weight_le {B : ℝ} (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ g.positions Γ)
    (hs : ∀ i ∈ s, Summable (g.rootNorm i)) (hB : ∀ i ∈ s, ∑' Γ, g.rootNorm i Γ ≤ B) :
    ‖∑' Γ, D.indicator g.weight Γ‖ ≤ #s * B :=
  calc ‖∑' Γ, D.indicator g.weight Γ‖
      ≤ ∑' Γ, ‖D.indicator g.weight Γ‖ :=
        norm_tsum_le_tsum_norm (g.summable_norm_indicator_weight hD hs)
    _ ≤ ∑ i ∈ s, ∑' Γ, g.rootNorm i Γ := g.tsum_norm_indicator_weight_le_sum hD hs
    _ ≤ #s * B := by simpa using sum_le_card_nsmul s _ B hB

end ContactSum

/-! ### Two weights with the same positions -/

section TwoWeights

variable {P : K → Finset ι} {s : Finset ι} {D : Set K} {x y : K → E}

/-- The rooted norms of a difference of weights are summable if those of the two weights are. -/
theorem summable_rootNorm_sub {i : ι} (hx : Summable ((mk P x).rootNorm i))
    (hy : Summable ((mk P y).rootNorm i)) : Summable ((mk P (x - y)).rootNorm i) := by
  refine (hx.add hy).of_nonneg_of_le (rootNorm_nonneg _ i) fun Γ ↦ ?_
  by_cases h : i ∈ P Γ
  · simpa only [rootNorm_of_mem _ (show i ∈ (mk P _).positions Γ from h),
      Pi.sub_apply] using norm_sub_le _ _
  · simp only [rootNorm_of_notMem _ (show i ∉ (mk P _).positions Γ from h), add_zero, le_refl]

/-- **The difference of two contact sums** (Supplement, proof of `prop:dressed-loops-two-runs`):
two weights with the same positions have contact sums which differ by at most `#s B`, if the rooted
sums of the difference of the weights at the contact positions `s` are at most `B`. -/
theorem norm_contact_sub_le [CompleteSpace E] {B : ℝ} (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ P Γ)
    (hx : ∀ i ∈ s, Summable ((mk P x).rootNorm i)) (hy : ∀ i ∈ s, Summable ((mk P y).rootNorm i))
    (hB : ∀ i ∈ s, ∑' Γ, (mk P (x - y)).rootNorm i Γ ≤ B) :
    ‖∑' Γ, D.indicator x Γ - ∑' Γ, D.indicator y Γ‖ ≤ #s * B := by
  have h := (mk P (x - y)).norm_tsum_indicator_weight_le hD
    (fun i hi ↦ summable_rootNorm_sub (hx i hi) (hy i hi)) hB
  rwa [Set.indicator_sub', funext (Pi.sub_apply _ _), Summable.tsum_sub
    ((mk P x).summable_norm_indicator_weight hD hx).of_norm
    ((mk P y).summable_norm_indicator_weight hD hy).of_norm] at h

end TwoWeights

/-! ### The interaction -/

section Interaction

variable {P : K → Finset ι} {s : Finset ι} {D : Set K} {x y : K → ℂ} {B δ t ν : ℝ}

/-- **The interaction of a fixed family is bounded** (Supplement, proof of
`prop:dressed-loops-two-runs`): `|Q(I)| ≤ e^{ν t/16}`, with `Q(I) = exp(-∑_{Γ ∈ D} φ(Γ))`, if the
rooted sums at the contact cubes `s` are at most `B` and `#s B ≤ ν t/32`. -/
theorem norm_exp_contact_le (hst : #s * B ≤ ν / 32 * t) (ht : 0 ≤ ν * t)
    (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ P Γ)
    (hx : ∀ i ∈ s, Summable ((mk P x).rootNorm i) ∧ ∑' Γ, (mk P x).rootNorm i Γ ≤ B) :
    ‖Complex.exp (-∑' Γ, D.indicator x Γ)‖ ≤ Real.exp (ν / 16 * t) := by
  have h := (mk P x).norm_tsum_indicator_weight_le hD (fun i hi ↦ (hx i hi).1)
    fun i hi ↦ (hx i hi).2
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hre := (Complex.re_le_norm (-∑' Γ, D.indicator x Γ)).trans_eq (norm_neg _)
  linarith

/-- **The interactions of a fixed family for two weights** (Supplement, proof of
`prop:dressed-loops-two-runs`): let every cluster of `D` have a contact cube in the finite set `s`,
let the rooted sums of the weights `x`, `y` at the cubes of `s` be at most `B`, those of `x - y` at
most `B δ`, and `#s B ≤ ν t/32`. Then both contact sums converge, and
`|exp(-∑_{Γ ∈ D} x(Γ)) - exp(-∑_{Γ ∈ D} y(Γ))| ≤ δ e^{ν t/16}`.
In the source `t = t_I`, `B` is of order `ρ_N` and `δ` is a multiple of the distance `𝗒_N` of the
production (`eq:production-distance`). -/
theorem norm_exp_contact_sub_le (hδ : 0 ≤ δ) (hst : #s * B ≤ ν / 32 * t)
    (hD : ∀ Γ ∈ D, ∃ i ∈ s, i ∈ P Γ)
    (hx : ∀ i ∈ s, Summable ((mk P x).rootNorm i) ∧ ∑' Γ, (mk P x).rootNorm i Γ ≤ B)
    (hy : ∀ i ∈ s, Summable ((mk P y).rootNorm i) ∧ ∑' Γ, (mk P y).rootNorm i Γ ≤ B)
    (hxy : ∀ i ∈ s, ∑' Γ, (mk P (x - y)).rootNorm i Γ ≤ B * δ) :
    Summable (D.indicator x) ∧ Summable (D.indicator y) ∧
      ‖Complex.exp (-∑' Γ, D.indicator x Γ) - Complex.exp (-∑' Γ, D.indicator y Γ)‖ ≤
        δ * Real.exp (ν / 16 * t) := by
  have hxs i (hi : i ∈ s) := (hx i hi).1
  have hys i (hi : i ∈ s) := (hy i hi).1
  refine ⟨((mk P x).summable_norm_indicator_weight hD hxs).of_norm,
    ((mk P y).summable_norm_indicator_weight hD hys).of_norm, ?_⟩
  set a := ν / 32 * t with ha
  -- both exponents have real part at most `a`
  have hre {z : K → ℂ} (hz : ‖∑' Γ, D.indicator z Γ‖ ≤ #s * B) :
      (-∑' Γ, D.indicator z Γ).re ≤ a :=
    ((Complex.re_le_norm _).trans_eq (norm_neg _)).trans (hz.trans hst)
  -- and they differ by at most `a δ`
  have hsub : ‖-∑' Γ, D.indicator x Γ - -∑' Γ, D.indicator y Γ‖ ≤ a * δ := by
    rw [neg_sub_neg, norm_sub_rev]
    refine (norm_contact_sub_le hD hxs hys hxy).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hst hδ
  calc ‖Complex.exp (-∑' Γ, D.indicator x Γ) - Complex.exp (-∑' Γ, D.indicator y Γ)‖
      ≤ Real.exp a * (a * δ) :=
        (Complex.norm_exp_sub_exp_le_of_re_le
          (hre ((mk P x).norm_tsum_indicator_weight_le hD hxs fun i hi ↦ (hx i hi).2))
          (hre ((mk P y).norm_tsum_indicator_weight_le hD hys fun i hi ↦ (hy i hi).2))).trans
          (mul_le_mul_of_nonneg_left hsub (Real.exp_pos a).le)
    _ ≤ Real.exp a * (Real.exp a * δ) := by
        gcongr
        linarith [Real.add_one_le_exp a]
    _ = δ * Real.exp (ν / 16 * t) := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm, ha]
        ring_nf

end Interaction

end CoreLean.WilsonLoop.ClusterGas
