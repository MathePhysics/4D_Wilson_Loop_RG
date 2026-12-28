module

public import CoreLean.CubeLayer
public import CoreLean.CubeChartData

@[expose] public section

/-! # `prop:cube-gauge`: the neighbourhood of `□^{∼4}` lies in the inner domain of `□₀`

The form `𝒜_B` of `lem:support-moved-minimiser` is the comparison solution at the data `B − E(B)` plus the exterior form
`E`-part, which vanishes on the bonds of the inner domain `Ω° = retainedSupportInner(□₀)` (the union of the cells of the
side `M₁a₀` in `□₀` at a distance at least `(21 + 5R₁)M₁a₀` from its complement). A point at a distance greater than
`(22 + 5R₁)M₁a₀` from the complement of `□₀` lies in `Ω°`: its cell of `M₁a₀` is in `□₀`, and every point of the cell
is at a distance at least `(21 + 5R₁)M₁a₀` from the complement (`mem_inner_of_deep`). The points of `□^{∼4}` are at a
distance greater than `s = Ma_n` from the complement of `□₀` (`cube4_deep`), and
`(22 + 5R₁)M₁ + 2 ≤ M` by `6R₁M₁ ≤ M_c ≤ M/60` (`eq:layer-condition-operators`, `M ≥ 2(27 + L)M_c`); hence every fine
point within `2a₀` of `□^{∼4}` lies in `Ω°` (`cube_inner`).
* `mem_inner_of_deep`, `cube_inner`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A point deep in `X` lies in the inner domain.** -/
theorem mem_inner_of_deep (S : SeqDom) (m R₁ : ℕ) (X : Set (Tor (ellT S.L S.mT))) {z : Tor (ellT S.L S.mT)}
    (h : ∀ w ∉ X, (22 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * a0 S) < dist z w) :
    z ∈ retainedSupportInner S m R₁ X := by
  have ha : 0 < (S.L : ℝ) ^ m * a0 S := by have := a0_pos S; have := S.Lpos; positivity
  obtain ⟨y, hy, hzy⟩ := cells_cover ha z
  have hR : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hnear : ∀ p ∈ cell ((S.L : ℝ) ^ m * a0 S) y, dist z p ≤ (S.L : ℝ) ^ m * a0 S := fun p hp => by
    rw [mem_cell] at hp hzy
    rw [dist_eq_norm]
    have e : z - p = (z - y) - (p - y) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith only [hp, hzy])
  refine mem_iUnion₂.2 ⟨y, ⟨hy, fun p hp => ?_, fun p hp w hw => ?_⟩, hzy⟩
  · by_contra hpX
    have := h p hpX
    have := hnear p hp
    nlinarith only [this, ‹(22 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * a0 S) < dist z p›, ha, hR]
  · have h1 := h w hw
    have h2 := hnear p hp
    have h3 := dist_triangle z p w
    nlinarith only [h1, h2, h3, ha]

variable (S : SeqDom)

/-- **The fine points within `2a₀` of `□^{∼4}` lie in the inner domain of `□₀`.** -/
theorem cube_inner {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ cube4 S n k) {z : Tor (ellT S.L S.mT)}
    (hz : dist z (S.ef x) ≤ 2 * a0 S) : z ∈ cubeΩ S Q n hn k := by
  refine mem_inner_of_deep (cubeDQ S Q n hn k) Q.P.m₁ Q.P.R₁ (cube0 S n k) fun w hw => ?_
  have hdeep := cube4_deep S (by omega) k hx hw
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- `(22 + 5R₁)M₁ + 2 ≤ M`
  have hcond := Q.isMc.1.2.2.2.2.2.2.1
  rw [Q.layer_R₁, Q.layer_M₁] at hcond
  have hMr : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hm₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL1
  have hmc : (S.L : ℝ) ^ Q.P.m₁ ≤ (S.L : ℝ) ^ Q.mc := pow_le_pow_right₀ hL1 Q.m₁_le
  have hR : (0 : ℝ) ≤ Q.P.R₁ := Nat.cast_nonneg _
  have hbig : (22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ + 2 ≤ (S.L : ℝ) ^ S.mM := by
    nlinarith only [hcond, hMr, hm₁, hmc, hR, hL1]
  have hs : stepSide S n = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * a0 S := by
    unfold stepSide sp; push_cast; ring
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ hL1
  have h2 : ((22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ + 2) * a0 S ≤ stepSide S n := by
    rw [hs]
    have h1 := mul_le_mul_of_nonneg_right hbig ha.le
    have h2 : (S.L : ℝ) ^ S.mM * a0 S ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * a0 S :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hLn) ha.le
    exact h1.trans h2
  have h3 := dist_triangle (S.ef x) z w
  rw [dist_comm] at hz
  change (22 + 5 * (Q.P.R₁ : ℝ)) * ((S.L : ℝ) ^ Q.P.m₁ * a0 S) < dist z w
  nlinarith only [hdeep, h2, h3, hz]

end RetainedSmallField
end CoreLean

end
