module

public import CoreLean.CubeGaugeStatement
public import CoreLean.P3B14b
public import CoreLean.CubeChartBase

@[expose] public section

/-! # `prop:cube-gauge`: the points of `□^{∼4}` lie in the top layer of `𝖲`

Proof of `prop:cube-gauge`, "The setting": "by the assumption `M ≥ 2(27 + L)M_c` its top domain `Ω_{n+1}(□₀)` contains
`□^{∼4}`, so that the points of `□^{∼4}` lie in its layer `n + 1`." With `s = Ma_n` the side of the cubes of `π_n`,
`□^{∼4}` and `□₀ = □^{∼5}` are the cells of the sides `10s` and `12s` about one centre, so that the points of `□^{∼4}` are
at a distance greater than `s` from the complement of `□₀` (`cube4_deep`). The depth `D_{n+1}` of the minimal sequence is
smaller than `s`: by `minDepth_inv`, `(L − 1)(D_{n+1} − M₁a₀) ≤ M_ca₀(L^{n+2} + 28L^{n+1})`, and
`(L − 1)M₁ + L(L + 28)L^nM_c < 2(L − 1)(L + 27)L^nM_c ≤ (L − 1)L^nM` for `L ≥ 3` (`minDepth_lt`). Hence
`□^{∼4} ⊂ Ω_{n+1}(□₀)` (`minimalDomain_deep`, `cube4_subset_top`), and since the domains above `n + 1` are empty, the
scale of every fine point of `□^{∼4}` is `n + 1` (`sc_cube4`).
* `cube4_deep`, `minDepth_lt`, `cube4_subset_top`, `sc_cube4`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

/-- The points of `□^{∼4}` are at a distance greater than `s = Ma_n` from the complement of `□₀`. -/
theorem cube4_deep {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {x w : Tor (ellT S.L S.mT)}
    (hx : x ∈ cube4 S n k) (hw : w ∉ cube0 S n k) : stepSide S n < dist x w := by
  have h4 : cube4 S n k = cell (2 * (((1 + 4 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 4
  have h5 : cube0 S n k = cell (2 * (((1 + 5 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 5
  rw [h4, mem_cell] at hx
  rw [h5, mem_cell] at hw
  push_neg at hw
  push_cast at hx hw
  rw [dist_eq_norm, norm_sub_rev]
  have htri : ‖w - cornerPt S n k‖ ≤ ‖w - x‖ + ‖x - cornerPt S n k‖ := by
    have e : w - cornerPt S n k = (w - x) + (x - cornerPt S n k) := by abel
    rw [e]; exact norm_add_le _ _
  linarith only [hx, hw, htri]

/-- **The depth `D_{n+1}` of the minimal sequence is smaller than `s = Ma_n`.** -/
theorem minDepth_lt {m₁ mc n : ℕ} (hm : m₁ ≤ mc) (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) :
    minDepth S m₁ mc (n + 1) < stepSide S n := by
  have hinv := minDepth_inv S m₁ mc (n + 1) (by omega)
  have ha := a0_pos S
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL3]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (S.L : ℝ) ^ mc * (S.L : ℝ) ^ n := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hm₁ : (S.L : ℝ) ^ m₁ ≤ P := by
    rw [hP]
    calc (S.L : ℝ) ^ m₁ ≤ (S.L : ℝ) ^ mc := pow_le_pow_right₀ hL1 hm
      _ = (S.L : ℝ) ^ mc * 1 := (mul_one _).symm
      _ ≤ (S.L : ℝ) ^ mc * (S.L : ℝ) ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
  have hMr : 2 * (27 + (S.L : ℝ)) * P ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n := by
    have h := (Nat.cast_le (α := ℝ)).2 hM
    push_cast at h
    rw [hP, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hs : stepSide S n = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * a0 S := by
    unfold stepSide sp; push_cast; ring
  have hR : (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (n + 1 + 1) + 28 * (S.L : ℝ) ^ (n + 1)) =
      a0 S * P * ((S.L : ℝ) ^ 2 + 28 * S.L) := by
    rw [hP]; ring
  rw [hR] at hinv
  rw [hs]
  -- `(L − 1)D < (L − 1)·2(27 + L)Pa₀`
  have h1 : ((S.L : ℝ) - 1) * minDepth S m₁ mc (n + 1) ≤
      ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ m₁ * a0 S) + a0 S * P * ((S.L : ℝ) ^ 2 + 28 * S.L) := by
    linarith only [hinv]
  have h2 : ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ m₁ * a0 S) ≤ ((S.L : ℝ) - 1) * (P * a0 S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm₁ ha.le) (by linarith only [hL3])
  have h3 : ((S.L : ℝ) - 1) * (P * a0 S) + a0 S * P * ((S.L : ℝ) ^ 2 + 28 * S.L) <
      ((S.L : ℝ) - 1) * (2 * (27 + (S.L : ℝ)) * P * a0 S) := by
    have hq : 0 < (S.L : ℝ) ^ 2 + 23 * S.L - 53 := by nlinarith only [hL3]
    have hPa : 0 < P * a0 S := mul_pos hP0 ha
    nlinarith only [hq, hPa]
  have h4 : ((S.L : ℝ) - 1) * (2 * (27 + (S.L : ℝ)) * P * a0 S) ≤
      ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * a0 S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMr ha.le) (by linarith only [hL3])
  have h5 : ((S.L : ℝ) - 1) * minDepth S m₁ mc (n + 1) <
      ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * a0 S) := by
    linarith only [h1, h2, h3, h4]
  exact lt_of_mul_lt_mul_left h5 (by linarith only [hL3])

/-- **`□^{∼4} ⊂ Ω_{n+1}(□₀)`.** -/
theorem cube4_subset_top {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {m₁ mc : ℕ} (hm : m₁ ≤ mc)
    (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) :
    cube4 S n k ⊆ minimalDomain S m₁ mc (cube0 S n k) (n + 1) := fun x hx =>
  minimalDomain_deep S m₁ mc (cube0 S n k) (n + 1) (by omega) x
    (fun w hw => (minDepth_lt S hm hM).trans (cube4_deep S hn k hx hw))

/-- **The fine points of `□^{∼4}` have the scale `n + 1` in the minimal sequence of `□₀` of the order `n + 1`.** -/
theorem sc_cube4 {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ cube4 S n k) :
    (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).toDomSeq.sc x = n + 1 := by
  have htop := cube4_subset_top S (by omega) k Q.m₁_le hM hx
  have hmem : ∀ j, x ∈ (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).toDomSeq.Ω j ↔
      S.ef x ∈ (if j ≤ n + 1 then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) j else ∅) := fun _ => Iff.rfl
  refine le_antisymm ?_ (((derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).toDomSeq.mem_iff x
    (n + 1)).1 ((hmem _).2 (by rw [if_pos le_rfl]; exact htop)))
  by_contra hlt
  have h := (hmem _).1 ((derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).toDomSeq.mem_sc x)
  rw [if_neg (by omega)] at h
  exact Set.notMem_empty _ h

end RetainedSmallField
end CoreLean

end
