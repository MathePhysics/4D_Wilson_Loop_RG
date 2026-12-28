module

public import CoreLean.CubeBase
public import CoreLean.CubeZGood

@[expose] public section

/-! # `prop:cube-gauge`, CG9b-3a: the size of the gauge of contours on `□₀`

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps") needs the
conjugations by `ū^{−1} = u(y)^{−1}` to be close to isometries. If the bonds of a configuration and their inverses are
at most `c ≥ 1`, the transport along the tree from the corner `x₀` to a site `z = x₀ + m` of `□₀` and its inverse are at
most `c^{|m|₁} ≤ c^{4ℓ}` (`treeHol_norm_le`, `|m|₁ ≤ 4ℓ` on the box of side `ℓ`), so that the gauge of contours
`u(z) = U(τ_{x_□})^{−1}U(τ_z)` and its inverse are at most `c^{8ℓ}` at the sites of `□₀` (`cubeU_norm_le`), and
`‖Ad_{u(z)^{−1}}X‖ ≤ c^{16ℓ}‖X‖` (`norm_Ad_le`).
* `treeGauge_box_norm_le`, `cubeU_norm_le`, `Ad_cubeU_inv_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes GroupMean PairConcrete LatticePaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom}

/-- **The transport along the tree to a site of `□₀` and its inverse are at most `c^{4ℓ}`.** -/
theorem treeGauge_box_norm_le {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {V : Config N (SequenceAverages.N0 S)} {c : ℝ} (hc : 1 ≤ c)
    (hV : ∀ μ y, ‖((V μ y : GLN) : Mat)‖ ≤ c) (hVi : ∀ μ y, ‖(((V μ y)⁻¹ : GLN) : Mat)‖ ≤ c)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) :
    ‖((treeGauge V (cubeCorner S n k) z : GLN) : Mat)‖ ≤ c ^ (4 * (2 * (6 * S.L ^ (S.mM + n)))) ∧
      ‖(((treeGauge V (cubeCorner S n k) z)⁻¹ : GLN) : Mat)‖ ≤ c ^ (4 * (2 * (6 * S.L ^ (S.mM + n)))) := by
  obtain ⟨hbox, -⟩ := site_cube0_box hn h10 k hz
  have hm : (fun ν => (z ν - cubeCorner S n k ν).val) 0 + (fun ν => (z ν - cubeCorner S n k ν).val) 1 +
      (fun ν => (z ν - cubeCorner S n k ν).val) 2 + (fun ν => (z ν - cubeCorner S n k ν).val) 3 ≤
      4 * (2 * (6 * S.L ^ (S.mM + n))) := by
    have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2; have h3 := hbox 3
    simp only at h0 h1 h2 h3 ⊢
    omega
  have h := treeHol_norm_le (zero_le_one.trans hc) hV hVi (cubeCorner S n k)
    (fun ν => (z ν - cubeCorner S n k ν).val)
  have hpow := pow_le_pow_right₀ hc hm
  unfold treeGauge
  exact ⟨h.1.trans hpow, h.2.trans hpow⟩

/-- **The gauge of contours at a site of `□₀` and its inverse are at most `c^{8ℓ}`.** -/
theorem cubeU_norm_le {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) {c : ℝ} (hc : 1 ≤ c)
    (hV : ∀ μ y, ‖((pairConfig S q μ y : GLN) : Mat)‖ ≤ c)
    (hVi : ∀ μ y, ‖(((pairConfig S q μ y)⁻¹ : GLN) : Mat)‖ ≤ c)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) :
    ‖((cubeU S n k q z : GLN) : Mat)‖ ≤ c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ∧
      ‖(((cubeU S n k q z)⁻¹ : GLN) : Mat)‖ ≤ c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) := by
  have hxb : baseSite S n k ∈ fineSet S (cube0 S n k) := by
    rw [baseSite_eq_pt S n k]
    exact pt_mem_cube0 hn h10 k (fun _ => by
      show 6 * S.L ^ (S.mM + n) < 2 * (6 * S.L ^ (S.mM + n))
      have := Nat.one_le_pow (S.mM + n) S.L S.Lpos; omega)
  have hb := treeGauge_box_norm_le hn h10 k hc hV hVi hxb
  have hzb := treeGauge_box_norm_le hn h10 k hc hV hVi hz
  have e : c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) =
      c ^ (4 * (2 * (6 * S.L ^ (S.mM + n)))) * c ^ (4 * (2 * (6 * S.L ^ (S.mM + n)))) := by
    rw [← pow_add]; congr 1; ring
  have hp : 0 ≤ c ^ (4 * (2 * (6 * S.L ^ (S.mM + n)))) := pow_nonneg (zero_le_one.trans hc) _
  rw [e]
  unfold cubeU
  constructor
  · rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hb.2 hzb.1 (norm_nonneg _) hp)
  · rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hzb.2 hb.1 (norm_nonneg _) hp)

/-- `‖Ad_{u(z)^{−1}}X‖ ≤ c^{16ℓ}‖X‖` at the sites of `□₀`. -/
theorem Ad_cubeU_inv_le {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) {c : ℝ} (hc : 1 ≤ c)
    (hV : ∀ μ y, ‖((pairConfig S q μ y : GLN) : Mat)‖ ≤ c)
    (hVi : ∀ μ y, ‖(((pairConfig S q μ y)⁻¹ : GLN) : Mat)‖ ≤ c)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) (X : Mat) :
    ‖Ad (cubeU S n k q z)⁻¹ X‖ ≤ c ^ (16 * (2 * (6 * S.L ^ (S.mM + n)))) * ‖X‖ := by
  have h := cubeU_norm_le hn h10 k q hc hV hVi hz
  have hp : 0 ≤ c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) := pow_nonneg (zero_le_one.trans hc) _
  have e : c ^ (16 * (2 * (6 * S.L ^ (S.mM + n)))) =
      c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) * c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) := by
    rw [← pow_add]; congr 1; ring
  calc ‖Ad (cubeU S n k q z)⁻¹ X‖
      ≤ ‖(((cubeU S n k q z)⁻¹ : GLN) : Mat)‖ * ‖X‖ * ‖(((cubeU S n k q z)⁻¹⁻¹ : GLN) : Mat)‖ := GroupMean.norm_Ad_le _ _
    _ ≤ c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) * ‖X‖ * c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) := by
        rw [inv_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)) h.1 (norm_nonneg _)
          (mul_nonneg hp (norm_nonneg _))
    _ = c ^ (16 * (2 * (6 * S.L ^ (S.mM + n)))) * ‖X‖ := by rw [e]; ring

end RetainedSmallField
end CoreLean

end
