module

public import CoreLean.CubeHoloReal

@[expose] public section

/-! # `prop:cube-gauge`, CG8a: products of close bonds

Proof of `prop:cube-gauge`, "The factorisation of `w`": the gauge of contours `u` of `e^{ia₀A'}U` and the gauge of
contours `u_r` of `U` differ little, being products of at most `8ℓ` bonds which differ by at most `ε`. If
`‖x‖, ‖x'‖ ≤ c^a`, `‖x − x'‖ ≤ ac^aε` and the same for `y` with `b`, then `‖xy − x'y'‖ ≤ (a + b)c^{a+b}ε` for `c ≥ 1`
(`prod_close`); by induction along the lines of the tree, for the transports along the tree and their inverses
(`lineProd_close`, `lineProd_inv_close`, `treeHol_close`), and for the gauge of contours at the sites of `□₀`,
`‖u(z) − u_r(z)‖ ≤ 8ℓc^{8ℓ}ε` (`cubeU_close`).
* `prod_close`, `lineProd_close`, `lineProd_inv_close`, `treeHol_close`, `CloseAt.mono`, `treeGauge_box_close`,
  `cubeU_close`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes PairConcrete LatticePaths WalkLocal

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- Two factors close at the exponents `a`, `b`. -/
def CloseAt (c ε : ℝ) (a : ℕ) (x x' : Mat) : Prop :=
  ‖x‖ ≤ c ^ a ∧ ‖x'‖ ≤ c ^ a ∧ ‖x - x'‖ ≤ a * c ^ a * ε

/-- **`‖xy − x'y'‖ ≤ (a + b)c^{a+b}ε`.** -/
theorem prod_close {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε) {a b : ℕ} {x x' y y' : Mat}
    (hx : CloseAt c ε a x x') (hy : CloseAt c ε b y y') : CloseAt c ε (a + b) (x * y) (x' * y') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hca : 0 ≤ c ^ a := pow_nonneg hc0 a
  have hcb : 0 ≤ c ^ b := pow_nonneg hc0 b
  unfold CloseAt
  rw [pow_add]
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul hx1 hy1 (norm_nonneg _) hca),
    (norm_mul_le _ _).trans (mul_le_mul hx2 hy2 (norm_nonneg _) hca), ?_⟩
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]
  have h1 : ‖(x - x') * y‖ ≤ a * c ^ a * ε * c ^ b :=
    (norm_mul_le _ _).trans (mul_le_mul hx3 hy1 (norm_nonneg _) (by positivity))
  have h2 : ‖x' * (y - y')‖ ≤ c ^ a * (b * c ^ b * ε) :=
    (norm_mul_le _ _).trans (mul_le_mul hx2 hy3 (norm_nonneg _) hca)
  push_cast
  calc ‖(x - x') * y + x' * (y - y')‖ ≤ a * c ^ a * ε * c ^ b + c ^ a * (b * c ^ b * ε) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (a + b) * (c ^ a * c ^ b) * ε := by ring

variable {n : ℕ} [NeZero n]

/-- **The transports along a line.** -/
theorem lineProd_close {V V' : Config N n} {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hb : ∀ μ y, CloseAt c ε 1 ((V μ y : GLN) : Mat) ((V' μ y : GLN) : Mat))
    (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) :
    CloseAt c ε k ((lineProd V x₀ b μ k : GLN) : Mat) ((lineProd V' x₀ b μ k : GLN) : Mat) := by
  induction k with
  | zero =>
    rw [lineProd_zero, lineProd_zero]
    exact ⟨by simpa using norm_one_mat_le, by simpa using norm_one_mat_le, by simp⟩
  | succ k ih =>
    rw [lineProd_succ, lineProd_succ, Units.val_mul, Units.val_mul]
    exact prod_close hc hε ih (hb _ _)

/-- **The inverses of the transports along a line.** -/
theorem lineProd_inv_close {V V' : Config N n} {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hb : ∀ μ y, CloseAt c ε 1 (((V μ y)⁻¹ : GLN) : Mat) (((V' μ y)⁻¹ : GLN) : Mat))
    (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) :
    CloseAt c ε k (((lineProd V x₀ b μ k)⁻¹ : GLN) : Mat) (((lineProd V' x₀ b μ k)⁻¹ : GLN) : Mat) := by
  induction k with
  | zero =>
    rw [lineProd_zero, lineProd_zero]
    exact ⟨by simpa using norm_one_mat_le, by simpa using norm_one_mat_le, by simp⟩
  | succ k ih =>
    rw [lineProd_succ, lineProd_succ, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul,
      show k + 1 = 1 + k by ring]
    exact prod_close hc hε (hb _ _) ih

/-- **The transports along the tree and their inverses.** -/
theorem treeHol_close {V V' : Config N n} {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hb : ∀ μ y, CloseAt c ε 1 ((V μ y : GLN) : Mat) ((V' μ y : GLN) : Mat))
    (hbi : ∀ μ y, CloseAt c ε 1 (((V μ y)⁻¹ : GLN) : Mat) (((V' μ y)⁻¹ : GLN) : Mat))
    (x₀ : Site n) (m : Fin 4 → ℕ) :
    CloseAt c ε (m 3 + m 2 + m 1 + m 0) ((treeHol V x₀ m : GLN) : Mat) ((treeHol V' x₀ m : GLN) : Mat) ∧
    CloseAt c ε (m 0 + (m 1 + (m 2 + m 3))) (((treeHol V x₀ m)⁻¹ : GLN) : Mat) (((treeHol V' x₀ m)⁻¹ : GLN) : Mat) := by
  have l := fun b μ k => lineProd_close hc hε hb x₀ b μ k
  have li := fun b μ k => lineProd_inv_close hc hε hbi x₀ b μ k
  constructor
  · unfold treeHol
    simp only [Units.val_mul]
    exact prod_close hc hε (prod_close hc hε (prod_close hc hε (l ![0, 0, 0, 0] 3 (m 3))
      (l ![0, 0, 0, m 3] 2 (m 2))) (l ![0, 0, m 2, m 3] 1 (m 1))) (l ![0, m 1, m 2, m 3] 0 (m 0))
  · unfold treeHol
    simp only [mul_inv_rev, Units.val_mul]
    exact prod_close hc hε (li ![0, m 1, m 2, m 3] 0 (m 0)) (prod_close hc hε (li ![0, 0, m 2, m 3] 1 (m 1))
      (prod_close hc hε (li ![0, 0, 0, m 3] 2 (m 2)) (li ![0, 0, 0, 0] 3 (m 3))))

/-- Weakening the exponent of `CloseAt`. -/
theorem CloseAt.mono {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε) {a a' : ℕ} (h : a ≤ a') {x x' : Mat}
    (hx : CloseAt c ε a x x') : CloseAt c ε a' x x' := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hp := pow_le_pow_right₀ hc h
  have ha : (a : ℝ) ≤ a' := by exact_mod_cast h
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨h1.trans hp, h2.trans hp, h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ha hp (pow_nonneg hc0 a) (Nat.cast_nonneg _)) hε)⟩

section Cube

variable [NeZero N] {S : SeqDom}

/-- The transport along the tree to a site of `□₀` and its inverse, at the exponent `4ℓ`. -/
theorem treeGauge_box_close {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {V V' : Config N (SequenceAverages.N0 S)} {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hb : ∀ μ y, CloseAt c ε 1 ((V μ y : GLN) : Mat) ((V' μ y : GLN) : Mat))
    (hbi : ∀ μ y, CloseAt c ε 1 (((V μ y)⁻¹ : GLN) : Mat) (((V' μ y)⁻¹ : GLN) : Mat))
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) :
    CloseAt c ε (4 * (2 * (6 * S.L ^ (S.mM + n)))) ((treeGauge V (cubeCorner S n k) z : GLN) : Mat)
        ((treeGauge V' (cubeCorner S n k) z : GLN) : Mat) ∧
      CloseAt c ε (4 * (2 * (6 * S.L ^ (S.mM + n)))) (((treeGauge V (cubeCorner S n k) z)⁻¹ : GLN) : Mat)
        (((treeGauge V' (cubeCorner S n k) z)⁻¹ : GLN) : Mat) := by
  obtain ⟨hbox, -⟩ := site_cube0_box hn h10 k hz
  have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2; have h3 := hbox 3
  simp only at h0 h1 h2 h3
  have h := treeHol_close hc hε hb hbi (cubeCorner S n k) (fun ν => (z ν - cubeCorner S n k ν).val)
  unfold treeGauge
  exact ⟨CloseAt.mono hc hε (by omega) h.1, CloseAt.mono hc hε (by omega) h.2⟩

/-- **`‖u(z) − u'(z)‖ ≤ 8ℓc^{8ℓ}ε` at the sites of `□₀`.** -/
theorem cubeU_close {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q q' : PairOn (N := N) S (cube0 S n k)) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hb : ∀ μ y, CloseAt c ε 1 ((pairConfig S q μ y : GLN) : Mat) ((pairConfig S q' μ y : GLN) : Mat))
    (hbi : ∀ μ y, CloseAt c ε 1 (((pairConfig S q μ y)⁻¹ : GLN) : Mat) (((pairConfig S q' μ y)⁻¹ : GLN) : Mat))
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) :
    ‖((cubeU S n k q z : GLN) : Mat) - ((cubeU S n k q' z : GLN) : Mat)‖ ≤
      (((8 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ)) * c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) * ε := by
  have hxb : baseSite S n k ∈ fineSet S (cube0 S n k) := by
    rw [baseSite_eq_pt S n k]
    exact pt_mem_cube0 hn h10 k (fun _ => by
      show 6 * S.L ^ (S.mM + n) < 2 * (6 * S.L ^ (S.mM + n))
      have := Nat.one_le_pow (S.mM + n) S.L S.Lpos; omega)
  have hb' := (treeGauge_box_close hn h10 k hc hε hb hbi hxb).2
  have hz' := (treeGauge_box_close hn h10 k hc hε hb hbi hz).1
  have h := prod_close hc hε hb' hz'
  unfold cubeU
  rw [Units.val_mul, Units.val_mul]
  have e : 4 * (2 * (6 * S.L ^ (S.mM + n))) + 4 * (2 * (6 * S.L ^ (S.mM + n))) = 8 * (2 * (6 * S.L ^ (S.mM + n))) := by
    ring
  rw [e] at h
  exact h.2.2

end Cube

end RetainedSmallField
end CoreLean

end
