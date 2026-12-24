module

public import CoreLean.CubeSites
public import CoreLean.ContourGauge

@[expose] public section

/-! # `prop:cube-gauge`, CG1: the gauge of contours at a representative

Proof of `prop:cube-gauge`, "The gauge of contours", at a representative `(𝐔, 𝐉)` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)`,
`𝐔 = e^{ia₀A'}U`: the sites of `□₀` are the box `x₀ + m`, `0 ≤ m_ν < ℓ = 12L^{m_M+n}` (`mem_fineSet_cube0_iff`); the
plaquettes of `𝐔` in `□₀` are within `ε = √Nα'₀(a₀/a_{n+1})²` of `id` in the operator norm (condition (iii) and
`lem:norms`(i)); the bonds and their inverses are at most `c` for `e^{a₀‖A'(b)‖} ≤ c` (`bond_norm_le`, `U` unitary; the
identity outside `□₀`). Hence in the gauge `u = U(γ)` of the contours of the tree from `x₀` (`contour_gauge`),
`1 + ‖𝐔^u(b) − id‖ ≤ (1 + c^{8ℓ}ε)^{3ℓ}` on the bonds of `□₀` (`cube_contour`).
* `cubeCorner`, `pt_sub_cubeCorner`, `pt_mem_cube0`, `site_cube0_box`, `bond_cube0_box`, `pairConfig_norm_le`,
  `cube_contour`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- The corner site `x₀ = x_□ − 6L^{m_M+n}(1, 1, 1, 1)` of the box of `□₀`. -/
def cubeCorner (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Site (SequenceAverages.N0 S) :=
  fun ν => baseSite S n k ν - ((6 * S.L ^ (S.mM + n) : ℕ) : ZMod (SequenceAverages.N0 S))

theorem pt_sub_cubeCorner (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (m : Fin 4 → ℕ) (ν : Fin 4) :
    pt (cubeCorner S n k) m ν - cubeCorner S n k ν = ((m ν : ℕ) : ZMod (SequenceAverages.N0 S)) := by
  simp [pt]

variable {S}

/-- **The points of the box are sites of `□₀`.** -/
theorem pt_mem_cube0 {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {m : Fin 4 → ℕ} (hm : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m) :
    pt (cubeCorner S n k) m ∈ fineSet S (cube0 S n k) := by
  rw [mem_fineSet_cube0_iff hn h10 k]
  intro ν
  have hsz : 2 * (6 * S.L ^ (S.mM + n)) ≤ SequenceAverages.N0 S := by
    have := (mem_fineSet_cube0_iff hn h10 k (cubeCorner S n k)).1
    rw [SequenceAverages.N0_eq S]
    have h1 : S.L ^ (S.mM + n) * S.L ^ (S.k - n) = S.L ^ S.mM * S.L ^ S.k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 1 ≤ S.L ^ (S.k - n) := Nat.one_le_pow _ _ S.Lpos
    have hP : S.L ^ (S.mM + n) ≤ S.L ^ S.mM * S.L ^ S.k := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ h2
    have h5 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h10
    have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    rw [h3]
    have e : (10 * S.L ^ S.mM + 1) * S.L ^ S.k = 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k := by ring
    rw [e] at h5
    omega
  show (pt (cubeCorner S n k) m ν - cubeCorner S n k ν).val < _
  rw [pt_sub_cubeCorner, ZMod.val_natCast, Nat.mod_eq_of_lt ((hm ν).trans_le hsz)]
  exact hm ν

/-- **The sites of `□₀` are points of the box**: `x = x₀ + m` with `m_ν = (x_ν − x₀_ν).val < 12L^{m_M+n}`. -/
theorem site_cube0_box {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S (cube0 S n k)) :
    InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) (fun ν => (x ν - cubeCorner S n k ν).val) ∧
      pt (cubeCorner S n k) (fun ν => (x ν - cubeCorner S n k ν).val) = x := by
  refine ⟨fun ν => (mem_fineSet_cube0_iff hn h10 k x).1 hx ν, funext fun ν => ?_⟩
  simp [pt, ZMod.natCast_zmod_val]

/-- **The bonds of `□₀` are bonds of the box**: for a bond `(x, x + a₀e_μ)` of `□₀`, `x = x₀ + m` with `m` in the box
and `m_μ + 1 < 12L^{m_M+n}`. -/
theorem bond_cube0_box {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) (fun ν => (x ν - cubeCorner S n k ν).val) ∧
      (x μ - cubeCorner S n k μ).val + 1 < 2 * (6 * S.L ^ (S.mM + n)) ∧
      pt (cubeCorner S n k) (fun ν => (x ν - cubeCorner S n k ν).val) = x := by
  obtain ⟨hbox, hpt⟩ := site_cube0_box hn h10 k hx.1
  refine ⟨hbox, ?_, hpt⟩
  have h2 := (mem_fineSet_cube0_iff hn h10 k (x + unit _ μ)).1 hx.2 μ
  have hsz : 2 * (6 * S.L ^ (S.mM + n)) < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq S]
    have h1 : S.L ^ (S.mM + n) * S.L ^ (S.k - n) = S.L ^ S.mM * S.L ^ S.k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2' : 1 ≤ S.L ^ (S.k - n) := Nat.one_le_pow _ _ S.Lpos
    have hP : S.L ^ (S.mM + n) ≤ S.L ^ S.mM * S.L ^ S.k := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ h2'
    have h5 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h10
    have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    have h4 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
    rw [h3]
    have e : (10 * S.L ^ S.mM + 1) * S.L ^ S.k = 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k := by ring
    rw [e] at h5
    omega
  -- `(x + e_μ − x₀)_μ = (x − x₀)_μ + 1`
  have e : (x + CoreLean.unit (SequenceAverages.N0 S) μ) μ - cubeCorner S n k μ =
      (x μ - cubeCorner S n k μ) + 1 := by
    rw [Pi.add_apply, CoreLean.unit, Pi.single_eq_same]; ring
  change ((x + CoreLean.unit (SequenceAverages.N0 S) μ) μ - cubeCorner S n k μ).val < _ at h2
  rw [e] at h2
  have hv : (x μ - cubeCorner S n k μ).val < 2 * (6 * S.L ^ (S.mM + n)) := hbox μ
  haveI : Fact (1 < SequenceAverages.N0 S) := ⟨by omega⟩
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one (n := SequenceAverages.N0 S)]; omega), ZMod.val_one] at h2
  · exact h2

/-- **The bonds of a representative and their inverses are at most `c`** for `e^{a₀‖A'(b)‖} ≤ c`, `1 ≤ c`. -/
theorem pairConfig_norm_le {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hjk : j ≤ S.k}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Mat} (hq : CubePairRep Q j hjk X α₀ α₁ q U A') {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ b, Real.exp (a0 S * ‖A' b‖) ≤ c) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    ‖((pairConfig S q μ y : GLN) : Mat)‖ ≤ c ∧ ‖(((pairConfig S q μ y)⁻¹ : GLN) : Mat)‖ ≤ c := by
  show ‖((supportedConfigValue S (fineSet S X) q.1 μ y : GLN) : Mat)‖ ≤ c ∧
    ‖(((supportedConfigValue S (fineSet S X) q.1 μ y)⁻¹ : GLN) : Mat)‖ ≤ c
  unfold supportedConfigValue
  split_ifs with h
  · rw [hq.rep]
    have e : (Complex.I * aC S) • A' ⟨(μ, y), h⟩ = Complex.I • (aC S • A' ⟨(μ, y), h⟩) := by rw [smul_smul]
    rw [e]
    obtain ⟨h1, h2⟩ := bond_norm_le (G.unitary _ (hq.real_mem ⟨(μ, y), h⟩)) (aC S • A' ⟨(μ, y), h⟩)
    have hn : ‖aC S • A' ⟨(μ, y), h⟩‖ = a0 S * ‖A' ⟨(μ, y), h⟩‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    rw [hn] at h1 h2
    exact ⟨h1.trans (hc _), h2.trans (hc _)⟩
  · simp only [inv_one, Units.val_one]
    exact ⟨CoreLean.norm_one_mat_le.trans hc1, CoreLean.norm_one_mat_le.trans hc1⟩

/-- **CG1 at a representative**: in the gauge of the contours of the tree from the corner site of `□₀`,
`1 + ‖𝐔^u(b) − id‖ ≤ (1 + c^{8ℓ}ε)^{3ℓ}` on the bonds of `□₀`, `ℓ = 12L^{m_M+n}`, `ε = √Nα'₀(a₀/a_{n+1})²`. -/
theorem cube_contour {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S (cube0 S n k)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {A' : XBonds S (cube0 S n k) → Mat} (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀) {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ b, Real.exp (a0 S * ‖A' b‖) ≤ c)
    {m : Fin 4 → ℕ} (hm : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m) {ν : Fin 4}
    (hmν : m ν + 1 < 2 * (6 * S.L ^ (S.mM + n))) :
    1 + ‖(((pairConfig S q).gauge (treeGauge (pairConfig S q) (cubeCorner S n k)) ν
        (pt (cubeCorner S n k) m) : GLN) : Mat) - 1‖ ≤
      (1 + c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) *
        (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2))) ^ (3 * (2 * (6 * S.L ^ (S.mM + n)))) := by
  have hsz : 2 * (6 * S.L ^ (S.mM + n)) ≤ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq S]
    have h1 : S.L ^ (S.mM + n) * S.L ^ (S.k - n) = S.L ^ S.mM * S.L ^ S.k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 1 ≤ S.L ^ (S.k - n) := Nat.one_le_pow _ _ S.Lpos
    have hP : S.L ^ (S.mM + n) ≤ S.L ^ S.mM * S.L ^ S.k := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ h2
    have h5 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h10
    have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    rw [h3]
    have e : (10 * S.L ^ S.mM + 1) * S.L ^ S.k = 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k := by ring
    rw [e] at h5
    omega
  have hε : 0 ≤ Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) := by positivity
  refine contour_gauge (fun _ => le_rfl) (fun _ => hsz) hc1 hε
    (fun μ y => (pairConfig_norm_le hq hc1 hc μ y).1) (fun μ y => (pairConfig_norm_le hq hc1 hc μ y).2)
    (fun m' μ ν' hμν hm' hm'μ hm'ν => ?_) hm hmν
  -- the plaquettes of the box lie in `□₀`
  have hcorner : ∀ m'' : Fin 4 → ℕ, InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m'' →
      pt (cubeCorner S n k) m'' ∈ fineSet S (cube0 S n k) := fun m'' h => pt_mem_cube0 hn h10 k h
  have hP : PlaqIn (fineSet S (cube0 S n k)) μ ν' (pt (cubeCorner S n k) m') := by
    have hμ := inBox_succ hm' hm'μ
    have hν := inBox_succ hm' hm'ν
    have hμν' : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n)))
        (Function.update (Function.update m' μ (m' μ + 1)) ν' (Function.update m' μ (m' μ + 1) ν' + 1)) :=
      inBox_succ hμ (by rw [Function.update_of_ne (ne_of_lt hμν).symm]; exact hm'ν)
    refine ⟨hcorner _ hm', ?_, ?_, ?_⟩
    · rw [pt_add_unit]; exact hcorner _ hμ
    · rw [pt_add_unit]; exact hcorner _ hν
    · rw [pt_add_unit, pt_add_unit]; exact hcorner _ hμν'
  have hhs := hq.plaq_bound μ ν' _ (ne_of_lt hμν) hP
  exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hhs (Real.sqrt_nonneg _))

end RetainedSmallField
end CoreLean

end
