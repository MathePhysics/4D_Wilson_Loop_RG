module

public import CoreLean.CubeBase
public import CoreLean.LP5a

@[expose] public section

/-! # `prop:cube-gauge`, CG2b: the gauge of contours on a ball of forms

Proof of `prop:cube-gauge`, "The gauge of contours" and "The transformation": `X` is "holomorphic in `A'`", and the
constructions apply on a ball of forms `A'` with values in `𝔤^c`. For the trivial real part `U` replaced by a gauge field
`U` and a form `A'` with `a₀‖A'(b)‖ ≤ r ≤ 1`, the bonds of `𝐔 = e^{ia₀A'}U` are within `2r` of those of `U`, and so are
their inverses (`norm_exp_sub_one_le_two`), so that the plaquettes of `𝐔` are within `(1 + 2r)^4 − 1` of those of `U`
(`mul_dev`, `plaq_dev`). The estimate of the gauge of contours from `x_□` holds for every configuration whose bonds and
their inverses are at most `c` and whose plaquettes in `□₀` are within `ε` of `id` (`base_gauge_dev`, the argument of
`cube_contour` and `cube_base_dev` with these two inputs): `‖V^u(b) − id‖ ≤ 24ℓε` for `c^{8ℓ} ≤ 2`, `12ℓε ≤ ½`.
* `norm_unit_le_one`, `norm_unit_inv_le_one`, `mul_dev`, `plaq_dev`, `baseGauge`, `cubeU_eq_baseGauge`,
  `base_gauge_dev`, `moved_bond_dev`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom}

/-- A unitary matrix has the operator norm at most `1`. -/
lemma norm_unit_le_one {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : ‖(W : Mat)‖ ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  exact (CStarRing.norm_of_mem_unitary hW).le

/-- The inverse of a unitary matrix has the operator norm at most `1`. -/
lemma norm_unit_inv_le_one {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖((W⁻¹ : GLN) : Mat)‖ ≤ 1 := by
  have hstar : ((W⁻¹ : GLN) : Mat) = star (W : Mat) :=
    Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 hW)
  rw [hstar, norm_star]
  exact norm_unit_le_one hW

omit [NeZero N] in
/-- **Products of perturbations**: `‖a'b' − ab‖ ≤ (1 + x)(1 + y) − 1` for `‖a‖, ‖b‖ ≤ 1`, `‖a' − a‖ ≤ x`, `‖b' − b‖ ≤ y`. -/
lemma mul_dev {a a' b b' : Mat} {x y : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖a' - a‖ ≤ x)
    (hy : ‖b' - b‖ ≤ y) : ‖a' * b' - a * b‖ ≤ (1 + x) * (1 + y) - 1 := by
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hx
  have e : a' * b' - a * b = (a' - a) * (b' - b) + (a' - a) * b + a * (b' - b) := by noncomm_ring
  rw [e]
  have h1 : ‖(a' - a) * (b' - b)‖ ≤ x * y := (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hx0)
  have h2 : ‖(a' - a) * b‖ ≤ x * 1 := (norm_mul_le _ _).trans (mul_le_mul hx hb (norm_nonneg _) hx0)
  have h3 : ‖a * (b' - b)‖ ≤ 1 * y := (norm_mul_le _ _).trans (mul_le_mul ha hy (norm_nonneg _) zero_le_one)
  calc ‖(a' - a) * (b' - b) + (a' - a) * b + a * (b' - b)‖
      ≤ ‖(a' - a) * (b' - b)‖ + ‖(a' - a) * b‖ + ‖a * (b' - b)‖ := norm_add₃_le
    _ ≤ x * y + x * 1 + 1 * y := add_le_add (add_le_add h1 h2) h3
    _ = (1 + x) * (1 + y) - 1 := by ring

/-- **The plaquettes of a perturbation**: if the bonds of `V` and their inverses are within `δ` of those of a unitary
configuration `U`, the plaquettes of `V` are within `(1 + δ)^4 − 1` of those of `U`. -/
lemma plaq_dev {n : ℕ} [NeZero n] (V U : Config N n) (μ ν : Fin 4) (x : Site n) {δ : ℝ}
    (hU : ∀ κ y, ((U κ y : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hd : ∀ κ y, ‖((V κ y : GLN) : Mat) - ((U κ y : GLN) : Mat)‖ ≤ δ)
    (hdi : ∀ κ y, ‖(((V κ y)⁻¹ : GLN) : Mat) - (((U κ y)⁻¹ : GLN) : Mat)‖ ≤ δ) :
    ‖((plaq V μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤ (1 + δ) ^ 4 - 1 := by
  rw [plaq_eq, plaq_eq]
  simp only [Units.val_mul]
  have n1 := norm_unit_le_one (hU μ x)
  have n2 := norm_unit_le_one (hU ν (x + unit n μ))
  have n3 := norm_unit_inv_le_one (hU μ (x + unit n ν))
  have n12 : ‖((U μ x : GLN) : Mat) * ((U ν (x + unit n μ) : GLN) : Mat)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul n1 n2 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
  have n123 : ‖((U μ x : GLN) : Mat) * ((U ν (x + unit n μ) : GLN) : Mat) *
      (((U μ (x + unit n ν))⁻¹ : GLN) : Mat)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul n12 n3 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
  have d12 := mul_dev n1 n2 (hd μ x) (hd ν (x + unit n μ))
  have d123 := mul_dev n12 n3 d12 (hdi μ (x + unit n ν))
  have d1234 := mul_dev n123 (norm_unit_inv_le_one (hU ν x)) d123 (hdi ν x)
  refine d1234.trans (le_of_eq ?_)
  ring

/-- **The gauge of contours from `x_□`** of a configuration `V`: `u(z) = u₀(x_□)^{−1}u₀(z)`, `u₀` the tree gauge from the
corner `x₀`. -/
def baseGauge (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (V : Config N (SequenceAverages.N0 S)) :
    Site (SequenceAverages.N0 S) → GLN :=
  fun z => (treeGauge V (cubeCorner S n k) (baseSite S n k))⁻¹ * treeGauge V (cubeCorner S n k) z

theorem cubeU_eq_baseGauge (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) :
    cubeU S n k q = baseGauge n k (pairConfig S q) := rfl

/-- **The gauge of contours from `x_□` for a configuration with bounded bonds and small plaquettes**: if the bonds of
`V` and their inverses are at most `c`, `c^{8ℓ} ≤ 2`, and the plaquettes of `□₀` are within `ε` of `id`,
`12ℓε ≤ ½`, then `‖V^u(b) − id‖ ≤ 24ℓε` on the bonds of `□₀`. -/
theorem base_gauge_dev {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) {V : Config N (SequenceAverages.N0 S)} {c ε : ℝ} (hc1 : 1 ≤ c) (hε : 0 ≤ ε)
    (hV : ∀ μ y, ‖((V μ y : GLN) : Mat)‖ ≤ c) (hVi : ∀ μ y, ‖(((V μ y)⁻¹ : GLN) : Mat)‖ ≤ c)
    (hpl : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y → ‖((plaq V μ ν y : GLN) : Mat) - 1‖ ≤ ε)
    (hc8 : c ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2)
    (hsm : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * ε ≤ 1 / 2)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    ‖((V.gauge (baseGauge n k V) μ x : GLN) : Mat) - 1‖ ≤ 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * ε := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = 2 * (6 * S.L ^ (S.mM + n)) := ⟨_, rfl⟩
  rw [← hℓ] at hc8 hsm ⊢
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hsz := cube_side_lt hn h10
  obtain ⟨hbox, hμ, hpt⟩ := bond_cube0_box hn h10 k hx
  -- the gauge of contours from the corner
  have hcon := contour_gauge (U := V) (x₀ := cubeCorner S n k) (ℓv := fun _ => 2 * (6 * S.L ^ (S.mM + n)))
    (ℓ := 2 * (6 * S.L ^ (S.mM + n))) (fun _ => le_rfl) (fun _ => hsz.le) hc1 hε hV hVi
    (fun m' μ' ν' hμν hm' hm'μ hm'ν => by
      have hcorner : ∀ m'' : Fin 4 → ℕ, InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m'' →
          pt (cubeCorner S n k) m'' ∈ fineSet S (cube0 S n k) := fun m'' h => pt_mem_cube0 hn h10 k h
      have hμ' := inBox_succ hm' hm'μ
      have hν' := inBox_succ hm' hm'ν
      have hμν' : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n)))
          (Function.update (Function.update m' μ' (m' μ' + 1)) ν' (Function.update m' μ' (m' μ' + 1) ν' + 1)) :=
        inBox_succ hμ' (by rw [Function.update_of_ne (ne_of_lt hμν).symm]; exact hm'ν)
      refine hpl μ' ν' _ (ne_of_lt hμν) ⟨hcorner _ hm', ?_, ?_, ?_⟩
      · rw [pt_add_unit]; exact hcorner _ hμ'
      · rw [pt_add_unit]; exact hcorner _ hν'
      · rw [pt_add_unit, pt_add_unit]; exact hcorner _ hμν') hbox hμ
  rw [hpt, ← hℓ] at hcon
  have hy : c ^ (8 * ℓ) * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hc8 hε
  have hk : ((3 * ℓ : ℕ) : ℝ) * (c ^ (8 * ℓ) * ε) ≤ 1 / 2 := by
    push_cast
    have : (3 * (ℓ : ℝ)) * (c ^ (8 * ℓ) * ε) ≤ 3 * ℓ * (2 * ε) := mul_le_mul_of_nonneg_left hy (by positivity)
    linarith only [this, hsm]
  have hpow := one_add_pow_sub_one_le (by positivity) hk
  have h3 : ((3 * ℓ : ℕ) : ℝ) * (c ^ (8 * ℓ) * ε) ≤ 3 * ℓ * (2 * ε) := by
    push_cast; exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hd : ‖((V.gauge (treeGauge V (cubeCorner S n k)) μ x : GLN) : Mat) - 1‖ ≤ 12 * ℓ * ε := by
    linarith only [hcon, hpow, h3]
  -- the constant `t = u₀(x_□)`
  have hT := treeHol_norm_le hc0 hV hVi (cubeCorner S n k) (fun _ => 6 * S.L ^ (S.mM + n))
  have htg : treeGauge V (cubeCorner S n k) (baseSite S n k) =
      treeHol V (cubeCorner S n k) (fun _ => 6 * S.L ^ (S.mM + n)) := by
    rw [baseSite_eq_pt S n k]
    exact treeGauge_pt _ _ fun _ => by omega
  rw [← htg] at hT
  obtain ⟨t, ht⟩ : ∃ t, t = treeGauge V (cubeCorner S n k) (baseSite S n k) := ⟨_, rfl⟩
  rw [← ht] at hT
  have hexp : 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) =
      2 * ℓ := by omega
  rw [hexp] at hT
  have hc4 : c ^ (2 * ℓ) * c ^ (2 * ℓ) ≤ 2 := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hc1 (by omega)).trans hc8
  have hu : baseGauge n k V = fun z => t⁻¹ * treeGauge V (cubeCorner S n k) z := by
    rw [ht]; rfl
  rw [hu, gauge_const_mul]
  obtain ⟨W, hW⟩ : ∃ W, W = V.gauge (treeGauge V (cubeCorner S n k)) μ x := ⟨_, rfl⟩
  rw [← hW] at hd ⊢
  have e : (((t⁻¹ * W * t⁻¹⁻¹ : GLN) : Mat) - 1) = ((t⁻¹ : GLN) : Mat) * ((W : Mat) - 1) * ((t : GLN) : Mat) := by
    rw [inv_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [e]
  calc ‖((t⁻¹ : GLN) : Mat) * ((W : Mat) - 1) * ((t : GLN) : Mat)‖
      ≤ ‖((t⁻¹ : GLN) : Mat)‖ * ‖(W : Mat) - 1‖ * ‖((t : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖((t⁻¹ : GLN) : Mat)‖ * ‖((t : GLN) : Mat)‖) * ‖(W : Mat) - 1‖ := by ring
    _ ≤ (c ^ (2 * ℓ) * c ^ (2 * ℓ)) * (12 * ℓ * ε) :=
        mul_le_mul (mul_le_mul hT.2 hT.1 (norm_nonneg _) (by positivity)) hd (norm_nonneg _) (by positivity)
    _ ≤ 2 * (12 * ℓ * ε) := mul_le_mul_of_nonneg_right hc4 (by positivity)
    _ = 24 * ℓ * ε := by ring

/-- **The bonds of `e^{ia₀A'}U`**: for a gauge field `U` and `a₀‖A'(b)‖ ≤ r ≤ 1`, the bonds of the pair
`(e^{ia₀A'}U, 𝐉)` and their inverses are within `2r` of those of `U`, and at most `e^r`. -/
theorem moved_bond_dev (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    (hU : ∀ b, U b ∈ G.carrier) {A' : XBonds S (cube0 S n k) → Mat} (J : XBonds S (cube0 S n k) → Mat) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : ∀ b, a0 S * ‖A' b‖ ≤ r) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    ‖((pairConfig S (cubeMkPair n k A' U J) μ y : GLN) : Mat) -
        ((supportedConfigValue S (fineSet S (cube0 S n k)) U μ y : GLN) : Mat)‖ ≤ 2 * r ∧
      ‖(((pairConfig S (cubeMkPair n k A' U J) μ y)⁻¹ : GLN) : Mat) -
        (((supportedConfigValue S (fineSet S (cube0 S n k)) U μ y)⁻¹ : GLN) : Mat)‖ ≤ 2 * r ∧
      ‖((pairConfig S (cubeMkPair n k A' U J) μ y : GLN) : Mat)‖ ≤ Real.exp r ∧
      ‖(((pairConfig S (cubeMkPair n k A' U J) μ y)⁻¹ : GLN) : Mat)‖ ≤ Real.exp r := by
  have ha := a0_pos S
  by_cases h : (μ, y) ∈ supportBondSet S (fineSet S (cube0 S n k))
  · simp only [pairConfig, supportedConfigValue, cubeMkPair, dif_pos h]
    obtain ⟨b, hb⟩ : ∃ b : XBonds S (cube0 S n k), b = ⟨(μ, y), h⟩ := ⟨_, rfl⟩
    rw [← hb]
    have hW := G.unitary _ (hU b)
    have hn : ‖(Complex.I * aC S) • A' b‖ = a0 S * ‖A' b‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hn' : ‖-((Complex.I * aC S) • A' b)‖ = a0 S * ‖A' b‖ := by rw [norm_neg, hn]
    have he := norm_exp_sub_one_le_two (N := N) ((hn.trans_le (hA b)).trans hr1)
    have he' := norm_exp_sub_one_le_two (N := N) ((hn'.trans_le (hA b)).trans hr1)
    rw [hn] at he
    rw [hn'] at he'
    have hu := norm_unit_le_one hW
    have hui := norm_unit_inv_le_one hW
    have hsm : (Complex.I * aC S) • A' b = Complex.I • (aC S • A' b) := by rw [mul_smul]
    have hna : ‖aC S • A' b‖ = a0 S * ‖A' b‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    obtain ⟨hb1, hb2⟩ := bond_norm_le hW (aC S • A' b)
    rw [hna] at hb1 hb2
    rw [← hsm] at hb1 hb2
    have hexp : Real.exp (a0 S * ‖A' b‖) ≤ Real.exp r := Real.exp_le_exp.2 (hA b)
    refine ⟨?_, ?_, hb1.trans hexp, hb2.trans hexp⟩
    · have e : ((expU ((Complex.I * aC S) • A' b) * U b : GLN) : Mat) - ((U b : GLN) : Mat) =
          (NormedSpace.exp ((Complex.I * aC S) • A' b) - 1) * ((U b : GLN) : Mat) := by
        rw [Units.val_mul, expU_val, sub_mul, one_mul]
      rw [e]
      calc ‖(NormedSpace.exp ((Complex.I * aC S) • A' b) - 1) * ((U b : GLN) : Mat)‖
          ≤ ‖NormedSpace.exp ((Complex.I * aC S) • A' b) - 1‖ * ‖((U b : GLN) : Mat)‖ := norm_mul_le _ _
        _ ≤ (2 * (a0 S * ‖A' b‖)) * 1 := mul_le_mul he hu (norm_nonneg _) (by positivity)
        _ ≤ 2 * r := by linarith only [hA b]
    · have e : (((expU ((Complex.I * aC S) • A' b) * U b)⁻¹ : GLN) : Mat) - (((U b)⁻¹ : GLN) : Mat) =
          (((U b)⁻¹ : GLN) : Mat) * (NormedSpace.exp (-((Complex.I * aC S) • A' b)) - 1) := by
        rw [mul_inv_rev, Units.val_mul, expU_inv, expU_val, mul_sub, mul_one]
      rw [e]
      calc ‖(((U b)⁻¹ : GLN) : Mat) * (NormedSpace.exp (-((Complex.I * aC S) • A' b)) - 1)‖
          ≤ ‖(((U b)⁻¹ : GLN) : Mat)‖ * ‖NormedSpace.exp (-((Complex.I * aC S) • A' b)) - 1‖ := norm_mul_le _ _
        _ ≤ 1 * (2 * (a0 S * ‖A' b‖)) := mul_le_mul hui he' (norm_nonneg _) zero_le_one
        _ ≤ 2 * r := by linarith only [hA b]
  · simp only [pairConfig, supportedConfigValue, dif_neg h, sub_self, norm_zero, inv_one, Units.val_one]
    have h1 : ‖(1 : Mat)‖ ≤ Real.exp r := CoreLean.norm_one_mat_le.trans (Real.one_le_exp hr0)
    exact ⟨by linarith only [hr0], by linarith only [hr0], h1, h1⟩

end RetainedSmallField
end CoreLean

end
