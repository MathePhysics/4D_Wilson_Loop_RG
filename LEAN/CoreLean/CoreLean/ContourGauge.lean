import CoreLean.CubeGauge
import CoreLean.LieAlgebra

/-! # `prop:cube-gauge`, CG1: the gauge of contours for complex configurations

Proof of `prop:cube-gauge`, "The gauge of contours": in the gauge `u(z) = 𝐔(τ_z)` of the paths `τ_z` from the base site,
`𝐔^u(b)` is a product of conjugated plaquettes, and "`‖𝐔^u(b) − id‖ ≤ e^{Σ_l‖W_l − id‖} − 1`". In the gauge of the
tree the configuration `V = 𝐔^u` is `1` on the bonds of the tree (`treeGauge_tree`, which holds for every
configuration), and going down a line on whose bonds `V = 1`, `V_ν(x + e_μ) = V(∂p_{μν}(x))V_ν(x)`. With the operator
norm, `1 + ‖AB − 1‖ ≤ (1 + ‖A − 1‖)(1 + ‖B − 1‖)` (`one_add_norm_mul_sub_one`), so that a bond is reached from the tree
by at most `3ℓ` plaquettes of `V` and `1 + ‖V(b) − 1‖ ≤ (1 + ε)^{3ℓ}` (`contour_tree`), for plaquettes of `V` within
`ε` of `1`. No unitarity is used: this is the complex version of `cube_gauge_tree`.
In the gauge `u(x) = U(γ_x)` the plaquettes are `u(x)U(∂p)u(x)^{−1}` (`plaq_gauge_norm_le`), with
`‖U(γ)^{±1}‖ ≤ c^{|γ|}` for bonds and inverses at most `c` (`treeHol_norm_le`); hence `contour_gauge`.
* `one_add_norm_mul_sub_one`, `descendC`, `tree_line_one`, `contour_tree`, `lineProd_norm_le`, `lineProd_inv_norm_le`,
  `treeHol_norm_le`, `plaq_gauge_norm_le`, `opNorm_one_le'`, `bond_norm_le`, `contour_gauge`, `one_add_pow_sub_one_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero n] in
/-- `1 + ‖AB − 1‖ ≤ (1 + ‖A − 1‖)(1 + ‖B − 1‖)`. -/
lemma one_add_norm_mul_sub_one (A B : Mat) : 1 + ‖A * B - 1‖ ≤ (1 + ‖A - 1‖) * (1 + ‖B - 1‖) := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  have h1 : ‖A * B - 1‖ ≤ ‖A - 1‖ * ‖B - 1‖ + ‖A - 1‖ + ‖B - 1‖ := by
    rw [e]
    exact (norm_add₃_le).trans (by gcongr; exact norm_mul_le _ _)
  nlinarith only [h1]

/-- **Going down a line in the direction `μ`** on whose `μ`-bonds `U = 1`:
`1 + ‖U_ν(x₀ + m) − 1‖ ≤ (1 + ε)^{m_μ}(1 + ‖U_ν(x₀ + m|_{m_μ = 0}) − 1‖)`. -/
lemma descendC (U : Config N n) (x₀ : Site n) {μ ν : Fin 4} (m : Fin 4 → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ k < m μ, U μ (pt x₀ (Function.update m μ k)) = 1 ∧
      U μ (pt x₀ (Function.update m μ k) + unit n ν) = 1)
    (hpl : ∀ k < m μ, ‖((plaq U μ ν (pt x₀ (Function.update m μ k)) : GLN) : Mat) - 1‖ ≤ ε) :
    1 + ‖((U ν (pt x₀ m) : GLN) : Mat) - 1‖ ≤
      (1 + ε) ^ m μ * (1 + ‖((U ν (pt x₀ (Function.update m μ 0)) : GLN) : Mat) - 1‖) := by
  have key : ∀ j ≤ m μ, 1 + ‖((U ν (pt x₀ (Function.update m μ j)) : GLN) : Mat) - 1‖ ≤
      (1 + ε) ^ j * (1 + ‖((U ν (pt x₀ (Function.update m μ 0)) : GLN) : Mat) - 1‖) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < m μ := hk
      obtain ⟨hU1, hU2⟩ := h1 k hk'
      have hp := plaq_eq U μ ν (pt x₀ (Function.update m μ k))
      rw [hU1, hU2, pt_add_unit] at hp
      simp only [Function.update_self, Function.update_idem, one_mul, inv_one, mul_one] at hp
      have hW : ((U ν (pt x₀ (Function.update m μ (k + 1))) : GLN) : Mat) =
          (plaq U μ ν (pt x₀ (Function.update m μ k)) : Mat) *
            ((U ν (pt x₀ (Function.update m μ k)) : GLN) : Mat) := by
        rw [hp]; simp
      have hm := one_add_norm_mul_sub_one (plaq U μ ν (pt x₀ (Function.update m μ k)) : Mat)
        ((U ν (pt x₀ (Function.update m μ k)) : GLN) : Mat)
      rw [← hW] at hm
      have hih := ih (Nat.le_of_succ_le hk)
      have hp1 : 1 + ‖((plaq U μ ν (pt x₀ (Function.update m μ k)) : GLN) : Mat) - 1‖ ≤ 1 + ε := by
        linarith only [hpl k hk']
      have hD : 0 ≤ 1 + ‖((U ν (pt x₀ (Function.update m μ k)) : GLN) : Mat) - 1‖ := by positivity
      calc 1 + ‖((U ν (pt x₀ (Function.update m μ (k + 1))) : GLN) : Mat) - 1‖
          ≤ (1 + ε) * (1 + ‖((U ν (pt x₀ (Function.update m μ k)) : GLN) : Mat) - 1‖) :=
            hm.trans (mul_le_mul_of_nonneg_right hp1 hD)
        _ ≤ (1 + ε) * ((1 + ε) ^ k * (1 + ‖((U ν (pt x₀ (Function.update m μ 0)) : GLN) : Mat) - 1‖)) :=
            mul_le_mul_of_nonneg_left hih (by linarith only [hε])
        _ = (1 + ε) ^ (k + 1) * (1 + ‖((U ν (pt x₀ (Function.update m μ 0)) : GLN) : Mat) - 1‖) := by ring
  have := key (m μ) le_rfl
  rwa [Function.update_eq_self] at this

/-- The `μ`-bonds of the lines used below are bonds of the tree. -/
lemma tree_line_one {U : Config N n} {x₀ : Site n} {ℓv : Fin 4 → ℕ}
    (htree : ∀ m ν, InBox ℓv m → m ν + 1 < ℓv ν → IsTree m ν → U ν (pt x₀ m) = 1)
    (m' : Fin 4 → ℕ) (μ ν' : Fin 4) (hμν : μ < ν') (hm' : InBox ℓv m') (hm'ν : m' ν' + 1 < ℓv ν')
    (ht1 : ∀ k < m' μ, IsTree (Function.update m' μ k) μ)
    (ht2 : ∀ k < m' μ, IsTree (Function.update (Function.update m' μ k) ν' (Function.update m' μ k ν' + 1)) μ) :
    ∀ k < m' μ, U μ (pt x₀ (Function.update m' μ k)) = 1 ∧
      U μ (pt x₀ (Function.update m' μ k) + unit n ν') = 1 := by
  intro k hk
  have hne : μ ≠ ν' := ne_of_lt hμν
  have hbox := inBox_update hm' μ hk.le
  have hμk : Function.update m' μ k μ + 1 < ℓv μ := by
    simp only [Function.update_self]; exact lt_of_le_of_lt hk (hm' μ)
  refine ⟨htree _ μ hbox hμk (ht1 k hk), ?_⟩
  rw [pt_add_unit]
  refine htree _ μ ?_ ?_ (ht2 k hk)
  · intro κ
    by_cases h : κ = ν'
    · subst h; simp only [Function.update_self, Function.update_of_ne hne.symm]; exact hm'ν
    · rw [Function.update_of_ne h]; exact hbox κ
  · rw [Function.update_of_ne hne]; exact hμk

/-- **The gauge of contours** for a configuration which is `1` on the bonds of the tree and whose plaquettes in the box
are within `ε` of `1` in the operator norm: `1 + ‖V(b) − 1‖ ≤ (1 + ε)^{3ℓ}` for the bonds `b` of the box. -/
theorem contour_tree {V : Config N n} {x₀ : Site n} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hpl : ∀ m μ ν, μ < ν → InBox ℓv m → m μ + 1 < ℓv μ → m ν + 1 < ℓv ν →
      ‖((plaq V μ ν (pt x₀ m) : GLN) : Mat) - 1‖ ≤ ε)
    (htree : ∀ m ν, InBox ℓv m → m ν + 1 < ℓv ν → IsTree m ν → V ν (pt x₀ m) = 1)
    {m : Fin 4 → ℕ} (hm : InBox ℓv m) {ν : Fin 4} (hmν : m ν + 1 < ℓv ν) :
    1 + ‖((V ν (pt x₀ m) : GLN) : Mat) - 1‖ ≤ (1 + ε) ^ (3 * ℓ) := by
  have hone : ∀ {W : GLN}, W = 1 → 1 + ‖(W : Mat) - 1‖ = 1 := fun h => by rw [h]; simp
  have h1ε : (1 : ℝ) ≤ 1 + ε := by linarith only [hε]
  have hmℓ : ∀ μ, m μ ≤ ℓ := fun μ => (hm μ).le.trans (hℓ μ)
  -- descending in the direction `μ < ν'` inside the box
  have desc : ∀ {μ ν' : Fin 4} (hμν : μ < ν') {m' : Fin 4 → ℕ} (hm' : InBox ℓv m') (hm'ν : m' ν' + 1 < ℓv ν')
      (ht1 : ∀ k < m' μ, IsTree (Function.update m' μ k) μ)
      (ht2 : ∀ k < m' μ, IsTree (Function.update (Function.update m' μ k) ν' (Function.update m' μ k ν' + 1)) μ),
      1 + ‖((V ν' (pt x₀ m') : GLN) : Mat) - 1‖ ≤
        (1 + ε) ^ m' μ * (1 + ‖((V ν' (pt x₀ (Function.update m' μ 0)) : GLN) : Mat) - 1‖) := by
    intro μ ν' hμν m' hm' hm'ν ht1 ht2
    have hne : μ ≠ ν' := ne_of_lt hμν
    refine descendC V x₀ m' hε (tree_line_one htree m' μ ν' hμν hm' hm'ν ht1 ht2) fun k hk => ?_
    refine hpl _ μ ν' hμν (inBox_update hm' μ hk.le) ?_ ?_
    · simp only [Function.update_self]; exact lt_of_le_of_lt hk (hm' μ)
    · rw [Function.update_of_ne hne.symm]; exact hm'ν
  have hpow : ∀ a b c : ℕ, a ≤ ℓ → b ≤ ℓ → c ≤ ℓ → (1 + ε) ^ a * (1 + ε) ^ b * (1 + ε) ^ c ≤ (1 + ε) ^ (3 * ℓ) :=
    fun a b c ha hb hc => by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ h1ε (by omega)
  have hp0 : ∀ a : ℕ, 0 ≤ (1 + ε) ^ a := fun a => by positivity
  have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
  rcases hν with rfl | rfl | rfl | rfl
  · rw [hone (htree m 0 hm hmν (Or.inl rfl))]
    exact one_le_pow₀ h1ε
  · have h0 := desc (show (0 : Fin 4) < 1 by decide) hm hmν (fun k _ => Or.inl rfl) (fun k _ => Or.inl rfl)
    rw [hone (htree _ 1 (inBox_update hm 0 (Nat.zero_le _))
      (by rw [Function.update_of_ne (by decide)]; exact hmν)
      (Or.inr (Or.inl ⟨rfl, by simp⟩))), mul_one] at h0
    refine h0.trans ?_
    have := hpow (m 0) 0 0 (hmℓ 0) (Nat.zero_le _) (Nat.zero_le _)
    simpa using this
  · have h0 := desc (show (0 : Fin 4) < 2 by decide) hm hmν (fun k _ => Or.inl rfl) (fun k _ => Or.inl rfl)
    obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = Function.update m 0 0 := ⟨_, rfl⟩
    rw [← hm1d] at h0
    have hm1 : InBox ℓv m1 := hm1d ▸ inBox_update hm 0 (Nat.zero_le _)
    have hm1ν : m1 2 + 1 < ℓv 2 := by rw [hm1d, Function.update_of_ne (by decide)]; exact hmν
    have h1 := desc (show (1 : Fin 4) < 2 by decide) hm1 hm1ν
      (fun k _ => Or.inr (Or.inl ⟨rfl, by simp [hm1d]⟩))
      (fun k _ => Or.inr (Or.inl ⟨rfl, by simp [hm1d, Function.update_of_ne]⟩))
    rw [hone (htree _ 2 (inBox_update hm1 1 (Nat.zero_le _))
      (by rw [Function.update_of_ne (by decide)]; exact hm1ν)
      (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hm1d], by simp⟩)))), mul_one] at h1
    have hm11 : m1 1 = m 1 := by rw [hm1d, Function.update_of_ne (by decide)]
    rw [hm11] at h1
    calc 1 + ‖((V 2 (pt x₀ m) : GLN) : Mat) - 1‖ ≤ (1 + ε) ^ m 0 * (1 + ε) ^ m 1 :=
          h0.trans (mul_le_mul_of_nonneg_left h1 (hp0 _))
      _ ≤ (1 + ε) ^ (3 * ℓ) := by
          have := hpow (m 0) (m 1) 0 (hmℓ 0) (hmℓ 1) (Nat.zero_le _)
          simpa using this
  · have h0 := desc (show (0 : Fin 4) < 3 by decide) hm hmν (fun k _ => Or.inl rfl) (fun k _ => Or.inl rfl)
    obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = Function.update m 0 0 := ⟨_, rfl⟩
    rw [← hm1d] at h0
    have hm1 : InBox ℓv m1 := hm1d ▸ inBox_update hm 0 (Nat.zero_le _)
    have hm1ν : m1 3 + 1 < ℓv 3 := by rw [hm1d, Function.update_of_ne (by decide)]; exact hmν
    have h1 := desc (show (1 : Fin 4) < 3 by decide) hm1 hm1ν
      (fun k _ => Or.inr (Or.inl ⟨rfl, by simp [hm1d]⟩))
      (fun k _ => Or.inr (Or.inl ⟨rfl, by simp [hm1d, Function.update_of_ne]⟩))
    obtain ⟨m2, hm2d⟩ : ∃ m2, m2 = Function.update m1 1 0 := ⟨_, rfl⟩
    rw [← hm2d] at h1
    have hm2 : InBox ℓv m2 := hm2d ▸ inBox_update hm1 1 (Nat.zero_le _)
    have hm2ν : m2 3 + 1 < ℓv 3 := by rw [hm2d, Function.update_of_ne (by decide)]; exact hm1ν
    have h2 := desc (show (2 : Fin 4) < 3 by decide) hm2 hm2ν
      (fun k _ => Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hm2d, hm1d], by simp [hm2d]⟩)))
      (fun k _ => Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hm2d, hm1d, Function.update_of_ne],
        by simp [hm2d, Function.update_of_ne]⟩)))
    rw [hone (htree _ 3 (inBox_update hm2 2 (Nat.zero_le _))
      (by rw [Function.update_of_ne (by decide)]; exact hm2ν)
      (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [hm2d, hm1d], by simp [hm2d], by simp⟩)))), mul_one] at h2
    have hm11 : m1 1 = m 1 := by rw [hm1d, Function.update_of_ne (by decide)]
    have hm22 : m2 2 = m 2 := by rw [hm2d, hm1d, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [hm11] at h1
    rw [hm22] at h2
    calc 1 + ‖((V 3 (pt x₀ m) : GLN) : Mat) - 1‖
        ≤ (1 + ε) ^ m 0 * ((1 + ε) ^ m 1 * (1 + ε) ^ m 2) :=
          h0.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (hp0 _))) (hp0 _))
      _ ≤ (1 + ε) ^ (3 * ℓ) := by
          rw [← mul_assoc]; exact hpow (m 0) (m 1) (m 2) (hmℓ 0) (hmℓ 1) (hmℓ 2)

/-! ### The configuration in the gauge of contours -/

variable [NeZero N]

/-- `‖U(line)‖ ≤ c^k` if every bond is at most `c`. -/
lemma lineProd_norm_le {U : Config N n} {c : ℝ} (hc : 0 ≤ c) (hU : ∀ μ y, ‖((U μ y : GLN) : Mat)‖ ≤ c)
    (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) : ‖((lineProd U x₀ b μ k : GLN) : Mat)‖ ≤ c ^ k := by
  induction k with
  | zero => simp [lineProd_zero]
  | succ k ih =>
    rw [lineProd_succ, Units.val_mul, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (hU _ _) (norm_nonneg _) (pow_nonneg hc _))

/-- `‖U(line)⁻¹‖ ≤ c^k` if the inverse of every bond is at most `c`. -/
lemma lineProd_inv_norm_le {U : Config N n} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ μ y, ‖(((U μ y)⁻¹ : GLN) : Mat)‖ ≤ c) (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) :
    ‖(((lineProd U x₀ b μ k)⁻¹ : GLN) : Mat)‖ ≤ c ^ k := by
  induction k with
  | zero => simp [lineProd_zero]
  | succ k ih =>
    rw [lineProd_succ, mul_inv_rev, Units.val_mul, pow_succ, mul_comm (c ^ k)]
    exact (norm_mul_le _ _).trans (mul_le_mul (hU _ _) ih (norm_nonneg _) hc)

/-- **The transport along a contour of the tree**: `‖U(γ_m)^{±1}‖ ≤ c^{m₀ + m₁ + m₂ + m₃}`. -/
lemma treeHol_norm_le {U : Config N n} {c : ℝ} (hc : 0 ≤ c) (hU : ∀ μ y, ‖((U μ y : GLN) : Mat)‖ ≤ c)
    (hUi : ∀ μ y, ‖(((U μ y)⁻¹ : GLN) : Mat)‖ ≤ c) (x₀ : Site n) (m : Fin 4 → ℕ) :
    ‖((treeHol U x₀ m : GLN) : Mat)‖ ≤ c ^ (m 0 + m 1 + m 2 + m 3) ∧
      ‖(((treeHol U x₀ m)⁻¹ : GLN) : Mat)‖ ≤ c ^ (m 0 + m 1 + m 2 + m 3) := by
  have l := fun b μ k => lineProd_norm_le hc hU x₀ b μ k
  have li := fun b μ k => lineProd_inv_norm_le hc hUi x₀ b μ k
  have hp : ∀ a : ℕ, 0 ≤ c ^ a := fun a => pow_nonneg hc a
  have e : c ^ (m 0 + m 1 + m 2 + m 3) = c ^ m 3 * c ^ m 2 * c ^ m 1 * c ^ m 0 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [e]
  constructor
  · unfold treeHol
    simp only [Units.val_mul]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (l _ _ _) (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (l _ _ _) (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul (l _ _ _) (l _ _ _) (norm_nonneg _) (hp _))
  · unfold treeHol
    simp only [mul_inv_rev, Units.val_mul]
    have e2 : c ^ m 3 * c ^ m 2 * c ^ m 1 * c ^ m 0 = c ^ m 0 * (c ^ m 1 * (c ^ m 2 * c ^ m 3)) := by ring
    rw [e2]
    refine (norm_mul_le _ _).trans (mul_le_mul (li _ _ _) ?_ (norm_nonneg _) (hp _))
    refine (norm_mul_le _ _).trans (mul_le_mul (li _ _ _) ?_ (norm_nonneg _) (hp _))
    exact (norm_mul_le _ _).trans (mul_le_mul (li _ _ _) (li _ _ _) (norm_nonneg _) (hp _))

omit [NeZero N] in
/-- **The plaquettes of a gauge transform**: `‖U^u(∂p) − 1‖ ≤ ‖u(x)‖‖u(x)⁻¹‖‖U(∂p) − 1‖`. -/
lemma plaq_gauge_norm_le (U : Config N n) (u : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    ‖((plaq (U.gauge u) μ ν x : GLN) : Mat) - 1‖ ≤
      ‖((u x : GLN) : Mat)‖ * ‖(((u x)⁻¹ : GLN) : Mat)‖ * ‖((plaq U μ ν x : GLN) : Mat) - 1‖ := by
  rw [plaq_gauge]
  have e : ((u x * plaq U μ ν x * (u x)⁻¹ : GLN) : Mat) - 1 =
      (u x : Mat) * ((plaq U μ ν x : Mat) - 1) * (((u x)⁻¹ : GLN) : Mat) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e]
  calc ‖(u x : Mat) * ((plaq U μ ν x : Mat) - 1) * (((u x)⁻¹ : GLN) : Mat)‖
      ≤ ‖(u x : Mat)‖ * ‖(plaq U μ ν x : Mat) - 1‖ * ‖(((u x)⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

omit [NeZero N] in
/-- `‖1‖ ≤ 1` for the operator norm. -/
lemma opNorm_one_le' : ‖(1 : Mat)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp

omit [NeZero N] in
/-- **A bond of a representative**: `‖(e^{iA}U₀)^{±1}‖ ≤ e^{‖A‖}` for unitary `U₀`. -/
lemma bond_norm_le {U0 : GLN} (hU0 : (U0 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Mat) :
    ‖((expU (Complex.I • A) * U0 : GLN) : Mat)‖ ≤ Real.exp ‖A‖ ∧
      ‖(((expU (Complex.I • A) * U0)⁻¹ : GLN) : Mat)‖ ≤ Real.exp ‖A‖ := by
  have hE : ∀ B : Mat, ‖((expU (Complex.I • B) : GLN) : Mat)‖ ≤ Real.exp ‖B‖ := fun B => by
    rw [expU_val]
    refine (norm_exp_le_of_one opNorm_one_le' _).trans (le_of_eq ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
  have hu : ‖(U0 : Mat)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Subsingleton.elim (U0 : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]
      exact zero_le_one
    · have : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
      exact (CStarRing.norm_of_mem_unitary hU0).le
  have hstar : ((U0⁻¹ : GLN) : Mat) = star (U0 : Mat) :=
    Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 hU0)
  have hui : ‖((U0⁻¹ : GLN) : Mat)‖ ≤ 1 := by
    rw [hstar, norm_star]; exact hu
  constructor
  · rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul (hE A) hu (norm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_inv_rev, Units.val_mul, expU_inv, ← smul_neg]
    have := mul_le_mul hui (hE (-A)) (norm_nonneg _) zero_le_one
    rw [norm_neg, one_mul] at this
    exact (norm_mul_le _ _).trans this

/-- **The gauge of contours for a complex configuration**: if the bonds and their inverses are at most `c ≥ 1` and the
plaquettes of the box are within `ε` of `1`, then in the gauge `u(x) = U(γ_x)` of the tree,
`1 + ‖U^u(b) − 1‖ ≤ (1 + c^{8ℓ}ε)^{3ℓ}` on the bonds of the box. -/
theorem contour_gauge {U : Config N n} {x₀ : Site n} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓ : ∀ μ, ℓv μ ≤ ℓ)
    (hℓn : ∀ μ, ℓv μ ≤ n) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε) (hU : ∀ μ y, ‖((U μ y : GLN) : Mat)‖ ≤ c)
    (hUi : ∀ μ y, ‖(((U μ y)⁻¹ : GLN) : Mat)‖ ≤ c)
    (hpl : ∀ m μ ν, μ < ν → InBox ℓv m → m μ + 1 < ℓv μ → m ν + 1 < ℓv ν →
      ‖((plaq U μ ν (pt x₀ m) : GLN) : Mat) - 1‖ ≤ ε)
    {m : Fin 4 → ℕ} (hm : InBox ℓv m) {ν : Fin 4} (hmν : m ν + 1 < ℓv ν) :
    1 + ‖((U.gauge (treeGauge U x₀) ν (pt x₀ m) : GLN) : Mat) - 1‖ ≤ (1 + c ^ (8 * ℓ) * ε) ^ (3 * ℓ) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine contour_tree hℓ (by positivity) (fun m' μ ν' hμν hm' hm'μ hm'ν => ?_)
    (fun m' ν' hm' hm'ν ht => treeGauge_tree U x₀ hℓn hm' hm'ν ht) hm hmν
  refine (plaq_gauge_norm_le U _ μ ν' _).trans ?_
  rw [treeGauge_pt U x₀ (fun κ => (hm' κ).trans_le (hℓn κ))]
  obtain ⟨h1, h2⟩ := treeHol_norm_le hc0 hU hUi x₀ m'
  have hsum : m' 0 + m' 1 + m' 2 + m' 3 ≤ 4 * ℓ := by
    have hb := fun κ => (hm' κ).le.trans (hℓ κ)
    have := hb 0; have := hb 1; have := hb 2; have := hb 3
    omega
  have hk : c ^ (m' 0 + m' 1 + m' 2 + m' 3) ≤ c ^ (4 * ℓ) := pow_le_pow_right₀ hc hsum
  have e : c ^ (8 * ℓ) = c ^ (4 * ℓ) * c ^ (4 * ℓ) := by rw [← pow_add]; congr 1; omega
  rw [e]
  exact mul_le_mul (mul_le_mul (h1.trans hk) (h2.trans hk) (norm_nonneg _) (by positivity))
    (hpl m' μ ν' hμν hm' hm'μ hm'ν) (norm_nonneg _) (by positivity)

omit [NeZero N] in
/-- **The product bound in a usable form**: `(1 + y)^k − 1 ≤ 2ky` for `y ≥ 0` and `ky ≤ ½`. -/
theorem one_add_pow_sub_one_le {y : ℝ} {k : ℕ} (hy : 0 ≤ y) (hk : k * y ≤ 1 / 2) :
    (1 + y) ^ k - 1 ≤ 2 * (k * y) := by
  have h1 : (1 + y) ^ k ≤ Real.exp (k * y) := by
    calc (1 + y) ^ k ≤ Real.exp y ^ k :=
          pow_le_pow_left₀ (by linarith only [hy]) (by linarith only [Real.add_one_le_exp y]) k
      _ = Real.exp (k * y) := by rw [← Real.exp_nat_mul]
  have hky : 0 ≤ (k : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy
  rcases hky.lt_or_eq with hpos | hzero
  · have h2 := Real.exp_bound_div_one_sub_of_interval' hpos (by linarith only [hk])
    have h3 : 1 / (1 - k * y) ≤ 1 + 2 * (k * y) := by
      rw [div_le_iff₀ (by linarith only [hk])]
      nlinarith only [hk, hky]
    linarith only [h1, h2, h3]
  · rw [← hzero, Real.exp_zero] at h1
    rw [← hzero]
    linarith only [h1]

end CoreLean

end
