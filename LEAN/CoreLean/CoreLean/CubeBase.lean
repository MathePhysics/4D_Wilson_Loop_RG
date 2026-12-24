module

public import CoreLean.CubeContourField

@[expose] public section

/-! # `prop:cube-gauge`, CG1–CG2 at the base site `x_□`

The proof of `prop:cube-gauge` takes the gauge of contours `u(z) = 𝐔(τ_z)` with paths `τ_z` from the base site `x_□`,
so that `u(x_□) = id`. The paths of the tree from the corner `x₀` of `□₀` give `u₀(z) = 𝐔(γ_z)`; the transformation
`u ≔ u₀(x_□)^{−1}u₀` is the holonomy along `γ_{x_□}^{−1}γ_z`, a path from `x_□` to `z`, and `u(x_□) = id`. Since
`𝐔^{cu₀} = c𝐔^{u₀}c^{−1}` for a constant `c` (`gauge_const_mul`) and `‖u₀(x_□)^{±1}‖ ≤ κ^{2ℓ}`, `κ = e^{α'₁a₀/a_{n+1}}`
(`treeHol_norm_le`, `x_□ = x₀ + 6P(1,1,1,1)`, `baseSite_eq_pt`), the bound `cube_contour_dev` becomes
`‖𝐔^u(b) − id‖ ≤ κ^{4ℓ}·12ℓε ≤ 24ℓε ≤ ½` on every bond of `□₀` (`cube_base_dev`), and the logarithm
`X = (ia₀)^{−1}log 𝐔^u` satisfies `e^{ia₀X} = 𝐔^u` and `a_{n+1}‖X‖ ≤ 576√NMα'₀/L ≤ C₀'Mα'₀`,
`C₀' = 768√N/L`, which is `eq:contour-field` (`cube_base_field`).
* `gauge_const_mul`, `cube_side_lt`, `baseSite_eq_pt`, `cubeU`, `cubeU_base`, `cube_bond_exp`, `cube_base_dev`,
  `cube_base_field`. -/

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

omit [NeZero N] in
/-- **A constant transformation conjugates**: `𝐔^{cu} = c𝐔^uc^{−1}`. -/
theorem gauge_const_mul {n : ℕ} (U : Config N n) (u : Site n → GLN) (c : GLN) (μ : Fin 4) (x : Site n) :
    U.gauge (fun z => c * u z) μ x = c * U.gauge u μ x * c⁻¹ := by
  simp only [Config.gauge, mul_inv_rev, mul_assoc]

/-- The side `12P` of `□₀` in lattice units is smaller than the side `N₀` of the torus. -/
theorem cube_side_lt {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) :
    2 * (6 * S.L ^ (S.mM + n)) < SequenceAverages.N0 S := by
  rw [SequenceAverages.N0_eq S]
  have h1 : S.L ^ (S.mM + n) * S.L ^ (S.k - n) = S.L ^ S.mM * S.L ^ S.k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : 1 ≤ S.L ^ (S.k - n) := Nat.one_le_pow _ _ S.Lpos
  have hP : S.L ^ (S.mM + n) ≤ S.L ^ S.mM * S.L ^ S.k := by
    rw [← h1]; exact Nat.le_mul_of_pos_right _ h2
  have h5 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h10
  have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
  have h4 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
  rw [h3]
  have e : (10 * S.L ^ S.mM + 1) * S.L ^ S.k = 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k := by ring
  rw [e] at h5
  omega

variable (S) in
/-- `x_□ = x₀ + 6P(1, 1, 1, 1)`. -/
theorem baseSite_eq_pt (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    baseSite S n k = pt (cubeCorner S n k) (fun _ => 6 * S.L ^ (S.mM + n)) :=
  funext fun ν => by simp only [pt, cubeCorner, sub_add_cancel]

variable (S) in
/-- **The gauge of contours from `x_□`**: `u(z) = u₀(x_□)^{−1}u₀(z)`, `u₀` the tree gauge from the corner `x₀`. -/
def cubeU (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) :
    Site (SequenceAverages.N0 S) → GLN :=
  fun z => (treeGauge (pairConfig S q) (cubeCorner S n k) (baseSite S n k))⁻¹ *
    treeGauge (pairConfig S q) (cubeCorner S n k) z

theorem cubeU_base (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) :
    cubeU S n k q (baseSite S n k) = 1 := inv_mul_cancel _

/-- **The bonds of a representative**: `e^{a₀‖A'(b)‖} ≤ κ = e^{α'₁a₀/a_{n+1}}`. -/
theorem cube_bond_exp {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} {α₀ α₁ : ℝ} {q : PairOn (N := N) S (cube0 S n k)}
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} {A' : XBonds S (cube0 S n k) → Mat}
    (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A') :
    0 ≤ α₁ ∧ ∀ b, Real.exp (a0 S * ‖A' b‖) ≤ Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  refine ⟨(mul_nonneg hsp.le (supOn_nonneg fun _ => norm_nonneg _)).trans hq.form_sup, fun b => ?_⟩
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
      sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
      (a := b.val) b.2
  rw [formValue_on S A' b.2] at h1
  have h2 : sp S.L S.k (n + 1) * ‖A' b‖ ≤ α₁ := (mul_le_mul_of_nonneg_left h1 hsp.le).trans hq.form_sup
  have h3 : ‖A' b‖ ≤ α₁ / sp S.L S.k (n + 1) := by rw [le_div_iff₀ hsp, mul_comm]; exact h2
  calc a0 S * ‖A' b‖ ≤ a0 S * (α₁ / sp S.L S.k (n + 1)) := mul_le_mul_of_nonneg_left h3 ha.le
    _ = α₁ * a0 S / sp S.L S.k (n + 1) := by ring

/-- **CG1 at `x_□`**: `‖𝐔^u(b) − id‖ ≤ 24ℓε` on every bond of `□₀`, `ℓ = 12P`, `ε = √Nα'₀(a₀/a_{n+1})²`. -/
theorem cube_base_dev {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S (cube0 S n k)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {A' : XBonds S (cube0 S n k) → Mat} (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀)
    (hsmall₁ : 8 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1)) ≤ Real.log 2)
    (hsmall₀ : 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    ‖(((pairConfig S q).gauge (cubeU S n k q) μ x : GLN) : Mat) - 1‖ ≤
      24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = 2 * (6 * S.L ^ (S.mM + n)) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) := ⟨_, rfl⟩
  have hε : 0 ≤ ε := by rw [hεd]; positivity
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  obtain ⟨hbox, hμ, hpt⟩ := bond_cube0_box hn h10 k hx
  have hsmall₀' : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2 := by
    rw [← hℓ, ← hεd] at hsmall₀ ⊢
    nlinarith only [hsmall₀, mul_nonneg hℓ0 hε]
  have hd := cube_contour_dev hn h10 k hq hα₀ hsmall₁ hsmall₀' hbox hμ
  rw [hpt, ← hℓ, ← hεd] at hd
  rw [← hℓ, ← hεd]
  rw [← hℓ] at hsmall₁
  -- the constant `c = u₀(x_□)^{−1}`
  obtain ⟨hα₁, hc⟩ := cube_bond_exp hq
  rw [← hκd] at hc
  have hκ1 : 1 ≤ κ := hκd ▸ Real.one_le_exp (by have := a0_pos S; have := Lattices.sp_pos (k := S.k) S.Lpos (n + 1); positivity)
  have hb := fun μ y => pairConfig_norm_le hq hκ1 hc μ y
  have hT := treeHol_norm_le (zero_le_one.trans hκ1) (fun μ y => (hb μ y).1) (fun μ y => (hb μ y).2)
    (cubeCorner S n k) (fun _ => 6 * S.L ^ (S.mM + n))
  have hsz := cube_side_lt hn h10
  have htg : treeGauge (pairConfig S q) (cubeCorner S n k) (baseSite S n k) =
      treeHol (pairConfig S q) (cubeCorner S n k) (fun _ => 6 * S.L ^ (S.mM + n)) := by
    rw [baseSite_eq_pt S n k]
    exact treeGauge_pt _ _ fun _ => by omega
  rw [← htg] at hT
  obtain ⟨t, ht⟩ : ∃ t, t = treeGauge (pairConfig S q) (cubeCorner S n k) (baseSite S n k) := ⟨_, rfl⟩
  rw [← ht] at hT
  have hexp : 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) + 6 * S.L ^ (S.mM + n) = 2 * ℓ := by
    omega
  rw [hexp] at hT
  -- `κ^{4ℓ} ≤ 2`
  have hκ8 : κ ^ (8 * ℓ) ≤ 2 := by
    rw [hκd, ← Real.exp_nat_mul]
    calc Real.exp (((8 * ℓ : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1))) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by push_cast; linarith only [hsmall₁])
      _ = 2 := Real.exp_log (by norm_num)
  have hκ4 : κ ^ (2 * ℓ) * κ ^ (2 * ℓ) ≤ 2 := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hκ1 (by omega)).trans hκ8
  -- the conjugation
  have hu : cubeU S n k q = fun z => t⁻¹ * treeGauge (pairConfig S q) (cubeCorner S n k) z := by
    rw [ht]; rfl
  rw [hu, gauge_const_mul]
  obtain ⟨W, hW⟩ : ∃ W, W = (pairConfig S q).gauge (treeGauge (pairConfig S q) (cubeCorner S n k)) μ x := ⟨_, rfl⟩
  rw [← hW] at hd ⊢
  have e : (((t⁻¹ * W * t⁻¹⁻¹ : GLN) : Mat) - 1) = ((t⁻¹ : GLN) : Mat) * ((W : Mat) - 1) * ((t : GLN) : Mat) := by
    rw [inv_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [e]
  calc ‖((t⁻¹ : GLN) : Mat) * ((W : Mat) - 1) * ((t : GLN) : Mat)‖
      ≤ ‖((t⁻¹ : GLN) : Mat)‖ * ‖(W : Mat) - 1‖ * ‖((t : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖((t⁻¹ : GLN) : Mat)‖ * ‖((t : GLN) : Mat)‖) * ‖(W : Mat) - 1‖ := by ring
    _ ≤ (κ ^ (2 * ℓ) * κ ^ (2 * ℓ)) * (12 * ℓ * ε) :=
        mul_le_mul (mul_le_mul hT.2 hT.1 (norm_nonneg _) (by positivity)) hd (norm_nonneg _) (by positivity)
    _ ≤ 2 * (12 * ℓ * ε) := mul_le_mul_of_nonneg_right hκ4 (by positivity)
    _ = 24 * ℓ * ε := by ring

/-- **CG2 at `x_□`, `eq:contour-field`**: `𝐔^u(b) = e^{ia₀X(b)}`, `X(b) = (ia₀)^{−1}log 𝐔^u(b)`, and
`a_{n+1}‖X(b)‖ ≤ C₀'Mα'₀`, `C₀' = 768√N/L`, on every bond of `□₀`. -/
theorem cube_base_field {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S (cube0 S n k)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {A' : XBonds S (cube0 S n k) → Mat} (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀)
    (hsmall₁ : 8 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1)) ≤ Real.log 2)
    (hsmall₀ : 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    let W := (((pairConfig S q).gauge (cubeU S n k q) μ x : GLN) : Mat)
    NormedSpace.exp ((Complex.I * aC S) • ((Complex.I * aC S)⁻¹ • LogM W)) = W ∧
      sp S.L S.k (n + 1) * ‖(Complex.I * aC S)⁻¹ • LogM W‖ ≤
        768 * Real.sqrt N / S.L * (S.L : ℝ) ^ S.mM * α₀ := by
  intro W
  have ha := a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hdev := cube_base_dev hn h10 k hq hα₀ hsmall₁ hsmall₀ hx
  have hhalf : ‖W - 1‖ ≤ 1 / 2 := hdev.trans hsmall₀
  have hIa : Complex.I * aC S ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  have hnI : ‖(Complex.I * aC S)⁻¹‖ = (a0 S)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hIa, one_smul]
    exact exp_LogM (by linarith only [hhalf])
  · rw [norm_smul, hnI]
    have hlog := RegularAverages.norm_LogM_le hhalf
    -- `a_{n+1}a₀^{−1}·2·24ℓε = 48ℓ√Nα'₀a₀/a_{n+1} = 576√NL^{m_M}α'₀/L`
    have e : sp S.L S.k (n + 1) * ((a0 S)⁻¹ * (2 * (24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2))))) =
        576 * Real.sqrt N / S.L * (S.L : ℝ) ^ S.mM * α₀ := by
      unfold sp
      push_cast
      have hη : 0 < eta S.L S.k := eta_pos S.Lpos
      rw [pow_add, pow_succ]
      field_simp
      ring
    calc sp S.L S.k (n + 1) * ((a0 S)⁻¹ * ‖LogM W‖)
        ≤ sp S.L S.k (n + 1) * ((a0 S)⁻¹ * (2 * (24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
          (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2))))) := by
          have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
          gcongr
          exact hlog.trans (by linarith only [hdev])
      _ = 576 * Real.sqrt N / S.L * (S.L : ℝ) ^ S.mM * α₀ := e
      _ ≤ 768 * Real.sqrt N / S.L * (S.L : ℝ) ^ S.mM * α₀ := by
          gcongr
          norm_num

end RetainedSmallField
end CoreLean

end
