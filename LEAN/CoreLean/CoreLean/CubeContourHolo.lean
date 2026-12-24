module

public import CoreLean.CubeContourBall
public import CoreLean.RealPoints
public import CoreLean.AxialGaugeHolo
public import CoreLean.Logarithm

@[expose] public section

/-! # `prop:cube-gauge`, CG2c: `X` is holomorphic in `A'`, with values in `𝔤^c`

Proof of `prop:cube-gauge`, "The gauge of contours": "`𝐔^u = e^{ia₀X}` on the bonds of `□₀` with a `1`-form `X` with
values in `𝔤^c`, holomorphic in `A'` [...] For a gauge field `𝐔` the transformation `u` has its values in `G` and `X` in
`𝔤`." For a gauge field `U` and the forms `A'` on the bonds of `□₀`, `W(A') ≔ 𝐔^u(b)`, `𝐔 = e^{ia₀A'}U`, is a
holomorphic function of `A'` (a product of the bonds `e^{ia₀A'(b')}U(b')`, of the tree transports, and of their
inverses: `cubeW_differentiableAt`). On the ball `a₀‖A'(b)‖ < r` its distance from `id` is at most
`24ℓε'`, `ε' = √Nα'₀(a₀/a_{n+1})² + (1 + 2r)⁴ − 1` (`cubeW_dev`, from `base_gauge_dev`, `moved_bond_dev`, and `plaq_dev`
with the plaquettes of `U`); for `24ℓε' ≤ r_G` (`lem:logarithm`(ii)) the function `X(A') = (ia₀)^{−1}log W(A')` is
holomorphic on the ball and takes values in `𝔤` at the real points (`W(A') ∈ G` there), so that by `lem:real-points`(ii)
it takes values in `𝔤^c` at the points of the ball with values in `𝔤^c` (`cubeX_mem`). The membership of `X` in `𝔤^c` is
not given a reason in the core; this is the reason.
* `lineProd_mem_sub`, `treeGauge_mem_sub`, `lineProd_differentiableAt`, `treeGauge_differentiableAt`, `cubeW`, `cubeX`,
  `bond_differentiableAt`, `cubeW_differentiableAt`, `cubeW_dev`, `cubeW_mem`, `cubeX_mem`. -/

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
lemma lineProd_mem_sub {m : ℕ} [NeZero m] (H : Subgroup GLN) {V : Config N m} (hV : ∀ μ y, V μ y ∈ H) (x₀ : Site m)
    (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) : lineProd V x₀ b μ k ∈ H := by
  induction k with
  | zero => rw [lineProd_zero]; exact H.one_mem
  | succ k ih => rw [lineProd_succ]; exact H.mul_mem ih (hV _ _)

omit [NeZero N] in
lemma treeGauge_mem_sub {m : ℕ} [NeZero m] (H : Subgroup GLN) {V : Config N m} (hV : ∀ μ y, V μ y ∈ H) (x₀ x : Site m) :
    treeGauge V x₀ x ∈ H := by
  unfold treeGauge treeHol
  exact H.mul_mem (H.mul_mem (H.mul_mem (lineProd_mem_sub H hV _ _ _ _) (lineProd_mem_sub H hV _ _ _ _))
    (lineProd_mem_sub H hV _ _ _ _)) (lineProd_mem_sub H hV _ _ _ _)

section Holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero N] in
lemma lineProd_differentiableAt {m : ℕ} [NeZero m] {V : E → Config N m} {e₀ : E}
    (hV : ∀ μ y, DifferentiableAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (x₀ : Site m) (b : Fin 4 → ℕ)
    (μ : Fin 4) (k : ℕ) : DifferentiableAt ℂ (fun e => ((lineProd (V e) x₀ b μ k : GLN) : Mat)) e₀ := by
  induction k with
  | zero => simp only [lineProd_zero, Units.val_one]; exact differentiableAt_const _
  | succ k ih => simp only [lineProd_succ, Units.val_mul]; exact ih.mul (hV _ _)

omit [NeZero N] in
lemma treeGauge_differentiableAt {m : ℕ} [NeZero m] {V : E → Config N m} {e₀ : E}
    (hV : ∀ μ y, DifferentiableAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (x₀ x : Site m) :
    DifferentiableAt ℂ (fun e => ((treeGauge (V e) x₀ x : GLN) : Mat)) e₀ := by
  unfold treeGauge treeHol
  simp only [Units.val_mul]
  exact (((lineProd_differentiableAt hV _ _ _ _).mul (lineProd_differentiableAt hV _ _ _ _)).mul
    (lineProd_differentiableAt hV _ _ _ _)).mul (lineProd_differentiableAt hV _ _ _ _)

/-- The gauge of contours from `x_□` of a holomorphic family of configurations is holomorphic. -/
lemma gauge_baseGauge_differentiableAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {V : E → Config N (SequenceAverages.N0 S)} {e₀ : E}
    (hV : ∀ μ y, DifferentiableAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    DifferentiableAt ℂ (fun e => (((V e).gauge (baseGauge n k (V e)) μ x : GLN) : Mat)) e₀ := by
  have e : (fun e => (((V e).gauge (baseGauge n k (V e)) μ x : GLN) : Mat)) = fun e =>
      (((treeGauge (V e) (cubeCorner S n k) (baseSite S n k))⁻¹ : GLN) : Mat) *
        ((treeGauge (V e) (cubeCorner S n k) x : GLN) : Mat) * ((V e μ x : GLN) : Mat) *
        ((((treeGauge (V e) (cubeCorner S n k) (x + unit _ μ))⁻¹ : GLN) : Mat) *
          ((treeGauge (V e) (cubeCorner S n k) (baseSite S n k) : GLN) : Mat)) := by
    funext e
    simp only [Config.gauge, baseGauge, mul_inv_rev, inv_inv, Units.val_mul]
  rw [e]
  have ht := fun z => treeGauge_differentiableAt hV (cubeCorner S n k) z
  exact (((Axial.units_inv_differentiableAt (ht _)).mul (ht _)).mul (hV _ _)).mul
    ((Axial.units_inv_differentiableAt (ht _)).mul (ht _))

end Holo

variable (S) in
/-- `W(A') = 𝐔^u(b)` at the bond `(x, x + a₀e_μ)`, `𝐔 = e^{ia₀A'}U`, `u` the gauge of contours from `x_□`. -/
def cubeW (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J : XBonds S (cube0 S n k) → Mat) (A' : XBonds S (cube0 S n k) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : Mat :=
  (((pairConfig S (cubeMkPair n k A' U J)).gauge (baseGauge n k (pairConfig S (cubeMkPair n k A' U J))) μ x :
    GLN) : Mat)

variable (S) in
/-- `X(A') = (ia₀)^{−1}log W(A')`. -/
def cubeX (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J : XBonds S (cube0 S n k) → Mat) (A' : XBonds S (cube0 S n k) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : Mat :=
  (Complex.I * aC S)⁻¹ • LogM (cubeW S n k U J A' μ x)

/-- The bonds of `(e^{ia₀A'}U, 𝐉)` are holomorphic in `A'`. -/
theorem bond_differentiableAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (κ : Fin 4)
    (y : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat) :
    DifferentiableAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) A₀ := by
  by_cases h : (κ, y) ∈ supportBondSet S (fineSet S (cube0 S n k))
  · have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) =
        fun A' => NormedSpace.exp ((Complex.I * aC S) • A' ⟨(κ, y), h⟩) * ((U ⟨(κ, y), h⟩ : GLN) : Mat) := by
      funext A'
      simp only [pairConfig, supportedConfigValue, cubeMkPair, dif_pos h, Units.val_mul, expU_val]
    rw [e]
    have hp : DifferentiableAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => A' ⟨(κ, y), h⟩) A₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S (cube0 S n k) => Mat)
        ⟨(κ, y), h⟩).differentiableAt
    have hlin : DifferentiableAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
        (Complex.I * aC S) • A' ⟨(κ, y), h⟩) A₀ := hp.const_smul (Complex.I * aC S)
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp A₀ hlin).mul_const _
  · have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) =
        fun _ => (1 : Mat) := by
      funext A'
      simp only [pairConfig, supportedConfigValue, dif_neg h, Units.val_one]
    rw [e]
    exact differentiableAt_const _

/-- **`W` is holomorphic in `A'`.** -/
theorem cubeW_differentiableAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat) :
    DifferentiableAt ℂ (fun A' => cubeW S n k U J A' μ x) A₀ :=
  gauge_baseGauge_differentiableAt n k (fun κ y => bond_differentiableAt n k U J κ y A₀) μ x

/-- **The distance of `W` from `id` on the ball** `a₀‖A'(b)‖ ≤ r`. -/
theorem cubeW_dev {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n))
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} (hU : ∀ b, U b ∈ G.carrier) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hplU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)
    (J : XBonds S (cube0 S n k) → Mat) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc8 : Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2)
    (hsm : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1)) ≤ 1 / 2)
    {A' : XBonds S (cube0 S n k) → Mat} (hA : ∀ b, a0 S * ‖A' b‖ ≤ r) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    ‖cubeW S n k U J A' μ x - 1‖ ≤ 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1)) := by
  have hb := moved_bond_dev (G := G) n k hU J hr0 hr1 hA
  have hUu : ∀ κ y, ((supportedConfigValue S (fineSet S (cube0 S n k)) U κ y : GLN) : Mat) ∈
      Matrix.unitaryGroup (Fin N) ℂ := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact G.unitary _ (hU _)
    · simp
  have hδ : 0 ≤ (1 + 2 * r) ^ 4 - 1 := by
    have : (1 : ℝ) ≤ (1 + 2 * r) ^ 4 := one_le_pow₀ (by linarith only [hr0])
    linarith only [this]
  have hε : 0 ≤ Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1) := by positivity
  refine base_gauge_dev hn h10 k (Real.one_le_exp hr0) hε (fun κ y => (hb κ y).2.2.1)
    (fun κ y => (hb κ y).2.2.2) (fun κ ν y hκν hP => ?_) hc8 hsm hx
  -- the plaquettes of `e^{ia₀A'}U` against those of `U`
  have hd := plaq_dev (pairConfig S (cubeMkPair n k A' U J)) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
    κ ν y hUu (fun κ' y' => (hb κ' y').1) (fun κ' y' => (hb κ' y').2.1)
  have hreal := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hplU κ ν y hκν hP) (Real.sqrt_nonneg N))
  calc ‖((plaq (pairConfig S (cubeMkPair n k A' U J)) κ ν y : GLN) : Mat) - 1‖
      = ‖(((plaq (pairConfig S (cubeMkPair n k A' U J)) κ ν y : GLN) : Mat) -
          ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) κ ν y : GLN) : Mat)) +
          (((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) κ ν y : GLN) : Mat) - 1)‖ := by
        congr 1; abel
    _ ≤ ((1 + 2 * r) ^ 4 - 1) + Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) :=
        (norm_add_le _ _).trans (add_le_add hd hreal)
    _ = Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1) := by ring

/-- **At the real points `W ∈ G`.** -/
theorem cubeW_mem (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    (hU : ∀ b, U b ∈ G.carrier) (J : XBonds S (cube0 S n k) → Mat) {A' : XBonds S (cube0 S n k) → Mat}
    (hA : ∀ b, A' b ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ∃ W ∈ G.carrier, (W : Mat) = cubeW S n k U J A' μ x := by
  have hV : ∀ κ y, pairConfig S (cubeMkPair n k A' U J) κ y ∈ G.carrier := fun κ y => by
    simp only [pairConfig, supportedConfigValue, cubeMkPair]
    split_ifs
    · exact G.carrier.mul_mem ((hA _).2 (a0 S)) (hU _)
    · exact G.carrier.one_mem
  refine ⟨_, ?_, rfl⟩
  simp only [Config.gauge, baseGauge]
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (treeGauge_mem_sub _ hV _ _))
    (treeGauge_mem_sub _ hV _ _)) (hV _ _)) (G.carrier.inv_mem (G.carrier.mul_mem
      (G.carrier.inv_mem (treeGauge_mem_sub _ hV _ _)) (treeGauge_mem_sub _ hV _ _)))

/-- **`X` has values in `𝔤^c` on the ball, and in `𝔤` at its real points**: for `24ℓε' ≤ r_G`. -/
theorem cubeX_mem (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rG : ℝ, 0 < rG ∧ rG < 1 ∧ ∀ {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}, (∀ b, U b ∈ G.carrier) →
      ∀ {α₀ : ℝ}, 0 ≤ α₀ → (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
        hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : Mat) - 1) ≤
          α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
      ∀ (J : XBonds S (cube0 S n k) → Mat) {r : ℝ}, 0 < r → r ≤ 1 →
      Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2 →
      24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1)) ≤ rG →
      ∀ {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      ∀ A' : XBonds S (cube0 S n k) → Mat, (∀ b, a0 S * ‖A' b‖ < r) →
        ((∀ b, A' b ∈ G.lieC) → cubeX S n k U J A' μ x ∈ G.lieC) ∧
        ((∀ b, A' b ∈ G.lie) → cubeX S n k U J A' μ x ∈ G.lie) := by
  obtain ⟨-, ⟨rG, hrG0, hrG1, hlog⟩, -, -⟩ := Logarithm.logarithm G hGc
  refine ⟨rG, hrG0, hrG1, ?_⟩
  intro S n hn h10 k U hU α₀ hα₀ hplU J r hr0 hr1 hc8 hsm μ x hx
  have ha := a0_pos S
  have hsm' : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) + ((1 + 2 * r) ^ 4 - 1)) ≤ 1 / 2 := by
    linarith only [hsm, hrG1]
  -- the ball and the distance of `W` from `id` on it
  have hball : ∀ A' : XBonds S (cube0 S n k) → Mat, A' ∈ Metric.ball (0 : XBonds S (cube0 S n k) → Mat) (r / a0 S) →
      ∀ b, a0 S * ‖A' b‖ ≤ r := fun A' hA' b => by
    rw [mem_ball_zero_iff] at hA'
    have h1 : ‖A' b‖ ≤ ‖A'‖ := norm_le_pi_norm A' b
    have h2 : a0 S * ‖A' b‖ ≤ a0 S * (r / a0 S) := mul_le_mul_of_nonneg_left (h1.trans hA'.le) ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at h2
  have hdev : ∀ A' : XBonds S (cube0 S n k) → Mat, (∀ b, a0 S * ‖A' b‖ ≤ r) →
      ‖cubeW S n k U J A' μ x - 1‖ ≤ rG := fun A' hA' =>
    (cubeW_dev hn h10 k hU hα₀ hplU J hr0.le hr1 hc8 hsm' hA' hx).trans hsm
  -- `X` is holomorphic on the ball
  have hF : DifferentiableOn ℂ (fun A' => cubeX S n k U J A' μ x)
      (Metric.ball (0 : XBonds S (cube0 S n k) → Mat) (r / a0 S)) := fun A' hA' => by
    have h1 : ‖cubeW S n k U J A' μ x - 1‖ < 1 := (hdev A' (hball A' hA')).trans_lt hrG1
    have hL := (analyticOnNhd_LogM (N := N) _ (show cubeW S n k U J A' μ x ∈ {W : Mat | ‖W - 1‖ < 1} from h1))
    exact ((hL.differentiableAt.comp A' (cubeW_differentiableAt n k U J μ x A')).const_smul (Complex.I * aC S)⁻¹).differentiableWithinAt
  -- `X` has values in `𝔤` at the real points
  have hreal : ∀ A' : XBonds S (cube0 S n k) → Mat, (∀ b, a0 S * ‖A' b‖ ≤ r) → (∀ b, A' b ∈ G.lie) →
      cubeX S n k U J A' μ x ∈ G.lie := fun A' hA' hAr => by
    obtain ⟨W, hWG, hW⟩ := cubeW_mem n k hU J hAr μ x
    have hd := hdev A' hA'
    rw [← hW] at hd
    obtain ⟨A, hA, -, -, hLA⟩ := hlog W hWG hd
    unfold cubeX
    rw [← hW, hLA, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
    have e : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
    rw [e]
    exact G.smul_mem_lie hA _
  refine fun A' hA' => ⟨fun hAc => ?_, fun hAr => hreal A' (fun b => (hA' b).le) hAr⟩
  -- `lem:real-points`(ii) on the ball
  have hr' : 0 < r / a0 S := div_pos hr0 ha
  have hA'ball : A' ∈ Metric.ball (0 : XBonds S (cube0 S n k) → Mat) (r / a0 S) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr']
    intro b
    rw [lt_div_iff₀ ha, mul_comm]
    exact hA' b
  refine RealPoints.real_points_ii G hGc Metric.isOpen_ball (convex_ball _ _)
    (V := {Z | Z ∈ Metric.ball (0 : XBonds S (cube0 S n k) → Mat) (r / a0 S) ∧ ∀ b, Z b ∈ G.lie})
    (fun _ h => h.1) (fun _ h => h.2) (fun Z₀ hZ₀ => ?_) ⟨0, Metric.mem_ball_self hr', fun _ => G.zero_mem_lie⟩
    hF (fun Z hZ => hreal Z (hball Z hZ.1) hZ.2) A' hA'ball hAc
  have h0 := hZ₀.1
  rw [mem_ball_zero_iff] at h0
  refine ⟨r / a0 S - ‖Z₀‖, by linarith only [h0], fun Z hZ hZn => ⟨?_, hZ⟩⟩
  rw [mem_ball_zero_iff]
  calc ‖Z‖ = ‖(Z - Z₀) + Z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖Z - Z₀‖ + ‖Z₀‖ := norm_add_le _ _
    _ < r / a0 S := by linarith only [hZn]

end RetainedSmallField
end CoreLean

end
