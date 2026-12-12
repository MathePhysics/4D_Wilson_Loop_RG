import CoreLean.CubeFixedChart

/-! # `prop:cube-gauge`, CG6e-2: the analyticity of the gauge of contours and of `X` in `A'`

Proof of `prop:cube-gauge`, "The gauge of contours": "`u(z) ≔ 𝐔(τ_z)`, a polynomial in the entries of the matrices
`𝐔(b)`", and `X` "holomorphic in `A'`". The bonds `e^{ia₀A'(b)}U(b)` of the pair are analytic in `A'`
(`bond_analyticAt`), and so are the products of bonds along the lines of the tree (`lineProd_analyticAt`), the tree
transports (`treeGauge_analyticAt`), their inverses (`analyticAt_inverse`), the gauge of contours from `x_□`
(`cubeU_analyticAt`), its values on the blocks (`blockConst`), the transforms `𝐔^u(b)` (`cubeW_analyticAt`), and, where
`‖𝐔^u(b) − id‖ < 1`, the logarithm `X(b)` (`cubeX_analyticAt`, `analyticOnNhd_LogM`).
* `units_inv_analyticAt`, `lineProd_analyticAt`, `treeGauge_analyticAt`, `bond_analyticAt`, `cubeU_analyticAt`,
  `cubeW_analyticAt`, `cubeX_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

section Holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero N] in
lemma units_inv_analyticAt {W : E → GLN} {e₀ : E} (hW : AnalyticAt ℂ (fun e => ((W e : GLN) : Mat)) e₀) :
    AnalyticAt ℂ (fun e => (((W e)⁻¹ : GLN) : Mat)) e₀ := by
  have h : (fun e => (((W e)⁻¹ : GLN) : Mat)) = fun e => Ring.inverse ((W e : GLN) : Mat) := by
    funext e; rw [Ring.inverse_unit]
  rw [h]
  exact (analyticAt_inverse (𝕜 := ℂ) (W e₀)).comp_of_eq hW rfl

omit [NeZero N] in
lemma lineProd_analyticAt {m : ℕ} [NeZero m] {V : E → Config N m} {e₀ : E}
    (hV : ∀ μ y, AnalyticAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (x₀ : Site m) (b : Fin 4 → ℕ)
    (μ : Fin 4) (k : ℕ) : AnalyticAt ℂ (fun e => ((lineProd (V e) x₀ b μ k : GLN) : Mat)) e₀ := by
  induction k with
  | zero => simp only [lineProd_zero, Units.val_one]; exact analyticAt_const
  | succ k ih => simp only [lineProd_succ, Units.val_mul]; exact ih.mul (hV _ _)

omit [NeZero N] in
lemma treeGauge_analyticAt {m : ℕ} [NeZero m] {V : E → Config N m} {e₀ : E}
    (hV : ∀ μ y, AnalyticAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (x₀ x : Site m) :
    AnalyticAt ℂ (fun e => ((treeGauge (V e) x₀ x : GLN) : Mat)) e₀ := by
  unfold treeGauge treeHol
  simp only [Units.val_mul]
  exact (((lineProd_analyticAt hV _ _ _ _).mul (lineProd_analyticAt hV _ _ _ _)).mul
    (lineProd_analyticAt hV _ _ _ _)).mul (lineProd_analyticAt hV _ _ _ _)

/-- The gauge of contours from `x_□` of an analytic family of configurations is analytic. -/
lemma baseGauge_analyticAt {S : SeqDom} (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {V : E → Config N (SequenceAverages.N0 S)} {e₀ : E}
    (hV : ∀ μ y, AnalyticAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun e => ((baseGauge n k (V e) x : GLN) : Mat)) e₀ := by
  unfold baseGauge
  simp only [Units.val_mul]
  exact (units_inv_analyticAt (treeGauge_analyticAt hV _ _)).mul (treeGauge_analyticAt hV _ _)

/-- The transforms by the gauge of contours are analytic. -/
lemma gauge_baseGauge_analyticAt {S : SeqDom} (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {V : E → Config N (SequenceAverages.N0 S)} {e₀ : E}
    (hV : ∀ μ y, AnalyticAt ℂ (fun e => ((V e μ y : GLN) : Mat)) e₀) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun e => (((V e).gauge (baseGauge n k (V e)) μ x : GLN) : Mat)) e₀ := by
  have e : (fun e => (((V e).gauge (baseGauge n k (V e)) μ x : GLN) : Mat)) = fun e =>
      ((baseGauge n k (V e) x : GLN) : Mat) * ((V e μ x : GLN) : Mat) *
        (((baseGauge n k (V e) (x + unit _ μ))⁻¹ : GLN) : Mat) := by
    funext e
    simp only [Config.gauge, Units.val_mul]
  rw [e]
  exact ((baseGauge_analyticAt n k hV x).mul (hV _ _)).mul (units_inv_analyticAt (baseGauge_analyticAt n k hV _))

end Holo

variable {S : SeqDom}

/-- The bonds of `(e^{ia₀A'}U, 𝐉)` are analytic in `A'`. -/
theorem bond_analyticAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (κ : Fin 4)
    (y : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat) :
    AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) A₀ := by
  by_cases h : (κ, y) ∈ supportBondSet S (fineSet S (cube0 S n k))
  · have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) =
        fun A' => NormedSpace.exp ((Complex.I * aC S) • A' ⟨(κ, y), h⟩) * ((U ⟨(κ, y), h⟩ : GLN) : Mat) := by
      funext A'
      simp only [pairConfig, supportedConfigValue, cubeMkPair, dif_pos h, Units.val_mul, expU_val]
    rw [e]
    have hp : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => A' ⟨(κ, y), h⟩) A₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S (cube0 S n k) => Mat) ⟨(κ, y), h⟩).analyticAt A₀
    have hs : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => (Complex.I * aC S) • A' ⟨(κ, y), h⟩) A₀ :=
      hp.fun_const_smul
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq hs rfl).mul analyticAt_const
  · have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((pairConfig S (cubeMkPair n k A' U J) κ y : GLN) : Mat)) =
        fun _ => (1 : Mat) := by
      funext A'
      simp only [pairConfig, supportedConfigValue, dif_neg h, Units.val_one]
    rw [e]
    exact analyticAt_const

/-- **The gauge of contours is analytic in `A'`.** -/
theorem cubeU_analyticAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat)
    (x : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat) :
    AnalyticAt ℂ (fun A' => ((cubeU S n k (cubeMkPair n k A' U J) x : GLN) : Mat)) A₀ :=
  baseGauge_analyticAt n k (fun κ y => bond_analyticAt n k U J κ y A₀) x

/-- **`W(A') = 𝐔^u(b)` is analytic in `A'`.** -/
theorem cubeW_analyticAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat) :
    AnalyticAt ℂ (fun A' => cubeW S n k U J A' μ x) A₀ :=
  gauge_baseGauge_analyticAt n k (fun κ y => bond_analyticAt n k U J κ y A₀) μ x

/-- **`X(A') = (ia₀)^{−1}log W(A')` is analytic in `A'`** where `‖W − id‖ < 1`. -/
theorem cubeX_analyticAt (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (A₀ : XBonds S (cube0 S n k) → Mat)
    (hW : ‖cubeW S n k U J A₀ μ x - 1‖ < 1) :
    AnalyticAt ℂ (fun A' => cubeX S n k U J A' μ x) A₀ := by
  have hL := analyticOnNhd_LogM (N := N) _ (show cubeW S n k U J A₀ μ x ∈ {W : Mat | ‖W - 1‖ < 1} from hW)
  exact (hL.comp_of_eq (cubeW_analyticAt n k U J μ x A₀) rfl).fun_const_smul

end RetainedSmallField
end CoreLean

end
