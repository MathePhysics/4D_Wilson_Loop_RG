module

public import CoreLean.RealPointsConvex
public import CoreLean.CubeAnalyticB
public import CoreLean.MovedPlaquette

@[expose] public section

/-! # `prop:cube-gauge`, CG6e-4b: the plaquettes and the gauge of contours on the ball `𝒜`

Proof of `prop:cube-gauge`, "The transformation": "on the ball `𝒜` of the forms `A'` with values in `𝔤^c` and
`a_{n+1}‖A'‖_∞ < 2α'₁`, `a_{n+1}²‖∇_UA'‖_∞ < 2α'₁`, [...] the constructions above apply with `2α'₁` and with the bound
`α'₀ + 30α'₁` of the plaquettes of `𝐔`, by Corollary `cor:moved-plaquette`". The pair `(e^{ia₀A'}U, 𝐉)` has the
configuration `e^{ia₀A'}U` of `cor:moved-plaquette` (`pairConfig_eq_move`); for `a_{n+1}‖A'(b)‖ ≤ ρ` and
`a_{n+1}²‖∇_UA'‖ ≤ ρ` on `□₀`, its plaquettes in `□₀` are within `10ρ(a₀/a_{n+1})²` of those of `U`
(`moved_plaquette`), hence within `(√Nα'₀ + 10ρ)(a₀/a_{n+1})²` of `id` (`cube_moved_plaq`), and the estimate of the
gauge of contours gives `‖𝐔^u(b) − id‖ ≤ 24ℓ(√Nα'₀ + 10ρ)(a₀/a_{n+1})²` on the bonds of `□₀` (`cube_ball_dev`).
* `pairConfig_eq_move`, `plaqIn_swap`, `cube_moved_plaq`, `cube_ball_dev`. -/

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

variable {S : SeqDom}

/-- **The configuration of the pair `(e^{ia₀A'}U, 𝐉)` is `e^{ia₀A'}U`** in the sense of `cor:moved-plaquette`. -/
theorem pairConfig_eq_move (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat) :
    pairConfig S (cubeMkPair n k A' U J) =
      MovedPlaquette.move (supportedConfigValue S (fineSet S (cube0 S n k)) U)
        (formValue S (cube0 S n k) A') (a0 S) := by
  funext μ x
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S (cube0 S n k))
  · simp only [pairConfig, supportedConfigValue, cubeMkPair, MovedPlaquette.move, formValue, dif_pos h, smul_smul]
  · simp only [pairConfig, supportedConfigValue, MovedPlaquette.move, formValue, dif_neg h, smul_zero, expU_zero,
      mul_one]

omit [NeZero N] in
theorem plaqIn_swap {m : ℕ} {R : Set (Site m)} {μ ν : Fin 4} {x : Site m} (h : PlaqIn R μ ν x) :
    PlaqIn R ν μ x := ⟨h.1, h.2.2.1, h.2.1, by rw [add_right_comm]; exact h.2.2.2⟩

/-- **The plaquettes of `e^{ia₀A'}U` in `□₀`** for `a_{n+1}‖A'(b)‖ ≤ ρ` and `a_{n+1}²‖∇_UA'‖ ≤ ρ`. -/
theorem cube_moved_plaq {G : GaugeGroup N} (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} (hU : ∀ b, U b ∈ G.carrier) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hplU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)
    (J A' : XBonds S (cube0 S n k) → Mat) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : sp S.L S.k (n + 1) * sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') ≤ ρ)
    (hD : sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
      (formValue S (cube0 S n k) A') ≤ ρ)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hρs : ρ ≤ 1 / 512) (hN : 1 ≤ N)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hμν : μ ≠ ν) (hP : PlaqIn (fineSet S (cube0 S n k)) μ ν x) :
    ‖((plaq (pairConfig S (cubeMkPair n k A' U J)) μ ν x : GLN) : Mat) - 1‖ ≤
      (Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hle : a0 S ≤ sp S.L S.k (n + 1) := by
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S (cube0 S n k)) U) := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hU _
    · exact G.carrier.one_mem
  -- the bounds of `A'` at the bonds of the plaquette
  have hbond : ∀ κ (y : Site (SequenceAverages.N0 S)), (κ, y) ∈ supportBondSet S (fineSet S (cube0 S n k)) →
      sp S.L S.k (n + 1) * ‖formValue S (cube0 S n k) A' κ y‖ ≤ ρ := fun κ y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
      (a := (κ, y)) hy) hsp.le).trans hA
  have hgrad : ∀ κ ν' (y : Site (SequenceAverages.N0 S)), PlaqIn (fineSet S (cube0 S n k)) κ ν' y →
      sp S.L S.k (n + 1) ^ 2 * ‖MovedPlaquette.Dcov (supportedConfigValue S (fineSet S (cube0 S n k)) U)
        (formValue S (cube0 S n k) A') (a0 S) κ ν' y‖ ≤ ρ := fun κ ν' y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S (cube0 S n k)) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
        (formValue S (cube0 S n k) A') (q.1, q.2.1) q.2.2‖) (a := (κ, ν', y)) hy) (sq_nonneg _)).trans hD
  have hb1 := hbond μ x ⟨hP.1, hP.2.1⟩
  have hb2 := hbond ν (x + unit _ μ) ⟨hP.2.1, hP.2.2.2⟩
  have hb3 := hbond μ (x + unit _ ν) ⟨hP.2.2.1, by have h4 := hP.2.2.2; rwa [add_right_comm] at h4⟩
  have hb4 := hbond ν x ⟨hP.1, hP.2.2.1⟩
  obtain ⟨-, hmv⟩ := MovedPlaquette.moved_plaquette G hN _ hUG (formValue S (cube0 S n k) A') μ ν x ha hle hα₀ hρ
    (hplU μ ν x hμν hP) hb1 hb2 hb3 hb4 (hgrad μ ν x hP) (hgrad ν μ x (plaqIn_swap hP)) hsm hρs
  rw [pairConfig_eq_move]
  have hreal := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hplU μ ν x hμν hP) (Real.sqrt_nonneg N))
  calc ‖((plaq (MovedPlaquette.move (supportedConfigValue S (fineSet S (cube0 S n k)) U)
        (formValue S (cube0 S n k) A') (a0 S)) μ ν x : GLN) : Mat) - 1‖
      = ‖(((plaq (MovedPlaquette.move (supportedConfigValue S (fineSet S (cube0 S n k)) U)
          (formValue S (cube0 S n k) A') (a0 S)) μ ν x : GLN) : Mat) -
          ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : GLN) : Mat)) +
          (((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : GLN) : Mat) - 1)‖ := by
        congr 1; abel
    _ ≤ 10 * ρ * (a0 S / sp S.L S.k (n + 1)) ^ 2 + Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) :=
        (norm_add_le _ _).trans (add_le_add hmv hreal)
    _ = (Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by ring

/-- **The gauge of contours on the ball `𝒜`**: `‖𝐔^u(b) − id‖ ≤ 24ℓ(√Nα'₀ + 10ρ)(a₀/a_{n+1})²` on the bonds of `□₀`. -/
theorem cube_ball_dev {G : GaugeGroup N} {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n))
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} (hU : ∀ b, U b ∈ G.carrier) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hplU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)
    (J A' : XBonds S (cube0 S n k) → Mat) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : sp S.L S.k (n + 1) * sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') ≤ ρ)
    (hD : sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
      (formValue S (cube0 S n k) A') ≤ ρ)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hρs : ρ ≤ 1 / 512) (hN : 1 ≤ N)
    (hc8 : Real.exp (ρ * (a0 S / sp S.L S.k (n + 1))) ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2)
    (hsm₀ : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) ≤ 1 / 2)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    ‖cubeW S n k U J A' μ x - 1‖ ≤
      24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hle : a0 S ≤ sp S.L S.k (n + 1) := by
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith
  have hq : 0 ≤ a0 S / sp S.L S.k (n + 1) := div_nonneg ha.le hsp.le
  have hq1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := (div_le_one hsp).2 hle
  set r := ρ * (a0 S / sp S.L S.k (n + 1)) with hr
  have hr0 : 0 ≤ r := mul_nonneg hρ hq
  have hr1 : r ≤ 1 := by
    have : r ≤ ρ * 1 := mul_le_mul_of_nonneg_left hq1 hρ
    linarith only [this, hρs]
  -- `a₀‖A'(b)‖ ≤ r`
  have hAb : ∀ b, a0 S * ‖A' b‖ ≤ r := fun b => by
    have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
        (a := b.val) b.2
    rw [formValue_on S A' b.2] at h1
    have h2 : sp S.L S.k (n + 1) * ‖A' b‖ ≤ ρ := (mul_le_mul_of_nonneg_left h1 hsp.le).trans hA
    rw [hr, mul_div_assoc', le_div_iff₀ hsp]
    nlinarith only [h2, ha]
  have hb := moved_bond_dev (G := G) n k hU J hr0 hr1 hAb
  have hε : 0 ≤ (Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by positivity
  exact base_gauge_dev hn h10 k (Real.one_le_exp hr0) hε (fun κ y => (hb κ y).2.2.1) (fun κ y => (hb κ y).2.2.2)
    (fun κ ν y hκν hP => cube_moved_plaq n k hU hα₀ hplU J A' hρ hA hD hsm hρs hN hκν hP) hc8 hsm₀ hx

/-- **The size of `X` on the ball**: from `‖𝐔^u(b) − id‖ ≤ δ ≤ ½`, `a_{n+1}‖X(b)‖ ≤ 2δa_{n+1}/a₀`. -/
theorem cubeX_size {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J A' : XBonds S (cube0 S n k) → Mat) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) {δ : ℝ}
    (hd : ‖cubeW S n k U J A' μ x - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    sp S.L S.k (n + 1) * ‖cubeX S n k U J A' μ x‖ ≤ 2 * δ * (sp S.L S.k (n + 1) / a0 S) := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hnI : ‖(Complex.I * aC S)⁻¹‖ = (a0 S)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  unfold cubeX
  rw [norm_smul, hnI]
  have hlog := RegularAverages.norm_LogM_le (hd.trans hδ)
  calc sp S.L S.k (n + 1) * ((a0 S)⁻¹ * ‖LogM (cubeW S n k U J A' μ x)‖)
      ≤ sp S.L S.k (n + 1) * ((a0 S)⁻¹ * (2 * δ)) := by
        gcongr
        exact hlog.trans (by linarith only [hd])
    _ = 2 * δ * (sp S.L S.k (n + 1) / a0 S) := by field_simp

end RetainedSmallField
end CoreLean

end
