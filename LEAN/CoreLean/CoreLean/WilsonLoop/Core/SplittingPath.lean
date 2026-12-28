module

public import CoreLean.WilsonLoop.Core.MovedRebase
public import CoreLean.WilsonLoop.Core.UnitLatticeSupport
public import CoreLean.PairDisc
public import CoreLean.SecondEntry25
public import CoreLean.AverageHolo
public import CoreLean.SmallFieldOperator

/-!
# The path between two splittings of one configuration

Core, `lem:component-weight`(iv). Let `e^{iX}F` and `e^{iY}F'` be two splittings of a configuration with values in `G^c` at one bond, up to a gauge transformation with values in
`G`. Here `X = X_R + iX_I` with `X_R`, `X_I` in `i𝔤`, and the family `X(ζ) = X_R + ζX_I` is real at the real `ζ`, and equal to `X` at `ζ = i`.

* `reLie`, `imLie`: the matrices `X_R`, `X_I`.
* `exists_splitting_path`: a holomorphic family `Y(ζ)` with `e^{iY(ζ)}F' = s e^{iX(ζ)}F s'⁻¹`, real at the real `ζ`, and equal to `Y` at `ζ = i`.
* `norm_plaq_moveC_smul_le`: if the fields `U` and `e^{iB}U` have small plaquettes and `B` is small, then the fields `e^{iτB}U`, `0 ≤ τ ≤ 1`, have small plaquettes.
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices NormedSpace LatticePaths AverageHolo LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The matrix `X_R = ½(X + X^*)`. -/
def reLie (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (X + Xᴴ)

/-- The matrix `X_I = (2i)⁻¹(X - X^*)`. -/
def imLie (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := (-(Complex.I / 2)) • (X - Xᴴ)

/-- **The line `X(ζ) = X_R + ζX_I`** through `X = X(i)`. -/
def lineLie (ζ : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := reLie X + ζ • imLie X

theorem lineLie_I (X : Mat) : lineLie Complex.I X = X := by
  have h : Complex.I * -(Complex.I / 2) = 1 / 2 := by linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  rw [lineLie, reLie, imLie, smul_smul, h, ← smul_add, add_add_sub_cancel, ← two_smul ℂ X, smul_smul]
  norm_num

theorem norm_reLie_le (X : Mat) : ‖reLie X‖ ≤ ‖X‖ := by
  rw [reLie, norm_smul]
  have h1 := norm_add_le X Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith only [h1]

theorem lineLie_sub (ζ : ℂ) (X Y : Mat) : lineLie ζ (X - Y) = lineLie ζ X - lineLie ζ Y := by
  simp only [lineLie, reLie, imLie, Matrix.conjTranspose_sub, smul_sub, smul_add]
  abel

/-- The line of a real multiple. -/
theorem lineLie_smul (ζ : ℂ) (a : ℝ) (X : Mat) : lineLie ζ ((a : ℂ) • X) = (a : ℂ) • lineLie ζ X := by
  have h : ((a : ℂ) • X)ᴴ = (a : ℂ) • Xᴴ := by rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [lineLie, lineLie, reLie, imLie, reLie, imLie, h]
  module

/-- The line of a transform by a unitary matrix. -/
theorem lineLie_Ad (ζ : ℂ) {U : GLN} (hU : (U : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (X : Mat) : lineLie ζ (Ad U X) = Ad U (lineLie ζ X) := by
  rw [lineLie, lineLie, reLie, imLie, reLie, imLie, SmallFieldDecay.Ad_conjTranspose hU, Ad_add, Ad_smul, Ad_smul, Ad_smul, Ad_add, Ad_sub]

theorem norm_imLie_le (X : Mat) : ‖imLie X‖ ≤ ‖X‖ := by
  rw [imLie, norm_smul]
  have h1 := norm_sub_le X Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  have h2 : ‖(-(Complex.I / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg, norm_div, Complex.norm_I]; norm_num
  rw [h2]
  linarith only [h1]

variable {G : GaugeGroup N}

theorem reLie_mem (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC) : reLie X ∈ G.lie := by
  refine GaugeGroup.mem_lie_iff.2 ⟨(GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).add_mem hX (G.conjTranspose_mem_lieC hX)), ?_⟩
  rw [reLie, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  norm_num

theorem imLie_mem (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC) : imLie X ∈ G.lie := by
  refine GaugeGroup.mem_lie_iff.2 ⟨(GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).sub_mem hX (G.conjTranspose_mem_lieC hX)), ?_⟩
  have h : star (-(Complex.I / 2) : ℂ) = Complex.I / 2 := by simp [neg_div]
  rw [imLie, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, h, neg_smul, ← smul_neg, neg_sub]

theorem lineLie_mem (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC) (t : ℝ) : lineLie t X ∈ G.lie := by
  rw [lineLie, Complex.coe_smul]
  exact (GaugeGroup.lieSubmodule hG).add_mem (reLie_mem hG hX) ((GaugeGroup.lieSubmodule hG).smul_mem t (imLie_mem hG hX))

theorem lineLie_mem_lieC (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC) (ζ : ℂ) : lineLie ζ X ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC (reLie_mem hG hX))
    ((GaugeGroup.lieCSubmodule hG).smul_mem ζ (GaugeGroup.lie_subset_lieC (imLie_mem hG hX)))

theorem norm_lineLie_le (X : Mat) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : ‖lineLie ζ X‖ ≤ 3 * ‖X‖ := by
  have h1 := norm_add_le (reLie X) (ζ • imLie X)
  rw [norm_smul] at h1
  change ‖reLie X + ζ • imLie X‖ ≤ _
  have h2 := mul_le_mul hζ (norm_imLie_le X) (norm_nonneg _) zero_le_two
  linarith only [h1, h2, norm_reLie_le X]

/-- **The path of the second splitting at one bond** (see the module documentation). -/
theorem exists_splitting_path [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (hr0 : 0 < r) (hG : G.LieInput) : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 / 64 ∧
    ∀ {s g : GLN}, s ∈ G.carrier → g ∈ G.carrier → ∀ {X Y : Mat}, X ∈ G.lieC → Y ∈ G.lieC → ∀ {m : ℝ}, ‖X‖ ≤ m → ‖Y‖ ≤ m → m ≤ m₀ →
      expU (Complex.I • Y) = s * expU (Complex.I • X) * s⁻¹ * g → ∃ y : ℂ → Mat, AnalyticOnNhd ℂ y (Metric.ball 0 2) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 2, y ζ ∈ G.lieC ∧ ‖y ζ‖ ≤ 20 * m ∧
          expU (Complex.I • y ζ) = s * expU (Complex.I • (lineLie ζ X)) * s⁻¹ * g) ∧
        (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 → y t ∈ G.lie) ∧ y Complex.I = Y := by
  refine ⟨min (1 / 64) (r / 10), lt_min (by norm_num) (by linarith only [hr0]), min_le_left _ _, ?_⟩
  intro s g hs hg X Y hX hY m hXm hYm hm he
  have hm1 : m ≤ 1 / 64 := hm.trans (min_le_left _ _)
  have hm2 : 10 * m ≤ r := by linarith only [hm.trans (min_le_right _ _)]
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hXm
  let M : ℂ → GLN := fun ζ => s * expU (Complex.I • (lineLie ζ X)) * s⁻¹ * g
  have hM1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, ‖(M ζ : Mat) - 1‖ ≤ 10 * m := fun ζ hζ => by
    have e1 : (M ζ : Mat) = ([Complex.I • Ad s (lineLie ζ X), -(Complex.I • Ad s X), Complex.I • Y].map exp).prod := by
      have e2 : M ζ = expU (Complex.I • Ad s (lineLie ζ X)) * expU (-(Complex.I • Ad s X)) * expU (Complex.I • Y) := by
        rw [he, ← expU_inv, ← Ad_smul, ← Ad_smul, ← expU_conj, ← expU_conj]
        change s * _ * s⁻¹ * g = _
        group
      rw [e2]
      simp only [Units.val_mul, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
    rw [e1]
    have h3 := norm_lineLie_le X (mem_ball_zero_iff.1 hζ).le
    have h4 : (([Complex.I • Ad s (lineLie ζ X), -(Complex.I • Ad s X), Complex.I • Y]).map norm).sum ≤ 5 * m := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg, CoreLean.norm_I_smul, GaugeGroup.opNorm_Ad hs]
      linarith only [h3, hXm, hYm]
    exact ((RegularAverages.prod_exp_small _ h4 (by linarith only [hm1])).2).trans (by linarith only)
  have hlt : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, ‖(M ζ : Mat) - 1‖ < 1 := fun ζ hζ => (hM1 ζ hζ).trans_lt (by linarith only [hm1])
  have hMa : AnalyticOnNhd ℂ (fun ζ => (M ζ : Mat)) (Metric.ball 0 2) := fun ζ _ => by
    have h1 : AnalyticAt ℂ (fun ζ : ℂ => Complex.I • (lineLie ζ X)) ζ :=
      analyticAt_const.fun_smul (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const))
    have h2 : AnalyticAt ℂ (fun ζ : ℂ => exp (Complex.I • (lineLie ζ X))) ζ :=
      AnalyticAt.comp_of_eq (g := fun Z : Mat => exp Z) (f := fun ζ : ℂ => Complex.I • (lineLie ζ X)) (NormedSpace.exp_analytic (𝕂 := ℂ) _) h1 rfl
    have h3 : (fun ζ => (M ζ : Mat)) = fun ζ : ℂ => (s : Mat) * exp (Complex.I • (lineLie ζ X)) * ((s⁻¹ : GLN) : Mat) * (g : Mat) := by
      funext ζ
      simp only [M, Units.val_mul, expU_val]
    rw [h3]
    exact ((analyticAt_const.fun_mul h2).fun_mul analyticAt_const).fun_mul analyticAt_const
  let y : ℂ → Mat := fun ζ => (1 / Complex.I : ℂ) • LogM (M ζ : Mat)
  have hya : AnalyticOnNhd ℂ y (Metric.ball 0 2) := fun ζ hζ =>
    analyticAt_const.fun_smul (AnalyticAt.comp_of_eq (g := LogM (N := N)) (f := fun ζ => (M ζ : Mat)) (analyticOnNhd_LogM _ (hlt ζ hζ)) (hMa ζ hζ) rfl)
  have hyr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 → y t ∈ G.lie := fun t ht =>
    hr.logM_mem_lie (M t) (mul_mem (mul_mem (mul_mem hs (by have h := (lineLie_mem hG hX t).2 1; rwa [Complex.ofReal_one, mul_one] at h)) (inv_mem hs)) hg) ((hM1 t ht).trans hm2)
  have hball : IsPreconnected (Metric.ball (0 : ℂ) 2) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self two_pos
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 :=
    Complex.continuous_ofReal.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [Complex.ofReal_zero]; exact h0))
  have hyC : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, y ζ ∈ G.lieC := fun ζ hζ => by
    have h1 : EqOn (fun ζ => ((WalkFamilies.projC hG (y ζ) : G.lieCSubmodule hG) : Mat)) y (Metric.ball 0 2) :=
      eqOn_of_eventually_real hball h0 (fun ζ hζ => ((((G.lieCSubmodule hG).subtypeL.comp (WalkFamilies.projC hG)).analyticAt _).comp (hya ζ hζ))) hya
        (hev.mono fun t ht => WalkFamilies.projC_of_mem hG (GaugeGroup.lie_subset_lieC (hyr t ht)))
    exact Set.mem_of_eq_of_mem (h1 hζ).symm (WalkFamilies.projC hG (y ζ)).2
  have hexp : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, expU (Complex.I • y ζ) = M ζ := fun ζ hζ => by
    refine Units.ext ?_
    rw [expU_val]
    change exp (Complex.I • (1 / Complex.I : ℂ) • LogM (M ζ : Mat)) = _
    rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (hlt ζ hζ)]
  refine ⟨y, hya, fun ζ hζ => ⟨hyC ζ hζ, ?_, hexp ζ hζ⟩, hyr, ?_⟩
  · change ‖(1 / Complex.I : ℂ) • LogM (M ζ : Mat)‖ ≤ _
    rw [norm_smul_logM]
    refine (norm_logM_le_div (hlt ζ hζ)).trans ?_
    have h1 := hM1 ζ hζ
    rw [div_le_iff₀ (by linarith only [h1, hm1])]
    have h2 : 20 * m * (1 / 2) ≤ 20 * m * (1 - ‖(M ζ : Mat) - 1‖) := mul_le_mul_of_nonneg_left (by linarith only [h1, hm1]) (by linarith only [hm0])
    linarith only [h1, h2]
  · have h1 : (M Complex.I : Mat) = exp (Complex.I • Y) := by
      rw [← expU_val, he]
      change ((s * expU (Complex.I • (lineLie Complex.I X)) * s⁻¹ * g : GLN) : Mat) = _
      rw [lineLie_I]
    change (1 / Complex.I : ℂ) • LogM (M Complex.I : Mat) = Y
    rw [h1, LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hYm, hm1, Real.log_two_gt_d9]), smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]

/-- **The plaquettes on the segment between two fields** (see the module documentation). -/
theorem norm_plaq_moveC_smul_le {n : ℕ} [NeZero n] {U : Config N n} (hU : IsGField G U) (B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) (μ ν : Fin 4) (x : Site n) {m κ : ℝ}
    (h1 : ‖B μ x‖ ≤ m) (h2 : ‖B ν (x + unit n μ)‖ ≤ m) (h3 : ‖B μ (x + unit n ν)‖ ≤ m) (h4 : ‖B ν x‖ ≤ m) (hm : 4 * m ≤ 1)
    (hκ : ‖((plaq (moveC U B) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤ κ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖((plaq (moveC U (τ • B)) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤ κ + 32 * m ^ 2 := by
  set P := plaq U μ ν x with hPd
  have hPG : P ∈ G.carrier := hU.hol_mem _
  have hPU4 : P * U ν x ∈ G.carrier := G.carrier.mul_mem hPG (hU ν x)
  let l : ℝ → List Mat := fun τ => [Complex.I • (τ : ℂ) • B μ x, Complex.I • (τ : ℂ) • Ad (U μ x) (B ν (x + unit n μ)),
    -(Complex.I • (τ : ℂ) • Ad (P * U ν x) (B μ (x + unit n ν))), -(Complex.I • (τ : ℂ) • Ad P (B ν x))]
  have hmove : ∀ τ : ℝ, ((plaq (moveC U (τ • B)) μ ν x : GLN) : Mat) = ((l τ).map exp).prod * (P : Mat) := fun τ => by
    have e1 : moveC U (τ • B) = MovedPlaquette.move U B τ := by
      funext ρ z
      change expU (Complex.I • (τ • B ρ z)) * U ρ z = expU (Complex.I • ((τ : ℂ) • B ρ z)) * U ρ z
      rw [Complex.coe_smul]
    rw [e1, MovedPlaquette.moved_identity]
    simp only [l, Units.val_mul, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
    rfl
  have hsum : ∀ τ : ℝ, (l τ).sum = (τ : ℂ) • (l 1).sum := fun τ => by
    simp only [l, List.sum_cons, List.sum_nil, add_zero, Complex.ofReal_one, one_smul, smul_add, smul_neg]
    rw [smul_comm (τ : ℂ) Complex.I, smul_comm (τ : ℂ) Complex.I, smul_comm (τ : ℂ) Complex.I, smul_comm (τ : ℂ) Complex.I]
  have hT : ∀ τ ∈ Icc (0 : ℝ) 1, ((l τ).map norm).sum ≤ 4 * m := fun τ hτ => by
    have hτ1 : ∀ Z : Mat, ‖Z‖ ≤ m → |τ| * ‖Z‖ ≤ m := fun Z hZ => by
      rw [abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hZ
    simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      GaugeGroup.opNorm_Ad (hU μ x), GaugeGroup.opNorm_Ad hPU4, GaugeGroup.opNorm_Ad hPG]
    linarith only [hτ1 _ h1, hτ1 _ h2, hτ1 _ h3, hτ1 _ h4]
  have hfac : ∀ Q : Mat, ‖Q * (P : Mat) - (P : Mat)‖ = ‖Q - 1‖ := fun Q => by
    have e : Q * (P : Mat) - (P : Mat) = (Q - 1) * (P : Mat) := by rw [sub_mul, one_mul]
    rw [e]
    exact CStarRing.norm_mul_mem_unitary _ (G.unitary _ hPG)
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have a1 := (RegularAverages.prod_exp_small _ (hT 1 h1m) hm).1
  have a2 := (RegularAverages.prod_exp_small _ (hT τ hτ) hm).1
  have a3 : ‖((l 1).map exp).prod - 1‖ ≤ κ := by
    rw [← hfac, ← hmove 1, one_smul]
    exact hκ
  have a4 : ‖(l 1).sum‖ ≤ κ + 16 * m ^ 2 := by
    have e : (l 1).sum = (((l 1).map exp).prod - 1) - (((l 1).map exp).prod - 1 - (l 1).sum) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith only [a1, a3, sq_nonneg m, (by ring : (4 * m) ^ 2 = 16 * m ^ 2)]
  rw [hmove τ, hfac]
  have e : ((l τ).map exp).prod - 1 = (((l τ).map exp).prod - 1 - (l τ).sum) + (l τ).sum := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a5 : ‖(l τ).sum‖ ≤ κ + 16 * m ^ 2 := by
    rw [hsum τ, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans a4
  linarith only [a2, a5, (by ring : (4 * m) ^ 2 = 16 * m ^ 2)]

end WilsonLoop

end CoreLean

end
