import CoreLean.RetainedUnitPerturb
import CoreLean.RetainedUnitBondAnalysis
import CoreLean.RetainedUnitForm
import CoreLean.RetainedStepFamily

/-! # `thm:unit-lattice`(i), step 5: the pairs of blocks at the background

(5d) of `SECTION10_PLAN.md` for the three linear maps of the forms `q^V_c`, at the configurations `e^{iA'}` close to
`id`: their difference with the maps at `id` is at most a constant times `‖A'‖`. Here `L·Q̃`, through the function
`G(A', B) = (1/i)log(M(e^{iB}e^{iA'})(c)M(e^{iA'})(c)⁻¹)` of `lem:unit-average-bond` (`Gfun`, holomorphic and
bounded by `½` for `L(‖A'‖ + ‖B‖) ≤ 1/128`), whose linear part in `B` is `L·Q̃(e^{iA'})` (`LQt_eq`). -/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths RelativeAverage AverageHolo BlockPaths RegularAverages

variable {N : ℕ} {n : ℕ} [NeZero n]

/-- `L·Q̃(V) = D_B unitLog(V; 0)` (`LQt_eq` without the hypothesis of the section). -/
lemma LQt_eq' (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h = fderiv ℂ (fun B => unitLog V B y μ h) 0 := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Qt, Qpl, smul_smul, mul_inv_cancel₀ hL, one_smul]; rfl

/-- **`L·Q̃` at `e^{iA'}`**: `‖L·Q̃(e^{iA'})B − L·Q̃(id)B‖ ≤ 8(256L)²‖A'‖‖B‖` for `‖A'‖ ≤ (1024L)⁻¹`. -/
theorem LQt_lipschitz (y : Site n) (μ : Fin 4) (h : ℕ) (A' : Form1 N n) (hA' : ‖A'‖ ≤ 1 / (1024 * Lr h))
    (B : Form1 N n) :
    ‖((2 * h + 1 : ℕ) : ℂ) • Qt (moveC (oneC (N := N)) A') y μ h B -
        ((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h B‖ ≤ 8 * (256 * Lr h) ^ 2 * ‖A'‖ * ‖B‖ := by
  have hL := Lr_pos h
  set r : ℝ := 1 / (256 * Lr h) with hr
  have hr0 : 0 < r := by positivity
  set g : Form1 N n × Form1 N n → Matrix (Fin N) (Fin N) ℂ := fun p => Gfun y μ h p.1 p.2 with hg
  have hsmall (p : Form1 N n × Form1 N n) (hp : p ∈ ball (0 : Form1 N n × Form1 N n) r) :
      ((2 * h + 1 : ℕ) : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ 1 / 128 := by
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hp
    have h1 : ‖p.1‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
    have h2 : ‖p.2‖ < r := lt_of_le_of_lt (le_max_right _ _) hp
    have e : Lr h * (r + r) = 1 / 128 := by rw [hr]; field_simp; ring
    calc ((2 * h + 1 : ℕ) : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ Lr h * (r + r) :=
          mul_le_mul_of_nonneg_left (by linarith) hL.le
      _ = 1 / 128 := e
  have hga : AnalyticOnNhd ℂ g (ball 0 r) := fun p hp => Gfun_analyticAt y μ p (hsmall p hp)
  have hgb : ∀ p ∈ ball (0 : Form1 N n × Form1 N n) r, ‖g p‖ ≤ 1 / 2 := fun p hp =>
    Gfun_bound y μ p.1 p.2 (hsmall p hp)
  have ha : ‖A'‖ ≤ r / 4 := by
    rw [hr]; calc ‖A'‖ ≤ 1 / (1024 * Lr h) := hA'
      _ = 1 / (256 * Lr h) / 4 := by field_simp; ring
  have hlin := UnitPerturb.linPart_lipschitz g hr0 hga hgb ha B
  have e1 : ((2 * h + 1 : ℕ) : ℂ) • Qt (moveC (oneC (N := N)) A') y μ h B =
      fderiv ℂ (fun y' => g (A', y')) 0 B := by
    rw [← ContinuousLinearMap.smul_apply, LQt_eq']; rfl
  have e2 : ((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h B = fderiv ℂ (fun y' => g (0, y')) 0 B := by
    rw [← ContinuousLinearMap.smul_apply, LQt_eq']
    simp only [hg, Gfun, moveC_zero]
  rw [e1, e2]
  refine hlin.trans (le_of_eq ?_)
  rw [hr]
  field_simp
  ring

/-! ### The holonomies of a path at `e^{iA'}` -/

/-- `‖PP₀⁻¹ − 1‖ ≤ 2a/(1 − a)` for `‖P − 1‖, ‖P₀ − 1‖ ≤ a < 1`. -/
lemma quot_sub_one_le {P P₀ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a : ℝ} (ha : a < 1)
    (hP : ‖(P : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) (hP₀ : ‖(P₀ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) :
    ‖((P * P₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * a / (1 - a) := by
  have h3 := norm_inv_le_of_near_one ha hP₀
  have e : ((P * P₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
      (((P : Matrix (Fin N) (Fin N) ℂ) - 1) - ((P₀ : Matrix (Fin N) (Fin N) ℂ) - 1)) *
        ((P₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Units.val_mul, sub_sub_sub_cancel_right, sub_mul, ← Units.val_mul P₀, mul_inv_cancel, Units.val_one]
  rw [e]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hP
  calc _ ≤ ‖((P : Matrix (Fin N) (Fin N) ℂ) - 1) - ((P₀ : Matrix (Fin N) (Fin N) ℂ) - 1)‖ *
        ‖((P₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ := norm_mul_le _ _
    _ ≤ (a + a) * (1 - a)⁻¹ := mul_le_mul ((norm_sub_le _ _).trans (add_le_add hP hP₀)) h3
        (norm_nonneg _) (by have : 0 < 1 - a := by linarith
                            positivity)
    _ = 2 * a / (1 - a) := by ring

/-- `(1/i)log((e^{iB}e^{iA'})(γ)(e^{iA'})(γ)⁻¹)`. -/
def hFun (γ : List (Bond n)) (A' B : Form1 N n) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / Complex.I : ℂ) • LogM ((((W2 A' B).hol γ * ((W2 A' 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    Matrix (Fin N) (Fin N) ℂ)

lemma hol_W2_near (γ : List (Bond n)) (A' B : Form1 N n) (hs : γ.length * (‖A'‖ + ‖B‖) ≤ 1 / 16) :
    ‖(((W2 A' B).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 17 / 256 := by
  refine (W2_hol_sub_one A' B γ).trans ?_
  have h0 : 0 ≤ (γ.length : ℝ) * (‖A'‖ + ‖B‖) := by positivity
  have := exp_small_bound h0 (by linarith)
  nlinarith

lemma hFun_quot_near (γ : List (Bond n)) (A' B : Form1 N n) (hs : γ.length * (‖A'‖ + ‖B‖) ≤ 1 / 16) :
    ‖((((W2 A' B).hol γ * ((W2 A' 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      34 / 239 := by
  have hs0 : γ.length * (‖A'‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 16 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (Nat.cast_nonneg _)).trans hs
  refine (quot_sub_one_le (by norm_num) (hol_W2_near γ A' B hs) (hol_W2_near γ A' 0 hs0)).trans ?_
  norm_num

lemma hFun_bound (γ : List (Bond n)) (A' B : Form1 N n) (hs : γ.length * (‖A'‖ + ‖B‖) ≤ 1 / 16) :
    ‖hFun γ A' B‖ ≤ 1 / 2 := by
  have hq := hFun_quot_near γ A' B hs
  unfold hFun
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  refine (RegularAverages.norm_LogM_le (hq.trans (by norm_num))).trans ?_
  linarith

lemma hFun_analyticAt (γ : List (Bond n)) (p₀ : Form1 N n × Form1 N n)
    (hs : γ.length * (‖p₀.1‖ + ‖p₀.2‖) ≤ 1 / 16) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => hFun γ p.1 p.2) p₀ := by
  have h1 := analyticAt_W2_hol (N := N) γ p₀
  have h2 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (((W2 p.1 0).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀ :=
    (analyticAt_W2_hol (N := N) γ (p₀.1, 0)).comp (f := fun p : Form1 N n × Form1 N n => (p.1, 0))
      (analyticAt_fst.prod analyticAt_const)
  have h3 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((((W2 p.1 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀ := by
    have e : (fun p : Form1 N n × Form1 N n => ((((W2 p.1 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) = fun p => Ring.inverse (((W2 p.1 0).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ) := by
      funext p; rw [Ring.inverse_unit]
    rw [e]
    exact AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => (((W2 p.1 0).hol γ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (analyticAt_inverse _) h2
  have hq := hFun_quot_near γ p₀.1 p₀.2 hs
  have hm : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
      ((((W2 p.1 p.2).hol γ * ((W2 p.1 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)) p₀ := by
    simp only [Units.val_mul]; exact h1.mul h3
  exact ((analyticOnNhd_LogM _ (by simp only [Set.mem_setOf_eq]; linarith)).comp hm).fun_const_smul

/-- At `A' = 0` the linear part is the sum along the path. -/
lemma hFun_linear_one (γ : List (Bond n)) : fderiv ℂ (fun B => hFun γ (0 : Form1 N n) B) 0 = BsumL γ := by
  have ht := hasFDerivAt_hol_one (N := N) (n := n) γ
  have e : (fun B : Form1 N n => ((((W2 0 B).hol γ * ((W2 0 0).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
      Matrix (Fin N) (Fin N) ℂ)) = fun B => (((moveC (oneC (N := N)) B).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) := by
    funext B
    simp only [W2, moveC_zero, hol_oneC, _root_.inv_one, mul_one]
  have h1 : (((moveC (oneC (N := N)) (0 : Form1 N n)).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simp only [moveC_zero, hol_oneC, Units.val_one]
  have hl := (LogM_comp_one ht h1).const_smul (1 / Complex.I : ℂ)
  have e2 : (fun B => hFun γ (0 : Form1 N n) B) = fun B => (1 / Complex.I : ℂ) •
      LogM ((((moveC (oneC (N := N)) B).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
    funext B; unfold hFun; rw [congrFun e B]
  have hd : fderiv ℂ (fun B => (1 / Complex.I : ℂ) •
      LogM ((((moveC (oneC (N := N)) B).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) 0 =
      (1 / Complex.I : ℂ) • Complex.I • BsumL γ := hl.fderiv
  rw [e2, hd, smul_smul, show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul]

/-- **The linear part of `hFun γ` at `e^{iA'}`**: `‖D_B hFun(A'; 0)B − Σ_γB‖ ≤ 8(32ℓ)²‖A'‖‖B‖` for
`‖A'‖ ≤ (128ℓ)⁻¹`, `ℓ` the length of `γ`. -/
theorem hFun_lipschitz (γ : List (Bond n)) (hℓ : 0 < γ.length) (A' : Form1 N n)
    (hA' : ‖A'‖ ≤ 1 / (128 * γ.length)) (B : Form1 N n) :
    ‖fderiv ℂ (fun B' => hFun γ A' B') 0 B - BsumL γ B‖ ≤ 8 * (32 * γ.length) ^ 2 * ‖A'‖ * ‖B‖ := by
  have hl : (0 : ℝ) < γ.length := by exact_mod_cast hℓ
  set r : ℝ := 1 / (32 * γ.length) with hr
  have hr0 : 0 < r := by positivity
  set g : Form1 N n × Form1 N n → Matrix (Fin N) (Fin N) ℂ := fun p => hFun γ p.1 p.2 with hg
  have hsmall (p : Form1 N n × Form1 N n) (hp : p ∈ ball (0 : Form1 N n × Form1 N n) r) :
      (γ.length : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ 1 / 16 := by
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hp
    have h1 : ‖p.1‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
    have h2 : ‖p.2‖ < r := lt_of_le_of_lt (le_max_right _ _) hp
    have e : (γ.length : ℝ) * (r + r) = 1 / 16 := by rw [hr]; field_simp; ring
    calc (γ.length : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ γ.length * (r + r) :=
          mul_le_mul_of_nonneg_left (by linarith) hl.le
      _ = 1 / 16 := e
  have hga : AnalyticOnNhd ℂ g (ball 0 r) := fun p hp => hFun_analyticAt γ p (hsmall p hp)
  have hgb : ∀ p ∈ ball (0 : Form1 N n × Form1 N n) r, ‖g p‖ ≤ 1 / 2 := fun p hp =>
    hFun_bound γ p.1 p.2 (hsmall p hp)
  have ha : ‖A'‖ ≤ r / 4 := by
    rw [hr]; calc ‖A'‖ ≤ 1 / (128 * γ.length) := hA'
      _ = 1 / (32 * γ.length) / 4 := by field_simp; ring
  have hlin := UnitPerturb.linPart_lipschitz g hr0 hga hgb ha B
  have e2 : BsumL γ B = fderiv ℂ (fun y' => g (0, y')) 0 B := by
    rw [← hFun_linear_one γ]
  rw [e2]
  refine hlin.trans (le_of_eq ?_)
  rw [hr]
  field_simp
  ring

/-! ### The transports at `e^{iA'}` -/

/-- `(1/i)log(𝐔(y, x)𝐔₀(y, x)⁻¹)` for `𝐔 = e^{iB}e^{iA'}` and `𝐔₀ = e^{iA'}`. -/
def tFun (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / Complex.I : ℂ) • LogM (((trans (W2 A' B) y h x * (trans (W2 A' 0) y h x)⁻¹ :
    (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)

lemma holG_W2_near (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 4096) (Γ : Ords (BlockPaths.offP h x)) :
    ‖((holG (W2 A' B) y h x Γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4000 := by
  unfold holG
  refine (W2_hol_sub_one A' B _).trans ?_
  have hl := length_stair_le y h x Γ
  have hs0 : 0 ≤ ‖A'‖ + ‖B‖ := by positivity
  have h1 : ((stair y (BlockPaths.offP h x) (BlockPaths.ordG h x Γ) 0).length : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 4096 :=
    (mul_le_mul_of_nonneg_right hl hs0).trans hs
  have h0 : 0 ≤ ((stair y (BlockPaths.offP h x) (BlockPaths.ordG h x Γ) 0).length : ℝ) * (‖A'‖ + ‖B‖) := by
    positivity
  have := exp_small_bound h0 (by linarith)
  nlinarith

lemma expsG_W2_le (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 4096) (i : Fin (nG h x)) :
    ‖expsG (W2 A' B) y h x i‖ ≤ 2 / 1999 := by
  unfold expsG
  have hq := quot_sub_one_le (by norm_num) (holG_W2_near y h x A' B hs (enumG h x i))
    (holG_W2_near y h x A' B hs (firstG h x))
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  refine (RegularAverages.norm_LogM_le (hq.trans (by norm_num))).trans ?_
  have : 2 * (1 / 4000 : ℝ) / (1 - 1 / 4000) = 2 / 3999 := by norm_num
  rw [this] at hq
  linarith

lemma trans_W2_near (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 4096) :
    ‖((trans (W2 A' B) y h x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 100 := by
  have hmean := MeanTransports.norm_meanV_le (N := N) (card_ords_pos _)
    (fun i => (expsG_W2_le y h x A' B hs i).trans (by norm_num)) (2 / 1999) (expsG_W2_le y h x A' B hs)
  set X := Complex.I • MeanTransports.meanV (expsG (W2 A' B) y h x) with hX
  have hXn : ‖X‖ ≤ 4 / 1999 := by
    rw [hX, norm_smul, Complex.norm_I, one_mul]; linarith
  have hE := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ X
  have hE' : Real.exp ‖X‖ - 1 ≤ ‖X‖ + ‖X‖ ^ 2 := exp_small_bound (norm_nonneg _) (by linarith)
  set P := ((holG (W2 A' B) y h x (firstG h x) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
  have hP := holG_W2_near y h x A' B hs (firstG h x)
  have e : ((trans (W2 A' B) y h x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
      (NormedSpace.exp X - 1) * P + (P - 1) := by
    simp only [RelativeAverage.trans, MeanTransports.mean, Units.val_mul, expU_val, hX, P]
    rw [sub_mul, one_mul]; abel
  rw [e]
  have hP1 : ‖P‖ ≤ 1 + 1 / 4000 := by
    calc ‖P‖ = ‖(P - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖P - 1‖ + ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 4000 + 1 := add_le_add hP norm_one_mat_le
      _ = 1 + 1 / 4000 := by ring
  have hX2 : ‖X‖ ^ 2 ≤ (4 / 1999) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hXn 2
  calc ‖(NormedSpace.exp X - 1) * P + (P - 1)‖ ≤ ‖NormedSpace.exp X - 1‖ * ‖P‖ + ‖P - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (4 / 1999 + (4 / 1999) ^ 2) * (1 + 1 / 4000) + 1 / 4000 := by
        gcongr
        linarith
    _ ≤ 1 / 100 := by norm_num

lemma tFun_quot_near (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 4096) :
    ‖((trans (W2 A' B) y h x * (trans (W2 A' 0) y h x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 / 99 := by
  have hs0 : 4 * h * (‖A'‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 4096 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (by positivity)).trans hs
  refine (quot_sub_one_le (by norm_num) (trans_W2_near y h x A' B hs) (trans_W2_near y h x A' 0 hs0)).trans ?_
  norm_num

lemma tFun_bound (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 4096) : ‖tFun y h x A' B‖ ≤ 1 / 2 := by
  have hq := tFun_quot_near y h x A' B hs
  unfold tFun
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  refine (RegularAverages.norm_LogM_le (hq.trans (by norm_num))).trans ?_
  linarith

lemma trans_W2_analyticAt (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (p₀ : Form1 N n × Form1 N n)
    (hs : 4 * h * (‖p₀.1‖ + ‖p₀.2‖) ≤ 1 / 4096) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((trans (W2 p.1 p.2) y h x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀ := by
  refine trans_analyticAt (fun p : Form1 N n × Form1 N n => W2 p.1 p.2) (fun μ z => ?_) y h x (fun i => ?_) ?_
  · have := analyticAt_W2_hol (N := N) [⟨z, μ, true⟩] p₀
    simpa [Config.hol, Config.val] using this
  · have hq := quot_sub_one_le (by norm_num) (holG_W2_near y h x p₀.1 p₀.2 hs (enumG h x i))
      (holG_W2_near y h x p₀.1 p₀.2 hs (firstG h x))
    exact hq.trans_lt (by norm_num)
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
      expsG_W2_le y h x p₀.1 p₀.2 hs i) (by norm_num)

lemma tFun_analyticAt (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) (p₀ : Form1 N n × Form1 N n)
    (hs : 4 * h * (‖p₀.1‖ + ‖p₀.2‖) ≤ 1 / 4096) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => tFun y h x p.1 p.2) p₀ := by
  have hs' : 4 * h * (‖p₀.1‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 4096 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p₀.2]) (by positivity)).trans hs
  have h1 := trans_W2_analyticAt y h x p₀ hs
  have h2 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((trans (W2 p.1 0) y h x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀ :=
    (trans_W2_analyticAt (N := N) y h x (p₀.1, 0) hs').comp (f := fun p : Form1 N n × Form1 N n => (p.1, 0))
      (analyticAt_fst.prod analyticAt_const)
  have h3 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (((trans (W2 p.1 0) y h x)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) p₀ := by
    have e : (fun p : Form1 N n × Form1 N n => (((trans (W2 p.1 0) y h x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) = fun p => Ring.inverse ((trans (W2 p.1 0) y h x :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
      funext p; rw [Ring.inverse_unit]
    rw [e]
    exact AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => ((trans (W2 p.1 0) y h x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (analyticAt_inverse _) h2
  have hq := tFun_quot_near y h x p₀.1 p₀.2 hs
  have hm : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
      (((trans (W2 p.1 p.2) y h x * (trans (W2 p.1 0) y h x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
        Matrix (Fin N) (Fin N) ℂ)) p₀ := by
    simp only [Units.val_mul]; exact h1.mul h3
  exact ((analyticOnNhd_LogM _ (by simp only [Set.mem_setOf_eq]; linarith)).comp hm).fun_const_smul

/-- At `A' = 0` the linear part is `B̄(y, x)` (`Btil_oneC`). -/
lemma tFun_linear_one (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) :
    fderiv ℂ (fun B => tFun y h x (0 : Form1 N n) B) 0 = Btil (oneC (N := N)) y h x := by
  have e : (fun B => tFun y h x (0 : Form1 N n) B) = fun B => (1 / Complex.I : ℂ) •
      LogM (((RelativeAverage.trans (moveC (oneC (N := N)) B) y h x *
        (RelativeAverage.trans (oneC (N := N)) y h x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) := by
    funext B
    simp only [tFun, W2, moveC_zero]
  rw [e]
  rfl

/-- **`B̃` at `e^{iA'}`**: `‖B̃(e^{iA'})(y, x)B − B̃(id)(y, x)B‖ ≤ 8(2^{15}h)²‖A'‖‖B‖` for `h ≥ 1` and
`‖A'‖ ≤ (2^{17}h)⁻¹`. -/
theorem tFun_lipschitz (y : Site n) (h : ℕ) (hh : 1 ≤ h) (x : BlockPaths.Pts h) (A' : Form1 N n)
    (hA' : ‖A'‖ ≤ 1 / (2 ^ 17 * h)) (B : Form1 N n) :
    ‖fderiv ℂ (fun B' => tFun y h x A' B') 0 B - Btil (oneC (N := N)) y h x B‖ ≤
      8 * (2 ^ 15 * h) ^ 2 * ‖A'‖ * ‖B‖ := by
  have hl : (0 : ℝ) < h := by exact_mod_cast hh
  set r : ℝ := 1 / (2 ^ 15 * h) with hr
  have hr0 : 0 < r := by positivity
  set g : Form1 N n × Form1 N n → Matrix (Fin N) (Fin N) ℂ := fun p => tFun y h x p.1 p.2 with hg
  have hsmall (p : Form1 N n × Form1 N n) (hp : p ∈ ball (0 : Form1 N n × Form1 N n) r) :
      4 * (h : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ 1 / 4096 := by
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hp
    have h1 : ‖p.1‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
    have h2 : ‖p.2‖ < r := lt_of_le_of_lt (le_max_right _ _) hp
    have e : 4 * (h : ℝ) * (r + r) = 1 / 4096 := by rw [hr]; field_simp; ring
    calc 4 * (h : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ 4 * h * (r + r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 4096 := e
  have hga : AnalyticOnNhd ℂ g (ball 0 r) := fun p hp => tFun_analyticAt y h x p (hsmall p hp)
  have hgb : ∀ p ∈ ball (0 : Form1 N n × Form1 N n) r, ‖g p‖ ≤ 1 / 2 := fun p hp =>
    tFun_bound y h x p.1 p.2 (hsmall p hp)
  have ha : ‖A'‖ ≤ r / 4 := by
    rw [hr]; calc ‖A'‖ ≤ 1 / (2 ^ 17 * h) := hA'
      _ = 1 / (2 ^ 15 * h) / 4 := by field_simp; ring
  have hlin := UnitPerturb.linPart_lipschitz g hr0 hga hgb ha B
  have e2 : Btil (oneC (N := N)) y h x B = fderiv ℂ (fun y' => g (0, y')) 0 B := by
    rw [← tFun_linear_one y h x]
  rw [e2]
  refine hlin.trans (le_of_eq ?_)
  rw [hr]
  field_simp
  ring

/-! ### (5b), (5c): the transports at the background, by the gauge of a block -/

/-- `(1/i)log(𝐔_B(y, x)𝐔(y, x)⁻¹)`, whose linear part at `0` is `B̃(y, x)` (`Btil`). -/
def bFun (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) (B : Form1 N n) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / Complex.I : ℂ) • LogM (((RelativeAverage.trans (moveC V B) y h x * (RelativeAverage.trans V y h x)⁻¹ :
    (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)

lemma holG_W2_near' (y : Site n) (h : ℕ) (x : Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 8192) (Γ : Ords (offP h x)) :
    ‖((holG (W2 A' B) y h x Γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 8000 := by
  unfold holG
  refine (W2_hol_sub_one A' B _).trans ?_
  have hl := length_stair_le y h x Γ
  have hs0 : 0 ≤ ‖A'‖ + ‖B‖ := by positivity
  have h1 : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 8192 :=
    (mul_le_mul_of_nonneg_right hl hs0).trans hs
  have h0 : 0 ≤ ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * (‖A'‖ + ‖B‖) := by positivity
  have := exp_small_bound h0 (by linarith)
  nlinarith

lemma expsG_W2_le' (y : Site n) (h : ℕ) (x : Pts h) (A' B : Form1 N n)
    (hs : 4 * h * (‖A'‖ + ‖B‖) ≤ 1 / 8192) (i : Fin (nG h x)) :
    ‖expsG (W2 A' B) y h x i‖ ≤ 1 / 1024 := by
  unfold expsG
  have hq := quot_sub_one_le (by norm_num) (holG_W2_near' y h x A' B hs (enumG h x i))
    (holG_W2_near' y h x A' B hs (firstG h x))
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  refine (RegularAverages.norm_LogM_le (hq.trans (by norm_num))).trans ?_
  have : 2 * (1 / 8000 : ℝ) / (1 - 1 / 8000) = 2 / 7999 := by norm_num
  rw [this] at hq
  linarith

lemma Btil_eq_fderiv_bFun (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) :
    Btil V y h x = fderiv ℂ (bFun V y h x) 0 := rfl

lemma expsG_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hVV : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) → V μ z = V' μ z) (x : Pts h) :
    expsG V y h x = expsG V' y h x := by
  have hhol : ∀ Γ, holG V y h x Γ = holG V' y h x Γ := fun Γ =>
    StraightExtension.hol_congr_of _ fun t ht => by
      have hnd : (ordG h x Γ).Nodup := (ordG_perm h x Γ).nodup_iff.2 (by decide)
      obtain ⟨h1, h2⟩ := stair_in_block hn (offP_inM h x) _ hnd t ht
      exact val_eq_of_pos hVV t h1 h2
  funext i; simp only [expsG, hhol]

/-- **Covariance and locality of the transports**: if `V^u = e^{iA}` on the bonds of the block `B(y)` and `u` is
unitary, then `tFun(A, Ad_uB) = Ad_{u(y)} bFun_V(B)` for `4h(‖A‖ + ‖B‖) ≤ 1/4096`. -/
theorem tFun_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (y : Site n) (x : Pts h) (A : Form1 N n)
    (hVA : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) →
      V.gauge u μ z = moveC (oneC (N := N)) A μ z)
    (B : Form1 N n) (hs : 4 * h * (‖A‖ + ‖B‖) ≤ 1 / 8192) :
    tFun y h x A (AdF u B) = Ad (u y) (bFun V y h x B) := by
  have hnB : ‖AdF u B‖ = ‖B‖ := norm_AdF_unitary hu B
  have hloc (B' : Form1 N n) : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) →
      W2 A B' μ z = moveC (V.gauge u) B' μ z := by
    intro μ z h1 h2
    simp only [W2, moveC, hVA μ z h1 h2]
  have hAd (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (u y) X‖ ≤ 2 * ‖X‖ := by
    rw [SupportCont.opNorm_Ad_unitary (hu y)]; linarith [norm_nonneg X]
  -- the transports of `𝐔_B` and of `𝐔` at `V^u`
  have htr (B' : Form1 N n) (hs' : 4 * h * (‖A‖ + ‖B'‖) ≤ 1 / 8192) :
      RelativeAverage.trans (W2 A (AdF u B')) y h x =
        u y * RelativeAverage.trans (moveC V B') y h x * (u (ofs y (offP h x)))⁻¹ := by
    have hs'' : 4 * h * (‖A‖ + ‖AdF u B'‖) ≤ 1 / 8192 := by rw [norm_AdF_unitary hu]; exact hs'
    rw [trans_local hn (hloc (AdF u B')) x, moveC_gauge]
    refine trans_gauge (moveC V B') u y h x hAd fun i => ?_
    have he := expsG_gauge (moveC V B') u y h x
    rw [← moveC_gauge, ← expsG_local hn (hloc (AdF u B')) x] at he
    have hb := expsG_W2_le' y h x A (AdF u B') hs'' i
    rw [he, SupportCont.opNorm_Ad_unitary (hu y)] at hb
    exact hb
  have hs0 : 4 * h * (‖A‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 8192 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (by positivity)).trans hs
  have h1 := htr B hs
  have h0 := htr 0 hs0
  have hAd0 : AdF u (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
  rw [hAd0, moveC_zero] at h0
  unfold tFun bFun
  rw [h1, h0]
  have e : ((u y * RelativeAverage.trans (moveC V B) y h x * (u (ofs y (offP h x)))⁻¹ *
      (u y * RelativeAverage.trans V y h x * (u (ofs y (offP h x)))⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) =
      Ad (u y) (((RelativeAverage.trans (moveC V B) y h x * (RelativeAverage.trans V y h x)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) := by
    have eU : (u y * RelativeAverage.trans (moveC V B) y h x * (u (ofs y (offP h x)))⁻¹ *
        (u y * RelativeAverage.trans V y h x * (u (ofs y (offP h x)))⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        u y * (RelativeAverage.trans (moveC V B) y h x * (RelativeAverage.trans V y h x)⁻¹) * (u y)⁻¹ := by
      group
    rw [eU]
    simp only [Ad, Units.val_mul]
  rw [e, LogM_conj, Ad_smul]

/-- **`B̃` at the background by the gauge of a block**: `B̃_V(y, x)B = Ad_{u(y)}⁻¹ D_B tFun(A; 0)(Ad_uB)`. -/
theorem Btil_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (y : Site n) (x : Pts h) (A : Form1 N n)
    (hVA : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) →
      V.gauge u μ z = moveC (oneC (N := N)) A μ z)
    (hA : 4 * h * ‖A‖ < 1 / 8192) (B : Form1 N n) :
    Btil V y h x B = Ad (u y)⁻¹ (fderiv ℂ (fun B' => tFun y h x A B') 0 (AdF u B)) := by
  -- `bFun = Ad_{u(y)}⁻¹ ∘ tFun(A, ·) ∘ Ad_u` near `0`
  have hev : bFun V y h x =ᶠ[nhds 0] fun B' => AdL (u y)⁻¹ (tFun y h x A (AdFL u B')) := by
    have hpos : 0 < (1 / 8192 - 4 * h * ‖A‖) / (4 * h + 1) := by
      have : 0 < 1 / 8192 - 4 * (h : ℝ) * ‖A‖ := by linarith
      positivity
    filter_upwards [Metric.ball_mem_nhds (0 : Form1 N n) hpos] with B' hB'
    rw [mem_ball, dist_zero_right] at hB'
    have hs : 4 * h * (‖A‖ + ‖B'‖) ≤ 1 / 8192 := by
      have h4 : 4 * (h : ℝ) * ‖B'‖ ≤ (4 * h + 1) * ‖B'‖ := by nlinarith [norm_nonneg B']
      have h5 : (4 * (h : ℝ) + 1) * ‖B'‖ ≤ 1 / 8192 - 4 * h * ‖A‖ := by
        rw [lt_div_iff₀ (by positivity)] at hB'; linarith
      nlinarith
    simp only [AdL_apply, AdFL_apply, tFun_gauge hn V u hu y x A hVA B' hs, Ad_inv_Ad]
  have hdiff : DifferentiableAt ℂ (fun B' => tFun y h x A B') (AdFL u 0) := by
    rw [map_zero]
    have hs : 4 * (h : ℝ) * (‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 4096 := by simp; linarith
    exact ((tFun_analyticAt y h x (A, 0) hs).comp (f := fun B' : Form1 N n => (A, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  rw [Btil_eq_fderiv_bFun, hev.fderiv_eq]
  have hc := ((AdL (u y)⁻¹).hasFDerivAt.comp (0 : Form1 N n)
    (hdiff.hasFDerivAt.comp (0 : Form1 N n) (AdFL u).hasFDerivAt))
  rw [show (fun B' => (AdL (u y)⁻¹) (tFun y h x A ((AdFL u) B'))) =
      ⇑(AdL (u y)⁻¹) ∘ (fun B' => tFun y h x A B') ∘ ⇑(AdFL u) from rfl, hc.fderiv]
  have hz : AdF u (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
  simp [AdFL_apply, hz]

/-! ### The circulations at the background -/

/-- `(1/i)log(𝐔_B(∂p)𝐔(∂p)⁻¹)`, whose linear part at `0` is the circulation `∂_𝐔B(p)`. -/
def pFun (V : Config N n) (μ ν : Fin 4) (z : Site n) (B : Form1 N n) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / Complex.I : ℂ) • LogM (((plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    Matrix (Fin N) (Fin N) ℂ)

/-- **The circulation `∂_𝐔B(p_{μν}(z))`**, the part of the first order of `(1/i)log(𝐔_B(∂p)𝐔(∂p)⁻¹)`. -/
def circV (V : Config N n) (μ ν : Fin 4) (z : Site n) : Form1 N n →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  fderiv ℂ (pFun V μ ν z) 0

/-- The ends of the bonds of a plaquette are its corners. -/
lemma plaqPath_ends {μ ν : Fin 4} {z : Site n} {P : Site n → Prop} (hz : P z) (h1 : P (z + unit n μ))
    (h2 : P (z + unit n ν)) (h3 : P (z + unit n μ + unit n ν)) :
    ∀ t ∈ plaqPath μ ν z, P t.site ∧ P t.plus := by
  intro t ht
  simp only [plaqPath, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨hz, h1⟩
  · exact ⟨h1, h3⟩
  · refine ⟨h3, ?_⟩
    simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte]
    rwa [show z + unit n μ + unit n ν - unit n μ = z + unit n ν by abel]
  · refine ⟨h2, ?_⟩
    simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte]
    rwa [add_sub_cancel_right]

/-- **Covariance and locality of the circulations**: if `V^u = e^{iA}` on the bonds between the corners of
`p_{μν}(z)` and `u` is unitary at `z`, then `hFun_{∂p}(A, Ad_uB) = Ad_{u(z)} pFun_V(B)`. -/
theorem pFun_gauge (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (μ ν : Fin 4) (z : Site n)
    (A : Form1 N n) {P : Site n → Prop} (hz : P z) (h1 : P (z + unit n μ)) (h2 : P (z + unit n ν))
    (h3 : P (z + unit n μ + unit n ν))
    (hVA : ∀ ρ w, P w → P (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w) (B : Form1 N n) :
    hFun (plaqPath μ ν z) A (AdF u B) = Ad (u z) (pFun V μ ν z B) := by
  have hloc (B' : Form1 N n) : (W2 A B').hol (plaqPath μ ν z) = (moveC (V.gauge u) B').hol (plaqPath μ ν z) := by
    refine StraightExtension.hol_congr_of _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := plaqPath_ends hz h1 h2 h3 t ht
    refine val_eq_of_pos (S := P) (fun ρ w hw hw' => ?_) t ht1 ht2
    simp only [W2, moveC, hVA ρ w hw hw']
  have hAd0 : AdF u (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
  have e1 := hloc (AdF u B)
  have e0 := hloc 0
  rw [moveC_gauge] at e1
  rw [moveC_zero] at e0
  unfold hFun pFun
  have ep : ∀ W : Config N n, (W.gauge u).hol (plaqPath μ ν z) = u z * plaq W μ ν z * (u z)⁻¹ := fun W =>
    plaq_gauge W u μ ν z
  rw [e1, show W2 A 0 = W2 A (AdF u 0) by rw [hAd0], hloc (AdF u 0), hAd0, moveC_zero, ep, ep]
  have eU : (u z * plaq (moveC V B) μ ν z * (u z)⁻¹ * (u z * plaq V μ ν z * (u z)⁻¹)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) = u z * (plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹) * (u z)⁻¹ := by group
  rw [eU, show ((u z * (plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹) * (u z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = Ad (u z) (((plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) by simp only [Ad, Units.val_mul],
    LogM_conj, Ad_smul]

/-- **The circulation at the background**: `∂_VB(p) = Ad_{u(z)}⁻¹ D_B hFun_{∂p}(A; 0)(Ad_uB)` for `‖A‖ ≤ 1/64`. -/
theorem circV_gauge (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (μ ν : Fin 4) (z : Site n)
    (A : Form1 N n) {P : Site n → Prop} (hz : P z) (h1 : P (z + unit n μ)) (h2 : P (z + unit n ν))
    (h3 : P (z + unit n μ + unit n ν))
    (hVA : ∀ ρ w, P w → P (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w)
    (hA : ‖A‖ ≤ 1 / 64) (B : Form1 N n) :
    circV V μ ν z B = Ad (u z)⁻¹ (fderiv ℂ (fun B' => hFun (plaqPath μ ν z) A B') 0 (AdF u B)) := by
  have hev : pFun V μ ν z = fun B' => AdL (u z)⁻¹ (hFun (plaqPath μ ν z) A (AdFL u B')) := by
    funext B'
    simp only [AdL_apply, AdFL_apply, pFun_gauge V u μ ν z A hz h1 h2 h3 hVA B', Ad_inv_Ad]
  have hdiff : DifferentiableAt ℂ (fun B' => hFun (plaqPath μ ν z) A B') (AdFL u 0) := by
    rw [map_zero]
    have hs : ((plaqPath μ ν z).length : ℝ) * (‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 16 := by
      simp only [plaqPath, List.length_cons, List.length_nil, norm_zero, add_zero]; push_cast; linarith
    exact ((hFun_analyticAt (plaqPath μ ν z) (A, 0) hs).comp (f := fun B' : Form1 N n => (A, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  unfold circV
  rw [hev]
  have hc := ((AdL (u z)⁻¹).hasFDerivAt.comp (0 : Form1 N n)
    (hdiff.hasFDerivAt.comp (0 : Form1 N n) (AdFL u).hasFDerivAt))
  rw [show (fun B' => (AdL (u z)⁻¹) (hFun (plaqPath μ ν z) A ((AdFL u) B'))) =
      ⇑(AdL (u z)⁻¹) ∘ (fun B' => hFun (plaqPath μ ν z) A B') ∘ ⇑(AdFL u) from rfl, hc.fderiv]
  have hz0 : AdF u (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
  simp [AdFL_apply, hz0]

/-! ### `L·Q̃` at the background -/

/-- **Covariance and locality of `unitLog`**: if `V^u = e^{iA}` on the bonds of `B¹(c)`, then
`G(A, Ad_uB) = Ad_{u(y)} unitLog_V(B)`. -/
theorem unitLog_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (y : Site n) (μ : Fin 4) (A : Form1 N n)
    (hVA : ∀ ν z, BondBc y h μ ν z → V.gauge u ν z = moveC (oneC (N := N)) A ν z) (B : Form1 N n) :
    Gfun y μ h A (AdF u B) = Ad (u y) (unitLog V B y μ h) := by
  unfold Gfun
  rw [← unitLog_local hn hVA (AdF u B)]
  unfold unitLog
  rw [moveC_gauge, avgM_gauge, avgM_gauge]
  have eU : (u y * avgM (moveC V B) y μ h * (u (cPlus y μ h))⁻¹ *
      (u y * avgM V y μ h * (u (cPlus y μ h))⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      u y * (avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹) * (u y)⁻¹ := by group
  rw [eU, show ((u y * (avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹) * (u y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = Ad (u y) (((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) by simp only [Ad, Units.val_mul],
    LogM_conj, Ad_smul]

/-- **`L·Q̃` at the background**: `L·Q̃_V B = Ad_{u(y)}⁻¹(L·Q̃(e^{iA})(Ad_uB))` for `‖A‖ ≤ (512L)⁻¹`. -/
theorem LQt_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (y : Site n) (μ : Fin 4) (A : Form1 N n)
    (hVA : ∀ ν z, BondBc y h μ ν z → V.gauge u ν z = moveC (oneC (N := N)) A ν z)
    (hA : ‖A‖ ≤ 1 / (512 * Lr h)) (B : Form1 N n) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B =
      Ad (u y)⁻¹ (((2 * h + 1 : ℕ) : ℂ) • Qt (moveC (oneC (N := N)) A) y μ h (AdF u B)) := by
  have hev : (fun B' => unitLog V B' y μ h) = fun B' => AdL (u y)⁻¹ (Gfun y μ h A (AdFL u B')) := by
    funext B'
    simp only [AdL_apply, AdFL_apply, unitLog_gauge hn V u y μ A hVA B', Ad_inv_Ad]
  have hL := Lr_pos h
  have hdiff : DifferentiableAt ℂ (fun B' => Gfun y μ h A B') (AdFL u 0) := by
    rw [map_zero]
    have hs : ((2 * h + 1 : ℕ) : ℝ) * (‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 128 := by
      simp only [norm_zero, add_zero]
      calc Lr h * ‖A‖ ≤ Lr h * (1 / (512 * Lr h)) := mul_le_mul_of_nonneg_left hA hL.le
        _ ≤ 1 / 128 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ((Gfun_analyticAt y μ (A, 0) hs).comp (f := fun B' : Form1 N n => (A, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  rw [← ContinuousLinearMap.smul_apply, LQt_eq', hev, ← ContinuousLinearMap.smul_apply, LQt_eq']
  have hc := ((AdL (u y)⁻¹).hasFDerivAt.comp (0 : Form1 N n)
    (hdiff.hasFDerivAt.comp (0 : Form1 N n) (AdFL u).hasFDerivAt))
  rw [show (fun B' => (AdL (u y)⁻¹) (Gfun y μ h A ((AdFL u) B'))) =
      ⇑(AdL (u y)⁻¹) ∘ (fun B' => Gfun y μ h A B') ∘ ⇑(AdFL u) from rfl, hc.fderiv]
  have hz0 : AdF u (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
  simp only [ContinuousLinearMap.comp_apply, AdFL_apply, AdL_apply, map_zero, hz0]
  rfl

end RetainedUnit
end CoreLean
