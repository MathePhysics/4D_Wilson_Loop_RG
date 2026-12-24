module

public import CoreLean.RetainedUnitBondTrivial

@[expose] public section

/-!
# A bounded holomorphic function of the field and of the fluctuation

The step "A bounded holomorphic function" of the proof of `lem:unit-average-bond` of BALABAN_CORE.tex
(`caba3218c234`). For forms `A'` and `B` with `L(‖A'‖ + ‖B‖) ≤ 1/128` the configuration `e^{iB}e^{iA'}`
(`W2 A' B`) has its values on the paths of the average of `c` close to `id`: a path of `ℓ` bonds has
`‖W(γ) - id‖ ≤ e^{ℓ(‖A'‖ + ‖B‖)} - 1` (`W2_hol_sub_one`, by writing the value as a product of `2ℓ` exponentials), the
loops have at most `6L` bonds and `[c]` has `L`, and so `‖M(e^{iB}e^{iA'})(c) - id‖ ≤ 1/14` (`avgM_W2_sub_one`).
Hence for `‖A'‖, ‖B‖ < r₀ ≤ (256L)⁻¹` the matrix `M(e^{iB}e^{iA'})(c)M(e^{iA'})(c)⁻¹` lies within `1/4` of `id`, and
`G(A', B) = (1/i) log` of it is defined, of a norm of at most `1`, and holomorphic in `(A', B)` (`Gfun_bound`,
`Gfun_analytic`). The core writes `e^{iB}e^{iA'} = e^{iΨ(B, A')}` with `lem:product` to reach the same bounds; the
product of the two exponentials is estimated here directly.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- The configuration `e^{iB}e^{iA'}`. -/
abbrev W2 (A' B : Form1 N n) : Config N n := moveC (moveC (oneC (N := N)) A') B

/-- The function `G(A', B) = (1/i) log(M(e^{iB}e^{iA'})(c) M(e^{iA'})(c)⁻¹)` of the proof. -/
def Gfun (y : Site n) (μ : Fin 4) (h : ℕ) (A' B : Form1 N n) : Mat := unitLog (moveC (oneC (N := N)) A') B y μ h

/-- The exponents of the value of `e^{iB}e^{iA'}` along a path. -/
def expList (A' B : Form1 N n) (γ : List (Bond n)) : List Mat :=
  γ.flatMap fun t => if t.pos then [Complex.I • B t.dir t.site, Complex.I • A' t.dir t.site]
    else [-(Complex.I • A' t.dir (t.site - unit n t.dir)), -(Complex.I • B t.dir (t.site - unit n t.dir))]

lemma W2_val_mat (A' B : Form1 N n) (t : Bond n) :
    (((W2 A' B).val t : GLN) : Mat) = ((expList A' B [t]).map exp).prod := by
  obtain ⟨z, ρ, s⟩ := t
  cases s
  · simp only [W2, Config.val, moveC, oneC, Bool.false_eq_true, ↓reduceIte, mul_one, _root_.mul_inv_rev,
      Units.val_mul, expU_inv, expU_val, expList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  · simp only [W2, Config.val, moveC, oneC, ↓reduceIte, mul_one, Units.val_mul, expU_val, expList,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]

lemma W2_hol (A' B : Form1 N n) : ∀ γ : List (Bond n),
    (((W2 A' B).hol γ : GLN) : Mat) = ((expList A' B γ).map exp).prod
  | [] => by simp [expList, Config.hol]
  | t :: γ => by
    rw [hol_cons, Units.val_mul, W2_val_mat, W2_hol A' B γ]
    simp only [expList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.prod_append]

lemma expList_norm (A' B : Form1 N n) : ∀ γ : List (Bond n),
    ((expList A' B γ).map norm).sum ≤ γ.length * (‖A'‖ + ‖B‖)
  | [] => by simp [expList]
  | t :: γ => by
    have ih := expList_norm A' B γ
    have hA : ∀ ρ z, ‖A' ρ z‖ ≤ ‖A'‖ := fun ρ z => (norm_le_pi_norm (A' ρ) z).trans (norm_le_pi_norm A' ρ)
    have hB : ∀ ρ z, ‖B ρ z‖ ≤ ‖B‖ := fun ρ z => (norm_le_pi_norm (B ρ) z).trans (norm_le_pi_norm B ρ)
    have e : expList A' B (t :: γ) = expList A' B [t] ++ expList A' B γ := by
      simp [expList, List.flatMap_cons]
    rw [e, List.map_append, List.sum_append, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    refine add_le_add ?_ ih
    obtain ⟨z, ρ, s⟩ := t
    cases s <;> simp only [expList, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg,
      norm_smul, Complex.norm_I, one_mul]
    · linarith [hA ρ (z - unit n ρ), hB ρ (z - unit n ρ)]
    · linarith [hA ρ z, hB ρ z]

/-- `‖(e^{iB}e^{iA'})(γ) - id‖ ≤ e^{ℓ(‖A'‖ + ‖B‖)} - 1` for a path of `ℓ` bonds. -/
lemma W2_hol_sub_one (A' B : Form1 N n) (γ : List (Bond n)) :
    ‖(((W2 A' B).hol γ : GLN) : Mat) - 1‖ ≤ Real.exp (γ.length * (‖A'‖ + ‖B‖)) - 1 := by
  rw [W2_hol]
  obtain ⟨h1, -⟩ := prod_exp_bound (expList A' B γ)
  set T := ((expList A' B γ).map norm).sum
  have hS : ‖(expList A' B γ).sum‖ ≤ T := norm_list_sum_le' _
  have hT := expList_norm A' B γ
  have e : ((expList A' B γ).map exp).prod - 1 =
      (((expList A' B γ).map exp).prod - 1 - (expList A' B γ).sum) + (expList A' B γ).sum := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := Real.exp_le_exp.2 hT
  linarith

/-- `(A', B) ↦ (e^{iB}e^{iA'})(γ)` is holomorphic. -/
lemma analyticAt_W2_hol (γ : List (Bond n)) (p₀ : Form1 N n × Form1 N n) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (((W2 p.1 p.2).hol γ : GLN) : Mat)) p₀ := by
  have hev : ∀ (F : Form1 N n × Form1 N n →L[ℂ] Form1 N n) (ρ : Fin 4) (z : Site n),
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Complex.I • F p ρ z) p₀ := fun F ρ z =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) ρ).comp F)).analyticAt
        p₀).const_smul (c := Complex.I)
  have hA := hev (ContinuousLinearMap.fst ℂ _ _)
  have hB := hev (ContinuousLinearMap.snd ℂ _ _)
  induction γ with
  | nil => simp only [Config.hol, List.map_nil, List.prod_nil, Units.val_one]; exact analyticAt_const
  | cons t γ ih =>
    have e : (fun p : Form1 N n × Form1 N n => (((W2 p.1 p.2).hol (t :: γ) : GLN) : Mat)) =
        fun p => (((W2 p.1 p.2).val t : GLN) : Mat) * (((W2 p.1 p.2).hol γ : GLN) : Mat) := by
      funext p; rw [hol_cons, Units.val_mul]
    rw [e]
    refine AnalyticAt.mul ?_ ih
    simp only [W2_val_mat]
    obtain ⟨z, ρ, s⟩ := t
    cases s
    · simp only [expList, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact ((exp_analytic _).comp (hA _ _).neg).mul ((exp_analytic _).comp (hB _ _).neg)
    · simp only [expList, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact ((exp_analytic _).comp (hB _ _)).mul ((exp_analytic _).comp (hA _ _))

/-! ### The average of `e^{iB}e^{iA'}` -/

lemma exp_small_bound {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : Real.exp x - 1 ≤ x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  linarith [le_abs_self (Real.exp x - 1 - x)]

lemma sum_wt_eq_one (h : ℕ) :
    ∑ x : Pts h, ∑ _Γ : Ords (offP h x), ∑ _Γ' : Ords (offP h x),
      ‖Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x)) x‖ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Average.wt]
  have hc : ∀ x : Pts h, (0 : ℝ) < Fintype.card (Ords (offP h x)) := fun x =>
    Nat.cast_pos.2 (card_ords_pos _)
  have e : ∀ x : Pts h, (Fintype.card (Ords (offP h x)) : ℝ) * ((Fintype.card (Ords (offP h x)) : ℝ) *
      ‖(((Fintype.card (Pts h) : ℂ) * (Fintype.card (Ords (offP h x)) : ℂ) *
        (Fintype.card (Ords (offP h x)) : ℂ))⁻¹)‖) = ((Fintype.card (Pts h) : ℝ))⁻¹ := fun x => by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have := hc x
    field_simp
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (Pts h) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

variable {h : ℕ}

/-- **`‖M(e^{iB}e^{iA'})(c) - id‖ ≤ 1/14`** for `L(‖A'‖ + ‖B‖) ≤ 1/128`. -/
theorem avgM_W2_sub_one (y : Site n) (μ : Fin 4) (A' B : Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) :
    ‖((avgM (W2 A' B) y μ h : GLN) : Mat) - 1‖ ≤ 1 / 14 := by
  set s := ‖A'‖ + ‖B‖
  have hs0 : 0 ≤ s := by positivity
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL1 : (1 : ℝ) ≤ Lr := by simp only [Lr]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  -- the loops
  have hloop : ∀ x Γ Γ', ‖(((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 6 / 128 + (6 / 128) ^ 2 := by
    intro x Γ Γ'
    have hlen := length_lpath (n := n) y μ (offP h) (ordG h) (offP_inM h) (ordG_perm h) x Γ Γ'
    have hl : ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
        Γ').length : ℝ) * s ≤ 6 / 128 := by
      have : ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
          Γ').length : ℝ) ≤ 6 * Lr := by simp only [Lr]; exact_mod_cast hlen
      nlinarith
    refine (W2_hol_sub_one A' B _).trans ?_
    have h0 : 0 ≤ ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
        Γ').length : ℝ) * s := by positivity
    have := exp_small_bound h0 (by linarith)
    nlinarith
  -- the logarithms of the loops and the exponent
  have hlog : ∀ x Γ Γ', ‖LogM ((((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat))‖ ≤ 1 / 18 := by
    intro x Γ Γ'
    have h1 := hloop x Γ Γ'
    have h2 := norm_LogM_sub_le (W := (((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat)) (by norm_num at h1 ⊢; linarith)
    have h3 := le_trans (norm_sub_norm_le _ _) h2
    have h4 : ‖(((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
        (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ^ 2 ≤ (6 / 128 + (6 / 128) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    norm_num at h1 h3 h4 ⊢
    linarith
  have hβ : ‖betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1) (offP h) (ordG h)‖ ≤
      1 / 18 := by
    unfold betaLog
    refine (norm_sum_le _ _).trans ?_
    have hw := sum_wt_eq_one h
    calc ∑ x : Pts h, ‖∑ Γ, ∑ Γ', Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x))
            x • ((1 / Complex.I : ℂ) • LogM ((((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
              y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat)))‖
        ≤ ∑ x : Pts h, ∑ Γ : Ords (offP h x), ∑ Γ' : Ords (offP h x),
            ‖Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x)) x‖ * (1 / 18) := by
          refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ' _ => ?_))
          rw [norm_smul, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
          exact mul_le_mul_of_nonneg_left (hlog x Γ Γ') (norm_nonneg _)
      _ = 1 / 18 := by simp only [← Finset.sum_mul, hw, one_mul]
  -- the straight path
  have hseg : ‖(((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1‖ ≤ 1 / 128 + (1 / 128) ^ 2 := by
    refine (W2_hol_sub_one A' B _).trans ?_
    rw [length_segZ, Int.natAbs_natCast]
    have h0 : 0 ≤ ((2 * h + 1 : ℕ) : ℝ) * s := by positivity
    have := exp_small_bound h0 (by linarith)
    have e : (((2 * h + 1 : ℕ) : ℕ) : ℝ) = Lr := rfl
    nlinarith
  -- the average
  have hE : ‖exp (Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1)
      (offP h) (ordG h)) - 1‖ ≤ 1 / 18 + (1 / 18) ^ 2 := by
    set X := Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1)
      (offP h) (ordG h)
    have hX : ‖X‖ ≤ 1 / 18 := by simp only [X, norm_smul, Complex.norm_I, one_mul]; exact hβ
    obtain ⟨h1, -⟩ := prod_exp_bound [X]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      add_zero] at h1
    have h2 := exp_small_bound (norm_nonneg X) (by linarith)
    have h3 : ‖exp X - 1‖ ≤ ‖exp X - 1 - X‖ + ‖X‖ := by
      have := norm_add_le (exp X - 1 - X) X; simpa using this
    have h4 : ‖X‖ ^ 2 ≤ (1 / 18) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    linarith
  have e : ((avgM (W2 A' B) y μ h : GLN) : Mat) - 1 =
      (exp (Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1) (offP h)
        (ordG h)) - 1) * (((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) +
      ((((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1) := by
    simp only [avgM, avgLogU, Units.val_mul, expU_val]; noncomm_ring
  rw [e]
  have hsegn : ‖(((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat)‖ ≤ 1 + (1 / 128 + (1 / 128) ^ 2) := by
    have := norm_add_le ((((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1) 1
    rw [sub_add_cancel] at this
    linarith [norm_one_mat_le (N := N)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) le_rfl).trans ?_
  have := mul_le_mul hE hsegn (norm_nonneg _) (by norm_num)
  norm_num at this hseg ⊢
  linarith

/-- For a unit `W` with `‖W - id‖ ≤ a < 1`, `‖W⁻¹‖ ≤ (1 - a)⁻¹`. -/
lemma norm_inv_le_of_near_one {W : GLN} {a : ℝ} (ha : a < 1) (hW : ‖(W : Mat) - 1‖ ≤ a) :
    ‖((W⁻¹ : GLN) : Mat)‖ ≤ (1 - a)⁻¹ := by
  have e : ((W⁻¹ : GLN) : Mat) = 1 - ((W⁻¹ : GLN) : Mat) * ((W : Mat) - 1) := by
    rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
  have h1 : ‖((W⁻¹ : GLN) : Mat)‖ ≤ 1 + ‖((W⁻¹ : GLN) : Mat)‖ * a := by
    conv_lhs => rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (norm_one_mat_le (N := N)) ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
  rw [show (1 - a)⁻¹ = 1 / (1 - a) from (one_div _).symm, le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg ((W⁻¹ : GLN) : Mat)]

/-- **The matrix under the logarithm**: for `L(‖A'‖ + ‖B‖) ≤ 1/128`,
`‖M(e^{iB}e^{iA'})(c)M(e^{iA'})(c)⁻¹ - id‖ ≤ 2/13 ≤ 1/4`. -/
theorem avgM_W2_quot (y : Site n) (μ : Fin 4) (A' B : Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) :
    ‖((avgM (W2 A' B) y μ h * (avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
  have hs' : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 128 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (by positivity)).trans hs
  have h1 := avgM_W2_sub_one y μ A' B hs
  have h2 := avgM_W2_sub_one y μ A' 0 hs'
  have h3 := norm_inv_le_of_near_one (by norm_num) h2
  set M := ((avgM (W2 A' B) y μ h : GLN) : Mat)
  set M' := ((avgM (W2 A' 0) y μ h : GLN) : Mat)
  have e : ((avgM (W2 A' B) y μ h * (avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) - 1 =
      ((M - 1) - (M' - 1)) * (((avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) := by
    rw [Units.val_mul, sub_sub_sub_cancel_right, sub_mul, ← Units.val_mul (avgM (W2 A' 0) y μ h), mul_inv_cancel,
      Units.val_one]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  have h4 : ‖(M - 1) - (M' - 1)‖ ≤ 1 / 14 + 1 / 14 := (norm_sub_le _ _).trans (add_le_add h1 h2)
  calc ‖(M - 1) - (M' - 1)‖ * ‖(((avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat)‖ ≤ (1 / 14 + 1 / 14) * (1 - 1 / 14)⁻¹ :=
        mul_le_mul h4 h3 (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 4 := by norm_num

/-- **`G` is bounded**: `‖G(A', B)‖ ≤ 1/2 ≤ 1` for `L(‖A'‖ + ‖B‖) ≤ 1/128`. -/
theorem Gfun_bound (y : Site n) (μ : Fin 4) (A' B : Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) : ‖Gfun y μ h A' B‖ ≤ 1 / 2 := by
  have hq := avgM_W2_quot y μ A' B hs
  simp only [Gfun, unitLog]
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  have e : moveC (moveC (oneC (N := N)) A') B = W2 A' B := rfl
  have e' : moveC (oneC (N := N)) A' = W2 A' 0 := by rw [W2, moveC_zero]
  rw [e, e']
  refine (norm_LogM_le (hq.trans (by norm_num))).trans ?_
  linarith

/-- `(A', B) ↦ M(e^{iB}e^{iA'})(c)` is holomorphic at the points with `L(‖A'‖ + ‖B‖) ≤ 1/128`. -/
theorem analyticAt_avgM_W2 (y : Site n) (μ : Fin 4) (p₀ : Form1 N n × Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖p₀.1‖ + ‖p₀.2‖) ≤ 1 / 128) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((avgM (W2 p.1 p.2) y μ h : GLN) : Mat)) p₀ := by
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hs0 : 0 ≤ ‖p₀.1‖ + ‖p₀.2‖ := by positivity
  have hloop : ∀ x Γ Γ', ‖(((W2 p₀.1 p₀.2).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 := by
    intro x Γ Γ'
    have hlen := length_lpath (n := n) y μ (offP h) (ordG h) (offP_inM h) (ordG_perm h) x Γ Γ'
    have hl : ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
        Γ').length : ℝ) * (‖p₀.1‖ + ‖p₀.2‖) ≤ 6 / 128 := by
      have : ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
          Γ').length : ℝ) ≤ 6 * Lr := by simp only [Lr]; exact_mod_cast hlen
      nlinarith
    refine (W2_hol_sub_one p₀.1 p₀.2 _).trans_lt ?_
    have h0 : 0 ≤ ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
        Γ').length : ℝ) * (‖p₀.1‖ + ‖p₀.2‖) := by positivity
    have := exp_small_bound h0 (by linarith)
    nlinarith
  have hβ : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => betaLog (ι := Pts h) (P := fun x => Ords (offP h x))
      (W2 p.1 p.2) y μ (2 * h + 1) (offP h) (ordG h)) p₀ := by
    unfold betaLog
    refine analyticAt_finsum' _ _ fun x _ => analyticAt_finsum' _ _ fun Γ _ =>
      analyticAt_finsum' _ _ fun Γ' _ => ?_
    have hL : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => LogM ((((W2 p.1 p.2).hol
        (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) :
          Mat))) p₀ :=
      (analyticOnNhd_LogM _ (by simpa using hloop x Γ Γ')).comp (analyticAt_W2_hol _ p₀)
    exact (hL.const_smul (c := (1 / Complex.I : ℂ))).const_smul (c := Average.wt _ _ x)
  have e : (fun p : Form1 N n × Form1 N n => ((avgM (W2 p.1 p.2) y μ h : GLN) : Mat)) =
      fun p => exp (Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 p.1 p.2) y μ (2 * h + 1)
        (offP h) (ordG h)) * (((W2 p.1 p.2).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) := by
    funext p; simp [avgM, avgLogU, Units.val_mul, expU_val]
  rw [e]
  exact ((exp_analytic _).comp (hβ.const_smul (c := Complex.I))).mul (analyticAt_W2_hol _ p₀)

/-- **`G` is holomorphic** in `(A', B)` at the points with `L(‖A'‖ + ‖B‖) ≤ 1/128`. -/
theorem Gfun_analyticAt (y : Site n) (μ : Fin 4) (p₀ : Form1 N n × Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖p₀.1‖ + ‖p₀.2‖) ≤ 1 / 128) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Gfun y μ h p.1 p.2) p₀ := by
  have hs' : ((2 * h + 1 : ℕ) : ℝ) * (‖p₀.1‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 128 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p₀.2]) (by positivity)).trans hs
  have h1 := analyticAt_avgM_W2 y μ p₀ hs
  have h2 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((avgM (W2 p.1 0) y μ h : GLN) : Mat)) p₀ :=
    (analyticAt_avgM_W2 (h := h) y μ (p₀.1, 0) hs').comp (f := fun p : Form1 N n × Form1 N n => (p.1, 0))
      (analyticAt_fst.prod analyticAt_const)
  have h3 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (((avgM (W2 p.1 0) y μ h)⁻¹ : GLN) : Mat)) p₀ := by
    have e : (fun p : Form1 N n × Form1 N n => (((avgM (W2 p.1 0) y μ h)⁻¹ : GLN) : Mat)) =
        fun p => Ring.inverse ((avgM (W2 p.1 0) y μ h : GLN) : Mat) := by
      funext p; rw [Ring.inverse_unit]
    rw [e]
    have hi : AnalyticAt ℂ (Ring.inverse : Mat → Mat) ((avgM (W2 p₀.1 0) y μ h : GLN) : Mat) :=
      analyticAt_inverse _
    exact AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => ((avgM (W2 p.1 0) y μ h : GLN) : Mat)) hi h2
  have hq := avgM_W2_quot y μ p₀.1 p₀.2 hs
  have h4 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
      LogM ((((avgM (W2 p.1 p.2) y μ h * (avgM (W2 p.1 0) y μ h)⁻¹ : GLN)) : Mat))) p₀ := by
    have hm : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
        (((avgM (W2 p.1 p.2) y μ h * (avgM (W2 p.1 0) y μ h)⁻¹ : GLN)) : Mat)) p₀ := by
      simp only [Units.val_mul]; exact h1.mul h3
    exact (analyticOnNhd_LogM _ (by simp only [Set.mem_setOf_eq]; linarith)).comp hm
  have e : (fun p : Form1 N n × Form1 N n => Gfun y μ h p.1 p.2) = fun p =>
      (1 / Complex.I : ℂ) • LogM ((((avgM (W2 p.1 p.2) y μ h * (avgM (W2 p.1 0) y μ h)⁻¹ : GLN)) : Mat)) := by
    funext p; simp only [Gfun, unitLog, W2, moveC_zero]
  rw [e]
  exact h4.fun_const_smul

end RetainedUnit
end CoreLean

end
