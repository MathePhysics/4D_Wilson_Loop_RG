module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import CoreLean.GridX0
public import CoreLean.StepActHolo

@[expose] public section

/-! # Steps A–C of the proof of `lem:activity-term`: the forms `Q(s)`, `B(s)` at a step

`Qs`: the matrix of the symmetric part of `Γ_0(s)` on the functions on `S_0`; `Bs`: that of `1_{S_0}Γ(s)1_{S_1}T(s)`. With
`ε = C₀e^{16κ}e^{-δ_IM/128}`, `K = C₀e^{16κ}`, `θ = C₀/(t₀ - 1)`, at a quadruple `q = q_1` for which `q_t` is admissible on
`W^-` for `|t| < t₀`:
* `Qs_formAt`: `Re Q(s) ≥ ¼γ_f` and `‖Im Q(s)‖ ≤ θ + ε` if `ε ≤ γ_f/8`;
* `Bs_norm`: `‖B(s)‖ ≤ C₀² + 3Kε`; `Bs_im`: `‖Im B(s)‖ ≤ 2C₀θ + 3Kε`. -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **Cauchy's estimate between `t = 1` and `t = -1`** for a matrix whose entries are holomorphic for `|t| < t₀`. -/
lemma cauchy_pm {f : ℂ → Matrix ι ι' ℂ} {t₀ C : ℝ} (ht : 1 < t₀)
    (hf : ∀ i k, ∀ t : ℂ, ‖t‖ < t₀ → AnalyticAt ℂ (fun t => f t i k) t) (hC : ∀ t : ℂ, ‖t‖ < t₀ → ‖f t‖ ≤ C) :
    ‖f 1 - f (-1)‖ ≤ 2 * (C / (t₀ - 1)) := by
  have hd : ∀ t : ℂ, ‖t‖ < t₀ → DifferentiableAt ℂ f t := fun t ht' => by
    have e : f = fun t => ∑ i, ∑ k, f t i k • Matrix.single i k (1 : ℂ) := by
      funext t
      conv_lhs => rw [Matrix.matrix_eq_sum_single (f t)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ =>
      ((hf i k t ht').differentiableAt).smul_const _
  have h1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv f z‖ ≤ C / (t₀ - 1) := fun z hz => by
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hin : ∀ ζ ∈ Metric.ball (0 : ℂ) (t₀ - 1), ‖z + ζ‖ < t₀ := fun ζ hζ => by
      have h2 : ‖ζ‖ < t₀ - 1 := by simpa using hζ
      linarith only [norm_add_le z ζ, h2, hz1]
    have h3 := CauchyBanach.norm_deriv_le_of_ball (g := fun ζ => f (z + ζ)) (ρ := t₀ - 1) (M := C)
      (by linarith only [ht])
      (fun ζ hζ => ((hd _ (hin ζ hζ)).comp ζ ((differentiableAt_const z).add differentiableAt_id)).differentiableWithinAt)
      fun ζ hζ => hC _ (hin ζ hζ)
    rwa [deriv_comp_const_add, add_zero] at h3
  have h2 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hd z (lt_of_le_of_lt (by simpa using hz) ht)) h1
    (show (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp) (show (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp)
  refine h2.trans (le_of_eq ?_)
  rw [show (1 : ℂ) - -1 = 2 by norm_num, Complex.norm_ofNat]; ring

lemma imM_add (M M' : Matrix ι ι' ℂ) : (M + M').map Complex.im = M.map Complex.im + M'.map Complex.im := by
  ext i j; simp

lemma norm_imM_add_le (M M' : Matrix ι ι' ℂ) :
    ‖((M + M').map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤
      ‖(M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ + ‖M'‖ := by
  have e : ((M + M').map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) =
      (M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) + (M'.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) := by
    ext i j; simp
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_imM_le M') _)

lemma conjM_mul {ι'' : Type*} [Fintype ι''] [DecidableEq ι''] (M : Matrix ι ι' ℂ) (M' : Matrix ι' ι'' ℂ) :
    conjM (M * M') = conjM M * conjM M' := Matrix.map_mul

lemma re_qf_ge (M : Matrix ι ι ℂ) (x : ι → ℝ) : -(‖M‖ * nsq x) ≤ (qf M x).re := by
  have h1 : ‖qf M x‖ ≤ ‖M‖ * nsq x := by
    have h2 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (cV x))
    have h3 : ‖(WithLp.toLp 2 (cV x) : EuclideanSpace ℂ ι)‖ ^ 2 = nsq x := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by
        show ‖((x i : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : qf M x = inner ℂ (WithLp.toLp 2 (cV x) : EuclideanSpace ℂ ι) (WithLp.toLp 2 (M *ᵥ cV x)) := by
      rw [EuclideanSpace.inner_toLp_toLp, qf, dotProduct_comm]
      congr 1
      exact funext fun i => (Complex.conj_ofReal (x i)).symm
    rw [h4]
    refine (norm_inner_le_norm _ _).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (WithLp.toLp 2 (cV x) : EuclideanSpace ℂ ι))
    refine h5.trans (le_of_eq ?_)
    rw [← h3]; ring
  have h6 := Complex.abs_re_le_norm (qf M x)
  linarith only [h1, h6, neg_abs_le (qf M x).re]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- An affine function of `t`, paired with a constant, is holomorphic. -/
lemma affine_pair {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (c : E) (a b : E') (t : ℂ) : AnalyticAt ℂ (fun t : ℂ => (c, a + (t / 2) • b)) t :=
  analyticAt_const.prod (analyticAt_const.add ((analyticAt_id.div_const).smul analyticAt_const))

omit [DecidableEq ι] in
lemma qf_add (M M' : Matrix ι ι ℂ) (x : ι → ℝ) : qf (M + M') x = qf M x + qf M' x := by
  rw [qf, qf, qf, Matrix.add_mulVec, dotProduct_add]

end ComplexGauss

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

/-! ### The parts without parameters -/

lemma cf_zero {Z : Finset (scaleGrid S n).Idx} {ω : RWalk A.hD F.RW}
    (h : cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω ≠ ∅) : A.cf Z (fun _ => 0) ω = 0 := by
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 h
  refine Finset.prod_eq_zero hc ?_
  unfold sTor
  split_ifs <;> rfl

section Split

variable {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
  {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM) (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ)
  {Φ : Quad (TT) N} (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ)

include A in
lemma zero_par : 2 ^ 17 * (0 : ℝ) ≤ F.δI * (S.L : ℝ) ^ S.mM := by
  rw [mul_zero]; exact mul_nonneg F.δI_pos.le (by positivity)

/-- `Γ(s) - Γ(0)`. -/
def farΓ (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  ∑' ι : ((A.JΓ Sb Z)ᶜ : Set (A.IΓ Sb)), A.cf Z s (A.ωΓ Sb ι.1) • A.KΓ Sb ι.1 Φ

/-- `T(s) - T(0)`. -/
def farT (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  ∑' ι : ((A.JT Sb Z)ᶜ : Set (A.IT Sb)), A.cf Z s (A.ωT Sb ι.1) • A.KT Sb ι.1 Φ

include hW hs0 hκ hκM hs hΦ in
theorem splitΓ (hSb : Sb ⊆ bStarO S n) :
    A.opΓ Sb Z s Φ = ∑' ι : A.JΓ Sb Z, A.KΓ Sb ι.1 Φ + A.farΓ Sb Z s Φ := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  exact coef_split A.hsep F.δI_pos hb (cf := fun ι => A.cf Z s (A.ωΓ Sb ι)) (fun ι y y' => A.cf_leΓ hκ hκM hs _ y y')
    (fun ι h => A.adm hW hs0 hΦ _ h) (A.JΓ Sb Z) fun ι hι => A.cf_one s hι

include hW hs0 hκ hκM hs hΦ in
theorem splitT (hSb : Sb ⊆ bStarO S n) :
    A.opT Sb Z s Φ = ∑' ι : A.JT Sb Z, A.KT Sb ι.1 Φ + A.farT Sb Z s Φ := by
  obtain ⟨b, hb⟩ := A.famT hSb
  exact coef_split A.hsep (by linarith only [F.δI_pos]) hb (cf := fun ι => A.cf Z s (A.ωT Sb ι))
    (fun ι y y' => A.cf_leT hκ hκM hs _ y y') (fun ι h => A.adm hW hs0 hΦ _ h) (A.JT Sb Z) fun ι hι => A.cf_one s hι

include hW hΦ in
theorem zeroΓ (hSb : Sb ⊆ bStarO S n) : A.opΓ Sb Z (fun _ => 0) Φ = ∑' ι : A.JΓ Sb Z, A.KΓ Sb ι.1 Φ := by
  rw [A.splitΓ hW (fun _ _ => rfl) le_rfl A.zero_par (fun _ _ => by rw [norm_zero]; exact (Real.exp_pos _).le) hΦ hSb]
  have h : A.farΓ Sb Z (fun _ => 0) Φ = 0 := by
    unfold farΓ
    rw [tsum_congr fun ι : ((A.JΓ Sb Z)ᶜ : Set (A.IΓ Sb)) => show _ = (0 : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat)) from
      (congrArg (fun a : ℂ => a • _) (A.cf_zero ι.2)).trans (zero_smul ℂ (A.KΓ Sb ι.1 Φ)), tsum_zero]
  rw [h, add_zero]

include hW hΦ in
theorem zeroT (hSb : Sb ⊆ bStarO S n) : A.opT Sb Z (fun _ => 0) Φ = ∑' ι : A.JT Sb Z, A.KT Sb ι.1 Φ := by
  rw [A.splitT hW (fun _ _ => rfl) le_rfl A.zero_par (fun _ _ => by rw [norm_zero]; exact (Real.exp_pos _).le) hΦ hSb]
  have h : A.farT Sb Z (fun _ => 0) Φ = 0 := by
    unfold farT
    rw [tsum_congr fun ι : ((A.JT Sb Z)ᶜ : Set (A.IT Sb)) => show _ = (0 : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat)) from
      (congrArg (fun a : ℂ => a • _) (A.cf_zero ι.2)).trans (zero_smul ℂ (A.KT Sb ι.1 Φ)), tsum_zero]
  rw [h, add_zero]

/-! ### The norms -/

include hW hs0 hκ hκM hs hΦ in
/-- `‖Γ(s)‖ ≤ C₀e^{16κ}`. -/
theorem opΓ_norm (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n)
    (hR : ∀ c ∈ R, c.1.1 = n) : ‖mop hG R' R (A.opΓ Sb Z s Φ)‖ ≤ F.C₀ N * Real.exp (16 * κ) := by
  have h := A.norm_Γ hW hs0 hκ hκM hs hΦ hSb Set.univ le_rfl hR' hR fun c _ c' _ ι _ _ => by
    rw [mul_zero]; exact ((TT).dF_nonneg _ _).trans (dF_le_dist _ _ _)
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have e := tsum_univ (f := fun ι => A.cf Z s (A.ωΓ Sb ι) • A.KΓ Sb ι Φ)
  rw [e] at h
  exact h

include hW hs0 hκ hκM hs hΦ in
/-- `‖T(s)‖ ≤ C₀e^{16κ}`. -/
theorem opT_norm (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n)
    (hR : ∀ c ∈ R, c.1.1 = n) : ‖mop hG R' R (A.opT Sb Z s Φ)‖ ≤ F.C₀ N * Real.exp (16 * κ) := by
  have h := A.norm_T hW hs0 hκ hκM hs hΦ hSb Set.univ le_rfl hR' hR fun c _ c' _ ι _ _ => by
    rw [mul_zero]; exact ((TT).dF_nonneg _ _).trans (dF_le_dist _ _ _)
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have e := tsum_univ (f := fun ι => A.cf Z s (A.ωT Sb ι) • A.KT Sb ι Φ)
  rw [e] at h
  exact h

/-- The small number `ε = C₀e^{16κ}e^{-δ_IM/128}`. -/
def epsA (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (κ : ℝ) : ℝ :=
  F.C₀ N * Real.exp (16 * κ) * Real.exp (-(F.δI / 16 * (1 / 8 * (S.L : ℝ) ^ S.mM)))

lemma epsA_nonneg (κ : ℝ) : 0 ≤ A.epsA κ :=
  mul_nonneg (mul_nonneg (F.C₀_nonneg N) (Real.exp_pos _).le) (Real.exp_pos _).le

include hW hs0 hκ hκM hs hΦ in
/-- `‖1_{R'}(Γ(s) - Γ(0))‖ ≤ ε` for bonds `R'` near `Z_0`. -/
theorem farΓ_norm (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n)
    (hR : ∀ c ∈ R, c.1.1 = n) (hZ : ∀ c ∈ R', (TT).ef (cm c) ∈ gset S n Z) :
    ‖mop hG R' R (A.farΓ Sb Z s Φ)‖ ≤ A.epsA κ := by
  refine A.norm_Γ hW hs0 hκ hκM hs hΦ hSb _ (E := 1 / 8 * (S.L : ℝ) ^ S.mM) (by positivity) hR' hR
    fun c hc c' _ ι hι _ => ?_
  have h1 := A.far_left Z (A.ωΓ Sb ι) (Finset.nonempty_iff_ne_empty.2 hι) (hZ c hc) (cm c')
  have h2 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
  linarith only [h1, h2]

include hW hs0 hκ hκM hs hΦ in
/-- `‖1_{R'}(T(s) - T(0))‖ ≤ ε` for bonds `R'` at a distance `≤ ¼M` from `Z_0`. -/
theorem farT_norm (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n)
    (hR : ∀ c ∈ R, c.1.1 = n)
    (hZ : ∀ c ∈ R', ∃ x, (TT).ef x ∈ gset S n Z ∧ (TT).dF x (cm c) ≤ 1 / 4 * (S.L : ℝ) ^ S.mM) :
    ‖mop hG R' R (A.farT Sb Z s Φ)‖ ≤ A.epsA κ := by
  refine A.norm_T hW hs0 hκ hκM hs hΦ hSb _ (E := 1 / 8 * (S.L : ℝ) ^ S.mM) (by positivity) hR' hR
    fun c hc c' _ ι hι _ => ?_
  obtain ⟨x, hx, hxc⟩ := hZ c hc
  have h1 := A.far_near Z (A.ωT Sb ι) (Finset.nonempty_iff_ne_empty.2 hι) hx (cm c) (cm c') hxc
  linarith only [h1]

include hW hΦ in
/-- `‖1_{R'}Γ(0)1_R‖ ≤ C₀e^{-δ_IM/128}` for bonds at a distance `≥ ¼M`. -/
theorem opΓ_far (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n)
    (hR : ∀ c ∈ R, c.1.1 = n) (hd : ∀ c ∈ R', ∀ c' ∈ R, 1 / 4 * (S.L : ℝ) ^ S.mM ≤ (TT).dF (cm c) (cm c')) :
    ‖mop hG R' R (A.opΓ Sb Z (fun _ => 0) Φ)‖ ≤ A.epsA 0 := by
  have h := A.norm_Γ hW (fun _ _ => rfl) le_rfl A.zero_par (s := fun _ => 0)
    (fun _ _ => by rw [norm_zero]; exact (Real.exp_pos _).le) hΦ hSb Set.univ
    (E := 1 / 8 * (S.L : ℝ) ^ S.mM) (by positivity) hR' hR fun c hc c' hc' ι _ _ => by
      have h1 := hd c hc c' hc'
      have h2 := dF_le_dist (A.ωΓ Sb ι) (cm c) (cm c')
      linarith only [h1, h2]
  have e := tsum_univ (f := fun ι => A.cf Z (fun _ => 0) (A.ωΓ Sb ι) • A.KΓ Sb ι Φ)
  rw [e] at h
  exact h

end Split

/-! ### The conjugate quadruple -/

include A in
lemma conj_tsum {I : Type*} {K : I → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat)} (h : Summable K) :
    ∑' ι, conjOp (dataConj hG (TT)) (dataConj hG (TT)) (K ι) = conjOp (dataConj hG (TT)) (dataConj hG (TT)) (∑' ι, K ι) :=
  ((conjOp (dataConj hG (TT)) (dataConj hG (TT))).hasSum h.hasSum).tsum_eq

section Imag

variable {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) {w : QuadCoord hG (S := TT)} {t₀ : ℝ}
  (ht₀ : 1 < t₀) (hadm : ∀ t : ℂ, ‖t‖ < t₀ →
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U (mixW hG t w)))

include hW in
theorem zero_sum {Φ : Quad (TT) N} (hSb : Sb ⊆ bStarO S n)
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ) :
    Summable (fun ι : A.JΓ Sb Z => A.KΓ Sb ι.1 Φ) ∧ Summable (fun ι : A.JT Sb Z => A.KT Sb ι.1 Φ) := by
  have h0 : ∀ C : (scaleGrid S (n + 1)).Idx, C ∉ coarseSet S hj Z → ‖(0 : ℂ)‖ ≤ Real.exp 0 := fun _ _ => by
    rw [norm_zero]; exact (Real.exp_pos _).le
  have h1 : Summable fun ι : A.JΓ Sb Z => A.cf Z (fun _ => 0) (A.ωΓ Sb ι.1) • A.KΓ Sb ι.1 Φ :=
    (A.summableΓ hW (s := fun _ => 0) (fun _ _ => rfl) le_rfl A.zero_par h0 hΦ hSb).subtype _
  have h2 : Summable fun ι : A.JT Sb Z => A.cf Z (fun _ => 0) (A.ωT Sb ι.1) • A.KT Sb ι.1 Φ :=
    (A.summableT hW (s := fun _ => 0) (fun _ _ => rfl) le_rfl A.zero_par h0 hΦ hSb).subtype _
  refine ⟨h1.congr fun ι => ?_, h2.congr fun ι => ?_⟩
  · exact (congrArg (fun a : ℂ => a • A.KΓ Sb ι.1 Φ) (A.cf_one _ ι.2)).trans (one_smul ℂ (A.KΓ Sb ι.1 Φ))
  · exact (congrArg (fun a : ℂ => a • A.KT Sb ι.1 Φ) (A.cf_one _ ι.2)).trans (one_smul ℂ (A.KT Sb ι.1 Φ))

include hW in
/-- `Γ(0)`, `T(0)` at `q̄` are the conjugates of `Γ(0)`, `T(0)` at `q`. -/
theorem zero_conj {Φ : Quad (TT) N} (hSb : Sb ⊆ bStarO S n)
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ) (R' R : Set (LBond (TT))) :
    mop hG R' R (A.opΓ Sb Z (fun _ => 0) Φ.conj) = conjM (mop hG R' R (A.opΓ Sb Z (fun _ => 0) Φ)) ∧
      mop hG R' R (A.opT Sb Z (fun _ => 0) Φ.conj) = conjM (mop hG R' R (A.opT Sb Z (fun _ => 0) Φ)) := by
  have hΦ' := Admissible.conj (QGamXT_conj G) hΦ
  obtain ⟨h1, h2⟩ := A.zero_sum hW hSb hΦ
  rw [A.zeroΓ hW hΦ' hSb, A.zeroΓ hW hΦ hSb, A.zeroT hW hΦ' hSb, A.zeroT hW hΦ hSb, ← mop_conj, ← mop_conj,
    ← A.conj_tsum h1, ← A.conj_tsum h2]
  refine ⟨congrArg _ (tsum_congr fun ι => ?_), congrArg _ (tsum_congr fun ι => ?_)⟩
  · exact realD_conj (A.KΓ₀ Sb) hG ι.1 Φ
  · exact realD_conj (A.KT₀ Sb) hG ι.1 Φ

lemma mix_analytic (w : QuadCoord hG (S := TT)) (t : ℂ) : AnalyticAt ℂ (fun t : ℂ =>
    ((fun _ => 0, mixW hG t w) : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT))) t :=
  affine_pair _ _ _ t

include hW hU ht₀ hadm in
/-- **The parts without parameters at `q_1` and `q_{-1}`** differ by at most `2θ`, `θ = C₀/(t₀ - 1)`. -/
theorem pm_le (hSb : Sb ⊆ bStarO S n) {R' R : Set (LBond (TT))} (hR' : ∀ c ∈ R', c.1.1 = n) (hR : ∀ c ∈ R, c.1.1 = n) :
    ‖mop hG R' R (A.opΓ Sb Z (fun _ => 0) (pt hG U w)) - conjM (mop hG R' R (A.opΓ Sb Z (fun _ => 0) (pt hG U w)))‖ ≤
        2 * (F.C₀ N / (t₀ - 1)) ∧
      ‖mop hG R' R (A.opT Sb Z (fun _ => 0) (pt hG U w)) - conjM (mop hG R' R (A.opT Sb Z (fun _ => 0) (pt hG U w)))‖ ≤
        2 * (F.C₀ N / (t₀ - 1)) := by
  have h1 : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U w) := by
    have h := hadm 1 (by rw [norm_one]; exact ht₀)
    rwa [mixW_one] at h
  have h0 : ∀ C : (scaleGrid S (n + 1)).Idx, C ∉ coarseSet S hj Z → ‖(0 : ℂ)‖ ≤ Real.exp 0 := fun _ _ => by
    rw [norm_zero]; exact (Real.exp_pos _).le
  have e0 : A.ext0 Z W (fun _ => 0) = fun _ => 0 := funext fun C => by unfold ext0; split_ifs <;> rfl
  have hz : ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖(fun _ => 0 : (scaleGrid S (n + 1)).Idx → ℂ) C‖ < Real.exp 0 :=
    fun _ _ _ => by rw [norm_zero]; exact Real.exp_pos _
  have eC : F.C₀ N * Real.exp (16 * 0) = F.C₀ N := by rw [mul_zero, Real.exp_zero, mul_one]
  obtain ⟨c1, c2⟩ := A.zero_conj hW hSb h1 R' R
  rw [← c1, ← c2, pt_conj hG hU, ← mixW_neg_one]
  constructor
  · have h := cauchy_pm (f := fun t => mop hG R' R (A.opΓ Sb Z (fun _ => 0) (pt hG U (mixW hG t w)))) (C := F.C₀ N) ht₀
      (fun i k t ht => by
        have g := A.holoΓ hW le_rfl A.zero_par hz (hadm t ht) hSb R' R i k
        have g2 := AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
          mop hG R' R (A.opΓ Sb Z (A.ext0 Z W p.1) (pt hG U p.2)) i k)
          (f := fun t : ℂ => ((fun _ => 0, mixW hG t w) : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT)))
          g (mix_analytic w t)
        refine g2.congr (Filter.Eventually.of_forall fun t' => ?_)
        show mop hG R' R (A.opΓ Sb Z (A.ext0 Z W (fun _ => 0)) _) i k = _
        rw [e0])
      (fun t ht => eC ▸ A.opΓ_norm hW (fun _ _ => rfl) le_rfl A.zero_par h0 (hadm t ht) hSb hR' hR)
    rwa [mixW_one] at h
  · have h := cauchy_pm (f := fun t => mop hG R' R (A.opT Sb Z (fun _ => 0) (pt hG U (mixW hG t w)))) (C := F.C₀ N) ht₀
      (fun i k t ht => by
        have g := A.holoT hW le_rfl A.zero_par hz (hadm t ht) hSb R' R i k
        have g2 := AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
          mop hG R' R (A.opT Sb Z (A.ext0 Z W p.1) (pt hG U p.2)) i k)
          (f := fun t : ℂ => ((fun _ => 0, mixW hG t w) : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT)))
          g (mix_analytic w t)
        refine g2.congr (Filter.Eventually.of_forall fun t' => ?_)
        show mop hG R' R (A.opT Sb Z (A.ext0 Z W (fun _ => 0)) _) i k = _
        rw [e0])
      (fun t ht => eC ▸ A.opT_norm hW (fun _ _ => rfl) le_rfl A.zero_par h0 (hadm t ht) hSb hR' hR)
    rwa [mixW_one] at h

end Imag

/-! ### The form `Q(s)` and the operator `B(s)` -/

/-- The bonds of `S_0` in the layer `n` of the walk sequence. -/
abbrev u₀ (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (Z : Finset (scaleGrid S n).Idx) : Set (LBond (TT)) := ulpS S mw hmw hC (S₀ S n Sb Z)

/-- The bonds of `S_1 = S ∖ S_0`. -/
abbrev u₁ (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (Z : Finset (scaleGrid S n).Idx) : Set (LBond (TT)) := ulpS S mw hmw hC (Sb \ S₀ S n Sb Z)

/-- The bonds of `S`. -/
abbrev uS (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    Set (LBond (TT)) := ulpS S mw hmw hC Sb

/-- **`Q(s)`** (`def:fluctuation-activities`(iii)), as a symmetric matrix on the functions on `S_0`. -/
def Qs (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : Matrix (Cix hG (A.u₀ Sb Z)) (Cix hG (A.u₀ Sb Z)) ℂ :=
  symM (mop hG (A.u₀ Sb Z) (A.u₀ Sb Z) (A.opΓ (S₀ S n Sb Z) Z s Φ))

/-- **`B(s) = 1_{S_0}Γ(s)1_{S_1}T(s)`**, so that `v(s; X) = B(s)X` (`def:fluctuation-activities`(iv)). -/
def Bs (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : Matrix (Cix hG (A.u₀ Sb Z)) (Cix hG (A.uS Sb)) ℂ :=
  mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z s Φ) * mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z s Φ)

section Final

variable {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
  {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM) (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) {w : QuadCoord hG (S := TT)} {t₀ : ℝ}
  (ht₀ : 1 < t₀) (hadm : ∀ t : ℂ, ‖t‖ < t₀ →
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U (mixW hG t w)))

include ht₀ hadm in
lemma adm_one : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U w) := by
  have h := hadm 1 (by rw [norm_one]; exact ht₀)
  rwa [mixW_one] at h

include hW hs0 hκ hκM hs hU ht₀ hadm in
/-- **`Re Q(s) ≥ ¼γ_f` and `‖Im Q(s)‖ ≤ θ + ε`** (steps A–C). -/
theorem Qs_formAt (hSb : Sb ⊆ bStarO S n) (hε : A.epsA κ ≤ F.γf / 8) :
    FormAt (A.Qs Sb Z s (pt hG U w)) (1 / 4 * F.γf) (F.C₀ N / (t₀ - 1) + A.epsA κ) := by
  have hΦ := A.adm_one ht₀ hadm
  have hS0 : S₀ S n Sb Z ⊆ bStarO S n := fun b hb => hSb hb.1
  have hZ : ∀ b ∈ S₀ S n Sb Z, levelPoint S n b.2 ∈ gset S n Z := fun b hb => hb.2.1
  have hl : ∀ c ∈ A.u₀ Sb Z, c.1.1 = n := fun c hc => layer_ulpS hc
  have h1 := A.farΓ_norm hW hs0 hκ hκM hs hΦ hS0 (R := A.u₀ Sb Z) hl hl (fun c hc => ef_ulpS hZ hc)
  have h2 := (A.pm_le hW hU ht₀ hadm hS0 hl hl).1
  have e : mop hG (A.u₀ Sb Z) (A.u₀ Sb Z) (A.opΓ (S₀ S n Sb Z) Z s (pt hG U w)) =
      mop hG (A.u₀ Sb Z) (A.u₀ Sb Z) (A.opΓ (S₀ S n Sb Z) Z (fun _ => 0) (pt hG U w)) +
        mop hG (A.u₀ Sb Z) (A.u₀ Sb Z) (A.farΓ (S₀ S n Sb Z) Z s (pt hG U w)) := by
    rw [A.splitΓ hW hs0 hκ hκM hs hΦ hS0, A.zeroΓ hW hΦ hS0, mop_add]
  have h3 := A.form_near hS0 hZ hW hΦ
  rw [← A.zeroΓ hW hΦ hS0] at h3
  unfold Qs
  refine formAt_symM (by linarith only [F.γf_pos]) (fun x => ?_) ?_
  · rw [e, qf_add, Complex.add_re]
    have h4 := re_qf_ge (mop hG (A.u₀ Sb Z) (A.u₀ Sb Z) (A.farΓ (S₀ S n Sb Z) Z s (pt hG U w))) x
    have h5 := mul_le_mul_of_nonneg_right (h1.trans hε) (show 0 ≤ nsq x from Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith only [h3 x, h4, h5]
  · rw [e]
    refine (norm_imM_add_le _ _).trans (add_le_add ((norm_imM_eq _).trans ?_) h1)
    linarith only [h2]

include hW hs0 hκ hκM hs ht₀ hadm in
/-- **`B(s) = B(0) + E_B` with `‖E_B‖ ≤ 3Kε`** (step B), `K = C₀e^{16κ}`. -/
theorem Bs_split (hSb : Sb ⊆ bStarO S n) :
    ‖A.Bs Sb Z s (pt hG U w) - A.Bs Sb Z (fun _ => 0) (pt hG U w)‖ ≤
      3 * (F.C₀ N * Real.exp (16 * κ)) * A.epsA κ := by
  have hΦ := A.adm_one ht₀ hadm
  obtain ⟨Φ, hΦe⟩ : ∃ Φ, Φ = pt hG U w := ⟨_, rfl⟩
  rw [← hΦe] at hΦ ⊢
  have hZ : ∀ b ∈ S₀ S n Sb Z, levelPoint S n b.2 ∈ gset S n Z := fun b hb => hb.2.1
  have hl0 : ∀ c ∈ A.u₀ Sb Z, c.1.1 = n := fun c hc => layer_ulpS hc
  have hl1 : ∀ c ∈ A.u₁ Sb Z, c.1.1 = n := fun c hc => layer_ulpS hc
  have hl : ∀ c ∈ A.uS Sb, c.1.1 = n := fun c hc => layer_ulpS hc
  have h0 : ∀ C : (scaleGrid S (n + 1)).Idx, C ∉ coarseSet S hj Z → ‖(0 : ℂ)‖ ≤ Real.exp 0 := fun _ _ => by
    rw [norm_zero]; exact (Real.exp_pos _).le
  -- the bonds of `S_1` near `Z_0`
  obtain ⟨un, hun⟩ : ∃ un : Set (LBond (TT)), un = {c | c ∈ A.u₁ Sb Z ∧
    ∃ x, (TT).ef x ∈ gset S n Z ∧ (TT).dF x (cm c) ≤ 1 / 4 * (S.L : ℝ) ^ S.mM} := ⟨_, rfl⟩
  obtain ⟨uf, huf⟩ : ∃ uf : Set (LBond (TT)), uf = A.u₁ Sb Z \ un := ⟨_, rfl⟩
  have hln : ∀ c ∈ un, c.1.1 = n := fun c hc => hl1 c (by rw [hun] at hc; exact hc.1)
  have hlf : ∀ c ∈ uf, c.1.1 = n := fun c hc => hl1 c (by rw [huf] at hc; exact hc.1)
  have hres : restrBonds (N := N) (A.u₁ Sb Z) = restrBonds un + restrBonds uf := by
    ext1 f
    funext c
    show restrBonds (A.u₁ Sb Z) f c = restrBonds un f c + restrBonds uf f c
    rw [restr_apply, restr_apply, restr_apply]
    by_cases h1 : c ∈ A.u₁ Sb Z
    · by_cases h2 : c ∈ un
      · have h3 : c ∉ uf := by rw [huf]; exact fun h => h.2 h2
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · have h3 : c ∈ uf := by rw [huf]; exact ⟨h1, h2⟩
        simp only [h1, h2, h3, ↓reduceIte, zero_add]
    · have h2 : c ∉ un := by rw [hun]; exact fun h => h1 h.1
      have h3 : c ∉ uf := by rw [huf]; exact fun h => h1 h.1
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
  have hpT : PresLie G (A.farT Sb Z s Φ) := presLie_tsum hG _ fun ι => presLie_smul hG (A.lieT hSb ι.1 Φ) _
  -- the splitting of the difference
  have eΓ : mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z s Φ) = mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z (fun _ => 0) Φ) +
      mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.farΓ Sb Z s Φ) := by
    rw [A.splitΓ hW hs0 hκ hκM hs hΦ hSb, A.zeroΓ hW hΦ hSb, mop_add]
  have eT : mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z s Φ) = mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z (fun _ => 0) Φ) +
      mop hG (A.u₁ Sb Z) (A.uS Sb) (A.farT Sb Z s Φ) := by
    rw [A.splitT hW hs0 hκ hκM hs hΦ hSb, A.zeroT hW hΦ hSb, mop_add]
  have e2 : mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z (fun _ => 0) Φ) * mop hG (A.u₁ Sb Z) (A.uS Sb) (A.farT Sb Z s Φ) =
      mop hG (A.u₀ Sb Z) un (A.opΓ Sb Z (fun _ => 0) Φ) * mop hG un (A.uS Sb) (A.farT Sb Z s Φ) +
        mop hG (A.u₀ Sb Z) uf (A.opΓ Sb Z (fun _ => 0) Φ) * mop hG uf (A.uS Sb) (A.farT Sb Z s Φ) := by
    rw [← mop_comp hG _ _ _ _ hpT, ← mop_comp hG _ _ _ _ hpT, ← mop_comp hG _ _ _ _ hpT, ← mop_add, hres,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have e : A.Bs Sb Z s Φ - A.Bs Sb Z (fun _ => 0) Φ =
      mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.farΓ Sb Z s Φ) * mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z s Φ) +
        (mop hG (A.u₀ Sb Z) un (A.opΓ Sb Z (fun _ => 0) Φ) * mop hG un (A.uS Sb) (A.farT Sb Z s Φ) +
          mop hG (A.u₀ Sb Z) uf (A.opΓ Sb Z (fun _ => 0) Φ) * mop hG uf (A.uS Sb) (A.farT Sb Z s Φ)) := by
    rw [← e2]
    unfold Bs
    rw [eΓ, eT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  -- the factors
  have b1 := A.farΓ_norm hW hs0 hκ hκM hs hΦ hSb (R := A.u₁ Sb Z) hl0 hl1 (fun c hc => ef_ulpS hZ hc)
  have b2 := A.opT_norm hW hs0 hκ hκM hs hΦ hSb (R' := A.u₁ Sb Z) (R := A.uS Sb) hl1 hl
  have b3 := A.opΓ_norm hW (fun _ _ => rfl) le_rfl A.zero_par h0 hΦ hSb (R' := A.u₀ Sb Z) (R := un) hl0 hln
  have b4 := A.farT_norm hW hs0 hκ hκM hs hΦ hSb (R' := un) (R := A.uS Sb) hln hl
    (fun c hc => by rw [hun] at hc; exact hc.2)
  have b5 := A.opΓ_far hW hΦ hSb (R' := A.u₀ Sb Z) (R := uf) hl0 hlf (fun c hc c' hc' => by
    rw [huf] at hc'
    refine (not_le.1 fun hle => hc'.2 ?_).le
    rw [hun]
    exact ⟨hc'.1, cm c, ef_ulpS hZ hc, hle⟩)
  have b6 : ‖mop hG uf (A.uS Sb) (A.farT Sb Z s Φ)‖ ≤ F.C₀ N * Real.exp (16 * κ) := by
    have h := A.norm_T hW hs0 hκ hκM hs hΦ hSb ((A.JT Sb Z)ᶜ) le_rfl hlf hl fun c _ c' _ ι _ _ => by
      rw [mul_zero]; exact ((TT).dF_nonneg _ _).trans (dF_le_dist _ _ _)
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact h
  have hC0 := F.C₀_nonneg N
  have hexp : Real.exp (16 * 0) ≤ Real.exp (16 * κ) := Real.exp_le_exp.2 (by linarith only [hκ])
  have hK : F.C₀ N * Real.exp (16 * 0) ≤ F.C₀ N * Real.exp (16 * κ) := mul_le_mul_of_nonneg_left hexp hC0
  have hε0 : A.epsA 0 ≤ A.epsA κ := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have hK0 : 0 ≤ F.C₀ N * Real.exp (16 * κ) := mul_nonneg hC0 (Real.exp_pos _).le
  have hεn := A.epsA_nonneg κ
  have p1 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul b1 b2 (norm_nonneg _) hεn)
  have p2 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (b3.trans hK) b4 (norm_nonneg _) hK0)
  have p3 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (b5.trans hε0) b6 (norm_nonneg _) hεn)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add p1 ((norm_add_le _ _).trans (add_le_add p2 p3))).trans (le_of_eq ?_))
  ring

include hW hs0 hκ hκM hs hU ht₀ hadm in
/-- **`‖B(s)‖ ≤ C₀² + 3Kε` and `‖Im B(s)‖ ≤ 2C₀θ + 3Kε`** (steps B, C). -/
theorem Bs_bounds (hSb : Sb ⊆ bStarO S n) :
    ‖A.Bs Sb Z s (pt hG U w)‖ ≤ F.C₀ N * F.C₀ N + 3 * (F.C₀ N * Real.exp (16 * κ)) * A.epsA κ ∧
      ‖((A.Bs Sb Z s (pt hG U w)).map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤
        2 * F.C₀ N * (F.C₀ N / (t₀ - 1)) + 3 * (F.C₀ N * Real.exp (16 * κ)) * A.epsA κ := by
  have hΦ := A.adm_one ht₀ hadm
  have h := A.Bs_split hW hs0 hκ hκM hs ht₀ hadm hSb
  have hl0 : ∀ c ∈ A.u₀ Sb Z, c.1.1 = n := fun c hc => layer_ulpS hc
  have hl1 : ∀ c ∈ A.u₁ Sb Z, c.1.1 = n := fun c hc => layer_ulpS hc
  have hl : ∀ c ∈ A.uS Sb, c.1.1 = n := fun c hc => layer_ulpS hc
  have h0 : ∀ C : (scaleGrid S (n + 1)).Idx, C ∉ coarseSet S hj Z → ‖(0 : ℂ)‖ ≤ Real.exp 0 := fun _ _ => by
    rw [norm_zero]; exact (Real.exp_pos _).le
  have eC : F.C₀ N * Real.exp (16 * 0) = F.C₀ N := by rw [mul_zero, Real.exp_zero, mul_one]
  have b1 := A.opΓ_norm hW (fun _ _ => rfl) le_rfl A.zero_par h0 hΦ hSb (R' := A.u₀ Sb Z) (R := A.u₁ Sb Z) hl0 hl1
  have b2 := A.opT_norm hW (fun _ _ => rfl) le_rfl A.zero_par h0 hΦ hSb (R' := A.u₁ Sb Z) (R := A.uS Sb) hl1 hl
  have d1 := (A.pm_le hW hU ht₀ hadm hSb hl0 hl1).1
  have d2 := (A.pm_le hW hU ht₀ hadm hSb hl1 hl).2
  rw [eC] at b1 b2
  have hC0 := F.C₀_nonneg N
  obtain ⟨P, hP⟩ : ∃ P, P = mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z (fun _ => 0) (pt hG U w)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z (fun _ => 0) (pt hG U w)) := ⟨_, rfl⟩
  have eB : A.Bs Sb Z (fun _ => 0) (pt hG U w) = P * Q := by rw [hP, hQ]; rfl
  rw [← hP] at b1 d1
  rw [← hQ] at b2 d2
  rw [eB] at h
  have e : A.Bs Sb Z s (pt hG U w) = P * Q + (A.Bs Sb Z s (pt hG U w) - P * Q) := (add_sub_cancel _ _).symm
  constructor
  · rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul b1 b2 (norm_nonneg _) hC0)) h)
  · rw [e]
    refine (norm_imM_add_le _ _).trans (add_le_add ((norm_imM_eq _).trans ?_) h)
    have e2 : P * Q - conjM (P * Q) = (P - conjM P) * Q + conjM P * (Q - conjM Q) := by
      rw [conjM_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e2]
    have p1 := (Matrix.l2_opNorm_mul (P - conjM P) Q).trans (mul_le_mul d1 b2 (norm_nonneg _)
      ((norm_nonneg _).trans d1))
    have p2 := (Matrix.l2_opNorm_mul (conjM P) (Q - conjM Q)).trans (mul_le_mul ((norm_conjM P).le.trans b1) d2
      (norm_nonneg _) hC0)
    have p3 := norm_add_le ((P - conjM P) * Q) (conjM P * (Q - conjM Q))
    linarith only [p1, p2, p3]

end Final

end ActStep

end WalkFamilies
end CoreLean

end
