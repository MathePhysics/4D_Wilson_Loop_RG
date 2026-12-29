module

public import CoreLean.WilsonLoop.Core.CoordinateSquareSums
public import CoreLean.WilsonLoop.Core.DataActionThird
public import CoreLean.WilsonLoop.Core.LabelDataOrdersGaugeFixing
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingExpansion

/-!
# The gauge fixing of a step to the third order

Core (`BALABAN_CORE.tex`), the remark after `def:unit-form`: for a configuration `V` which is near `id` on the blocks of the points `y` and has the transports `V(y, x) = id`,
`𝐆(e^{iB}V) = ½ 𝐆^{(2)}(B) + O(‖B‖_∞ ∑_b |B(b)|²)`, with constants which depend on `L` only.

* `goodAt_norm_trans_moveC_le`: the transports of a block of a moved field near `id`.
* `norm_aTerm_unitTransport_sub_le`: one term of the gauge fixing to the third order, in the norm of the block.
* `norm_unitGaugeFixing_add_sub_le`: the sum, at a move `X + Q` with a small `Q`, against `𝐆^{(2)}(X)`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RelativeAverage AxialReference BlockPaths LatticePaths BlockHolonomies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transports of a block of a moved field near `id`** (Core, `lem:moved-transports`): the moved field stays in the open domain of the means, and its transports are at most `4`. -/
theorem goodAt_norm_trans_moveC_le [NeZero N] {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} (hn : 4 * h + 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hah : Real.exp (8 * h * (2 * a)) - 1 < 1 / 2048)
    {V : Config N n} (hV : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → ‖(V σ w : Mat) - 1‖ ≤ a / 4) {B : Form1 N n} (hB : ‖B‖ ≤ a) :
    GoodAt (moveC V B) y h ∧ ∀ x, ‖(trans (moveC V B) y h x : Mat)‖ ≤ 4 := by
  have hb (σ w) (hw : Bm y h w) (hw' : Bm y h (w + unit n σ)) :
      ‖(moveC V B σ w : Mat) - 1‖ ≤ Real.exp (2 * a) - 1 ∧ ‖(((moveC V B σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp (2 * a) - 1 := by
    have hv := hV σ w hw hw'
    have h₁ : ‖(V σ w : Mat) - 1‖ ≤ 1 / 2 := by linarith only [hv, ha1]
    have hd := norm_expU_mul_expU_sub_one_le (B σ w) ((1 / Complex.I : ℂ) • LogM (V σ w : Mat))
    have hle : ‖B σ w‖ + ‖(1 / Complex.I : ℂ) • LogM (V σ w : Mat)‖ ≤ 2 * a := by
      rw [norm_smul_logM]
      linarith only [RegularAverages.norm_LogM_le h₁, (norm_le_pi_norm (B σ) w).trans ((norm_le_pi_norm B σ).trans hB), hv, ha0]
    rw [expU_I_smul_logM (lt_of_le_of_lt h₁ (by norm_num))] at hd
    exact hd.imp (·.trans (sub_le_sub_right (Real.exp_le_exp.2 hle) _)) (·.trans (sub_le_sub_right (Real.exp_le_exp.2 hle) _))
  have hpath (x : Pts h) (Γ : Ords (offP h x)) (t : CoreLean.Bond n) (ht : t ∈ stair y (offP h x) (ordG h x Γ) 0) : Bm y h t.site ∧ Bm y h t.plus :=
    stair_in_block hn (offP_inM h x) _ ((ordG_perm h x Γ).nodup_iff.2 (by decide)) t ht
  have hg := goodAt_of_forall_norm_apply_sub_one_le hpath hb (by positivity) hah
  refine ⟨hg, fun x ↦ ?_⟩
  have hol : ‖(holG (moveC V B) y h x (firstG h x) : Mat)‖ ≤ 2 := by
    have hd := Config.norm_hol_sub_one_le_exp hb (hpath x (firstG h x))
    have hl := length_stair_le y (offP_inM h x) (ordG_perm h x (firstG h x))
    have he' := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (show ((stair y (offP h x) (ordG h x (firstG h x)) 0).length : ℝ) ≤ 8 * h by
        exact_mod_cast (by omega : (stair y (offP h x) (ordG h x (firstG h x)) 0).length ≤ 8 * h)) (show 0 ≤ 2 * a by positivity))
    unfold holG
    exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one]; linarith only [hd, he', hah])
  have hv := (MeanTransports.meanV_spec (card_ords_pos _) (fun i ↦ (hg.expsG_le x i).trans (by norm_num))).1
  rw [RelativeAverage.trans, MeanTransports.mean, Units.val_mul]
  refine (norm_mul_le _ _).trans (le_trans ?_ (by norm_num : (2 : ℝ) * 2 ≤ 4))
  exact mul_le_mul (by
    refine (WalkLocal.norm_expU_le _).trans ?_
    exact (Real.exp_le_exp.2 hv).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))) hol (norm_nonneg _) (by norm_num)

/-- The radius of the blocks satisfies the condition of `goodAt_norm_trans_moveC_le`. -/
theorem exp_mul_blockTransportRadius_lt {L h : ℕ} (hh : h ≤ L) : Real.exp (8 * h * (2 * blockTransportRadius L)) - 1 < 1 / 2048 := by
  have h1 : (h : ℝ) ≤ L := by exact_mod_cast hh
  have ht : 8 * (h : ℝ) * (2 * blockTransportRadius L) ≤ 1 / 8192 := by
    unfold blockTransportRadius
    field_simp
    linarith only [h1]
  have he := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8192) (by norm_num) (by norm_num)
  linarith only [Real.exp_le_exp.2 ht, he]

variable [NeZero N] {L m : ℕ} [NeZero (L * m)]

/-- The configuration is near `id` on the block of `y`. -/
def IsNearOneOnBlock (L : ℕ) [NeZero (L * m)] (V : Config N (L * m)) (y : Site m) : Prop :=
  ∀ σ w, Bm (scaleSite L y) (L / 2) w → Bm (scaleSite L y) (L / 2) (w + unit _ σ) → ‖(V σ w : Mat) - 1‖ ≤ blockTransportRadius L / 4

/-- The norm of a form on the block of `y`. -/
def siteNorm (L : ℕ) [NeZero (L * m)] (y : Site m) (B : Form1 N (L * m)) : ℝ := ‖Form1.restrictOn (Bm (scaleSite L y) (L / 2)) B‖

section Term

variable {V : Config N (L * m)} {y : Site m} (hL : Odd L) (hm : 2 ≤ m) (hV : IsNearOneOnBlock L V y)
include hL hm hV

theorem IsNearOneOnBlock.analyticAt_unitTransport (x : blockPts L) {B : Form1 N (L * m)} (hB : ‖B‖ < blockTransportRadius L) :
    AnalyticAt ℂ (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat)) B :=
  trans_moveC_analyticAt (goodAt_norm_trans_moveC_le ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm) (blockTransportRadius_pos L).le (blockTransportRadius_le L)
    (exp_mul_blockTransportRadius_lt (Nat.div_le_self L 2)) hV hB.le).1 x

theorem IsNearOneOnBlock.norm_unitTransport_le (x : blockPts L) {B : Form1 N (L * m)} (hB : ‖B‖ ≤ blockTransportRadius L) : ‖(unitTransport L (moveC V B) y x : Mat)‖ ≤ 4 :=
  (goodAt_norm_trans_moveC_le ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm) (blockTransportRadius_pos L).le (blockTransportRadius_le L)
    (exp_mul_blockTransportRadius_lt (Nat.div_le_self L 2)) hV hB).2 x

variable {x : blockPts L} (h1 : unitTransport L V y x = 1)
include h1

/-- The transport of the moved field differs from `id` by a multiple of the move. -/
theorem IsNearOneOnBlock.norm_unitTransport_sub_one_le {B : Form1 N (L * m)} (hB : ‖B‖ ≤ blockTransportRadius L) :
    ‖(unitTransport L (moveC V B) y x : Mat) - 1‖ ≤ 8 / blockTransportRadius L * ‖B‖ := by
  have ha := blockTransportRadius_pos L
  have hd : DifferentiableOn ℂ (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat)) (ball 0 (blockTransportRadius L)) := fun A hA ↦
    (hV.analyticAt_unitTransport hL hm x (mem_ball_zero_iff.1 hA)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hd ha (fun A hA ↦ hV.norm_unitTransport_le hL hm x (mem_ball_zero_iff.1 hA).le)
    (mem_closedBall_zero_iff.2 hB) (hV.norm_unitTransport_le hL hm x hB)
  simp only [moveC_zero, h1, Units.val_one, sub_zero] at h
  exact h.trans_eq (by norm_num)

/-- The term of the gauge fixing is quadratic in the move. -/
theorem IsNearOneOnBlock.norm_aTerm_le {B : Form1 N (L * m)} (hB : ‖B‖ ≤ blockTransportRadius L / 256) :
    ‖aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹)‖ ≤ 128 / blockTransportRadius L ^ 2 * ‖B‖ ^ 2 := by
  have ha := blockTransportRadius_pos L
  have h2 := hV.norm_unitTransport_sub_one_le hL hm h1 (hB.trans (by linarith only [ha]))
  have h3 : 8 / blockTransportRadius L * ‖B‖ ≤ 1 / 32 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith only [hB]
  have h4 := DirectAction.norm_aW_sub_le (unitTransport L (moveC V B) y x) 1 h3 h2 (by simpa using (norm_nonneg _).trans h2)
  rw [show 1 - ntr (reW (1 : GLN)) = 0 from aTerm_one, sub_zero, Units.val_one] at h4
  rw [h1, _root_.inv_one, mul_one]
  have h5 : 0 ≤ 8 / blockTransportRadius L * ‖B‖ := by positivity
  calc ‖aTerm (unitTransport L (moveC V B) y x)‖ ≤ 21 / 20 * (8 / blockTransportRadius L * ‖B‖) * ‖(unitTransport L (moveC V B) y x : Mat) - 1‖ := h4
    _ ≤ 21 / 20 * (8 / blockTransportRadius L * ‖B‖) * (8 / blockTransportRadius L * ‖B‖) := by gcongr
    _ = 21 / 20 * 64 / blockTransportRadius L ^ 2 * ‖B‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **One term of the gauge fixing to the third order**, in the norm of the forms. -/
theorem IsNearOneOnBlock.norm_aTerm_sub_le_norm {B : Form1 N (L * m)} (hB : ‖B‖ ≤ blockTransportRadius L / 512) :
    ‖aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹) - 1 / 2 * ntr (unitTransportLin L V y x B * unitTransportLin L V y x B)‖ ≤
      65536 / blockTransportRadius L ^ 3 * ‖B‖ ^ 3 := by
  have ha := blockTransportRadius_pos L
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Form1 N (L * m) → ℂ, Φ = fun B ↦ aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹) := ⟨_, rfl⟩
  have h00 : ‖(0 : Form1 N (L * m))‖ < blockTransportRadius L := by rwa [norm_zero]
  have hder := aTerm_unitTransport_derivs (V := V) (y := y) (x := x) (hV.analyticAt_unitTransport hL hm x h00).contDiffAt
  rw [← hΦ] at hder
  have hΦ0 : Φ 0 = 0 := by rw [hΦ]; simp only [moveC_zero, h1, _root_.inv_one, mul_one, aTerm_one]
  have han : ∀ A : Form1 N (L * m), ‖A‖ < blockTransportRadius L → AnalyticAt ℂ Φ A := fun A hA ↦ by
    have hT := hV.analyticAt_unitTransport hL hm x hA
    rw [hΦ]
    simp only [h1, _root_.inv_one, mul_one]
    exact analyticAt_const.sub ((ntrL (N := N)).analyticAt _ |>.comp ((hT.fun_add (inv_analyticAt hT)).fun_const_smul (c := (1 / 2 : ℂ))))
  rcases eq_or_ne B 0 with rfl | hB0
  · have h2 : aTerm (unitTransport L (moveC V 0) y x * (unitTransport L V y x)⁻¹) = 0 := by simpa only [hΦ] using hΦ0
    rw [h2, map_zero, mul_zero, norm_zero]
    simp [ntr]
  have hn : 0 < ‖B‖ := norm_pos_iff.2 hB0
  have hR : 2 ≤ blockTransportRadius L / 256 / ‖B‖ := by
    rw [le_div_iff₀ hn]
    linarith only [hB]
  have hz : ∀ z : ℂ, ‖z‖ < blockTransportRadius L / 256 / ‖B‖ → ‖z • B‖ < blockTransportRadius L / 256 := fun z hz ↦ by
    rw [norm_smul]
    exact (lt_div_iff₀ hn).1 hz
  have h := norm_taylor_two_le_of_line (Φ := Φ) (B := B) hR (K := 128 / blockTransportRadius L ^ 2 * ‖B‖ ^ 2) (by positivity) hΦ0
    (fun z hzR ↦ han _ ((hz z hzR).trans (by linarith only [ha]))) fun z hzR ↦ by
      rw [hder.2.1, _root_.zero_apply, mul_zero, sub_zero, hΦ]
      refine (hV.norm_aTerm_le hL hm h1 (hz z hzR).le).trans_eq ?_
      rw [norm_smul]
      ring
  rw [hder.2.1, _root_.zero_apply, sub_zero, hder.2.2, hΦ] at h
  refine h.trans_eq ?_
  field_simp
  norm_num

/-- `B̃(y, x)` is bounded by the norm of the form. -/
theorem IsNearOneOnBlock.norm_unitTransportLin_le_norm (B : Form1 N (L * m)) : ‖unitTransportLin L V y x B‖ ≤ 8 / blockTransportRadius L * ‖B‖ := by
  have ha := blockTransportRadius_pos L
  have h00 : ‖(0 : Form1 N (L * m))‖ < blockTransportRadius L := by rwa [norm_zero]
  have hd := hasFDerivAt_unitTransport_quot_zero (V := V) (y := y) (x := x) (hV.analyticAt_unitTransport hL hm x h00).differentiableAt
  have hD : DifferentiableOn ℂ (fun B : Form1 N (L * m) ↦ ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)) (ball 0 (blockTransportRadius L)) := fun A hA ↦ by
    simp only [h1, _root_.inv_one, mul_one]
    exact (hV.analyticAt_unitTransport hL hm x (mem_ball_zero_iff.1 hA)).differentiableAt.differentiableWithinAt
  have h := CauchyBanach.norm_fderiv_le (M := 4) ha hD (fun A hA ↦ by
    simp only [h1, _root_.inv_one, mul_one]
    exact hV.norm_unitTransport_le hL hm x (mem_ball_zero_iff.1 hA).le) (X := 0) (by rw [norm_zero]; positivity)
  rw [hd.fderiv, norm_smul, Complex.norm_I, one_mul] at h
  exact ((unitTransportLin L V y x).le_opNorm B).trans (mul_le_mul_of_nonneg_right (h.trans_eq (by norm_num)) (norm_nonneg _))

end Term

section Local

variable {V : Config N (L * m)} {y : Site m} (hL : Odd L) (hm : 2 ≤ m)
include hL hm

/-- The transport of the moved field reads the move on the block only. -/
theorem unitTransport_moveC_restrictOn (B : Form1 N (L * m)) (x : blockPts L) :
    unitTransport L (moveC V (Form1.restrictOn (Bm (scaleSite L y) (L / 2)) B)) y x = unitTransport L (moveC V B) y x :=
  unitTransport_congr_config hL hm (fun σ w hw hw' ↦ by simp only [moveC, Form1.restrictOn_apply_of_mem B (Form1.mem_bondsIn.2 ⟨hw, hw'⟩)]) x

/-- `B̃(y, x)` reads the form on the block only. -/
theorem unitTransportLin_restrictOn (hV : IsNearOneOnBlock L V y) (x : blockPts L) (B : Form1 N (L * m)) :
    unitTransportLin L V y x (Form1.restrictOn (Bm (scaleSite L y) (L / 2)) B) = unitTransportLin L V y x B := by
  have h00 : ‖(0 : Form1 N (L * m))‖ < blockTransportRadius L := by rw [norm_zero]; exact blockTransportRadius_pos L
  have hd := hasFDerivAt_unitTransport_quot_zero (V := V) (y := y) (x := x) (hV.analyticAt_unitTransport hL hm x h00).differentiableAt
  obtain ⟨P, hP⟩ : ∃ P : Form1 N (L * m) →L[ℂ] Form1 N (L * m), P = Form1.restrictOn (Bm (scaleSite L y) (L / 2)) := ⟨_, rfl⟩
  have hc := HasFDerivAt.comp (0 : Form1 N (L * m)) (f := P) (by rw [map_zero]; exact hd) P.hasFDerivAt
  have he : (fun B : Form1 N (L * m) ↦ ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)) ∘ P =
      fun B : Form1 N (L * m) ↦ ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat) := funext fun B ↦ by
    rw [Function.comp_apply, hP, unitTransport_moveC_restrictOn hL hm]
  rw [he] at hc
  have h := congrArg (fun T : Form1 N (L * m) →L[ℂ] Mat ↦ T B) (hc.unique hd)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply] at h
  rw [← hP]
  exact smul_right_injective _ Complex.I_ne_zero h

end Local

/-! ### The sum over the points -/

theorem siteNorm_nonneg (y : Site m) (B : Form1 N (L * m)) : 0 ≤ siteNorm L y B := norm_nonneg _

theorem siteNorm_le_norm (y : Site m) (B : Form1 N (L * m)) : siteNorm L y B ≤ ‖B‖ := Form1.supNormOn_le_norm B

theorem siteNorm_add_le (y : Site m) (B B' : Form1 N (L * m)) : siteNorm L y (B + B') ≤ siteNorm L y B + siteNorm L y B' := by
  unfold siteNorm
  rw [map_add]
  exact norm_add_le _ _

/-- The sum of the squares of the norms on the blocks of the points. -/
theorem sum_siteNorm_sq_le [NeZero m] (hL : Odd L) (ys : Finset (Site m)) (B : Form1 N (L * m)) :
    ∑ y ∈ ys, siteNorm L y B ^ 2 ≤ 8 * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2 := by
  classical
  calc ∑ y ∈ ys, siteNorm L y B ^ 2 ≤ ∑ y ∈ ys, blockNorm L ((0 : Fin 4), y) B ^ 2 := by
        refine sum_le_sum fun y _ ↦ pow_le_pow_left₀ (siteNorm_nonneg y B) ?_ 2
        exact Form1.supNormOn_mono (fun w hw ↦ Or.inl hw) B
    _ = ∑ c ∈ ys.image (Prod.mk (0 : Fin 4)), blockNorm L c B ^ 2 := (sum_image (f := fun c : Fin 4 × Site m ↦ blockNorm L c B ^ 2) fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).2).symm
    _ ≤ _ := sum_blockNorm_sq_le hL _ B

/-- The constant of the gauge fixing to the third order. -/
def gaugeThirdConst (L : ℕ) (K : ℝ) : ℝ :=
  ((2 * (L / 2) + 1) ^ 4 : ℕ) * (32 * (65536 / blockTransportRadius L ^ 3) * (1 + K) + 4 * (8 / blockTransportRadius L) ^ 2 * (1 + 2 * K))

theorem gaugeThirdConst_nonneg (L : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ gaugeThirdConst L K := by
  have := blockTransportRadius_pos L
  unfold gaugeThirdConst
  positivity

/-- `2pq ≤ tp² + q²/t`. -/
theorem two_mul_mul_le_of_le {p q t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) : 2 * p * q ≤ t * p ^ 2 + q ^ 2 / t := by
  rcases (hp.trans hpt).eq_or_lt with rfl | ht
  · obtain rfl : p = 0 := le_antisymm hpt hp
    simp
  · have h : t * p ^ 2 + q ^ 2 / t - 2 * p * q = t * (p - q / t) ^ 2 := by
      field_simp
      ring
    linarith only [h, mul_nonneg ht.le (sq_nonneg (p - q / t))]

omit [NeZero (L * m)] in
/-- The change of `tr A²`. -/
theorem norm_ntr_add_sq_sub_le {A D : Mat} {c p q t : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpt : p ≤ t) (hA : ‖A‖ ≤ c * p) (hD : ‖D‖ ≤ c * q) :
    ‖ntr ((A + D) * (A + D)) - ntr (A * A)‖ ≤ c ^ 2 * (t * p ^ 2 + q ^ 2 / t + q ^ 2) := by
  have h1 : ntr ((A + D) * (A + D)) - ntr (A * A) = ntr (A * D) + ntr (D * A) + ntr (D * D) := by
    rw [add_mul, mul_add, mul_add, ntr_add', ntr_add', ntr_add']
    ring
  rw [h1]
  calc ‖ntr (A * D) + ntr (D * A) + ntr (D * D)‖ ≤ ‖A‖ * ‖D‖ + ‖D‖ * ‖A‖ + ‖D‖ * ‖D‖ :=
        norm_add₃_le.trans (add_le_add (add_le_add (RetainedUnit.norm_ntr_le_mul _ _) (RetainedUnit.norm_ntr_le_mul _ _)) (RetainedUnit.norm_ntr_le_mul _ _))
    _ ≤ (c * p) * (c * q) + (c * q) * (c * p) + (c * q) * (c * q) := by gcongr
    _ = c ^ 2 * (2 * p * q + q ^ 2) := by ring
    _ ≤ _ := by gcongr; exact two_mul_mul_le_of_le hp hpt

/-- One term at the move `X + Q` against the form at `X`. -/
theorem IsNearOneOnBlock.norm_aTerm_add_sub_le {V : Config N (L * m)} {y : Site m} (hL : Odd L) (hm : 2 ≤ m) (hV : IsNearOneOnBlock L V y) {x : blockPts L} (h1 : unitTransport L V y x = 1)
    {X Q : Form1 N (L * m)} {t : ℝ} (ht : t ≤ blockTransportRadius L / 1024) (hX : ‖X‖ ≤ t) (hQ : ‖Q‖ ≤ t) :
    ‖aTerm (unitTransport L (moveC V (X + Q)) y x * (unitTransport L V y x)⁻¹) - 1 / 2 * ntr (unitTransportLin L V y x X * unitTransportLin L V y x X)‖ ≤
      65536 / blockTransportRadius L ^ 3 * (4 * t * (siteNorm L y X ^ 2 + siteNorm L y Q ^ 2)) +
        1 / 2 * ((8 / blockTransportRadius L) ^ 2 * (t * siteNorm L y X ^ 2 + siteNorm L y Q ^ 2 / t + siteNorm L y Q ^ 2)) := by
  have ha := blockTransportRadius_pos L
  have hp0 := siteNorm_nonneg y X
  have hq0 := siteNorm_nonneg y Q
  have hpt := (siteNorm_le_norm y X).trans hX
  have hqt := (siteNorm_le_norm y Q).trans hQ
  have hpq := siteNorm_add_le y X Q
  have hl (B : Form1 N (L * m)) : ‖unitTransportLin L V y x B‖ ≤ 8 / blockTransportRadius L * siteNorm L y B := by
    rw [← unitTransportLin_restrictOn hL hm hV x B]
    exact hV.norm_unitTransportLin_le_norm hL hm h1 _
  -- the change of the form
  have h5 := norm_ntr_add_sq_sub_le (c := 8 / blockTransportRadius L) (by positivity) hp0 hq0 hpt (hl X) (hl Q)
  rw [← map_add] at h5
  -- the term at `X + Q` to the third order
  have hb : ‖X + Q‖ ≤ blockTransportRadius L / 512 := (norm_add_le _ _).trans (by linarith only [hX, hQ, ht])
  have h := hV.norm_aTerm_sub_le_norm hL hm h1 (B := Form1.restrictOn (Bm (scaleSite L y) (L / 2)) (X + Q)) ((siteNorm_le_norm y (X + Q)).trans hb)
  rw [unitTransport_moveC_restrictOn hL hm, unitTransportLin_restrictOn hL hm hV] at h
  obtain ⟨p, hp⟩ : ∃ p, p = siteNorm L y X := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = siteNorm L y Q := ⟨_, rfl⟩
  rw [← hp, ← hq] at hpq h5 ⊢
  rw [← hp] at hp0 hpt
  rw [← hq] at hq0 hqt
  have h3 : (p + q) ^ 3 ≤ 4 * t * (p ^ 2 + q ^ 2) := by
    have h4 : (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by linarith only [sq_nonneg (p - q)]
    calc (p + q) ^ 3 = (p + q) * (p + q) ^ 2 := by ring
      _ ≤ (2 * t) * (2 * (p ^ 2 + q ^ 2)) := mul_le_mul (by linarith only [hpt, hqt]) h4 (sq_nonneg _) (by linarith only [hp0, hpt])
      _ = _ := by ring
  have h2 := h.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hpq 3).trans h3) (by positivity))
  have h6 : ‖(1 / 2 : ℂ) * (ntr (unitTransportLin L V y x (X + Q) * unitTransportLin L V y x (X + Q)) - ntr (unitTransportLin L V y x X * unitTransportLin L V y x X))‖ ≤
      1 / 2 * ((8 / blockTransportRadius L) ^ 2 * (t * p ^ 2 + q ^ 2 / t + q ^ 2)) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left h5 (by norm_num)
  have h7 := (norm_add_le _ _).trans (add_le_add h2 h6)
  rwa [mul_sub, sub_add_sub_cancel] at h7

/-- **The gauge fixing to the third order** (Core, the remark after `def:unit-form`): at a configuration near `id` on the blocks of the points `ys`, whose transports there are `id`, and
at the move `X + Q` with `∑_b |Q(b)|² ≤ K t² ∑_b |X(b)|²`, the gauge fixing is `½ 𝐆^{(2)}(X)` up to a multiple of `t ∑_b |X(b)|²`. -/
theorem norm_unitGaugeFixing_add_sub_le [NeZero m] (hL : Odd L) (hm : 2 ≤ m) {V : Config N (L * m)} {ys : Finset (Site m)} (hV : ∀ y ∈ ys, IsNearOneOnBlock L V y)
    (h1 : ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L, unitTransport L V y x = 1) {X Q : Form1 N (L * m)} {t K : ℝ} (hK : 0 ≤ K) (ht : t ≤ blockTransportRadius L / 1024) (hX : ‖X‖ ≤ t) (hQ : ‖Q‖ ≤ t)
    (hQs : ∑ b : Fin 4 × Site (L * m), ‖Q b.1 b.2‖ ^ 2 ≤ K * t ^ 2 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2) :
    ‖unitGaugeFixing L V ys (X + Q) - 1 / 2 * unitGaugeForm L V ys X X‖ ≤ gaugeThirdConst L K * (t * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2) := by
  have ha := blockTransportRadius_pos L
  have ha1 := blockTransportRadius_le L
  have ht0 : 0 ≤ t := (norm_nonneg X).trans hX
  have ht1 : t ≤ 1 := by linarith only [ht, ha1]
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs1 : ∑ y ∈ ys, siteNorm L y X ^ 2 ≤ 8 * P := hP ▸ sum_siteNorm_sq_le hL ys X
  have hs2 : ∑ y ∈ ys, siteNorm L y Q ^ 2 ≤ 8 * (K * t ^ 2 * P) := (sum_siteNorm_sq_le hL ys Q).trans (mul_le_mul_of_nonneg_left (hP ▸ hQs) (by norm_num))
  have hs3 : (∑ y ∈ ys, siteNorm L y Q ^ 2) / t ≤ 8 * (K * t * P) := by
    rcases ht0.eq_or_lt with rfl | ht2
    · simp
    · rw [div_le_iff₀ ht2]
      exact hs2.trans_eq (by ring)
  have ht2 : K * t ^ 2 * P ≤ K * t * P := by
    have : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht0 ht1
    gcongr
  have ht3 : K * t ^ 2 * P ≤ K * P := by
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    calc K * t ^ 2 * P ≤ K * 1 * P := by gcongr
      _ = _ := by ring
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = 65536 / blockTransportRadius L ^ 3 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = (8 / blockTransportRadius L) ^ 2 := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := hc₃ ▸ by positivity
  have hc₂0 : 0 ≤ c₂ := hc₂ ▸ by positivity
  have hcard : ((blockPtsNonCentre L).card : ℝ) ≤ ((2 * (L / 2) + 1) ^ 4 : ℕ) := by
    refine Nat.cast_le.2 ((card_le_univ _).trans_eq ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hterm : ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L,
      ‖aTerm (unitTransport L (moveC V (X + Q)) y x * (unitTransport L V y x)⁻¹) - 1 / 2 * ntr (unitTransportLin L V y x X * unitTransportLin L V y x X)‖ ≤
        c₃ * (4 * t * (siteNorm L y X ^ 2 + siteNorm L y Q ^ 2)) + 1 / 2 * (c₂ * (t * siteNorm L y X ^ 2 + siteNorm L y Q ^ 2 / t + siteNorm L y Q ^ 2)) := fun y hy x hx ↦
    hc₃ ▸ hc₂ ▸ (hV y hy).norm_aTerm_add_sub_le hL hm (h1 y hy x hx) ht hX hQ
  have hsum : ∑ y ∈ ys, (c₃ * (4 * t * (siteNorm L y X ^ 2 + siteNorm L y Q ^ 2)) + 1 / 2 * (c₂ * (t * siteNorm L y X ^ 2 + siteNorm L y Q ^ 2 / t + siteNorm L y Q ^ 2))) =
      c₃ * (4 * t * (∑ y ∈ ys, siteNorm L y X ^ 2 + ∑ y ∈ ys, siteNorm L y Q ^ 2)) +
        1 / 2 * (c₂ * (t * ∑ y ∈ ys, siteNorm L y X ^ 2 + (∑ y ∈ ys, siteNorm L y Q ^ 2) / t + ∑ y ∈ ys, siteNorm L y Q ^ 2)) := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_div]
  have hform : unitGaugeFixing L V ys (X + Q) - 1 / 2 * unitGaugeForm L V ys X X = ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
      (aTerm (unitTransport L (moveC V (X + Q)) y x * (unitTransport L V y x)⁻¹) - 1 / 2 * ntr (unitTransportLin L V y x X * unitTransportLin L V y x X)) := by
    simp only [unitGaugeFixing_apply, unitGaugeForm_apply, sum_sub_distrib, mul_sum]
  rw [hform, ← hP]
  calc _ ≤ ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L, (c₃ * (4 * t * (siteNorm L y X ^ 2 + siteNorm L y Q ^ 2)) + 1 / 2 * (c₂ * (t * siteNorm L y X ^ 2 + siteNorm L y Q ^ 2 / t + siteNorm L y Q ^ 2))) :=
        (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ (norm_sum_le _ _).trans (sum_le_sum (hterm y hy)))
    _ = ((blockPtsNonCentre L).card : ℝ) * ∑ y ∈ ys, (c₃ * (4 * t * (siteNorm L y X ^ 2 + siteNorm L y Q ^ 2)) + 1 / 2 * (c₂ * (t * siteNorm L y X ^ 2 + siteNorm L y Q ^ 2 / t + siteNorm L y Q ^ 2))) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (L / 2) + 1) ^ 4 : ℕ) * (c₃ * (4 * t * (8 * P + 8 * (K * P))) + 1 / 2 * (c₂ * (t * (8 * P) + 8 * (K * t * P) + 8 * (K * t * P)))) := by
        rw [hsum]
        have hs4 := hs2.trans (mul_le_mul_of_nonneg_left ht3 (by norm_num))
        have hs5 := hs2.trans (mul_le_mul_of_nonneg_left ht2 (by norm_num))
        have hn1 : 0 ≤ ∑ y ∈ ys, siteNorm L y X ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        have hn2 : 0 ≤ ∑ y ∈ ys, siteNorm L y Q ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        gcongr
    _ = _ := by rw [gaugeThirdConst, ← hc₃, ← hc₂]; ring

end CoreLean.WilsonLoop

end
