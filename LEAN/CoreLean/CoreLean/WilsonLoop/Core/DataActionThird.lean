module

public import CoreLean.CubicCauchy
public import CoreLean.NearSecond
public import CoreLean.WilsonLoop.Core.ComparisonAction
public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# The terms of the third order of the least action

Core (`BALABAN_CORE.tex`), `lem:data-action-third`: for the least action `Φ` of `lem:data-action` and real rows `B` with `‖B‖_∞ ≤ ¼ r_⋆` which vanish on the bonds of `Γ_0`, the difference of `Φ(B)` and its Taylor polynomial of the second
order at `0` is at most `C_Φ ‖B‖_∞ ∑_c ‖B(c)‖²`.

* `RetainedSupportedInnerBackgroundAt.norm_sndFDeriv_le`: the second derivative of the move in the direction of the rows twice, at a site `x`: at most the square of the moment of the rows with half of the decay.
* `RetainedSupportedInnerBackgroundAt.norm_dataAction_sub_fderiv_le`: the least action is linear up to `C |z|² ∑_c ‖B(c)‖²` at the rows `zB`.
* `RetainedSupportMovedMinimiserAt.norm_dataAction_taylor_two_le`: the lemma.

The proof differs from the Core's, which bounds the third derivative of `Φ` at three bonds and needs the number `r₁(1/12, δ₂)` of `lem:summation`.
Here each plaquette is expanded to the first order along the disc `z ↦ zB`, `|z| ≤ ½ r_⋆ ‖B‖⁻¹`, on which the error is at most `C |z|² ∑_c ‖B(c)‖²`, and Cauchy's estimate on this disc gives the factor `‖B‖_∞ / r_⋆` of the remainder of the third order.
So the number `r₁(½, δ₂)` of the setting suffices, and complex rows are admitted.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MovedPlaquette LatticePaths RetainedUnit

/-- **The term of a moved plaquette to the first order** (Core, `prop:wilson-terms`, steps (4) and (6)): for a form of the size `ρ ≤ 1/1024` at the plaquette the error is at most `262200 ρ² (a₀/a)⁴`. -/
theorem norm_actionTerm_expMul_sub_fderiv_le {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {U : Config N n} {A : Form1 N n} {μ ν : Fin 4} {x : Site n} {η a ρ α : ℝ} (hU : LatticeKappa.IsGField G U) (hη : 0 < η) (ha : η ≤ a)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) (hP : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (η / a) ^ 2) (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 1024)
    (hA : IsPlaquetteFormBound U A η a ρ μ ν x) :
    ‖actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x - fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A‖ ≤ 262200 * ρ ^ 2 * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have h1 := norm_actionTerm_expMul_sub_le hU hη ha hα hαs hP hρ hρs hA
  have h2 : ‖D1 (η : ℂ) U A μ ν x‖ ≤ 2 * ρ / a ^ 2 := (le_div_iff₀' (by positivity)).2 hA.sq_mul_norm_D1_le
  have h3 : ‖(η : ℂ) ^ 4 / 2 * ntr (D1 (η : ℂ) U A μ ν x ^ 2)‖ ≤ 2 * ρ ^ 2 * (η / a) ^ 4 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, Complex.norm_ofNat, sq (D1 (η : ℂ) U A μ ν x)]
    calc η ^ 4 / 2 * ‖ntr (D1 (η : ℂ) U A μ ν x * D1 (η : ℂ) U A μ ν x)‖ ≤ η ^ 4 / 2 * ((2 * ρ / a ^ 2) * (2 * ρ / a ^ 2)) := by
          gcongr
          exact (norm_ntr_le_mul _ _).trans (mul_le_mul h2 h2 (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  have hα' : α ≤ 1 / 512 := le_trans (le_mul_of_one_le_left hα (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N))) hαs
  have h4 : 2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α ≤ 262198 * ρ ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left hρs (sq_nonneg ρ)
    have h6 := mul_le_mul_of_nonneg_left hα' (sq_nonneg ρ)
    linarith only [h5, h6, sq_nonneg ρ]
  have h7 := norm_add_le (actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x - fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A - (η : ℂ) ^ 4 / 2 * ntr (D1 (η : ℂ) U A μ ν x ^ 2))
    ((η : ℂ) ^ 4 / 2 * ntr (D1 (η : ℂ) U A μ ν x ^ 2))
  rw [sub_add_cancel] at h7
  have h8 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (η / a) ^ 4)
  linarith only [h1, h3, h7, h8]

/-! ### Holomorphic functions on a line -/

section Line

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative of a holomorphic function along the line of `B`, near `0`. -/
theorem _root_.AnalyticAt.eventually_hasDerivAt_line {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (B : E) : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w : ℂ ↦ f (w • B)) (fderiv ℂ f (z • B) B) z := by
  have hl : Tendsto (fun w : ℂ ↦ w • B) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ B)
  filter_upwards [hl.eventually hf.eventually_analyticAt] with z hz
  exact hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z (by simpa using (hasDerivAt_id z).smul_const B)

/-- **Two holomorphic functions which agree on a line** have the same first and second derivatives along it. -/
theorem fderiv_two_eq_of_eventually_eq_line {f g : E → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) {B : E} (h : ∀ᶠ z in 𝓝 (0 : ℂ), f (z • B) = g (z • B)) :
    fderiv ℂ f 0 B = fderiv ℂ g 0 B ∧ fderiv ℂ (fderiv ℂ f) 0 B B = fderiv ℂ (fderiv ℂ g) 0 B B := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℂ f (z • B) B = fderiv ℂ g (z • B) B := by
    filter_upwards [hf.eventually_hasDerivAt_line B, hg.eventually_hasDerivAt_line B, h.eventually_nhds] with z h2 h3 h4
    exact h2.unique (h3.congr_of_eventuallyEq h4)
  have h2 : ∀ {k : E → ℂ}, AnalyticAt ℂ k 0 → HasDerivAt (fun z : ℂ ↦ fderiv ℂ k (z • B) B) (fderiv ℂ (fderiv ℂ k) 0 B B) 0 := fun hk ↦
    ((hasDerivAt_fderiv_ray hk B).clm_apply (hasDerivAt_const 0 B)).congr_deriv (by simp)
  refine ⟨?_, (h2 hf).unique ((h2 hg).congr_of_eventuallyEq h1)⟩
  have h3 := h1.self_of_nhds
  rwa [zero_smul] at h3

/-- **The remainder of the third order by Cauchy's estimate**: a holomorphic function which is linear up to `K|z|²` on the disc `z ↦ zB`, `|z| < R`, `R ≥ 2`, differs at `B` from its Taylor polynomial of the second order by at most `2K/R`. -/
theorem norm_taylor_two_le_of_line {Φ : E → ℂ} {B : E} {R K : ℝ} (hR : 2 ≤ R) (hK : 0 ≤ K) (h0 : Φ 0 = 0) (han : ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ Φ (z • B)) (h : ∀ z : ℂ, ‖z‖ < R → ‖Φ (z • B) - z * fderiv ℂ Φ 0 B‖ ≤ ‖z‖ ^ 2 * K) :
    ‖Φ B - fderiv ℂ Φ 0 B - 1 / 2 * fderiv ℂ (fderiv ℂ Φ) 0 B B‖ ≤ 2 * K / R := by
  have hR0 : 0 < R := by linarith only [hR]
  have ha0 : AnalyticAt ℂ Φ 0 := by simpa using han 0 (by simpa using hR0)
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, q = fun z ↦ Φ (z • B) - z * fderiv ℂ Φ 0 B := ⟨_, rfl⟩
  have hqa : AnalyticOnNhd ℂ q (Metric.ball 0 R) := fun z hz ↦ by
    rw [hq]
    exact ((han z (mem_ball_zero_iff.1 hz)).comp_of_eq (f := fun w : ℂ ↦ w • B) (analyticAt_id.smul analyticAt_const) rfl).sub (analyticAt_id.mul analyticAt_const)
  have h1 := hqa.norm_taylor_remainder_two_le_of_ball hR0 (M := R ^ 2 * K) (v := 1) (fun z hz ↦ by
    rw [hq]
    exact (h z (mem_ball_zero_iff.1 hz)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le 2) hK)) (by rw [norm_one]; linarith only [hR])
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt q (fderiv ℂ Φ (z • B) B - fderiv ℂ Φ 0 B) z := by
    filter_upwards [ha0.eventually_hasDerivAt_line B] with z hz
    rw [hq]
    exact (hz.sub ((hasDerivAt_id z).mul_const (fderiv ℂ Φ 0 B))).congr_deriv (by rw [one_mul])
  have hd1 : fderiv ℂ q 0 1 = 0 := by
    have h2 := hd.self_of_nhds.deriv
    rwa [zero_smul, sub_self] at h2
  have hd2 : fderiv ℂ (fderiv ℂ q) 0 1 1 = fderiv ℂ (fderiv ℂ Φ) 0 B B := by
    have h2 : HasDerivAt (fun z ↦ fderiv ℂ q z 1) (fderiv ℂ (fderiv ℂ q) 0 1 1) 0 :=
      ((hqa 0 (Metric.mem_ball_self hR0)).fderiv.differentiableAt.hasFDerivAt.hasDerivAt.clm_apply (hasDerivAt_const 0 (1 : ℂ))).congr_deriv (by simp)
    have h3 : HasDerivAt (fun z : ℂ ↦ fderiv ℂ Φ (z • B) B - fderiv ℂ Φ 0 B) (fderiv ℂ (fderiv ℂ Φ) 0 B B) 0 :=
      (((hasDerivAt_fderiv_ray ha0 B).clm_apply (hasDerivAt_const 0 B)).congr_deriv (by simp)).sub_const _
    exact h2.unique (h3.congr_of_eventuallyEq (hd.mono fun z hz ↦ hz.deriv))
  have hq0 : q 0 = 0 := by rw [hq]; simp [h0]
  have hq1 : q 1 = Φ B - fderiv ℂ Φ 0 B := by rw [hq]; simp
  rw [zero_add, hq0, hq1, hd1, hd2, sub_zero, sub_zero, norm_one, smul_eq_mul, ← one_div] at h1
  refine h1.trans_eq ?_
  field_simp

end Line

end CoreLean.WilsonLoop

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths PairConcrete WalkLocal BlockFormDirichlet WilsonLoop WalkFamilies SmallFieldBlocks RetainedSmallField MovedPlaquette BlockFormDirichlet.LayerBump BlockHolonomies

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "row" => Pi.single (M := fun _ : LBond S => Mat)

/-! ### Sums over the bonds of the layers -/

/-- **The sum over the bonds of the layers with half of the decay** (Core, `eq:summation`): a point is the first end of at most eight positive bonds of the layers. -/
theorem sum_exp_half_dF_initialFine_le {δ : ℝ} (hδ : 0 < δ) (hRM : S.L ≤ S.R * S.L ^ S.mM) (hs : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ c : LBond S, Real.exp (-(δ / 2) * S.dF y.val (initialFine S c)) ≤ 8 * summationC1 S.L (1 / 2) δ := by
  classical
  obtain ⟨e, he⟩ : ∃ e : LBond S → Bp S × (Bool × Fin 4), ∀ c, e c = (⟨initialFine S c, (retained_background_start S hRM c).1⟩, decide (c.scale = S.toDomSeq.sc (initialFine S c)), c.val.2.2) := ⟨_, fun _ ↦ rfl⟩
  have hinj : Function.Injective e := by
    intro c c' h
    rw [he, he] at h
    have hx : initialFine S c = initialFine S c' := congrArg (fun a ↦ a.1.val) h
    have hy : c.val.2.1 = c'.val.2.1 := by rw [← ef_initialFine S c, ← ef_initialFine S c', hx]
    have hdir : c.val.2.2 = c'.val.2.2 := congrArg (fun a ↦ a.2.2) h
    have hTag : decide (c.scale = S.toDomSeq.sc (initialFine S c)) = decide (c'.scale = S.toDomSeq.sc (initialFine S c')) := congrArg (fun a ↦ a.2.1) h
    have he' : c.scale = c'.scale := by
      have h1 := (retained_background_start S hRM c).2
      have h2 := (retained_background_start S hRM c').2
      rw [← hx] at h2 hTag
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2] at hTag
      · simp [h1, h2] at hTag
      · exact h1.trans h2.symm
    exact Subtype.ext (Prod.ext he' (Prod.ext hy hdir))
  have h1 : ∀ c : LBond S, Real.exp (-(δ / 2) * S.dF y.val (initialFine S c)) = Real.exp (-(δ / 2) * S.dF y.val (e c).1.val) := fun c ↦ by rw [he]
  calc ∑ c : LBond S, Real.exp (-(δ / 2) * S.dF y.val (initialFine S c)) = ∑ c : LBond S, Real.exp (-(δ / 2) * S.dF y.val (e c).1.val) := sum_congr rfl fun c _ ↦ h1 c
    _ = ∑ z ∈ univ.map ⟨e, hinj⟩, Real.exp (-(δ / 2) * S.dF y.val z.1.val) := by rw [sum_map]; rfl
    _ ≤ ∑ z : Bp S × (Bool × Fin 4), Real.exp (-(δ / 2) * S.dF y.val z.1.val) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le
    _ = 8 * ∑ z ∈ detB S.toDomSeq, Real.exp (-(1 / 2 * δ * S.dF y.val z)) := by
        rw [Fintype.sum_prod_type, ← sum_coe_sort (detB S.toDomSeq), mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        dsimp only
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, show -(δ / 2) * S.dF y.val z.val = -(1 / 2 * δ * S.dF y.val z.val) by ring]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (S.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ hs y.property) (by norm_num)

/-- **The square of the moment of the rows** by the test of Schur: with half of the decay, the squares of the moments at the plaquettes have the sum `128 c₁² ∑_c ‖B(c)‖²`. -/
theorem sum_sq_retainedComparisonMoment_le {δ : ℝ} (hδ : 0 < δ) (hRM : S.L ≤ S.R * S.L ^ S.mM) (hs : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (B : Rows) :
    ∑ p : Fine × Fin 4 × Fin 4, retainedComparisonMoment S (δ / 2) univ B (blockPoint p.1) ^ 2 * (a0 S / vectorBlockSpacing S p.1) ^ 4 ≤ 128 * summationC1 S.L (1 / 2) δ ^ 2 * ∑ c, ‖B c‖ ^ 2 := by
  have hc := summationC1_nonneg S.L (1 / 2) δ
  have h1 : ∀ x : Fine, retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2 ≤ 8 * summationC1 S.L (1 / 2) δ * ∑ c, Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq x))) * ‖B c‖ ^ 2 := fun x ↦ by
    have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun c ↦ Real.exp (-(δ / 2) * S.dF (blockPoint x).val (initialFine S c)) * ‖B c‖) (f := fun c ↦ Real.exp (-(δ / 2) * S.dF (blockPoint x).val (initialFine S c)))
      (g := fun c ↦ Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq x))) * ‖B c‖ ^ 2) (fun c _ ↦ (Real.exp_pos _).le) (fun c _ ↦ by positivity) fun c _ ↦ by
        rw [S.dF_comm (initialFine S c), blockPoint_coe, show -(1 / 2 * δ * S.dF (bc S.toDomSeq x) (initialFine S c)) = -(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c) by ring]
        exact le_of_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_right (sum_exp_half_dF_initialFine_le hδ hRM hs _) (sum_nonneg fun c _ ↦ by positivity))
  calc ∑ p : Fine × Fin 4 × Fin 4, retainedComparisonMoment S (δ / 2) univ B (blockPoint p.1) ^ 2 * (a0 S / vectorBlockSpacing S p.1) ^ 4
      = 16 * ∑ x : Fine, retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2 * (a0 S / vectorBlockSpacing S x) ^ 4 := by
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        simp
    _ ≤ 16 * ∑ x : Fine, 8 * summationC1 S.L (1 / 2) δ * (∑ c, Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq x))) * ‖B c‖ ^ 2) * (a0 S / vectorBlockSpacing S x) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (h1 x) (by positivity)) (by norm_num)
    _ = 128 * summationC1 S.L (1 / 2) δ * ∑ c, ‖B c‖ ^ 2 * ∑ x : Fine, Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq x))) * (a0 S / vectorBlockSpacing S x) ^ 4 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_congr rfl fun x _ ↦ by ring
    _ ≤ 128 * summationC1 S.L (1 / 2) δ * ∑ c, ‖B c‖ ^ 2 * summationC1 S.L (1 / 2) δ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (sum_exp_neg_dF_mul_pow_le hδ hs (retained_background_start S hRM c).1) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [← sum_mul]; ring

/-! ### The second derivative of the move -/

variable [NeZero N] {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → (Matrix (Fin N) (Fin N) ℂ)} {F : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)} {r δ β b b' : ℝ}

/-- **The second derivative of the move at two bonds** (Core, the proof of `lem:data-action-third`, "the second derivative decays"): by Cauchy's estimate in the direction of either bond and the symmetry of the second derivative, for a linear
map `T` of the forms which reads the value and the gradient at a site `x`. -/
theorem RetainedSupportedInnerBackgroundAt.norm_sndFDeriv_single_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') [DecidableEq (LBond S)] (hb : 0 ≤ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : Forms →L[ℂ] E) (x : Fine)
    (hT : ∀ K, ‖T K‖ ≤ sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ K i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U K i x‖) {X : Rows} (hX : ∀ c, X c ∈ G.lieC) (hXr : ‖X‖ < r)
    (c₁ c₂ : LBond S) {Z₁ Z₂ : Mat} (hZ₁ : Z₁ ∈ G.lieC) (hZ₂ : Z₂ ∈ G.lieC) :
    ‖T (fderiv ℂ (fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F)) X (row c₁ Z₁) (row c₂ Z₂))‖ ≤ b / (r - ‖X‖) *
      ((Real.exp (-(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₁)) * ‖Z₁‖) * (Real.exp (-(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₂)) * ‖Z₂‖)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedSupportedComparisonSolution hG Ω U V D F := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = r - ‖X‖ := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; linarith only [hXr]
  have hlie : ∀ (c : LBond S) {Z : Mat}, Z ∈ G.lieC → ∀ d, row c Z d ∈ G.lieC := fun c Z hZ d ↦ by
    rcases eq_or_ne d c with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact (G.lieCSubmodule hG).zero_mem
  -- one direction
  have key : ∀ (c c' : LBond S) {Z Z' : Mat}, Z ∈ G.lieC → Z' ∈ G.lieC → Z ≠ 0 → ‖T (fderiv ℂ (fderiv ℂ φ) X (row c Z) (row c' Z'))‖ ≤ b / R * ‖Z‖ * ‖Z'‖ * Real.exp (-δ * S.dF (bc S.toDomSeq x) (initialFine S c')) := by
    intro c c' Z Z' hZ hZ' hZ0
    have hn : 0 < ‖Z‖ := norm_pos_iff.2 hZ0
    have hline : ∀ t : ℂ, ‖t‖ ≤ R / ‖Z‖ → (∀ d, (X + t • row c Z) d ∈ G.lieC) ∧ ‖X + t • row c Z‖ ≤ r := fun t ht ↦
      ⟨fun d ↦ (G.lieCSubmodule hG).add_mem (hX d) ((G.lieCSubmodule hG).smul_mem t (hlie c hZ d)), by
        have h1 := norm_add_le X (t • row c Z)
        rw [norm_smul, Pi.norm_single] at h1
        have h2 := (le_div_iff₀ hn).1 ht
        linarith only [h1, h2, hR]⟩
    have h1 := NearCauchy.second_deriv_cauchy φ X (row c Z) (div_pos hR0 hn) (fun t ht ↦ hφ ▸ (hi.2 _ (hline t ht).1 (hline t ht).2).1) T (row c' Z')
      (M := b * Real.exp (-δ * S.dF (bc S.toDomSeq x) (initialFine S c')) * ‖Z'‖) fun t ht ↦ by
        have h2 := ((hi.2 _ (hline t ht.le).1 (hline t ht.le).2).2.2.2.2 c' (row c' Z') (hlie c' hZ') (fun d hd ↦ Pi.single_eq_of_ne hd _) (blockPoint x)).1 x (blockPoint_coe x).symm
        rw [Pi.norm_single, blockPoint_coe, sc_bc] at h2
        rw [hφ]
        exact (hT _).trans h2.1
    refine h1.trans_eq ?_
    field_simp
  have hD0 : ∀ c c', fderiv ℂ (fderiv ℂ φ) X (row c 0) (row c' Z₂) = 0 := fun c c' ↦ by rw [Pi.single_zero, map_zero, zero_apply]
  rw [← hφ, ← hR]
  have hrhs : 0 ≤ b / R * ((Real.exp (-(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₁)) * ‖Z₁‖) * (Real.exp (-(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₂)) * ‖Z₂‖)) := by positivity
  rcases eq_or_ne Z₁ 0 with rfl | h₁
  · rwa [hD0, map_zero, norm_zero]
  rcases eq_or_ne Z₂ 0 with rfl | h₂
  · rwa [Pi.single_zero (M := fun _ : LBond S => Mat) c₂, map_zero, map_zero, norm_zero]
  have hsymm : fderiv ℂ (fderiv ℂ φ) X (row c₂ Z₂) (row c₁ Z₁) = fderiv ℂ (fderiv ℂ φ) X (row c₁ Z₁) (row c₂ Z₂) :=
    ((show AnalyticAt ℂ φ X from hφ ▸ (hi.2 X hX hXr.le).1).contDiffAt.isSymmSndFDerivAt_of_omega).eq _ _
  have k₂ := key c₁ c₂ hZ₁ hZ₂ h₁
  have k₁ := key c₂ c₁ hZ₂ hZ₁ h₂
  rw [hsymm, mul_right_comm (b / R)] at k₁
  refine (le_exp_half_sum (norm_nonneg _) (by positivity) k₁ k₂).trans_eq ?_
  rw [show -δ * ((S.dF (bc S.toDomSeq x) (initialFine S c₁) + S.dF (bc S.toDomSeq x) (initialFine S c₂)) / 2) =
    -(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₁) + -(δ / 2) * S.dF (bc S.toDomSeq x) (initialFine S c₂) by ring, Real.exp_add]
  ring

/-- **The second derivative of the move in the direction of the rows twice** is at most the square of their moment with half of the decay. -/
theorem RetainedSupportedInnerBackgroundAt.norm_sndFDeriv_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') (hb : 0 ≤ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : Forms →L[ℂ] E) (x : Fine)
    (hT : ∀ K, ‖T K‖ ≤ sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ K i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U K i x‖) {X B : Rows} (hX : ∀ c, X c ∈ G.lieC) (hXr : ‖X‖ < r)
    (hB : ∀ c, B c ∈ G.lieC) :
    ‖T (fderiv ℂ (fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F)) X B B)‖ ≤ b / (r - ‖X‖) * retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2 := by
  classical
  have hBs := retained_background_direction_single_sum univ B fun c hc ↦ absurd (mem_univ c) hc
  have h1 : T (fderiv ℂ (fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F)) X B B) =
      ∑ c, ∑ c', T (fderiv ℂ (fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F)) X (row c (B c)) (row c' (B c'))) := by
    conv_lhs => rw [hBs]
    simp only [map_sum, ContinuousLinearMap.sum_apply]
    exact sum_comm
  rw [h1, sq, retainedComparisonMoment, sum_mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c' _ ↦ ?_)
  rw [blockPoint_coe]
  exact hi.norm_sndFDeriv_single_le hb T x hT hX hXr c c' (hB c) (hB c')

/-! ### The least action on a disc of rows -/

/-- **The move to the first order in the rows** on the disc `z ↦ zB`: the error is at most `|z|² (2b/r) m²`, `m` the moment of `B` with half of the decay. -/
theorem RetainedSupportedInnerBackgroundAt.norm_sub_smul_fderiv_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') (hb : 0 ≤ b) (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : Forms →L[ℂ] E) (x : Fine)
    (hT : ∀ K, ‖T K‖ ≤ sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ K i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U K i x‖) {B : Rows} (hB : ∀ c, B c ∈ G.lieC) {z : ℂ} (hz : ‖z‖ * ‖B‖ ≤ r / 2) :
    ‖T (retainedSupportedComparisonSolution hG Ω U V D F (z • B) - z • fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F) 0 B)‖ ≤ ‖z‖ ^ 2 * (2 * b / r * retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedSupportedComparisonSolution hG Ω U V D F := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * b / r * retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h0 : φ 0 = 0 := hφ ▸ hi.1
  rw [← hφ, ← hK]
  have hball : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, (∀ c, (w • B) c ∈ G.lieC) ∧ ‖w • B‖ ≤ r / 2 := fun w hw ↦
    ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem w (hB c), by rw [norm_smul]; exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hw) (norm_nonneg _)).trans hz⟩
  have han : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, AnalyticAt ℂ φ (w • B) := fun w hw ↦ hφ ▸ (hi.2 _ (hball w hw).1 ((hball w hw).2.trans (half_le_self hr.le))).1
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ w • B) B w := fun w ↦ by simpa using (hasDerivAt_id w).smul_const B
  have hz0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖z‖ := Metric.mem_closedBall_self (norm_nonneg z)
  have hzz : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.2 le_rfl
  -- the first derivative along the disc
  have h1 : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, HasDerivAt (fun w : ℂ ↦ T (fderiv ℂ φ (w • B) B)) (T (fderiv ℂ (fderiv ℂ φ) (w • B) B B)) w := fun w hw ↦ by
    have h2 := (han w hw).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt w (hl w)
    exact T.hasFDerivAt.comp_hasDerivAt w (h2.clm_apply (hasDerivAt_const w B) |>.congr_deriv (by simp))
  have h2 : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, ‖T (fderiv ℂ φ (w • B) B) - T (fderiv ℂ φ 0 B)‖ ≤ K * ‖z‖ := fun w hw ↦ by
    have h3 := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K) (fun v hv ↦ (h1 v hv).hasDerivWithinAt) (fun v hv ↦ ?_) hz0 hw
    · rw [zero_smul, sub_zero] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hK0)
    · obtain ⟨h4, h5⟩ := hball v hv
      rw [hφ, hK]
      refine (hi.norm_sndFDeriv_le hb T x hT h4 (h5.trans_lt (half_lt_self hr)) hB).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [show 2 * b / r = b / (r / 2) by field_simp]
      exact div_le_div_of_nonneg_left hb (by positivity) (by linarith only [h5])
  -- the move along the disc
  have h3 := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun w : ℂ ↦ T (φ (w • B)) - w • T (fderiv ℂ φ 0 B)) (C := K * ‖z‖)
    (fun v hv ↦ ((T.hasFDerivAt.comp_hasDerivAt v ((han v hv).differentiableAt.hasFDerivAt.comp_hasDerivAt v (hl v))).sub ((hasDerivAt_id v).smul_const (T (fderiv ℂ φ 0 B)))).hasDerivWithinAt)
    (fun v hv ↦ by rw [one_smul]; exact h2 v hv) hz0 hzz
  rw [zero_smul, zero_smul, h0, map_zero, sub_zero, sub_zero, sub_zero] at h3
  rw [map_sub, map_smul]
  exact h3.trans_eq (by ring)

/-- The bounds of a form at a site by its value and its gradient, for two linear maps. -/
theorem size_le_of_eval {K : Forms} {x : Fine} {d : ℝ} (h₁ : ‖((sp S.L S.k (S.toDomSeq.sc x) : ℝ) : ℂ) • evalX x K‖ ≤ d) (h₂ : ‖((sp S.L S.k (S.toDomSeq.sc x) ^ 2 : ℝ) : ℂ) • gradX (aC S) U x K‖ ≤ d) :
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ K i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U K i x‖ ≤ 2 * d := by
  have ha : 0 < sp S.L S.k (S.toDomSeq.sc x) := Lattices.sp_pos S.Lpos _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at h₁
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h₂
  have h₁' : sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ K i x‖ ≤ d := h₁
  have h₂' : sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U K i x‖ ≤ d := h₂
  linarith only [h₁', h₂']

/-- **The size of the move on the disc** in the unit of the layer: at most the moment of the rows with half of the decay, and at most `2b‖zB‖`. -/
theorem RetainedSupportedInnerBackgroundAt.size_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') (hb : 0 ≤ b) (hr : 0 < r) (hδ : 0 < δ) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hs : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {B : Rows} (hB : ∀ c, B c ∈ G.lieC) {z : ℂ} (hz : ‖z‖ * ‖B‖ ≤ r / 2) (x : Fine) :
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ retainedSupportedComparisonSolution hG Ω U V D F (z • B) i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U (retainedSupportedComparisonSolution hG Ω U V D F (z • B)) i x‖ ≤
      min (b * (‖z‖ * retainedComparisonMoment S (δ / 2) univ B (blockPoint x))) (2 * (b * (‖z‖ * ‖B‖))) := by
  classical
  have hzB : ∀ c, (z • B) c ∈ G.lieC := fun c ↦ (G.lieCSubmodule hG).smul_mem z (hB c)
  have hzn : ‖z • B‖ ≤ r := by rw [norm_smul]; exact hz.trans (half_le_self hr.le)
  have h0l : ∀ c, (0 : Rows) c ∈ G.lieC := fun c ↦ (G.lieCSubmodule hG).zero_mem
  refine le_min ?_ ?_
  · have h1 := (retained_comparison_segment hG U (retainedSupportedComparisonSolution hG Ω U V D F) hδ hb hRM hs (fun X hX hXr ↦ (hi.2 X hX hXr).1) (fun X hX hXr c A hA ↦ (hi.2 X hX hXr).2.2.2.2 c (row c A)
      (fun d ↦ by
        rcases eq_or_ne d c with rfl | h
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h]; exact (G.lieCSubmodule hG).zero_mem) (fun d hd ↦ Pi.single_eq_of_ne hd _)) 0 (z • B) h0l hzB (by rw [norm_zero]; exact hr.le) hzn univ
      (fun c hc ↦ absurd (mem_univ c) hc) (blockPoint x) x (blockPoint_coe x).symm).1
    rw [hi.1, sub_zero, sub_zero, blockPoint_coe, sc_bc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hb)
    rw [retainedComparisonMoment, retainedComparisonMoment, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (norm_nonneg _)
    have h2 := mul_nonneg hδ.le (S.dF_nonneg (blockPoint x).val (initialFine S c))
    linarith only [h2]
  · have h1 : backgroundFieldNorm U (retainedSupportedComparisonSolution hG Ω U V D F (z • B)) ≤ b * (‖z‖ * ‖B‖) := by rw [← norm_smul]; exact (hi.2 _ hzB hzn).2.2.2.1
    have ha : 0 < sp S.L S.k (S.toDomSeq.sc x) := Lattices.sp_pos S.Lpos _
    have hv := (vectorBlockSpacing_eq_sp S x).ge
    have h0 : 0 ≤ b * (‖z‖ * ‖B‖) := by positivity
    have h2 : ‖fun i ↦ retainedSupportedComparisonSolution hG Ω U V D F (z • B) i x‖ ≤ b * (‖z‖ * ‖B‖) / sp S.L S.k (S.toDomSeq.sc x) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' ha).2 ((mul_norm_le_backgroundFieldNorm hv i).trans h1)
    have h3 : ‖fun i ↦ retainedBackgroundGradient U (retainedSupportedComparisonSolution hG Ω U V D F (z • B)) i x‖ ≤ b * (‖z‖ * ‖B‖) / sp S.L S.k (S.toDomSeq.sc x) ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' (by positivity)).2 ((sq_mul_norm_Dfw_le_backgroundFieldNorm ha.le hv i.1 i.2).trans h1)
    have h4 := (le_div_iff₀' ha).1 h2
    have h5 := (le_div_iff₀' (pow_pos ha 2)).1 h3
    linarith only [h4, h5]

/-- **One plaquette on the disc of rows**: the term of the moved plaquette is linear in the rows up to `|z|² (262200b² + b/(64r)) m² (a₀/a_j)⁴`. -/
theorem RetainedSupportedInnerBackgroundAt.norm_actionTerm_sub_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') (hU : LatticeKappa.IsGField G U) (hb : 0 < b) (hr : 0 < r) (hδ : 0 < δ) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {B : Rows} (hB : ∀ c, B c ∈ G.lieC) (hB0 : B ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ * ‖B‖ ≤ r / 2) (hz' : 2 * (b * (‖z‖ * ‖B‖)) ≤ 1 / 1024) {α : ℝ} (hα : 0 ≤ α)
    (hαs : Real.sqrt N * α ≤ 1 / 512) {μ ν : Fin 4} {x : Fine} (hP : hs (((plaq U μ ν x : Matˣ) : Mat) - 1) ≤ α * (a0 S / vectorBlockSpacing S x) ^ 2) :
    ‖actionTerm (expMul (aC S) (retainedSupportedComparisonSolution hG Ω U V D F (z • B)) U) μ ν x - actionTerm U μ ν x -
        z * fderiv ℂ (fun X ↦ actionTerm (expMul (aC S) X U) μ ν x) 0 (fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F) 0 B)‖ ≤
      ‖z‖ ^ 2 * ((262200 * b ^ 2 + b / (64 * r)) * (retainedComparisonMoment S (δ / 2) univ B (blockPoint x) ^ 2 * (a0 S / vectorBlockSpacing S x) ^ 4)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = retainedSupportedComparisonSolution hG Ω U V D F (z • B) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V D F) 0 B := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = retainedComparisonMoment S (δ / 2) univ B (blockPoint x) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hB0
    rw [hm]
    exact sum_pos' (fun c _ ↦ by positivity) ⟨c, mem_univ c, mul_pos (Real.exp_pos _) (norm_pos_iff.2 hc)⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hav := a0_le_vectorBlockSpacing S x
  rw [vectorBlockSpacing_eq_sp] at hP hav ⊢
  rw [← hA, ← hK, ← hm]
  have hq : 0 ≤ (a0 S / sp S.L S.k (S.toDomSeq.sc x)) ^ 4 := by positivity
  -- the terms of the second order in the move
  have hsz := hi.size_le hb.le hr hδ hRM hSum hB hz x
  rw [← hA, ← hm] at hsz
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (b * (‖z‖ * m)) (1 / 1024) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by positivity) (by norm_num)
  have h1 := norm_actionTerm_expMul_sub_fderiv_le hU (a0_pos S) hav hα hαs hP hρ0 (hρ ▸ min_le_right _ _) (isPlaquetteFormBound_of_size_le hU (hsz.trans (by rw [hρ]; exact min_le_min_left _ hz')) μ ν)
  have h2 : 262200 * ρ ^ 2 ≤ 262200 * (b * (‖z‖ * m)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le (hρ ▸ min_le_left _ _) 2) (by norm_num)
  -- the terms of the second order of the move
  have ha : 0 < sp S.L S.k (S.toDomSeq.sc x) := Lattices.sp_pos S.Lpos _
  have h3 := hi.norm_sub_smul_fderiv_le hb.le hr (((sp S.L S.k (S.toDomSeq.sc x) : ℝ) : ℂ) • evalX x) x (fun K ↦ by
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]; exact le_add_of_nonneg_right (by positivity)) hB hz
  have h4 := hi.norm_sub_smul_fderiv_le hb.le hr (((sp S.L S.k (S.toDomSeq.sc x) ^ 2 : ℝ) : ℂ) • gradX (aC S) U x) x (fun K ↦ by
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left (by positivity)) hB hz
  rw [smul_apply, ← hA, ← hK, ← hm] at h3 h4
  have h5 := norm_fderiv_actionTerm_expMul_zero_le hU (a0_pos S) ha hP (isPlaquetteFormBound_of_size_le hU (size_le_of_eval h3 h4) μ ν)
  have h6 : 2 * (2 * (‖z‖ ^ 2 * (2 * b / r * m ^ 2))) * α ≤ ‖z‖ ^ 2 * (b / (64 * r)) * m ^ 2 := by
    have hα' : α ≤ 1 / 512 := le_trans (le_mul_of_one_le_left hα (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N))) hαs
    calc 2 * (2 * (‖z‖ ^ 2 * (2 * b / r * m ^ 2))) * α ≤ 2 * (2 * (‖z‖ ^ 2 * (2 * b / r * m ^ 2))) * (1 / 512) := by gcongr
      _ = _ := by field_simp; norm_num
  have h7 := mul_le_mul_of_nonneg_right h2 hq
  have h8 := mul_le_mul_of_nonneg_right h6 hq
  obtain ⟨T, hT⟩ : ∃ T : Forms →L[ℂ] ℂ, T = fderiv ℂ (fun X ↦ actionTerm (expMul (aC S) X U) μ ν x) 0 := ⟨_, rfl⟩
  have h1' : ‖actionTerm (expMul (aC S) A U) μ ν x - actionTerm U μ ν x - T A‖ ≤ 262200 * ρ ^ 2 * (a0 S / sp S.L S.k (S.toDomSeq.sc x)) ^ 4 := hT ▸ h1
  have h5' : ‖T (A - z • K)‖ ≤ 2 * (2 * (‖z‖ ^ 2 * (2 * b / r * m ^ 2))) * α * (a0 S / sp S.L S.k (S.toDomSeq.sc x)) ^ 4 := hT ▸ h5
  rw [← hT, show actionTerm (expMul (aC S) A U) μ ν x - actionTerm U μ ν x - z * T K = (actionTerm (expMul (aC S) A U) μ ν x - actionTerm U μ ν x - T A) + T (A - z • K) by
    rw [map_sub, map_smul, smul_eq_mul]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (h1'.trans h7) (h5'.trans h8)).trans_eq (by ring))

omit [NeZero N] in
open Classical in
/-- The complex action on a set of sites is a sum over its plaquettes. -/
theorem supportActionC_eq_sum (W : Set Fine) (U : Cfg) : supportActionC W U = ∑ p ∈ plaquettesIn (univ.filter (· ∈ W)), actionTerm U p.2.1 p.2.2 p.1 := by
  have h1 := plaquetteActionOn_eq_plaquetteAction_ite (univ.filter (· ∈ W)) (fun _ ↦ 1) U
  have h2 : (fun p : Fine × Fin 4 × Fin 4 ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ univ.filter (· ∈ W) then (1 : ℝ) else 0) = fun p ↦ if PlaqIn W p.2.1 p.2.2 p.1 then 1 else 0 := by
    funext p
    refine if_congr ?_ rfl rfl
    simp [plaqCorners, insert_subset_iff, PlaqIn]
  rw [supportActionC, ← h2, ← h1, plaquetteActionOn]
  exact sum_congr rfl fun p _ ↦ by simp

/-- **The least action on the disc of rows** is linear up to `C |z|² ∑_c ‖B(c)‖²` (the sum over the plaquettes by `eq:summation` and the test of Schur). -/
theorem RetainedSupportedInnerBackgroundAt.norm_dataAction_sub_fderiv_le (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b') (hU : LatticeKappa.IsGField G U) (hb : 0 < b) (hr : 0 < r) (hδ : 0 < δ) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hSum : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {W : Set Fine} {α : ℝ} (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j) ^ 2)) (hα : 0 ≤ α) (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512)
    {B : Rows} (hB : ∀ c, B c ∈ G.lieC) {z : ℂ} (hz : ‖z‖ * ‖B‖ ≤ r / 2) (hz' : 2 * (b * (‖z‖ * ‖B‖)) ≤ 1 / 1024) :
    ‖dataAction W U (retainedSupportedComparisonSolution hG Ω U V D F) (z • B) - z * fderiv ℂ (dataAction W U (retainedSupportedComparisonSolution hG Ω U V D F)) 0 B‖ ≤
      ‖z‖ ^ 2 * ((262200 * b ^ 2 + b / (64 * r)) * (128 * summationC1 S.L (1 / 2) δ ^ 2 * ∑ c, ‖B c‖ ^ 2)) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedSupportedComparisonSolution hG Ω U V D F := ⟨_, rfl⟩
  have h0 : φ 0 = 0 := hφ ▸ hi.1
  have hsum0 : 0 ≤ ∑ c, ‖B c‖ ^ 2 := sum_nonneg fun c _ ↦ sq_nonneg _
  rw [← hφ]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [zero_smul, dataAction_zero W U h0, zero_mul, sub_zero, norm_zero]; positivity
  rcases eq_or_ne B 0 with rfl | hB0
  · rw [smul_zero, dataAction_zero W U h0, map_zero, mul_zero, sub_zero, norm_zero]; positivity
  -- the derivative at the base
  have hd : fderiv ℂ (dataAction W U φ) 0 B = ∑ p ∈ plaquettesIn (univ.filter (· ∈ W)), fderiv ℂ (fun X ↦ actionTerm (expMul (aC S) X U) p.2.1 p.2.2 p.1) 0 (fderiv ℂ φ 0 B) := by
    have h1 : HasFDerivAt φ (fderiv ℂ φ 0) 0 := (show AnalyticAt ℂ φ 0 from hφ ▸ (hi.2 0 (fun c ↦ (G.lieCSubmodule hG).zero_mem) (by rw [norm_zero]; exact hr.le)).1).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun X ↦ ∑ p ∈ plaquettesIn (univ.filter (· ∈ W)), actionTerm (expMul (aC S) (φ X) U) p.2.1 p.2.2 p.1)
        (∑ p ∈ plaquettesIn (univ.filter (· ∈ W)), (fderiv ℂ (fun X ↦ actionTerm (expMul (aC S) X U) p.2.1 p.2.2 p.1) 0).comp (fderiv ℂ φ 0)) 0 :=
      HasFDerivAt.fun_sum fun p _ ↦ (show HasFDerivAt (fun X ↦ actionTerm (expMul (aC S) X U) p.2.1 p.2.2 p.1) _ (φ 0) by
        rw [h0]; exact (analyticAt_actionTerm_expMul (aC S) U 0 p.2.1 p.2.2 p.1).differentiableAt.hasFDerivAt).comp 0 h1
    have h3 : dataAction W U φ = fun X ↦ ∑ p ∈ plaquettesIn (univ.filter (· ∈ W)), actionTerm (expMul (aC S) (φ X) U) p.2.1 p.2.2 p.1 - supportActionC W U := funext fun X ↦ by rw [dataAction, supportActionC_eq_sum W (expMul _ _ _)]
    rw [h3, (h2.sub_const _).fderiv, _root_.sum_apply]
    rfl
  rw [hd, dataAction, supportActionC_eq_sum, supportActionC_eq_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  have hP' : ∀ j ≤ S.k, PlaqBoundHS U (((univ.filter (· ∈ W) : Finset Fine) : Set Fine) ∩ S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j) ^ 2) := by
    rw [coe_filter]
    simpa only [mem_univ, true_and, Set.ofPred_mem_eq] using hP
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p hp ↦ hφ ▸ hi.norm_actionTerm_sub_le hU hb hr hδ (by omega) hSum hB hB0 hz0 hz hz' (by positivity) hαs (hs_plaq_sub_one_le_of_mem_plaquettesIn hRM hα hP' hp)).trans ?_)
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans ?_ (sum_sq_retainedComparisonMoment_le hδ (by omega) hSum B)) (by positivity)) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦ by positivity

/-! ### The lemma -/

/-- **The number `C_Φ`** of `lem:data-action-third`, with `r_⋆` and `B₆` of `eq:data-action-numbers`. -/
def dataActionThirdBound (N L : ℕ) (Cd ε B₆ δ₂ : ℝ) : ℝ :=
  4 * ((262200 * B₆ ^ 2 + B₆ / (64 * dataActionRadius N L Cd ε B₆)) * (128 * summationC1 L (1 / 2) δ₂ ^ 2)) / dataActionRadius N L Cd ε B₆

theorem dataActionThirdBound_nonneg {L : ℕ} (hL : 0 < L) {Cd ε B₆ : ℝ} (hCd : 0 < Cd) (hε : 0 < ε) (hB₆ : 0 < B₆) (δ₂ : ℝ) : 0 ≤ dataActionThirdBound N L Cd ε B₆ δ₂ := by
  have h1 := dataActionRadius_pos (N := N) hL hCd hε hB₆
  unfold dataActionThirdBound
  positivity

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {W : Set (Site (SequenceAverages.N0 S))} {hΩ : S.IsWide Ω}

/-- **The terms of the third order of the least action** (Core, `lem:data-action-third`), with the numbers of `lem:data-action`: for rows `B` in `𝔤^c` with `‖B‖_∞ ≤ ¼ r_⋆` which vanish on the bonds of `Γ_0`, the least action `Φ` satisfies
`|Φ(B) - DΦ(0)[B] - ½ D²Φ(0)[B, B]| ≤ C_Φ ‖B‖_∞ ∑_c ‖B(c)‖²`.  The condition `α ≤ r_⋆` is that of `lem:data-action`. -/
theorem RetainedSupportMovedMinimiserAt.norm_dataAction_taylor_two_le {a C Cd ε B₆ α : ℝ} (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C) (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β B₆ b')
    (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α) (hα : 0 ≤ α) (hαr : α ≤ dataActionRadius N S.L Cd ε B₆) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (hL : (S.L : ℝ) ^ 3 ≤ B₆) (hδ : 0 < δ)
    (hSum : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR : 0 < dataActionRadius N S.L Cd ε B₆) (hr : dataActionRadius N S.L Cd ε B₆ < r) {B : Rows} (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ ≤ dataActionRadius N S.L Cd ε B₆ / 4)
    (hB0 : ∀ c : LBond S, c.scale = 0 → B c = 0) :
    let Φ := dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F)
    ‖Φ B - fderiv ℂ Φ 0 B - 1 / 2 * fderiv ℂ (fderiv ℂ Φ) 0 B B‖ ≤ dataActionThirdBound N S.L Cd ε B₆ δ * ‖B‖ * ∑ c, ‖B c‖ ^ 2 := by
  classical
  intro Φ
  have hl : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hB₆ : 1 ≤ B₆ := (one_le_pow₀ hl).trans hL
  have hB₆0 : 0 < B₆ := by linarith only [hB₆]
  have hr0 : 0 < r := hR.trans hr
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = dataActionRadius N S.L Cd ε B₆ := ⟨_, rfl⟩
  rw [← hϱ] at hR hr hBr hαr
  -- the third number of the radius
  have hϱ1 : ϱ * (2048 * N * (S.L : ℝ) ^ 4 * B₆) ≤ 1 := by
    have h1 : ϱ ≤ 1 / (2 * (1024 * N) * (S.L : ℝ) ^ 4 * B₆) := by rw [hϱ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ((le_div_iff₀ (by positivity)).1 h1).trans_eq' (by ring)
  have hL4 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 4 := pow_le_pow_right₀ hl (by norm_num)
  have hϱB : 2048 * (B₆ * ϱ) ≤ 1 := by
    refine le_trans ?_ hϱ1
    have h1 : 1 ≤ (N : ℝ) * (S.L : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hNr (one_le_pow₀ hl)
    calc 2048 * (B₆ * ϱ) ≤ 2048 * (B₆ * ϱ) * ((N : ℝ) * (S.L : ℝ) ^ 4) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  have hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 := by
    have h1 : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hNr]⟩
    have h2 : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ N * ((S.L : ℝ) ^ 4 * ϱ) := by gcongr
    have h3 : (N : ℝ) * ((S.L : ℝ) ^ 4 * ϱ) ≤ N * ((S.L : ℝ) ^ 4 * ϱ) * B₆ := le_mul_of_one_le_right (by positivity) hB₆
    linarith only [h2, h3, hϱ1]
  -- on the rows which vanish on the bonds of `Γ_0` the move is the inner solution
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedSupportedComparisonSolution hG Ω U V D F := ⟨_, rfl⟩
  have hext : ∀ z : ℂ, ‖z • B‖ < r → Φ (z • B) = dataAction W U φ (z • B) := fun z hz ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, h1⟩ := h.2.2 (z • B) hz fun c ↦ (G.lieCSubmodule hG).smul_mem z (hB c)
    have h2 := (h1 fun c hc ↦ by
      rw [Pi.smul_apply, hB0 c (by
        by_contra h0
        exact hc.2 (retained_of_scale_pos S Ω (by omega) (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero h0))), smul_zero]).1
    simp only [Φ, dataAction, h2, hφ]
  have h0l : ∀ c, (0 : Rows) c ∈ G.lieC := fun c ↦ (G.lieCSubmodule hG).zero_mem
  have hΦ0 : AnalyticAt ℂ Φ 0 := analyticAt_dataAction _ _ (h.2.2 0 (by rwa [norm_zero]) h0l).1
  have hφa : ∀ z : ℂ, ‖z • B‖ ≤ r → AnalyticAt ℂ (dataAction W U φ) (z • B) := fun z hz ↦ analyticAt_dataAction _ _ (hφ ▸ (hi.2 _ (fun c ↦ (G.lieCSubmodule hG).smul_mem z (hB c)) hz).1)
  have hφ0 : AnalyticAt ℂ (dataAction W U φ) 0 := by simpa using hφa 0 (by simpa using hr0.le)
  have hev : ∀ᶠ z in nhds (0 : ℂ), Φ (z • B) = dataAction W U φ (z • B) := by
    have h1 : Filter.Tendsto (fun z : ℂ ↦ ‖z • B‖) (nhds 0) (nhds 0) := (continuous_id.smul continuous_const).norm.tendsto' 0 0 (by simp)
    filter_upwards [h1.eventually (gt_mem_nhds hr0)] with z hz using hext z hz
  obtain ⟨e1, e2⟩ := fderiv_two_eq_of_eventually_eq_line hΦ0 hφ0 hev
  have e0 := hext 1 (by rw [one_smul]; linarith only [hBr, hr, hR])
  rw [one_smul] at e0
  rw [e0, e1, e2]
  have hsum0 : 0 ≤ ∑ c, ‖B c‖ ^ 2 := sum_nonneg fun c _ ↦ sq_nonneg _
  rcases eq_or_ne B 0 with rfl | hBne
  · rw [dataAction_zero W U (hφ ▸ hi.1)]; simp
  have hBn : 0 < ‖B‖ := norm_pos_iff.2 hBne
  -- the disc of the radius `ϱ/(2‖B‖)`
  obtain ⟨R, hRd⟩ : ∃ R, R = ϱ / (2 * ‖B‖) := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by rw [hRd, le_div_iff₀ (by positivity)]; linarith only [hBr]
  have hdisc : ∀ z : ℂ, ‖z‖ < R → ‖z‖ * ‖B‖ ≤ ϱ / 2 := fun z hz ↦ by
    rw [hRd, lt_div_iff₀ (by positivity)] at hz
    linarith only [hz]
  have key := norm_taylor_two_le_of_line (Φ := dataAction W U φ) (B := B) hR2 (K := (262200 * B₆ ^ 2 + B₆ / (64 * r)) * (128 * summationC1 S.L (1 / 2) δ ^ 2 * ∑ c, ‖B c‖ ^ 2)) (by positivity) (dataAction_zero W U (hφ ▸ hi.1))
    (fun z hz ↦ hφa z (by rw [norm_smul]; linarith only [hdisc z hz, hr, hR])) fun z hz ↦ hφ ▸ hi.norm_dataAction_sub_fderiv_le hU hB₆0 hr0 hδ hRM hSum (fun j hj ↦ (hreg j hj).1) hα hαs hB (by linarith only [hdisc z hz, hr])
      (by have h1 := mul_le_mul_of_nonneg_left (hdisc z hz) hB₆0.le; linarith only [h1, hϱB])
  refine key.trans ?_
  have h1 : B₆ / (64 * r) ≤ B₆ / (64 * ϱ) := div_le_div_of_nonneg_left hB₆0.le (by positivity) (by linarith only [hr])
  calc 2 * ((262200 * B₆ ^ 2 + B₆ / (64 * r)) * (128 * summationC1 S.L (1 / 2) δ ^ 2 * ∑ c, ‖B c‖ ^ 2)) / R
      ≤ 2 * ((262200 * B₆ ^ 2 + B₆ / (64 * ϱ)) * (128 * summationC1 S.L (1 / 2) δ ^ 2 * ∑ c, ‖B c‖ ^ 2)) / R := by
        have hR0 : 0 < R := by linarith only [hR2]
        gcongr
    _ = _ := by rw [dataActionThirdBound, ← hϱ, hRd]; field_simp; ring

/-- **The least action on a support with its terms of the third order** (Core, `lem:data-action`(i), (ii) and `lem:data-action-third`): the numbers are chosen before the sequence of domains.  The base has the regularity `α = B₃ε ≤ min{c₆L⁻², r_⋆}`
of `lem:data-action`; the rows are complex, bounded by `¼ r_⋆`, and vanish on the bonds of `Γ_0`. -/
theorem RetainedVariationalProblemOnSupportAt.exists_dataAction_third {L m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb : ℝ} (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb) (hL : 0 < L) (hR₂ : 4 * L ≤ R₂)
    (hB₃ : 0 ≤ B₃) (haV1 : 0 < aV1) :
    ∃ εₛ R C_G C_Φ ϱ : ℝ, 0 < εₛ ∧ 0 < R ∧ 1 ≤ C_G ∧ 0 ≤ C_Φ ∧
      ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM, S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
      let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
      let Wf := T.ef ⁻¹' W
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ εₛ → B₃ * ε ≤ 1 / (48 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2 → B₃ * ε ≤ R →
      ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N), (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε → SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ φ : (LBond T → Mat) → Form1 N (SequenceAverages.N0 T), IsDataAction hG Wf U V₀ aV0 (B₃ * ε) R C_G φ ∧
        ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ R / 4 → (∀ c : LBond T, c.scale = 0 → B c = 0) →
          ‖dataAction Wf U φ B - fderiv ℂ (dataAction Wf U φ) 0 B - 1 / 2 * fderiv ℂ (fderiv ℂ (dataAction Wf U φ)) 0 B B‖ ≤ C_Φ * ‖B‖ * ∑ c, ‖B c‖ ^ 2 := by
  obtain ⟨Cd, εₛ, B₆, B₆', δ₂, ϱ, Ccf, hCd, hε, hB₆, -, hδ₂, hR, hC, H⟩ := h.exists_dataAction hL hR₂ hB₃
  refine ⟨min εₛ aV1, dataActionRadius N L Cd εₛ (max B₆ ((L : ℝ) ^ 3)), dataActionGradientBound L B₆ δ₂, dataActionThirdBound N L Cd εₛ (max B₆ ((L : ℝ) ^ 3)) δ₂, max ϱ (summationR1 L (1 / 2) δ₂), lt_min hε haV1,
    dataActionRadius_pos hL (by linarith only [hCd]) hε (lt_max_of_lt_left hB₆), hC, dataActionThirdBound_nonneg hL (by linarith only [hCd]) hε (lt_max_of_lt_left hB₆) δ₂, ?_⟩
  intro S hSL hm hM hSR hϱ hw W hW T Wf ε hε0 hεs hα hαR V₀ U₀ hV hReg hMin U
  obtain ⟨hΩ, D, F, r, hRr, hmoved, hinner, -, hact⟩ := H S hSL hm hM hSR ((le_max_left _ _).trans hϱ) hw W hW ε hε0 (hεs.trans (min_le_left _ _)) hα V₀ U₀ hV hReg hMin
  -- the radius for the larger number
  have hRle : dataActionRadius N L Cd εₛ (max B₆ ((L : ℝ) ^ 3)) ≤ dataActionRadius N L Cd εₛ B₆ := by
    have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h1 := le_max_left B₆ ((L : ℝ) ^ 3)
    unfold dataActionRadius
    gcongr
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM := ((show 4 * S.L ≤ R₂ by rwa [hSL]).trans hTR).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hbase := (h.core.minimalOrbitAt_reblock hSL hm hM hw hW hV hε0 (hεs.trans (min_le_right _ _)) hReg).regular_of_minimal hMin
  have hsum : summationR1 T.L (1 / 2) δ₂ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    unfold T
    rw [retainedBaseReblock_R_mul_pow_mM, retainedBaseReblock_L]
    rw [← hSL] at hϱ
    exact (le_max_right _ _).trans hϱ
  subst L
  exact ⟨_, hact.mono hRle, fun B hB hBr hB0 ↦ hmoved.norm_dataAction_taylor_two_le (S := T) (hinner.mono_bound (le_max_left _ _)) (supportedConfigValue_isGField T G Wf U₀ hbase.1) hbase.2 (mul_nonneg hB₃ hε0) hαR hRM (le_max_right _ _) hδ₂ hsum
    (dataActionRadius_pos hL (by linarith only [hCd]) hε (lt_max_of_lt_left hB₆)) (hRle.trans_lt hRr) hB hBr hB0⟩

end CoreLean.RetainedVariational

end
