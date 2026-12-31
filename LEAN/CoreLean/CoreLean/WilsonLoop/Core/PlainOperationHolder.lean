module

public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.FT1
public import CoreLean.PairOperators
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.PlainChainFar

/-!
# The modulus of the relative logarithm

Core, `lem:chain-far`, `eq:chain-far-bound`. Apply Schwarz's lemma in the
direction of the difference of the two fields. The product estimate on
the disc then gives a bound proportional to the difference, including
for increments of the first differences.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {P E : Form1 N S.size} {a : ℝ} {x z : Site S.size} {γ : List (Bond S.size)}

omit [NeZero N] in
private theorem plainLine_norm {ι : Type*} [Fintype ι]
    (f g : ι → Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    ‖fun i ↦ f i + t • g i‖ ≤ ‖f‖ + ‖t‖ * ‖g‖ := by
  rw [← norm_smul]
  exact norm_add_le f (t • g)

omit [NeZero N] in
private theorem plainLine_unit (ha : 0 ≤ a) (t : ℂ) :
    unitNorm U (P + t • E) a x ≤ unitNorm U P a x + ‖t‖ * unitNorm U E a x := by
  simp only [unitNorm, gradU_add_smul, Pi.add_apply, Pi.smul_apply]
  have h₁ := plainLine_norm (fun i ↦ P i x) (fun i ↦ E i x) t
  have h₂ := plainLine_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U P i x)
    (fun i ↦ gradU (S.spacing 0 : ℂ) U E i x) t
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

omit [NeZero N] in
private theorem plainLine_increment (t : ℂ) :
    gradIncrement U (P + t • E) x z γ ≤
      gradIncrement U P x z γ + ‖t‖ * gradIncrement U E x z γ := by
  simp only [gradIncrement, gradU_add_smul, Ad_add, Ad_smul, add_sub_add_comm, ← smul_sub]
  exact plainLine_norm _ _ _

omit [NeZero N] in
private theorem plainLine_gradient (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    {t : ℂ} (h₁ : unitNorm U P a x ≤ 1 / 128) (h₂ : unitNorm U (P + t • E) a x ≤ 1 / 128)
    (i : Fin 4 × Fin 4) :
    AnalyticAt ℂ (fun s : ℂ ↦ gradU (S.spacing 0 : ℂ) U
      (movedForm (S.spacing 0) (P + s • E) (-P)) i x) t := by
  have ha' := (S.spacing_pos 0).le.trans ha
  have aux (y : Site S.size) (hy : ∀ A : Form1 N S.size,
      a * ‖A i.2 y‖ ≤ unitNorm U A a x) :
      AnalyticAt ℂ (fun s : ℂ ↦ movedForm (S.spacing 0) (P + s • E) (-P) i.2 y) t := by
    refine analyticAt_movedForm (S.spacing_pos 0) (A := fun s : ℂ ↦ P + s • E)
      (𝔄 := fun _ ↦ -P) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      analyticAt_const ?_
    simp only [Pi.neg_apply, norm_neg]
    have small (A : Form1 N S.size) : S.spacing 0 * ‖A i.2 y‖ ≤ unitNorm U A a x :=
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hy A)
    exact (add_le_add ((small _).trans h₂) ((small _).trans h₁)).trans_lt
      (by linarith only [Real.log_two_gt_d9])
  have h := aux x fun _ ↦ mul_norm_le_unitNorm ha' _
  have h' := aux (x + unit _ i.1) fun _ ↦ mul_norm_add_unit_le hU ha _ _
  unfold gradU Dfw Ad
  exact (((analyticAt_const.mul h').mul analyticAt_const).sub h).fun_const_smul

omit [NeZero N] in
/-- The scaled increment of the logarithm of
`exp(ia₀(P + E)) exp(-ia₀P)`. Here `ω` is the Hölder modulus of the
distance in units of `a`, and `K` is the constant of the interior estimate.
Only sites as far from `x` as the other endpoint enter the two size bounds. -/
theorem plainLog_increment (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hγ : IsShortest x z γ) {ω K ε : ℝ} (hω : S.spacing 0 * d1 x z / a ≤ ω)
    (hK : 0 ≤ K) (hε : 0 < ε) (hs : ε < 1 / 256)
    (hP : ∀ y, d1 x y ≤ d1 x z → unitNorm U P a y ≤ 1 / 256)
    (hE : ∀ y, d1 x y ≤ d1 x z → unitNorm U E a y ≤ ε)
    (hp : a ^ 2 * gradIncrement U P x z γ ≤ K * (1 / 256) * ω)
    (he : a ^ 2 * gradIncrement U E x z γ ≤ K * ε * ω) :
    a ^ 2 * gradIncrement U (movedForm (S.spacing 0) (P + E) (-P)) x z γ ≤
      (120 * K + 240) * ε * ω := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hw : 0 ≤ ω := le_trans (by have := S.spacing_pos 0; positivity) hω
  let R := 1 / 256 / ε
  have hR : 1 < R := (lt_div_iff₀ hε).2 (by simpa using hs)
  let F := fun t : ℂ ↦ movedForm (S.spacing 0) (P + t • E) (-P)
  have ht {t : ℂ} (h : t ∈ ball (0 : ℂ) R) : ‖t‖ * ε ≤ 1 / 256 :=
    (le_div_iff₀ hε).1 (mem_ball_zero_iff.1 h).le
  have hb {t : ℂ} (h : t ∈ ball (0 : ℂ) R) (y) (hy : d1 x y ≤ d1 x z) :
      unitNorm U (P + t • E) a y ≤ 1 / 128 :=
    (plainLine_unit ha'.le t).trans ((add_le_add (hP y hy)
      ((mul_le_mul_of_nonneg_left (hE y hy) (norm_nonneg _)).trans (ht h))).trans (by norm_num))
  have hF (t : ℂ) (h : t ∈ ball (0 : ℂ) R) :
      a ^ 2 * gradIncrement U (F t) x z γ ≤ (60 * K / 256 + 7680 / 128 ^ 2) * ω := by
    have hp' : ∀ y, d1 x y ≤ d1 x z → unitNorm U (-P) a y ≤ 1 / 128 :=
      fun y hy ↦ by rw [unitNorm_neg]; exact (hP y hy).trans (by norm_num)
    refine (sq_mul_gradIncrement_movedForm_le hU ha le_rfl hγ (hb h) hp').trans ?_
    rw [gradIncrement_neg]
    have hi := mul_le_mul_of_nonneg_left
      (plainLine_increment (U := U) (P := P) (E := E) (x := x) (z := z) (γ := γ) t) (sq_nonneg a)
    linarith only [hi, hp, mul_le_mul_of_nonneg_left he (norm_nonneg t),
      mul_le_mul_of_nonneg_right (ht h) (mul_nonneg hK hw), hω]
  have hzero : F 0 = 0 := by
    funext μ y
    simp only [F, zero_smul, add_zero, movedForm_apply, Pi.neg_apply, smul_neg,
      psi_eq_Log, BakerCampbellHausdorff.exp_mul_exp_neg ℂ, LogM_one, smul_zero, Pi.zero_apply]
  have hone : F 1 = movedForm (S.spacing 0) (P + E) (-P) := by simp [F]
  rw [← hone, gradIncrement, ← le_div_iff₀' (sq_pos_of_pos ha')]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  let f := fun t : ℂ ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (F t) i z) -
    gradU (S.spacing 0 : ℂ) U (F t) i x
  have hd : DifferentiableOn ℂ f (ball 0 R) := by
    intro t h
    have hg (y) (hy : d1 x y ≤ d1 x z) :
        AnalyticAt ℂ (fun u ↦ gradU (S.spacing 0 : ℂ) U (F u) i y) t :=
      plainLine_gradient hU ha ((hP y hy).trans (by norm_num)) (hb h y hy) i
    exact (((analyticAt_const.mul (hg z le_rfl)).mul analyticAt_const).sub
      (hg x (by simp [d1_self]))).differentiableAt.differentiableWithinAt
  have h0 : f 0 = 0 := by simp [f, hzero, gradU, Dfw, Ad]
  have H := PairOperators.schwarz_difference hR hd
    (B := (60 * K / 256 + 7680 / 128 ^ 2) * ω / a ^ 2)
    (fun t h ↦ (norm_le_pi_norm (fun j ↦ Ad (U.hol γ)
      (gradU (S.spacing 0 : ℂ) U (F t) j z) - gradU (S.spacing 0 : ℂ) U (F t) j x) i).trans
        ((le_div_iff₀' (sq_pos_of_pos ha')).2 (hF t h)))
  rw [h0, sub_zero] at H
  exact H.trans_eq (by unfold R; field_simp; ring)

open Lattices WalkFamilies SequenceIndex RetainedVariational GaugeGroup WalkLocal

variable {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {V : GField G S.size}

/-- The two comparison sizes on a cube give the modulus of the relative
logarithm with the size of the difference, by interior regularity. -/
theorem plainLog_of_size (D : DomainSeq S e he R) {j : ℕ} {β ε : ℝ}
    (hg : HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ j))
    (hr : 16 * S.L ^ j ≤ S.size) (hβ : 0 < β) (hb : β < 1)
    (hε : 0 < ε) (hs : ε < 1 / 256)
    (hp : ∀ y, dinf y x ≤ 4 * S.L ^ j → comparisonFieldSize V P (S.spacing j) y ≤ 1 / 256)
    (he : ∀ y, dinf y x ≤ 4 * S.L ^ j → comparisonFieldSize V E (S.spacing j) y ≤ ε)
    (hd : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ) :
    S.spacing j ^ 2 * gradIncrement V.toConfig (movedForm (S.spacing 0) (P + E) (-P)) x z γ ≤
      (120 * InteriorSchauder.CI β + 240) * ε * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have hL : 0 < (S.L : ℝ) := Nat.cast_pos.mpr S.L_pos
  have h₀ := S.spacing_pos 0
  have near (y) (hy : d1 x y ≤ d1 x z) : dinf y x ≤ 4 * S.L ^ j := by
    rw [dinf_comm]
    exact ((dinf_le_d1 _ _).trans (hy.trans hd)).trans (by omega)
  refine plainLog_increment (GField.isGField_toConfig V) (S.spacing_monotone (Nat.zero_le _))
    hγ ?_ (InteriorSchauder.CI_nonneg hβ hb) hε hs
    (fun y hy ↦ (unitNorm_le_comparisonFieldSize V _ (S.spacing_pos _).le y).trans
      (hp y (near y hy)))
    (fun y hy ↦ (unitNorm_le_comparisonFieldSize V _ (S.spacing_pos _).le y).trans
      (he y (near y hy)))
    (hg.sq_mul_gradIncrement_le D hr hβ hb hp hd hγ)
    (hg.sq_mul_gradIncrement_le D hr hβ hb he hd hγ)
  rw [S.spacing_eq_pow_mul j, mul_comm (S.spacing 0), mul_div_mul_right _ _ h₀.ne']
  exact Real.self_le_rpow_of_le_one (by positivity)
    ((div_le_one (by positivity)).2 (by exact_mod_cast hd)) hb.le

namespace IsComparisonMap

variable {W : Finset (Site S.size)} {δ C C' s : ℝ}
  {F : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
  {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
  {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
    Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The comparison of two rows controls all four terms in the interior
estimate. The componentwise bounds cost a factor four. -/
theorem plainSub_size (h : IsComparisonMap D W V δ C C' s F H w)
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s) (y : Site S.size) :
    comparisonFieldSize V (H b₂ - H b₁) (D.spacingAt y) y ≤
      4 * (C * retainedComparisonMoment D.toSeqDom δ Finset.univ (b₂ - b₁)
        (blockPoint (y.cast D.size_eq_N0))) := by
  let M := C * retainedComparisonMoment D.toSeqDom δ Finset.univ (b₂ - b₁)
    (blockPoint (y.cast D.size_eq_N0))
  have h₁ := fun μ ν ↦ h.sub_le b₁ hb₁ b₂ hb₂ μ ν y
  have h₂ := fun μ ↦ h.sub_second_le b₁ hb₁ b₂ hb₂ μ y
  have ha : 0 < D.spacingAt y := D.spacingAt_pos _
  have hm : 0 ≤ M := (add_nonneg (mul_nonneg ha.le (norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans (h₁ 0 0)
  have aux {ι : Type} [Fintype ι] (f : ι → Matrix (Fin N) (Fin N) ℂ)
      {a : ℝ} (ha : 0 < a) (hf : ∀ i, a * ‖f i‖ ≤ M) : a * ‖f‖ ≤ M :=
    (le_div_iff₀' ha).1 ((pi_norm_le_iff_of_nonneg (div_nonneg hm ha.le)).2
      fun i ↦ (le_div_iff₀' ha).2 (hf i))
  change _ ≤ 4 * M
  rw [show 4 * M = M + M + (M + M) by ring]
  refine add_le_add (add_le_add (aux _ ha ?_) (aux _ (pow_pos ha 2) ?_))
    (add_le_add (aux _ (pow_pos ha 3) ?_) (aux _ (pow_pos ha 3) ?_))
  · exact fun μ ↦ (le_add_of_nonneg_right (by positivity)).trans (h₁ μ 0)
  · exact fun i ↦ (le_add_of_nonneg_left (mul_nonneg ha.le (norm_nonneg _))).trans (h₁ i.2 i.1)
  · exact fun μ ↦ (le_add_of_nonneg_right (mul_nonneg (pow_pos ha 3).le
      (norm_nonneg _))).trans (h₂ μ)
  · exact fun μ ↦ (le_add_of_nonneg_left (mul_nonneg (pow_pos ha 3).le
      (norm_nonneg _))).trans (h₂ μ)

omit [NeZero N] [NeZero R] in
private theorem plainLayerSize {A : Form1 N S.size} {y : Site S.size}
    (hRM : 5 * S.L ≤ R * S.L ^ e) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
    comparisonFieldSize V A (D.spacingAt x) y ≤
      (S.L : ℝ) ^ 3 * comparisonFieldSize V A (D.spacingAt y) y := by
  have hxy : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
    by_cases hz : D.toDomSeq.sc x = 0
    · omega
    apply D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred
    have hpow : S.L ^ D.toDomSeq.sc x = S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    change (dinf y x : ℝ) ≤ ((R * S.L ^ e : ℕ) : ℝ) * (S.L : ℝ) ^ (D.toDomSeq.sc x - 1)
    rw [hpow, ← mul_assoc] at hy
    exact_mod_cast hy.trans (Nat.mul_le_mul_right _ (by omega : 4 * S.L ≤ R * S.L ^ e))
  have h := comparisonFieldSize_mono V A (S.spacing_pos _).le (S.spacing_monotone hxy) y
  rw [Scales.spacing_succ] at h
  exact h.trans (comparisonFieldSize_mul_le V A (S.spacing_pos _).le (Nat.one_le_cast.2 S.L_pos) y)

/-- The Hölder part of `eq:link-difference` after the product logarithm.
The rows have the decay used by `relative_of_row_decay`. The distance
`d` is measured from the site, before enlarging its block for the
interior estimate. -/
theorem plainLog_decay (h : IsComparisonMap D W V δ C C' s F H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hRM : 5 * S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    {e₀ R₀ : ℕ} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D₀ : DomainSeq S e₀ he₀ R₀}
    (hD : ∀ i, D.Ω i ⊆ D₀.Ω i) {T : Finset (Site S.size)}
    {η A d : ℝ} (hηδ : η ≤ δ) (hA : 0 ≤ A)
    (hrow : ∀ c : LBond D.toSeqDom, ∀ t : ℝ,
      (∀ v ∈ T, t ≤ D₀.siteDist ((S.cells c.scale c.2.1).centre (D.lbondSite c)) v) →
        ‖b₂ c - b₁ c‖ ≤ A * Real.exp (-(η * t)))
    (hd : ∀ v ∈ T, d ≤ D₀.siteDist x v)
    (hg : HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))
    (hr : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size) {β ε : ℝ} (hβ : 0 < β) (hb : β < 1)
    (hs : (S.L : ℝ) ^ 3 * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * s) ≤ 1 / 256)
    (hε : 0 < ε) (hsmall : ε < 1 / 256)
    (hdec : (S.L : ℝ) ^ 3 * (4 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
      (A * Real.exp (-(η / 2 * (d - 16 * S.L - 2))))))) ≤ ε)
    (hz : d1 x z ≤ S.L ^ D.toDomSeq.sc x) (hγ : IsShortest x z γ) :
    D.spacingAt x ^ 2 * gradIncrement V.toConfig
      (movedForm (S.spacing 0) (H b₂) (-(H b₁))) x z γ ≤
      (120 * InteriorSchauder.CI β + 240) * ε *
        ((d1 x z : ℝ) / S.L ^ D.toDomSeq.sc x) ^ β := by
  have hM : S.L ≤ R * S.L ^ e := by omega
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans hb₁.2
  have hL : 0 ≤ (S.L : ℝ) ^ 3 := by positivity
  have hp (y) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
      comparisonFieldSize V (H b₁) (D.spacingAt x) y ≤ 1 / 256 := by
    refine (plainLayerSize hRM hy).trans ((mul_le_mul_of_nonneg_left
      ((h.isMove b₁ hb₁).size_le_of_rowGrowthLE hδ hC hM hr1 hs₀ ?_) hL).trans hs)
    exact fun c ↦ ((norm_le_pi_norm b₁ c).trans hb₁.2).trans
      (le_mul_of_one_le_right hs₀
        (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))
  have hsub (y) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
      comparisonFieldSize V (H b₂ - H b₁) (D.spacingAt x) y ≤ ε := by
    refine (plainLayerSize hRM hy).trans ((mul_le_mul_of_nonneg_left
      ((h.plainSub_size hb₁ hb₂ y).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE
          hδ hM hr1 (by positivity : 0 ≤ A * Real.exp (-(η / 2 * (d - 16 * S.L - 2)))) ?_) hC)
        (by norm_num))) hL).trans hdec)
    intro c
    let p := SmallFieldBlocks.bc D.toDomSeq y
    let q := (S.cells c.scale c.2.1).centre (D.lbondSite c)
    have hxy : D.siteDist x y ≤ 16 * S.L := by
      simpa only [Nat.cast_ofNat, show (4 : ℝ) * 4 = 16 by norm_num] using
        D.siteDist_le_of_dinf_le (c := 4) hRM ((dinf_comm x y).trans_le hy)
    have he : ∀ v ∈ T, (d - 16 * S.L - 2 - D.siteDist p q) / 2 ≤ D₀.siteDist q v := by
      intro v hv
      have h₁ := (hd v hv).trans (D₀.siteDist_triangle x q v)
      have h₂ := (DomainSeq.siteDist_le_of_Ω_subset hD x q).trans (D.siteDist_triangle x y q)
      have h₃ : D.siteDist y p ≤ 2 := D.siteDist_bc_le y
      linarith only [h₁, h₂, h₃, hxy, D.siteDist_triangle y p q, D₀.siteDist_nonneg q v]
    refine (hrow c _ he).trans ?_
    rw [mul_assoc A, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    change _ ≤ -(η / 2 * (d - 16 * S.L - 2)) + δ / 2 * D.siteDist p q
    linarith only [mul_le_mul_of_nonneg_right hηδ (D.siteDist_nonneg p q)]
  have hlog := plainLog_of_size D hg hr hβ hb hε hsmall hp hsub hz hγ
  rw [add_comm (H b₁), sub_add_cancel] at hlog
  exact hlog

end IsComparisonMap

end CoreLean.WilsonLoop

end
