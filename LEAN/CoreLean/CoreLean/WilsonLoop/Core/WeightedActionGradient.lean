module

public import CoreLean.PlaqLip
public import CoreLean.SFShellDecay
public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The derivative of a weighted action away from the weight

Core `prop:box-denominator`, "The exponent", estimates the derivative of the action with the weight
`1 - ζ_X` in the direction of the data on one bond `c'`.  The weight vanishes near `c'` and the
derivative of the fluctuation decays away from `c'`, so the derivative is exponentially small in the
distance of the weight from `c'`.  This file proves the estimate for any weight on a support.

## Main statements

* `CoreLean.WilsonLoop.fderiv_plaquetteActionOn_expMul`: the derivative of a weighted action is the
  sum over the plaquettes.
* `CoreLean.WilsonLoop.norm_fderiv_actionTerm_expMul_le`: the derivative of the term of one
  plaquette in the fluctuation.
* `RetainedBackgroundDerivativeBounds.norm_fderiv_plaquetteActionOn_le` in
  `CoreLean.RetainedVariational`: the derivative of a weighted action in a direction with the decay
  of `eq:background-derivative`, for a weight supported at a distance of at least `D` from the bond.
* `CoreLean.RetainedVariational.hs_plaq_sub_one_le_of_mem_plaquettesIn`: the plaquettes of a regular
  field in the unit of the layer of their base point.

## Implementation notes

The Core pairs the derivative of the field with the current of the weighted action, which contains
the differences of the weight.  We bound the term of each plaquette by the differences of the
field instead, from upstream's `DirectAction.plaquette_lipschitz` (`lem:remainder-local`).  No
regularity of the weight is needed, only the bound `1`, and only the plaquette condition of
`def:regular-fields`(i) enters, not that of the current.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`(ii), `eq:background-derivative`,
  `eq:summation`, `lem:small-plaquettes`, `eq:moved-plaquette`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MovedPlaquette Filter Topology

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}

omit [NeZero N] in
/-- The norm of a form at the end of a bond, from the value and the covariant difference at its
start, in the units of a spacing `a ≥ η` (Core `eq:product-exponents`). -/
theorem mul_norm_apply_add_unit_le {U : Config N n} (hU : LatticeKappa.IsGField G U) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) {η a : ℝ} (hη : 0 < η) (ha : η ≤ a) :
    a * ‖A ν (x + unit n μ)‖ ≤ a * ‖A ν x‖ + a ^ 2 * ‖Dfw (η : ℂ) U μ (A ν) x‖ := by
  have hη' : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
  have h : ‖A ν (x + unit n μ)‖ ≤ ‖A ν x‖ + η * ‖Dfw (η : ℂ) U μ (A ν) x‖ := by
    rw [← G.opNorm_Ad (hU μ x),
      productExponent_two (η : ℂ) (Complex.ofReal_ne_zero.2 hη.ne') A U μ ν x]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, hη'])
  have h0 := hη.le.trans ha
  calc
    _ ≤ a * (‖A ν x‖ + η * ‖Dfw (η : ℂ) U μ (A ν) x‖) := mul_le_mul_of_nonneg_left h h0
    _ ≤ a * (‖A ν x‖ + a * ‖Dfw (η : ℂ) U μ (A ν) x‖) := by gcongr
    _ = _ := by ring

omit [NeZero N] in
/-- A weighted action is holomorphic in the fluctuation (Core `lem:action`(iii),
`prop:box-denominator`). -/
theorem analyticAt_plaquetteActionOn_expMul (W : Finset (Site n))
    (ζ : Site n × Fin 4 × Fin 4 → ℝ) (a : ℂ) (U : Config N n) (A : Form1 N n) :
    AnalyticAt ℂ (fun X ↦ plaquetteActionOn W ζ (expMul a X U)) A :=
  Finset.analyticAt_fun_sum _ fun p _ ↦
    analyticAt_const.mul (analyticAt_actionTerm_expMul a U A p.2.1 p.2.2 p.1)

omit [NeZero N] in
/-- The derivative of a weighted action in the fluctuation is the sum of those of the terms of the
plaquettes. -/
theorem fderiv_plaquetteActionOn_expMul (W : Finset (Site n)) (ζ : Site n × Fin 4 × Fin 4 → ℝ)
    (a : ℂ) (U : Config N n) (A K : Form1 N n) :
    fderiv ℂ (fun X ↦ plaquetteActionOn W ζ (expMul a X U)) A K = ∑ p ∈ plaquettesIn W,
      (ζ p : ℂ) • fderiv ℂ (fun X ↦ actionTerm (expMul a X U) p.2.1 p.2.2 p.1) A K := by
  have h := HasFDerivAt.fun_sum (u := plaquettesIn W) fun p _ ↦
    (analyticAt_actionTerm_expMul a U A p.2.1 p.2.2 p.1).differentiableAt.hasFDerivAt.const_mul
      (ζ p : ℂ)
  simpa [plaquetteActionOn] using congrArg (· K) h.fderiv

/-- **The derivative of the term of a plaquette in the fluctuation** (Core `prop:box-denominator`,
"The exponent"): for `|U(∂p) - 1| ≤ α (η/a)²` and a fluctuation `A` of the size `ρ` in the units of
the spacing `a`, the derivative at `A` in a direction `K` of the size `d` is at most
`42 d (√N α + 40 ρ) (η/a)⁴`. -/
theorem norm_fderiv_actionTerm_expMul_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    {A K : Form1 N n} {μ ν : Fin 4} {x : Site n} {η a α ρ d : ℝ} (hη : 0 < η) (ha : η ≤ a)
    (hα : 0 ≤ α) (hP : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (η / a) ^ 2)
    (hαs : Real.sqrt N * α ≤ 1 / 512) (hρs : ρ < 1 / 2048) (hA : ∀ i, a * ‖A i x‖ ≤ ρ)
    (hdA : ∀ i k, a ^ 2 * ‖Dfw (η : ℂ) U k (A i) x‖ ≤ ρ)
    (hK : ∀ i k, a * ‖K i x‖ + a ^ 2 * ‖Dfw (η : ℂ) U k (K i) x‖ ≤ d) :
    ‖fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) A K‖ ≤
      42 * d * (Real.sqrt N * α + 40 * ρ) * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have hρ : 0 ≤ ρ := le_trans (by positivity) (hA 0)
  have hd : 0 ≤ d := le_trans (by positivity) (hK 0 0)
  have hAd (i : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU i x)]
    linarith [norm_nonneg Z]
  have hline : HasDerivAt (fun z : ℂ ↦ actionTerm (expMul (η : ℂ) (A + z • K) U) μ ν x)
      (fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) A K) 0 := by
    have hl : HasDerivAt (fun z : ℂ ↦ A + z • K) K 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const K).const_add A
    exact (analyticAt_actionTerm_expMul (η : ℂ) U A μ ν x).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hl (by simp)
  -- Upstream's estimate asks for positive sizes; enlarge both by `t`.
  have key (t : ℝ) (ht : 0 < t) (hts : 4 * ρ + t ≤ 1 / 512) :
      ‖fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) A K‖ ≤
        42 * (d + t) * (Real.sqrt N * α + 10 * (4 * ρ + t)) * (η / a) ^ 4 := by
    have hdt : 0 < d + t := by linarith
    refine hline.le_of_lip' (by positivity) ?_
    have hsmall : ∀ᶠ z : ℂ in 𝓝 0, 4 * (‖z‖ * (d + t)) < 4 * ρ + t := by
      have hc : Continuous fun z : ℂ ↦ 4 * (‖z‖ * (d + t)) := by fun_prop
      exact hc.continuousAt.eventually_lt_const (by simp; linarith)
    filter_upwards [hsmall] with z hz
    obtain rfl | hz0 := eq_or_ne z 0
    · simp
    have hzn := norm_pos_iff.2 hz0
    have hv (i : Fin 4) : a * ‖(z • K) i x‖ ≤ ‖z‖ * (d + t) := by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      gcongr
      have : 0 ≤ a ^ 2 * ‖Dfw (η : ℂ) U 0 (K i) x‖ := by positivity
      linarith [hK i 0]
    have hD (i k : Fin 4) : Dcov U (z • K) η k i x = z • Dfw (η : ℂ) U k (K i) x :=
      DirectAction.Dcov_smul U z K η k i x
    have hdv (i k : Fin 4) : a ^ 2 * ‖Dcov U (z • K) η k i x‖ ≤ 2 * (‖z‖ * (d + t)) := by
      rw [hD, norm_smul, mul_left_comm]
      have : 0 ≤ a * ‖K i x‖ := by positivity
      have : a ^ 2 * ‖Dfw (η : ℂ) U k (K i) x‖ ≤ d + t := by linarith [hK i k]
      nlinarith [mul_le_mul_of_nonneg_left this hzn.le, mul_pos hzn hdt]
    have hvs (i k : Fin 4) : a * ‖(z • K) i (x + unit n k)‖ ≤ ‖z‖ * (d + t) := by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      gcongr
      linarith [mul_norm_apply_add_unit_le hU K k i x hη ha, hK i k]
    have hAs (i k : Fin 4) : a * ‖A i (x + unit n k)‖ ≤ (4 * ρ + t) / 2 := by
      linarith [mul_norm_apply_add_unit_le hU A k i x hη ha, hA i, hdA i k]
    have hAi (i : Fin 4) : a * ‖A i x‖ ≤ (4 * ρ + t) / 2 := by linarith [hA i]
    have hdAi (i k : Fin 4) : a ^ 2 * ‖Dcov U A η k i x‖ ≤ 4 * ρ + t :=
      (hdA i k).trans (by linarith)
    refine (DirectAction.plaquette_lipschitz (NeZero.pos N) U A (z • K) μ ν x hη ha hα
      (by linarith) (by positivity) hz.le (hAd μ) (hAd ν) hP hαs hts
      ⟨hAi μ, hAs ν μ, hAs μ ν, hAi ν, hdAi ν μ, hdAi μ ν⟩
      ⟨hv μ, hvs ν μ, hvs μ ν, hv ν, hdv ν μ, hdv μ ν⟩).trans_eq' ?_ |>.trans_eq ?_
    · rw [zero_smul, add_zero]
    · rw [sub_zero]
      ring
  have hc : Continuous fun t : ℝ ↦
      42 * (d + t) * (Real.sqrt N * α + 10 * (4 * ρ + t)) * (η / a) ^ 4 := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (ge_of_tendsto hlim ?_).trans_eq (by ring)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show 0 < 1 / 512 - 4 * ρ by linarith))] with t ht hts
  exact key t ht (by linarith)

end WilsonLoop

namespace RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete WalkLocal WilsonLoop RetainedUnit
  SmallFieldBlocks LatticePaths BlockHolonomies WalkFamilies

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The summation over the fine sites** of a weight with exponential decay, in the units of the
cells (Core `eq:summation` with `α = 1/2`). -/
theorem sum_exp_neg_dF_mul_pow_le {δ : ℝ} (hδ : 0 < δ)
    (hs : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {q : Fine}
    (hq : q ∈ detB S.toDomSeq) :
    ∑ x : Fine, Real.exp (-(1 / 2 * δ * S.dF q (bc S.toDomSeq x))) *
      (a0 S / vectorBlockSpacing S x) ^ 4 ≤ summationC1 S.L (1 / 2) δ := by
  rw [UnitSchur.sum_cells (blockC S) (blockC_partition S)]
  refine le_of_eq_of_le ?_ (S.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ hs hq)
  rw [← Finset.sum_coe_sort (detB S.toDomSeq)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy : 0 < aB S y := pow_pos (by exact_mod_cast S.Lpos) _
  have ha := a0_pos S
  rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-(1 / 2 * δ * S.dF q y.val)) *
    (a0 S / (a0 S * aB S y)) ^ 4) fun x hx ↦ by
      rw [bc_eq_of_mem_blockC S y hx, vectorBlockSpacing_of_mem S y hx],
    Finset.sum_const, nsmul_eq_mul, card_blockC]
  field_simp

/-- **The plaquettes in the unit of the layer of their base point** (Core `def:regular-fields`(i)):
if the plaquettes of `U` in `W ∩ Ω_j` are at most `α (a₀/a_j)²` for all `j`, then every plaquette in
`W` is at most `L²α (a₀/a)²`, `a` the spacing of the layer of its base point `x`: for `x` in the
layer `j` it lies in `Ω_{j-1}`. -/
theorem hs_plaq_sub_one_le_of_mem_plaquettesIn {U : Config N (SequenceAverages.N0 S)}
    {W : Finset Fine} {α : ℝ} (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (hα : 0 ≤ α)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((W : Set Fine) ∩ S.toDomSeq.Ω j)
      (α * (a0 S / sp S.L S.k j) ^ 2)) {p : Fine × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) :
    hs (((plaq U p.2.1 p.2.2 p.1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      (S.L : ℝ) ^ 2 * α * (a0 S / vectorBlockSpacing S p.1) ^ 2 := by
  have ha := a0_pos S
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
  let j := S.toDomSeq.sc x
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hvs : vectorBlockSpacing S x ≤ S.L * sp S.L S.k (j - 1) := by
    rw [vectorBlockSpacing_eq_sp S x, ← SeqDom.sp_succ]
    exact S.sp_mono (by omega)
  have hs' : 0 < sp S.L S.k (j - 1) := Lattices.sp_pos S.Lpos _
  have hx := vectorBlockSpacing_pos S x
  have hprev := RetainedGauge.current_stencil_in_previous_domain hRM hj (S.ef_mem_sc x)
    ν μ (Finset.mem_insert_self x _)
  have hin : PlaqIn ((W : Set Fine) ∩ S.toDomSeq.Ω (j - 1)) μ ν x := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (plaqIn_coe_iff).2 hsub
    obtain ⟨k₀, k₁, k₂, k₃⟩ := hprev
    exact ⟨⟨h₀, S.mem_toDomSeq_Ω.mpr k₀⟩, ⟨h₁, S.mem_toDomSeq_Ω.mpr k₁⟩,
      ⟨h₂, S.mem_toDomSeq_Ω.mpr k₂⟩, ⟨h₃, S.mem_toDomSeq_Ω.mpr k₃⟩⟩
  refine (hP (j - 1) ((Nat.sub_le _ _).trans hj) μ ν x hin).trans ?_
  have hr : a0 S / sp S.L S.k (j - 1) ≤ S.L * (a0 S / vectorBlockSpacing S x) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs' hx, mul_right_comm, mul_comm _ (a0 S)]
    exact mul_le_mul_of_nonneg_left hvs ha.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hα).trans_eq ?_
  ring

variable [NeZero N]

/-- **The derivative of a weighted action away from the weight** (Core `prop:box-denominator`, "The
exponent", as in `lem:data-action`(ii)).  At a fluctuation `A` of the norm `ρ` over a base with
plaquettes of the size `α` in the units of the layers, let the direction `K` decay away from the
bond `c` at the rate `δ₂` (`eq:background-derivative`).  For a weight `|w| ≤ 1` whose plaquettes lie
at a distance `d ≥ D` from the start of `c`, half of the decay gives the factor `e^{-δ₂D/2}` and the
other half the sum of `eq:summation`. -/
theorem RetainedBackgroundDerivativeBounds.norm_fderiv_plaquetteActionOn_le
    {U : Config N (SequenceAverages.N0 S)} {A K : Form1 N (SequenceAverages.N0 S)} {c : LBond S}
    {δ₂ β b b' m : ℝ} (hd : RetainedBackgroundDerivativeBounds U c δ₂ β b b' m K)
    (hU : LatticeKappa.IsGField G U) {W : Finset Fine} {α ρ D : ℝ}
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((W : Set Fine) ∩ S.toDomSeq.Ω j)
      (α * (a0 S / sp S.L S.k j) ^ 2))
    (hα : 0 ≤ α) (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512)
    (hA : landauFieldNorm U (fun _ ↦ 1) A ≤ ρ) (hρ : ρ < 1 / 2048)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (hb : 0 ≤ b) (hm : 0 ≤ m) (hδ₂ : 0 < δ₂)
    (hR : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {w : Fine × Fin 4 × Fin 4 → ℝ} (hw : ∀ p, |w p| ≤ 1)
    (hwD : ∀ p ∈ plaquettesIn W, w p ≠ 0 → D ≤ S.dF (bc S.toDomSeq p.1) (crd S 0 c.val.2.1)) :
    ‖fderiv ℂ (fun X ↦ plaquetteActionOn W w (expMul (aC S) X U)) A K‖ ≤
      672 * b * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 40 * ρ) * summationC1 S.L (1 / 2) δ₂ *
        Real.exp (-(δ₂ * D / 2)) * m := by
  have ha := a0_pos S
  let q : Fine := crd S 0 c.val.2.1
  have hq : q ∈ detB S.toDomSeq := (retained_background_start S (by omega) c).1
  have hρ0 : 0 ≤ ρ := le_trans
    (mul_nonneg (vectorBlockSpacing_pos S q).le (norm_nonneg (A 0 q)))
    ((vectorBlockSpacing_mul_norm_le_landauFieldNorm U A 0 q).trans hA)
  let Q := Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 40 * ρ
  have hQ : 0 ≤ Q := by positivity
  let g (x : Fine) : ℝ := 42 * b * Q * Real.exp (-(δ₂ * D / 2)) * m *
    (Real.exp (-(1 / 2 * δ₂ * S.dF q (bc S.toDomSeq x))) * (a0 S / vectorBlockSpacing S x) ^ 4)
  have hg (x : Fine) : 0 ≤ g x := by positivity
  have hterm (p : Fine × Fin 4 × Fin 4) (hp : p ∈ plaquettesIn W) :
      ‖(w p : ℂ) • fderiv ℂ (fun X ↦ actionTerm (expMul (aC S) X U) p.2.1 p.2.2 p.1) A K‖ ≤
        g p.1 := by
    obtain hwp | hwp := eq_or_ne (w p) 0
    · rw [hwp, Complex.ofReal_zero, zero_smul, norm_zero]
      exact hg _
    have hplaq := hs_plaq_sub_one_le_of_mem_plaquettesIn hRM hα hP hp
    obtain ⟨x, μ, ν⟩ := p
    dsimp only at hplaq
    let j := S.toDomSeq.sc x
    have hv : vectorBlockSpacing S x = sp S.L S.k j := vectorBlockSpacing_eq_sp S x
    have hx := vectorBlockSpacing_pos S x
    have hK (i k : Fin 4) : vectorBlockSpacing S x * ‖K i x‖ +
        vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U k (K i) x‖ ≤
          b * Real.exp (-δ₂ * S.dF (bc S.toDomSeq x) q) * m := by
      have h := ((hd ⟨_, SFBounds.bc_mem_detB S x⟩).1 x rfl).1
      rw [hv]
      have hsc : S.toDomSeq.sc (bc S.toDomSeq x) = j :=
        sc_bc S.toDomSeq x
      simp only [hsc] at h
      refine (add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ K i x) i)
        (Lattices.sp_pos S.Lpos _).le) (mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun i ↦ retainedBackgroundGradient U K i x) (k, i))
            (sq_nonneg _))).trans h
    have hmain := norm_fderiv_actionTerm_expMul_le hU ha (a0_le_vectorBlockSpacing S x)
      (by positivity) hplaq hαs hρ
      (fun i ↦ (vectorBlockSpacing_mul_norm_le_landauFieldNorm U A i x).trans hA)
      (fun i k ↦ (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm U A k i x).trans hA) hK
    have hexp : Real.exp (-δ₂ * S.dF (bc S.toDomSeq x) q) ≤
        Real.exp (-(δ₂ * D / 2)) * Real.exp (-(1 / 2 * δ₂ * S.dF q (bc S.toDomSeq x))) := by
      rw [← Real.exp_add, S.dF_comm q]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hwD _ hp hwp) hδ₂.le
      linarith
    rw [norm_smul, Complex.norm_real]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hmain.trans ?_)
    calc
      _ ≤ 42 * (b * (Real.exp (-(δ₂ * D / 2)) *
          Real.exp (-(1 / 2 * δ₂ * S.dF q (bc S.toDomSeq x)))) * m) * Q *
            (a0 S / vectorBlockSpacing S x) ^ 4 := by gcongr
      _ = g x := by ring
  rw [fderiv_plaquetteActionOn_expMul]
  calc
    _ ≤ ∑ p ∈ plaquettesIn W, g p.1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ p : Fine × Fin 4 × Fin 4, g p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hg _
    _ = 16 * ∑ x, g x := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    _ ≤ 16 * (42 * b * Q * Real.exp (-(δ₂ * D / 2)) * m * summationC1 S.L (1 / 2) δ₂) := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_exp_neg_dF_mul_pow_le hδ₂ hR hq
    _ = _ := by ring

end RetainedVariational

end CoreLean
