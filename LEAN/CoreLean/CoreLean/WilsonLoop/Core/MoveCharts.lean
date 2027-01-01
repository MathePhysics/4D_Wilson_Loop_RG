module

public import CoreLean.RetainedUnitCt2Lie
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation
public import CoreLean.WilsonLoop.Core.MoveGaugeBound

/-!
# The charts at a small complex move

Let `V = e^{ia₀A}U` be a small complex move of a regular gauge field `U`.  The transformation of the
gauged moves of `V` is defined and holomorphic near `V`, and its derivative `κ` in the direction of a
form `K` is bounded on a block of side `a_j` by `C a_j sup |K|`.  In Core, `lem:complex-minimisers`
this gives the bound of the gauge transformation `u` to the first order.

## Main definitions

* `CoreLean.RetainedVariational.HasMoveCharts`.

## Main statements

* `CoreLean.RetainedVariational.exists_hasMoveCharts`.

## References

* Core `def:gauged-move`, `lem:gauged-bound`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge RetainedAdmissiblePair WalkLocal
  Filter MultiscaleAverages PairConcrete
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The charts at a complex move** `V = e^{ia₀A}U`: the averages and the transports of `V` relative
to `U`, and of the small moves of `V`, are in their charts; the transformation `w` of the gauged move
of `U` by `A` is close to `1`; and the derivative of the transformation of the gauged moves of `V` is
bounded on each block. -/
structure HasMoveCharts (G : GaugeGroup N) (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (C : ℝ) : Prop where
  chart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U
    (AverageHolo.moveC U (aC S • A)) p
  chart_move : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean
    (AverageHolo.moveC U (aC S • A)) (AverageHolo.moveC U (aC S • A)) p
  near : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0, ∀ p : BPt S,
    AdmissibleTransformationAnalyticChart S .mean (AverageHolo.moveC U (aC S • A))
      (AverageHolo.moveC (AverageHolo.moveC U (aC S • A)) (aC S • H)) p
  norm_Ad_le : ∀ x, ∀ X : Matrix (Fin N) (Fin N) ℂ,
    ‖Ad (gaugedTransform S U (aC S • A) x) X‖ ≤ 2 * ‖X‖ ∧
      ‖Ad (gaugedTransform S U (aC S • A) x)⁻¹ X‖ ≤ 2 * ‖X‖
  mem : (∀ μ x, A μ x ∈ G.lieC) → ∀ x, gaugedTransform S U (aC S • A) x ∈ G.complexified
  deriv_mem : (∀ μ x, A μ x ∈ G.lieC) → ∀ K : Form1 N (SequenceAverages.N0 S),
    (∀ μ x, K μ x ∈ G.lieC) →
      ∀ x, moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x ∈ G.lieC
  deriv_mem_lie : (∀ μ x, A μ x ∈ G.lie) → ∀ K : Form1 N (SequenceAverages.N0 S),
    (∀ μ x, K μ x ∈ G.lie) →
      ∀ x, moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x ∈ G.lie
  norm_deriv_le : ∀ (p : BPt S) (K : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
    (∀ μ y, S.ef y ∈ S.Δy p.val → S.ef (y + unit _ μ) ∈ S.Δy p.val → ‖K μ y‖ ≤ m) →
      ∀ x, S.ef x ∈ S.Δy p.val →
        ‖moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x‖ ≤ C * (sp S.L S.k p.val.1 * m)
  deriv_eq_zero : ∀ p : BPt S, p.val.1 = 0 → ∀ K : Form1 N (SequenceAverages.N0 S),
    ∀ x, S.ef x ∈ S.Δy p.val → moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x = 0

/-- **The charts at small complex moves of a regular gauge field** (Core, `lem:gauged-bound`). -/
theorem exists_hasMoveCharts (G : GaugeGroup N) [CompactSpace G.carrier] (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ρ →
      LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) →
        HasMoveCharts G S U A C := by
  obtain ⟨r, hr, -, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G G.isClosed_mats
  obtain ⟨c₄, -, c, C₁, C₂, -, -, hc, hC₁, -, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G G.isClosed_mats h hh hr
  obtain ⟨r₀, hr₀, -, hlog⟩ := WilsonLoop.exists_layerRows_one_mem_rowPolydiscC G
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = |pairSizeConstant c₄ C₁ C₂| + 36 * C₁ + 1 := ⟨_, rfl⟩
  have hP₁ : 0 < P := by rw [hP]; positivity
  have hPs : pairSizeConstant c₄ C₁ C₂ ≤ P := by
    rw [hP]; linarith only [le_abs_self (pairSizeConstant c₄ C₁ C₂), hC₁]
  have hPc : 36 * C₁ ≤ P := by
    rw [hP]; linarith only [abs_nonneg (pairSizeConstant c₄ C₁ C₂)]
  have hsmall {t : ℝ} (h₀ : 0 ≤ t) (ht : t ≤ P⁻¹) :
      pairSizeConstant c₄ C₁ C₂ * t ≤ 1 ∧ 36 * C₁ * t ≤ 1 := by
    have h₁ : P * t ≤ 1 := by
      calc P * t ≤ P * P⁻¹ := mul_le_mul_of_nonneg_left ht hP₁.le
        _ = 1 := mul_inv_cancel₀ hP₁.ne'
    exact ⟨(mul_le_mul_of_nonneg_right hPs h₀).trans h₁,
      (mul_le_mul_of_nonneg_right hPc h₀).trans h₁⟩
  refine ⟨min (c / 4) P⁻¹, 12 * C₁, by positivity, by positivity, ?_⟩
  intro S hS U α hα hαc hGF hpl A hA
  have hAc (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : vectorBlockSpacing S x * ‖A μ x‖ ≤ c / 4 :=
    (hA μ x).trans (min_le_left _ _)
  obtain ⟨E, hOpen, hConvex, hZero, hMem⟩ :=
    exists_pair_weighted_open_chart (N := N) S (c / 2) (half_pos hc)
  have hAt (q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (hq : q ∈ E) :=
    hPair S hS U q.1 q.2 α hα (hαc.trans ((min_le_left _ _).trans (by linarith))) hGF hpl
      fun μ x ↦ ⟨((hMem q).1 hq μ x).1.le, ((hMem q).1 hq μ x).2.le⟩
  have hc₂ : 0 < c / 2 := half_pos hc
  have hE₀ : ((0 : Form1 N (SequenceAverages.N0 S)), A) ∈ E := (hMem _).2 fun μ x ↦
    ⟨by simpa using hc₂, (hAc μ x).trans_lt (by linarith)⟩
  have hE₁ : (A, (0 : Form1 N (SequenceAverages.N0 S))) ∈ E := (hMem _).2 fun μ x ↦
    ⟨(hAc μ x).trans_lt (by linarith), by simpa using hc₂⟩
  have hev : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0, (A, H) ∈ E :=
    (Continuous.prodMk_right A).continuousAt.eventually (hOpen.mem_nhds hE₁)
  have hcomplex (q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (hq : q ∈ E)
      (h₁ : ∀ μ y, q.1 μ y ∈ G.lieC) (h₂ : ∀ μ y, q.2 μ y ∈ G.lieC)
      (x : Site (SequenceAverages.N0 S)) : pairTransformation S U q.1 q.2 x ∈ G.complexified :=
    hComplex S U E hOpen hConvex hZero x (fun q hq ↦ (hAt q hq).1.holomorphic x)
      (fun q hq ↦ (hAt q hq).2 x) (fun q hq h₀ h₁ ↦ (hAt q hq).1.real h₀ h₁ x) q hq h₁ h₂
  have hz : aC S • (0 : Form1 N (SequenceAverages.N0 S)) = 0 := smul_zero _
  -- the transformation of the move of `U` by `A` is that of the pair `(0, A)`
  have hw (x : Site (SequenceAverages.N0 S)) :
      gaugedTransform S U (aC S • A) x = pairTransformation S U 0 A x := by
    have h₁ := (hAt _ hE₀).1.principal x
    simp only [hz, RelativeAverage.moveC_zero] at h₁
    exact h₁
  -- the transformation of the moves of `V` along a line
  have hline (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
      HasDerivAt (fun s : ℂ ↦ (pairTransformation S U A (s • K) x : Mat))
        (Complex.I • moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x) 0 := by
    have h₁ : DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
        (pairTransformation S U A H x : Mat)) 0 :=
      (((hAt _ hE₁).1.holomorphic x).comp_of_eq (analyticAt_const.prod analyticAt_id)
        rfl).differentiableAt
    have h₂ : (fun H : Form1 N (SequenceAverages.N0 S) ↦ (principalAdmissibleTransformation S .mean
        (AverageHolo.moveC U (aC S • A))
          (AverageHolo.moveC (AverageHolo.moveC U (aC S • A)) (aC S • H)) x : Mat)) =ᶠ[𝓝 0]
        fun H ↦ (pairTransformation S U A H x : Mat) :=
      hev.mono fun H hH ↦ congrArg Units.val ((hAt _ hH).1.principal x)
    have h₃ : HasDerivAt (fun s : ℂ ↦ s • K) K 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const K).congr_deriv (one_smul ℂ K)
    refine (h₁.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h₃ (zero_smul ℂ K).symm).congr_deriv ?_
    rw [moveGaugeDeriv, h₂.fderiv_eq, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hone (x : Site (SequenceAverages.N0 S)) : pairTransformation S U A 0 x = 1 :=
    (hAt _ hE₁).1.zero_move rfl x
  have hlin (K : Form1 N (SequenceAverages.N0 S)) :
      Tendsto (fun s : ℂ ↦ s • K) (𝓝 0) (𝓝 0) := by
    have h₁ : Continuous fun s : ℂ ↦ s • K := continuous_id.smul continuous_const
    have h₂ := h₁.tendsto 0
    rwa [zero_smul] at h₂
  have hval (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
      moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x =
        (-Complex.I) • Complex.I • moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x := by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hderivLog (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
      HasDerivAt (fun s : ℂ ↦ (-Complex.I) • LogM (pairTransformation S U A (s • K) x : Mat))
        (moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x) 0 := by
    rw [hval K x]
    refine HasDerivAt.fun_const_smul _ ?_
    have h₂ : HasFDerivAt (LogM : Mat → Mat) (ContinuousLinearMap.id ℂ Mat)
        (pairTransformation S U A ((0 : ℂ) • K) x : Mat) := by
      rw [zero_smul, hone x, Units.val_one]
      exact RelativeAverage.hasFDerivAt_LogM_one
    exact h₂.comp_hasDerivAt (0 : ℂ) (hline K x)
  have hnear (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) {ε : ℝ}
      (hε : 0 < ε) :
      ∀ᶠ s : ℂ in 𝓝 0, ‖(pairTransformation S U A (s • K) x : Mat) - 1‖ < ε := by
    have h₂ : ContinuousAt (fun s : ℂ ↦ ‖(pairTransformation S U A (s • K) x : Mat) - 1‖) 0 :=
      ((hline K x).continuousAt.sub continuousAt_const).norm
    refine h₂.eventually (gt_mem_nhds ?_)
    show ‖(pairTransformation S U A ((0 : ℂ) • K) x : Mat) - 1‖ < ε
    rw [zero_smul, hone x, Units.val_one, sub_self, norm_zero]
    exact hε
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, hev.mono fun H hH p ↦ (hAt _ hH).1.open_charts p, fun x X ↦ ?_,
    fun hL x ↦ ?_, fun hL K hK x ↦ ?_, fun hL K hK x ↦ ?_, fun p K m hm hKm x hx ↦ ?_, fun p hp K x hx ↦ ?_⟩
  · have h₁ := ((hAt _ hE₀).1.open_charts p).principal
    simpa only [hz, RelativeAverage.moveC_zero] using h₁
  · have h₁ := ((hAt _ hE₁).1.open_charts p).principal
    simpa only [hz, RelativeAverage.moveC_zero] using h₁
  · rw [hw x]
    have hx := mem_determiningBlockOfFine S x
    have h2 : ‖X‖ ≤ 2 * ‖X‖ := by linarith only [norm_nonneg X]
    rcases Nat.eq_zero_or_pos (determiningBlockOfFine S x).val.1 with h₀ | h₀
    · rw [(hAt _ hE₀).1.scale_zero _ h₀ x hx, inv_one, Ad_one]
      exact ⟨h2, h2⟩
    · obtain ⟨ht₀, ht, -⟩ := admissibleBlockFieldSize_bounds S (determiningBlockOfFine S x) A
        (ρ := P⁻¹) (by positivity) fun μ x ↦ (hA μ x).trans (min_le_right _ _)
      obtain ⟨hz₀, hz₁, -⟩ := admissibleBlockFieldSize_bounds S (determiningBlockOfFine S x)
        (0 : Form1 N (SequenceAverages.N0 S)) (ρ := P⁻¹) (by positivity) fun μ x ↦ by
          simpa using hP₁.le
      obtain ⟨h₁, h₂⟩ := hsmall ht₀ ht
      obtain ⟨-, -, h₃⟩ := (hAt _ hE₀).1.size _ h₀ h₁ (hsmall hz₀ hz₁).1 x hx
      have h₄ : (1 + 36 * C₁ * admissibleBlockFieldSize S (determiningBlockOfFine S x) A) * ‖X‖ ≤
          2 * ‖X‖ := mul_le_mul_of_nonneg_right (by linarith only [h₂]) (norm_nonneg X)
      exact ⟨(h₃ X).1.trans h₄, (h₃ X).2.trans h₄⟩
  · rw [hw x]
    exact hcomplex _ hE₀ (fun _ _ ↦ G.lie_subset_lieC G.zero_mem_lie) hL x
  · -- the logarithm of the transformation has values in the complexified algebra
    obtain ⟨hGL⟩ : Nonempty G.LieInput := ⟨G.lieInput_of_isClosed G.isClosed_mats⟩
    refine RetainedUnit.hasDerivAt_mem_of_eventually (K := G.lieCSubmodule hGL)
      (Submodule.isClosed_of_finiteDimensional _) (hderivLog K x) ?_
    filter_upwards [hnear K x hr₀, (hlin K).eventually hev] with s hs hsE
    have h₂ := (hlog (ι := Unit) (fun _ ↦ pairTransformation S U A (s • K) x) r₀ hr₀.le le_rfl
      (fun _ ↦ Subgroup.mem_sup_left (hcomplex _ hsE hL
        (fun μ y ↦ (G.lieCSubmodule hGL).smul_mem s (hK μ y)) x)) fun _ ↦ hs.le).1 ()
    simp only [WilsonLoop.layerRows, Average.logU, Pi.one_apply, inv_one, mul_one] at h₂
    exact h₂
  · -- at real forms the transformation has values in the group
    obtain ⟨hGL⟩ : Nonempty G.LieInput := ⟨G.lieInput_of_isClosed G.isClosed_mats⟩
    obtain ⟨r₁, hr₁⟩ := G.exists_isLogRadius
    have hof : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
      have h := Complex.continuous_ofReal.tendsto 0
      rwa [Complex.ofReal_zero] at h
    refine RetainedUnit.hasDerivAt_mem_lie hGL (GaugeGroup.isClosed_lie G.isClosed_mats)
      (hderivLog K x) ?_
    filter_upwards [hof.eventually (hnear K x hr₁.pos), hof.eventually ((hlin K).eventually hev)]
      with t ht htE
    have h₁ : pairTransformation S U A ((t : ℂ) • K) x ∈ G.carrier :=
      (hAt _ htE).1.real hL (fun μ y ↦ G.smul_mem_lie (hK μ y) t) x
    have h₂ := hr₁.smul_logM_mem_lie h₁ ht.le
    rwa [one_div, Complex.inv_I] at h₂
  · have hsp : 0 ≤ sp S.L S.k p.val.1 := (Lattices.sp_pos (k := S.k) S.Lpos p.val.1).le
    rw [hval K x, norm_smul, norm_neg, Complex.norm_I, one_mul]
    rcases Nat.eq_zero_or_pos p.val.1 with h₀ | h₀
    · have h₁ : HasDerivAt (fun s : ℂ ↦ (pairTransformation S U A (s • K) x : Mat)) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : Mat)).congr_of_eventuallyEq
          (((hlin K).eventually hev).mono fun s hs ↦ by
            exact congrArg Units.val ((hAt _ hs).1.scale_zero p h₀ x hx))
      rw [(hline K x).unique h₁, norm_zero]
      positivity
    · have hsize (s : ℂ) : 0 ≤ admissibleBlockFieldSize S p (s • K) ∧
          admissibleBlockFieldSize S p (s • K) ≤ ‖s‖ * (sp S.L S.k p.val.1 * m) := by
        constructor
        · refine mul_nonneg hsp (Real.sSup_nonneg ?_)
          rintro _ ⟨μ, y, -, -, rfl⟩
          exact norm_nonneg _
        · rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (by positivity)) hsp
          rintro _ ⟨μ, y, h₁, h₂, rfl⟩
          rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
          exact mul_le_mul_of_nonneg_left (hKm μ y h₁ h₂) (norm_nonneg s)
      have hsm : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ * (sp S.L S.k p.val.1 * m) ≤ P⁻¹ := by
        have h₁ : ContinuousAt (fun s : ℂ ↦ ‖s‖ * (sp S.L S.k p.val.1 * m)) 0 :=
          (continuous_norm.continuousAt (x := (0 : ℂ))).mul continuousAt_const
        refine (h₁.eventually (gt_mem_nhds ?_)).mono fun _ h₂ ↦ h₂.le
        show ‖(0 : ℂ)‖ * (sp S.L S.k p.val.1 * m) < P⁻¹
        rw [norm_zero, zero_mul]
        positivity
      refine (hline K x).le_of_lip' (by positivity) ?_
      filter_upwards [hsm, (hlin K).eventually hev] with s hs hsE
      obtain ⟨ht₀, ht, -⟩ := admissibleBlockFieldSize_bounds S p A
        (ρ := P⁻¹) (by positivity) fun μ x ↦ (hA μ x).trans (min_le_right _ _)
      obtain ⟨h₁, -, -⟩ := (hAt _ hsE).1.size p h₀ (hsmall (hsize s).1 ((hsize s).2.trans hs)).1
        (hsmall ht₀ ht).1 x hx
      rw [zero_smul, hone x, Units.val_one, sub_zero]
      refine h₁.trans ((mul_le_mul_of_nonneg_left (hsize s).2 (by positivity)).trans_eq ?_)
      ring
  · have h₁ : HasDerivAt (fun s : ℂ ↦ (pairTransformation S U A (s • K) x : Mat)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : Mat)).congr_of_eventuallyEq
        (((hlin K).eventually hev).mono fun s hs ↦ by
          exact congrArg Units.val ((hAt _ hs).1.scale_zero p hp x hx))
    rw [hval K x, (hline K x).unique h₁, smul_zero]

end CoreLean.RetainedVariational
