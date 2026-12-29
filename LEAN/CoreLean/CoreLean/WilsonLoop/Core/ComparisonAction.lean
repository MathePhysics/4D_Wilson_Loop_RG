module

public import CoreLean.WilsonLoop.Core.ComparisonLinear
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The action along the moves of the comparison of two minimisers

For the family of moves `φ(B)` of `prop:comparison`(ii), (iii) on a support, over a regular field
`U₀`, this file bounds the change of a weighted action `A(ζ, e^{ia₀φ(B)}U₀)` in the rows `B`.  The
bound of one plaquette is `eq:comparison` in the unit of its layer; the sum over the plaquettes is
`eq:summation`, so no count of the sites of the layers enters, only the sum of the norms of the
rows.

## Main statements

* `CoreLean.WilsonLoop.norm_actionTerm_expMul_add_sub_le`: the change of the term of a plaquette
  under a change of the form.
* `CoreLean.RetainedVariational.sum_plaquettesIn_mul_retainedComparisonMoment_le`: the sum over the
  plaquettes of the right sides of `eq:comparison`.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn.norm_plaquetteActionOn_sub_le`: the change
  of the weighted action between two rows, with the decay for rows away from the weight.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn.norm_plaquetteActionOn_sub_fderiv_le`: the
  weighted action is that of the base and its first variation in the direction of the linearised
  move, up to `C ‖b‖_∞ ∑_c ‖b(c)‖`.

## References

* Core, `prop:comparison`(ii), `eq:comparison`, `eq:two-moves-comparison`, `eq:summation`,
  `lem:weighted-action`, `prop:wilson-local-complex`, Step A.
-/

@[expose] public section

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MovedPlaquette LatticePaths

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}

/-- **The change of the term of a plaquette under a change of the form** (Core,
`lem:weighted-action`, for one plaquette): let `|U(∂p) - 1| ≤ α (η/a)²`, and let the forms `A` and
`K` have the sizes `ρ < 1/4096` and `d ≤ 2ρ` at `p`.  Then the terms of `e^{iη(A+K)}U` and
`e^{iηA}U` at `p` differ by at most `42 d (√𝗇 α + 80 ρ)(η/a)⁴`. -/
theorem norm_actionTerm_expMul_add_sub_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    {A K : Form1 N n} {μ ν : Fin 4} {x : Site n} {η a α ρ d : ℝ} (hη : 0 < η) (ha : η ≤ a)
    (hα : 0 ≤ α) (hP : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (η / a) ^ 2)
    (hαs : Real.sqrt N * α ≤ 1 / 512) (hρ : ρ < 1 / 4096) (hd : d ≤ 2 * ρ)
    (hA : IsPlaquetteFormBound U A η a ρ μ ν x) (hK : IsPlaquetteFormBound U K η a d μ ν x) :
    ‖actionTerm (expMul (η : ℂ) (A + K) U) μ ν x - actionTerm (expMul (η : ℂ) A U) μ ν x‖ ≤
      42 * d * (Real.sqrt N * α + 80 * ρ) * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hA.fst
  have hd0 : 0 ≤ d := le_trans (by positivity) hK.fst
  have hAd (i : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU i x)]
    linarith [norm_nonneg Z]
  -- Upstream's estimate asks for positive sizes; enlarge both by `t`.
  have key (t : ℝ) (ht : 0 < t) (hts : 8 * ρ + 4 * t ≤ 1 / 512) :
      ‖actionTerm (expMul (η : ℂ) (A + K) U) μ ν x - actionTerm (expMul (η : ℂ) A U) μ ν x‖ ≤
        42 * (d + t) * (Real.sqrt N * α + 10 * (8 * ρ + 4 * t)) * (η / a) ^ 4 :=
    DirectAction.plaquette_lipschitz (NeZero.pos N) U A K μ ν x hη ha hα (by positivity)
      (by linarith) (by linarith) (hAd μ) (hAd ν) hP hαs hts
      ⟨by linarith [hA.fst], by linarith [hA.snd], by linarith [hA.trd], by linarith [hA.fth],
        hA.dfst.trans (by linarith), hA.dsnd.trans (by linarith)⟩
      ⟨by linarith [hK.fst], by linarith [hK.snd], by linarith [hK.trd], by linarith [hK.fth],
        hK.dfst.trans (by linarith), hK.dsnd.trans (by linarith)⟩
  have hc : Continuous fun t : ℝ ↦
      42 * (d + t) * (Real.sqrt N * α + 10 * (8 * ρ + 4 * t)) * (η / a) ^ 4 := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (ge_of_tendsto hlim ?_).trans_eq (by ring)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show 0 < (1 / 512 - 8 * ρ) / 4 by linarith))] with t ht hts
  exact key t ht (by linarith)

end WilsonLoop

namespace RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete WalkLocal WilsonLoop RetainedUnit
  SmallFieldBlocks LatticePaths BlockHolonomies WalkFamilies BlockFormDirichlet.LayerBump

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The sum over the plaquettes of the right sides of `eq:comparison`** (Core, `eq:summation`):
for a weight `|ζ| ≤ v` whose plaquettes lie at a distance of at least `D(c)` from every bond `c`
where the rows do not vanish, half of the decay gives the factor `e^{-δD(c)/2}` and the other half
the sum of `eq:summation`. -/
theorem sum_plaquettesIn_mul_retainedComparisonMoment_le {δ v : ℝ} {D : LBond S → ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hR : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hv : 0 ≤ v) {W : Finset Fine}
    {ζ : Fine × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, |ζ p| ≤ v) {b : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hD : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 → ∀ c, b c ≠ 0 →
      D c ≤ S.dF (bc S.toDomSeq p.1) (initialFine S c)) :
    ∑ p ∈ plaquettesIn W, |ζ p| * (retainedComparisonMoment S δ univ b (blockPoint p.1) *
        (a0 S / vectorBlockSpacing S p.1) ^ 4) ≤
      16 * v * summationC1 S.L (1 / 2) δ * ∑ c, Real.exp (-(δ * D c / 2)) * ‖b c‖ := by
  let g (c : LBond S) (x : Fine) : ℝ := v * Real.exp (-(δ * D c / 2)) * ‖b c‖ *
    (Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq x))) *
      (a0 S / vectorBlockSpacing S x) ^ 4)
  have hg (c : LBond S) (x : Fine) : 0 ≤ g c x := by positivity
  have hterm : ∀ p ∈ plaquettesIn W,
      |ζ p| * (retainedComparisonMoment S δ univ b (blockPoint p.1) *
        (a0 S / vectorBlockSpacing S p.1) ^ 4) ≤ ∑ c, g c p.1 := by
    intro p hp
    obtain h0 | h0 := eq_or_ne (ζ p) 0
    · rw [h0, abs_zero, zero_mul]
      exact sum_nonneg fun c _ ↦ hg c _
    rw [retainedComparisonMoment, sum_mul, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    obtain hb | hb := eq_or_ne (b c) 0
    · simp [g, hb]
    have hexp : Real.exp (-δ * S.dF (blockPoint p.1).val (initialFine S c)) ≤
        Real.exp (-(δ * D c / 2)) *
          Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq p.1))) := by
      rw [← Real.exp_add, S.dF_comm (initialFine S c), blockPoint_coe]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hD p hp h0 c hb) hδ.le
      linarith
    calc _ ≤ v * (Real.exp (-(δ * D c / 2)) *
          Real.exp (-(1 / 2 * δ * S.dF (initialFine S c) (bc S.toDomSeq p.1))) * ‖b c‖ *
            (a0 S / vectorBlockSpacing S p.1) ^ 4) := by
          gcongr
          exact hζ p
      _ = g c p.1 := by ring
  calc _ ≤ ∑ p ∈ plaquettesIn W, ∑ c, g c p.1 := sum_le_sum hterm
    _ ≤ ∑ p : Fine × Fin 4 × Fin 4, ∑ c, g c p.1 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sum_nonneg fun c _ ↦ hg c _
    _ = 16 * ∑ c, ∑ x, g c x := by
      rw [Fintype.sum_prod_type, sum_comm (f := g), mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      simp
    _ ≤ 16 * ∑ c, v * Real.exp (-(δ * D c / 2)) * ‖b c‖ * summationC1 S.L (1 / 2) δ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ ?_) (by norm_num)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_neg_dF_mul_pow_le hδ hR
        (retained_background_start S hRM c).1) (by positivity)
    _ = _ := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun c _ ↦ by ring

variable [NeZero N]

/-- **The right side of `eq:comparison` by the supremum norm of the rows** (Core,
`eq:summation`). -/
theorem retainedComparisonMoment_le_mul_norm {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hR : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (b : LBond S → Matrix (Fin N) (Fin N) ℂ) (y : Bp S) :
    retainedComparisonMoment S δ univ b y ≤ 8 * summationC1 S.L (1 / 2) δ * ‖b‖ := by
  refine (retained_comparison_moment_bound S hδ hRM hR univ b y).trans ?_
  have hd : 0 ≤ retainedDirectionDistance S univ y.val :=
    Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact S.dF_nonneg _ _)
  have hc := summationC1_nonneg S.L (1 / 2) δ
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by norm_num) hc)
    (Real.exp_le_one_iff.2 (by nlinarith))) (norm_nonneg _)

variable {hG : G.LieInput} {W : Finset (Site (SequenceAverages.N0 S))}
  {Ω : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)} {Q : ComparisonConstants}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

namespace IsSupportedComparisonOn

/-- **The change of a weighted action between two rows** (Core, `lem:weighted-action` with
`eq:two-moves-comparison`): let `U₀` have plaquettes of at most `α (a₀/a_j)²` in `W ∩ Ω_j`, and let
the rows `B₁`, `B₂` of `𝔤^c` be so small that `16 B₆ c₁ ‖B_i‖ ≤ ρ < 1/4096`.  Then for a weight
`|ζ| ≤ v` whose plaquettes lie at a distance of at least `D(c)` from every bond `c` where `B₁` and
`B₂` differ,

`|A(ζ, e^{ia₀φ(B₂)}U₀) - A(ζ, e^{ia₀φ(B₁)}U₀)| ≤
  1344 B₆ c₁ (√𝗇 L² α + 80 ρ) v ∑_c e^{-δ₂D(c)/2} ‖B₂(c) - B₁(c)‖`. -/
theorem norm_plaquetteActionOn_sub_le
    (h : IsSupportedComparisonOn S hG (W : Set Fine) Ω V₀ U₀ Q φ w)
    (hU : LatticeKappa.IsGField G U₀) {α ρ : ℝ}
    (hP : ∀ j ≤ S.k, PlaqBoundHS U₀ ((W : Set Fine) ∩ S.toDomSeq.Ω j)
      (α * (a0 S / sp S.L S.k j) ^ 2))
    (hα : 0 ≤ α) (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hρ : ρ < 1 / 4096)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hR : summationR1 S.L (1 / 2) Q.δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {B₁ B₂ : LBond S → Matrix (Fin N) (Fin N) ℂ} (h₁ : B₁ ∈ rowPolydiscC G (LBond S) Q.ρ)
    (h₂ : B₂ ∈ rowPolydiscC G (LBond S) Q.ρ)
    (hB₁ : 16 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ * ‖B₁‖ ≤ ρ)
    (hB₂ : 16 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ * ‖B₂‖ ≤ ρ) {v : ℝ} (hv : 0 ≤ v)
    {D : LBond S → ℝ}
    {ζ : Fine × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, |ζ p| ≤ v)
    (hD : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 → ∀ c, B₁ c ≠ B₂ c →
      D c ≤ S.dF (bc S.toDomSeq p.1) (initialFine S c)) :
    ‖plaquetteActionOn W ζ (expMul (aC S) (φ B₂) U₀) -
        plaquetteActionOn W ζ (expMul (aC S) (φ B₁) U₀)‖ ≤
      1344 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ *
        (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) * v *
          ∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖B₂ c - B₁ c‖ := by
  have hB₆ := Q.B₆_nonneg
  have hRM' : S.L ≤ S.R * S.L ^ S.mM := by omega
  have hc := summationC1_nonneg S.L (1 / 2) Q.δ₂
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hB₁
  have hm (b : LBond S → Matrix (Fin N) (Fin N) ℂ) (y : Bp S) :
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ univ b y ≤
        16 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ * ‖b‖ :=
    (mul_le_mul_of_nonneg_left (retainedComparisonMoment_le_mul_norm Q.δ₂_pos hRM' hR b y)
      (by positivity)).trans_eq (by ring)
  have hterm : ∀ p ∈ plaquettesIn W,
      ‖(ζ p : ℂ) • actionTerm (expMul (aC S) (φ B₂) U₀) p.2.1 p.2.2 p.1 -
        (ζ p : ℂ) • actionTerm (expMul (aC S) (φ B₁) U₀) p.2.1 p.2.2 p.1‖ ≤
      84 * Q.B₆ * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) *
        (|ζ p| * (retainedComparisonMoment S Q.δ₂ univ (B₂ - B₁) (blockPoint p.1) *
          (a0 S / vectorBlockSpacing S p.1) ^ 4)) := by
    intro p hp
    have hplaq := hs_plaq_sub_one_le_of_mem_plaquettesIn hRM hα hP hp
    rw [vectorBlockSpacing_eq_sp] at hplaq ⊢
    have hsz := h.size_le B₁ h₁ p.1
    have h3 : 0 ≤ sp S.L S.k (S.toDomSeq.sc p.1) := (Lattices.sp_pos S.Lpos _).le
    have hA : IsPlaquetteFormBound U₀ (φ B₁) (a0 S) (sp S.L S.k (S.toDomSeq.sc p.1)) ρ
        p.2.1 p.2.2 p.1 :=
      isPlaquetteFormBound_of_size_le hU ((le_add_of_nonneg_right (by positivity)).trans
        (hsz.trans ((hm _ _).trans hB₁))) _ _
    have hK := isPlaquetteFormBound_of_size_le hU (h.sub_size_le B₁ h₁ B₂ h₂ p.1) p.2.1 p.2.2
    have hd : 2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ univ (B₂ - B₁) (blockPoint p.1) ≤
        2 * ρ := by
      refine (hm _ _).trans ((mul_le_mul_of_nonneg_left (norm_sub_le _ _)
        (by positivity)).trans ?_)
      rw [mul_add]
      linarith
    have key := norm_actionTerm_expMul_add_sub_le hU (a0_pos S)
      ((a0_le_vectorBlockSpacing S p.1).trans_eq (vectorBlockSpacing_eq_sp S p.1)) (by positivity)
      hplaq hαs hρ hd hA hK
    rw [add_sub_cancel] at key
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans_eq (by ring)
  have hsum := sum_plaquettesIn_mul_retainedComparisonMoment_le (b := B₂ - B₁) Q.δ₂_pos hRM' hR hv
    hζ fun p hp h0 c hc ↦ hD p hp h0 c fun h ↦ hc (by rw [Pi.sub_apply, h, sub_self])
  have hK0 : 0 ≤ 84 * Q.B₆ * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) := by positivity
  calc _ ≤ ∑ p ∈ plaquettesIn W, 84 * Q.B₆ * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) *
        (|ζ p| * (retainedComparisonMoment S Q.δ₂ univ (B₂ - B₁) (blockPoint p.1) *
          (a0 S / vectorBlockSpacing S p.1) ^ 4)) := by
        simp only [plaquetteActionOn, ← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left hsum hK0).trans_eq ?_
        simp only [Pi.sub_apply]
        ring

/-- **The weighted action to the first order in the rows** (Core, `lem:data-action-derivatives`(ii)
in the form of `prop:wilson-local-complex`, Step A): in the setting of
`norm_plaquetteActionOn_sub_le`, let `0 < r ≤ ϱ` with `16 B₆ c₁ r ≤ ρ < 1/4096`.  Then for the rows
`b` of `𝔤^c` with `‖b‖_∞ ≤ r/2` and the linearised move `K = Dφ(0)[b]`,

`|A(ζ, e^{ia₀φ(b)}U₀) - A(ζ, U₀) - D A(ζ, U₀)[K]| ≤
  2688 B₆ c₁ (√𝗇 L² α + 80 ρ) v r⁻¹ ‖b‖_∞ ∑_c ‖b(c)‖`,

by Cauchy's estimate in the direction of `b`. -/
theorem norm_plaquetteActionOn_sub_fderiv_le
    (h : IsSupportedComparisonOn S hG (W : Set Fine) Ω V₀ U₀ Q φ w)
    (hU : LatticeKappa.IsGField G U₀) {α ρ r : ℝ}
    (hP : ∀ j ≤ S.k, PlaqBoundHS U₀ ((W : Set Fine) ∩ S.toDomSeq.Ω j)
      (α * (a0 S / sp S.L S.k j) ^ 2))
    (hα : 0 ≤ α) (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hρ : ρ < 1 / 4096)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hR : summationR1 S.L (1 / 2) Q.δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : 0 < r)
    (hrQ : r ≤ Q.ρ) (hrρ : 16 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ * r ≤ ρ)
    {b : LBond S → Matrix (Fin N) (Fin N) ℂ} (hb : b ∈ rowPolydiscC G (LBond S) (r / 2)) {v : ℝ}
    (hv : 0 ≤ v) {ζ : Fine × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, |ζ p| ≤ v) :
    ‖plaquetteActionOn W ζ (expMul (aC S) (φ b) U₀) - plaquetteActionOn W ζ U₀ -
        fderiv ℂ (fun X ↦ plaquetteActionOn W ζ (expMul (aC S) X U₀)) 0 (fderiv ℂ φ 0 b)‖ ≤
      2688 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ *
        (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) * v / r * ‖b‖ * ∑ c, ‖b c‖ := by
  have hB₆ := Q.B₆_nonneg
  have hc := summationC1_nonneg S.L (1 / 2) Q.δ₂
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hrρ
  have hφ0 := h.analyticOnNhd 0 (zero_mem_rowPolydiscC Q.ρ_pos.le)
  let T : Form1 N (SequenceAverages.N0 S) → ℂ := fun X ↦ plaquetteActionOn W ζ (expMul (aC S) X U₀)
  have hT0 : T 0 = plaquetteActionOn W ζ U₀ := by simp only [T, expMul_zero_left]
  obtain rfl | hb0 := eq_or_ne b 0
  · have : T (φ 0) - plaquetteActionOn W ζ U₀ - fderiv ℂ T 0 (fderiv ℂ φ 0 0) = 0 := by
      rw [h.map_zero, hT0, map_zero, map_zero, sub_self, sub_zero]
    change ‖T (φ 0) - plaquetteActionOn W ζ U₀ - fderiv ℂ T 0 (fderiv ℂ φ 0 0)‖ ≤ _
    rw [this, norm_zero, norm_zero, mul_zero, zero_mul]
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set K₀ := 1344 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ *
    (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * ρ) * v with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  let F : ℂ → ℂ := fun z ↦ T (φ (z • b)) - T 0
  have hmem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (r / ‖b‖)) :
      z • b ∈ rowPolydiscC G (LBond S) r := by
    refine ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem _ (hb.1 c), ?_⟩
    rw [norm_smul]
    exact ((lt_div_iff₀ hbn).1 (mem_ball_zero_iff.1 hz)).le
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 (r / ‖b‖)) := fun z hz ↦ by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ φ (z • b)) z :=
      (h.analyticOnNhd _ (rowPolydiscC_mono hrQ (hmem z hz))).comp_of_eq
        (f := fun z : ℂ ↦ z • b) (analyticAt_id.smul analyticAt_const) rfl
    exact ((analyticAt_plaquetteActionOn_expMul W ζ (aC S) U₀ (φ (z • b))).comp_of_eq
      (f := fun z : ℂ ↦ φ (z • b)) h1 rfl).sub analyticAt_const
  have hFM : ∀ z ∈ Metric.ball (0 : ℂ) (r / ‖b‖), ‖F z‖ ≤ K₀ * (r / ‖b‖) * ∑ c, ‖b c‖ := by
    intro z hz
    have hzb := hmem z hz
    have h1 := h.norm_plaquetteActionOn_sub_le hU hP hα hαs hρ hRM hR (D := 0)
      (zero_mem_rowPolydiscC Q.ρ_pos.le) (rowPolydiscC_mono hrQ hzb) (by simpa using hρ0)
      ((mul_le_mul_of_nonneg_left hzb.2 (by positivity)).trans hrρ) hv hζ
      fun _ _ _ _ _ ↦ S.dF_nonneg _ _
    rw [h.map_zero] at h1
    refine h1.trans ?_
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul,
      Pi.zero_apply, sub_zero, Pi.smul_apply, norm_smul, ← mul_sum]
    have h2 := (mem_ball_zero_iff.1 hz).le
    have h3 : 0 ≤ ∑ c, ‖b c‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    calc _ = K₀ * (‖z‖ * ∑ c, ‖b c‖) := by rw [hK₀]
      _ ≤ K₀ * (r / ‖b‖ * ∑ c, ‖b c‖) := by gcongr
      _ = _ := by ring
  have hR2 : ‖(1 : ℂ)‖ ≤ r / ‖b‖ / 2 := by
    rw [norm_one, le_div_iff₀ two_pos, le_div_iff₀ hbn]
    linarith [hb.2]
  have htay := hFa.norm_sub_taylor_le_of_half_radius (div_pos hr hbn) hFM hR2 2
  have hder : fderiv ℂ F 0 1 = fderiv ℂ T 0 (fderiv ℂ φ 0 b) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
    have h2 : HasDerivAt (fun z : ℂ ↦ φ (z • b)) (fderiv ℂ φ 0 b) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (l' := fderiv ℂ φ 0) (0 : ℂ)
        (by rw [zero_smul]; exact hφ0.differentiableAt.hasFDerivAt) h1
    have h3 : HasDerivAt (fun z : ℂ ↦ T (φ (z • b))) (fderiv ℂ T 0 (fderiv ℂ φ 0 b)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := T) (l' := fderiv ℂ T 0) (0 : ℂ)
        (by
          rw [zero_smul, h.map_zero]
          exact (analyticAt_plaquetteActionOn_expMul W ζ (aC S) U₀
            0).differentiableAt.hasFDerivAt) h2
    exact (h3.sub_const (T 0)).hasFDerivAt.fderiv ▸ by simp
  have hF0 : F 0 = 0 := by simp only [F, zero_smul, h.map_zero, sub_self]
  have hF1 : F 1 = T (φ b) - plaquetteActionOn W ζ U₀ := by simp only [F, one_smul, hT0]
  simp only [sum_range_succ, sum_range_zero, zero_add, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, hF0, hder, hF1] at htay
  refine htay.trans_eq ?_
  rw [norm_one, hK₀]
  field_simp
  ring

end IsSupportedComparisonOn

end RetainedVariational

end CoreLean
