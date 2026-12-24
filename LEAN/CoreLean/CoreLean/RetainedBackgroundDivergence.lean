module

public import CoreLean.RetainedLandauGaugeSecondOrder

@[expose] public section

/-! The whole-torus Landau condition in the weighted second-order estimate. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

private theorem background_divergence_weighted (U : Cfg) (hU : IsGField G U)
    (A : Forms) (w : Bp S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hw : landauWeightOfRate δ w)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (x : Fine) :
    landauSiteWeight w x * vectorBlockSpacing S x^2 * ‖Ds1 (aC S) U A x‖ ≤
      (4 * (S.L : ℝ)^2 * Real.exp (6 * δ)) * landauFieldNorm U w A := by
  let s := vectorBlockSpacing S x
  let C := (S.L : ℝ)^2 * Real.exp (6 * δ)
  let P := landauFieldNorm U w A
  have hWx : 0 < landauSiteWeight w x := hw.1 _
  have hEach (i : Fin 4) :
      landauSiteWeight w x * s^2 * ‖Dbw (aC S) U i (A i) x‖ ≤ C * P := by
    let y := x - unit (SequenceAverages.N0 S) i
    have hNear : Blocks.d1 x y ≤ 2 := (d1_sub_unit_le x i).trans (by norm_num)
    obtain ⟨hW, hS⟩ := landau_near_weight_spacing hδ hRM w hw x y hNear
    have hS' := pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hS 2
    have hWy : 0 < landauSiteWeight w y := hw.1 _
    have hProd : landauSiteWeight w x * s^2 ≤ C * (landauSiteWeight w y * vectorBlockSpacing S y^2) := by
      calc
        _ ≤ (Real.exp (6 * δ) * landauSiteWeight w y) * ((S.L : ℝ) * vectorBlockSpacing S y)^2 :=
          mul_le_mul hW hS' (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le hWy.le)
        _ = _ := by unfold C; ring
    have hV := (landauValue_sample_le w (-2) (fun ij : Fin 4 × Fin 4 =>
      Dfw (aC S) U ij.1 (A ij.2)) (i,i) y).trans
        (show _ ≤ P from le_max_right _ _)
    rw [neg_neg, Real.rpow_ofNat] at hV
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg, GaugeGroup.opNorm_Ad (LatticeKappa.IsGField.val_mem hU _)]
    exact (mul_le_mul_of_nonneg_right hProd (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV (by unfold C; positivity))
  change landauSiteWeight w x * s^2 * ‖∑ i, Dbw (aC S) U i (A i) x‖ ≤ _
  calc
    _ ≤ landauSiteWeight w x * s^2 * ∑ i, ‖Dbw (aC S) U i (A i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hWx.le (sq_nonneg _))
    _ = ∑ i, landauSiteWeight w x * s^2 * ‖Dbw (aC S) U i (A i) x‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Fin 4, C * P := Finset.sum_le_sum fun i _ => hEach i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold C P; ring

/-- The differentiated Landau constraint controls the weighted
covariant gradient of the divergence through the actual scalar projector. -/
theorem retained_background_divergence_gradient (hG : G.LieInput) (U : Cfg)
    (hU : IsGField G U) (hComplex : G.carrier ≤ G.complexified)
    (A : Forms) (hLie : ∀ i x, A i x ∈ G.lieC) (hGauge : InLandauGauge S hG Ω U A)
    (w : Bp S → ℝ) {δ r B : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r / 8)
    (hw : landauWeightOfRate δ w)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hGreen : RetainedGlobalGreenClaims hG Ω U r B) :
    landauValueNorm w (-3) (fun i => Dfw (aC S) U i (Ds1 (aC S) U A)) ≤
      B * ((4 * (S.L : ℝ)^2 * Real.exp (6 * δ)) * landauFieldNorm U w A) := by
  let D := S.ef ⁻¹' Ω
  let P := PsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U 1 D
  let f := Ds1 (aC S) U A
  let d := (4 * (S.L : ℝ)^2 * Real.exp (6 * δ)) * landauFieldNorm U w A
  have hd : 0 ≤ d := by
    apply mul_nonneg (by positivity)
    exact landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) A
  have hw' : landauWeightOfRate (r / 8) w :=
    ⟨hw.1, fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδr (dB_nonneg S y z))) (hw.1 z).le)⟩
  have hf : ∀ x, f x ∈ G.lieC := by
    intro x
    let p := G.lieCSubmodule hG
    change (∑ i, Dbw (aC S) U i (A i) x) ∈ p
    refine p.sum_mem fun i _ => ?_
    rw [Dbw_eq_neg_Ad_Dfw]
    refine p.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hComplex (hU i _))) ?_)
    exact p.smul_mem _ (p.sub_mem (GaugeGroup.Ad_mem_lieC hG (hComplex (hU i _)) (hLie i _)) (hLie i _))
  have hProjected : f = P f := by
    change (piF0 hG D - P) f = 0 at hGauge
    have hP : piF0 hG D f = P f := sub_eq_zero.mp hGauge
    funext x
    simpa only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem (show x ∈ D from Set.mem_univ _),
      RelativeAverage.piProj_self hG (hf x)] using congrFun hP x
  have hInput : RetainedWeightedValueBound w (-2) (fun _ : Unit => f) d :=
    (retained_pair_disc_weighted_value_iff w (-2) _ d).2 (fun _ x => by
      simpa only [retainedAverageFineWeight, landauSiteWeight, neg_neg, Real.rpow_ofNat] using
        background_divergence_weighted U hU A w hδ hw hRM x)
  have hOutput := (hGreen.scalar w hw' (-2) (by norm_num) f d hd hf hInput).2.2.2.2
  rw [show (-2 : ℝ) - 1 = -3 by norm_num] at hOutput
  apply landauValueNorm_le
  intro i x
  have h := (retained_pair_disc_weighted_value_iff w (-3) _ (B * d)).1 hOutput i x
  rw [D0L_apply] at h
  change landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖Dfw (aC S) U i f x‖ ≤ _
  rw [congrArg (fun g => Dfw (aC S) U i g x) hProjected]
  exact h


/-- The projected divergence has the weighted scalar gradient bound on
retained bonds. The wide collar controls crossing bonds at scale zero. -/
theorem retained_background_divergence_gradient_regional (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Cfg) (hWide : S.IsWide ΩD) (hU : IsGField G U) (hComplex : G.carrier ≤ G.complexified)
    (A : Forms) (hLie : ∀ i x, A i x ∈ G.lieC) (hGauge : InLandauGauge S hG ΩD U A)
    (w : Bp S → ℝ) {δ r B : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r/8) (hw : landauWeightOfRate δ w)
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B) :
    landauValueNorm w (-3) (fun i => Dfw (aC S) U i (Ds1 (aC S) U A)) ≤
      max B (1+Real.exp (6*δ))*((4*(S.L : ℝ)^2*Real.exp (6*δ))*landauFieldNorm U w A) := by
  let D := S.ef ⁻¹' ΩD
  let P := PsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U 1 D
  let f := Ds1 (aC S) U A
  let d := (4*(S.L : ℝ)^2*Real.exp (6*δ))*landauFieldNorm U w A
  have hd : 0 ≤ d := mul_nonneg (by positivity) (landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) A)
  have hw' : landauWeightOfRate (r/8) w := ⟨hw.1,fun y z => (hw.2 y z).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδr (dB_nonneg S y z))) (hw.1 z).le)⟩
  have hf : ∀ x, f x ∈ G.lieC := by
    intro x
    let p := G.lieCSubmodule hG
    change (∑ i, Dbw (aC S) U i (A i) x) ∈ p
    refine p.sum_mem fun i _ => ?_
    rw [Dbw_eq_neg_Ad_Dfw]
    exact p.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hComplex (hU i _)))
      (p.smul_mem _ (p.sub_mem (GaugeGroup.Ad_mem_lieC hG (hComplex (hU i _)) (hLie i _)) (hLie i _))))
  have hP : piF0 hG D f = P f := by
    change (piF0 hG D-P) f = 0 at hGauge
    exact sub_eq_zero.mp hGauge
  have hAt (x : Fine) (hx : x ∈ D) : f x = P f x := by
    simpa only [piF0,LinearMap.coe_mk,AddHom.coe_mk,Set.indicator_of_mem hx,
      RelativeAverage.piProj_self hG (hf x)] using congrFun hP x
  have hBound (x : Fine) : landauSiteWeight w x*vectorBlockSpacing S x^2*‖f x‖ ≤ d :=
    background_divergence_weighted U hU A w hδ hw hRM x
  have hInput : RetainedWeightedValueBound w (-2) (fun _ : Unit => f) d :=
    (retained_pair_disc_weighted_value_iff w (-2) _ d).2 (fun _ x => by
      simpa only [retainedAverageFineWeight,landauSiteWeight,neg_neg,Real.rpow_ofNat] using hBound x)
  have hOutput := (hGreen.scalar w hw' (-2) (by norm_num) f d hd hf hInput).2.2.2.2
  rw [show (-2 : ℝ)-1 = -3 by norm_num] at hOutput
  apply landauValueNorm_le
  intro i x
  let y := x+unit (SequenceAverages.N0 S) i
  by_cases hb : x ∈ D ∧ y ∈ D
  · have h := (retained_pair_disc_weighted_value_iff w (-3) _ (B*d)).1 hOutput i x
    rw [D0L_apply] at h
    change landauSiteWeight w x*vectorBlockSpacing S x^(-(-3 : ℝ))*‖Dfw (aC S) U i f x‖ ≤ _
    have hDiff : Dfw (aC S) U i f x = Dfw (aC S) U i (P f) x := by
      change (aC S)⁻¹ • (Ad (U i x) (f y)-f x) = (aC S)⁻¹ • (Ad (U i x) (P f y)-P f x)
      rw [hAt x hb.1,hAt y hb.2]
    rw [hDiff]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  · have hDist : dist (S.ef x) (S.ef y) ≤ 2*sp S.L S.k 0 := by
      dsimp only [y]
      rw [SFBounds.ef_add_unit]
      exact (S.dist_bend 0 (S.ef x) i).trans
        (le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.Lpos 0).le (by norm_num))
    have hsc : S.ef x ∈ S.Γ 0 ∧ S.ef y ∈ S.Γ 0 := by
      rcases not_and_or.mp hb with hx | hy
      · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inl hx)).1,
          (S.wide_domain_i hWide (S.ef_mem_TL0 y)
            (Or.inr ⟨S.ef x,hx,by simpa only [dist_comm] using hDist⟩)).1⟩
      · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inr ⟨S.ef y,hy,hDist⟩)).1,
          (S.wide_domain_i hWide (S.ef_mem_TL0 y) (Or.inl hy)).1⟩
    have hx := spacing_of_zero_layer hsc.1
    have hy := spacing_of_zero_layer hsc.2
    have hNear : Blocks.d1 x y ≤ 2 := (d1_add_unit_le x i).trans (by norm_num)
    have hWeight := (landau_near_weight_spacing hδ hRM w hw x y hNear).1
    have hx' : landauSiteWeight w x*(a0 S)^2*‖f x‖ ≤ d := by simpa only [hx] using hBound x
    have hy' : landauSiteWeight w y*(a0 S)^2*‖f y‖ ≤ d := by simpa only [hy] using hBound y
    have hY : landauSiteWeight w x*(a0 S)^2*‖f y‖ ≤ Real.exp (6*δ)*d :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWeight (sq_nonneg _)) (norm_nonneg _)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hy' (Real.exp_pos _).le)
    have hC : ‖aC S‖ = a0 S := by rw [aC,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a0_pos S)]
    change landauSiteWeight w x*vectorBlockSpacing S x^(-(-3 : ℝ))*‖Dfw (aC S) U i f x‖ ≤ _
    rw [neg_neg,Real.rpow_ofNat,hx,Dfw,norm_smul,norm_inv,hC]
    change landauSiteWeight w x*(a0 S)^3*((a0 S)⁻¹*‖Ad (U i x) (f y)-f x‖) ≤ _
    have hPow : (a0 S)^3*(a0 S)⁻¹ = (a0 S)^2 := by field_simp [(a0_pos S).ne']
    rw [← mul_assoc _ _ _,mul_assoc _ ((a0 S)^3),hPow]
    have h := norm_sub_le (Ad (U i x) (f y)) (f x)
    rw [GaugeGroup.opNorm_Ad (hU i x)] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
    rw [mul_add]
    exact ((add_le_add hY hx').trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)


end

end CoreLean.RetainedVariational
