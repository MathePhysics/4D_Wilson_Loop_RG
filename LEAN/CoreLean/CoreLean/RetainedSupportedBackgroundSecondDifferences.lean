module

public import CoreLean.RetainedBackgroundSecondDifferences
public import CoreLean.RetainedSupportStencils

@[expose] public section

/-! The two second differences of the actual inner solution on a wide domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge WalkLocal SFBounds SmallFieldBlocks LatticePaths
  BlockHolonomies LatticeKappa Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Lie[" hG "]" => lieCForms S hG

private theorem supported_second_difference_collar (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (S.ef ⁻¹' ΩD) i) :
    vectorBlockSpacing S x = a0 S ∧ ∀ j : Fin 4, vectorBlockSpacing S (x-unit _ j) = a0 S := by
  obtain ⟨z,hz,hDist⟩ : ∃ z ∉ ΩD, dist (S.ef x) z ≤ a0 S := by
    rcases not_and_or.mp hx with h | h
    · exact ⟨S.ef x,h,by rw [dist_self]; exact (a0_pos S).le⟩
    · exact ⟨S.ef (x+unit _ i),h,by rw [dist_comm]; exact support_neighbor_dist S x i⟩
  have hAt (y : Fine) (hy : dist (S.ef y) (S.ef x) ≤ a0 S) : vectorBlockSpacing S y = a0 S := by
    apply spacing_of_zero_layer
    apply (S.wide_domain_i hΩ (S.ef_mem_TL0 y) (Or.inr ⟨z,hz,?_⟩)).1
    have h := (dist_triangle (S.ef y) (S.ef x) z).trans (add_le_add hy hDist)
    have he : sp S.L S.k 0 = a0 S := by simp [sp,a0]
    rw [he]
    exact h.trans_eq (by ring)
  refine ⟨hAt x (by rw [dist_self]; exact (a0_pos S).le),?_⟩
  intro j
  have he : x-unit _ j+unit _ j = x := sub_add_cancel _ _
  have hn := support_neighbor_dist S (x-unit _ j) j
  rw [he] at hn
  exact hAt (x-unit _ j) ((dist_comm _ _).trans_le hn)

private theorem supported_backward_second_term (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (w : Bp S → ℝ) {δ M : ℝ} (hδ : 0 ≤ δ) (hw : landauWeightOfRate δ w)
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)) (g : Scalars)
    (j : Fin 4) (x : Fine)
    (hx : landauSiteWeight w x*(a0 S)^2*‖g x‖ ≤ M)
    (hy : landauSiteWeight w (x-unit _ j)*(a0 S)^2*‖g (x-unit _ j)‖ ≤ M) :
    landauSiteWeight w x*(a0 S)^3*‖Dbw (aC S) U j g x‖ ≤ (1+Real.exp (6*δ))*M := by
  let y := x-unit (SequenceAverages.N0 S) j
  have hWy := (landau_near_weight_spacing hδ hRM w hw x y ((d1_sub_unit_le x j).trans (by norm_num))).1
  have hY : landauSiteWeight w x*(a0 S)^2*‖g y‖ ≤ Real.exp (6*δ)*M :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWy (sq_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)
  have hN : ‖aC S‖ = a0 S := by rw [aC,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a0_pos S)]
  have hPow : (a0 S)^3*(a0 S)⁻¹ = (a0 S)^2 := by field_simp [(a0_pos S).ne']
  rw [Dbw,norm_smul,norm_inv,hN]
  change landauSiteWeight w x*(a0 S)^3*((a0 S)⁻¹*‖Ad (U j y)⁻¹ (g y)-g x‖) ≤ _
  rw [← mul_assoc _ _ _,mul_assoc _ ((a0 S)^3),hPow]
  have h := norm_sub_le (Ad (U j y)⁻¹ (g y)) (g x)
  rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hU j y))] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
  rw [mul_add]
  exact (add_le_add hY hx).trans_eq (by ring)

/-- On an exterior or crossing bond the second differences are bounded
directly by the first-order norm at scale zero. -/
theorem retained_supported_boundary_second_differences (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (K : Forms) (w : Bp S → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hw : landauWeightOfRate δ w)
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (S.ef ⁻¹' ΩD) i) :
    let P := landauFieldNorm U w K
    let C := 8*(1+Real.exp (6*δ))
    landauSiteWeight w x*vectorBlockSpacing S x^3*‖Ds2 (aC S) U (D1 (aC S) U K) i x‖ ≤ C*P ∧
    landauSiteWeight w x*vectorBlockSpacing S x^3*‖Lap (aC S) U (K i) x‖ ≤ C*P := by
  intro P C
  obtain ⟨hs,hsy⟩ := supported_second_difference_collar ΩD hΩ i x hx
  have hP : 0 ≤ P := landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) K
  have hGrad (j k : Fin 4) (y : Fine) (hY : vectorBlockSpacing S y = a0 S) :
      landauSiteWeight w y*(a0 S)^2*‖Dfw (aC S) U j (K k) y‖ ≤ P := by
    have h := (landauValue_sample_le w (-2) (retainedBackgroundGradient U K) (j,k) y).trans
      (show landauValueNorm w (-2) (retainedBackgroundGradient U K) ≤ P from le_max_right _ _)
    simpa only [retainedBackgroundGradient,neg_neg,Real.rpow_ofNat,hY] using h
  have hCurl (j : Fin 4) (y : Fine) (hY : vectorBlockSpacing S y = a0 S) :
      landauSiteWeight w y*(a0 S)^2*‖D1 (aC S) U K j i y‖ ≤ 2*P := by
    change landauSiteWeight w y*(a0 S)^2*‖Dfw (aC S) U j (K i) y-Dfw (aC S) U i (K j) y‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (hGrad j i y hY) (hGrad i j y hY)
  have hOne (j : Fin 4) := supported_backward_second_term U hU w hδ hw hRM (D1 (aC S) U K j i) j x
    (hCurl j x hs) (hCurl j _ (hsy j))
  have hTwo (j : Fin 4) := supported_backward_second_term U hU w hδ hw hRM (Dfw (aC S) U j (K i)) j x
    (hGrad j i x hs) (hGrad j i _ (hsy j))
  have hSum (f : Fin 4 → Mat) {D : ℝ} (hD : ∀ j, landauSiteWeight w x*(a0 S)^3*‖f j‖ ≤ D) :
      landauSiteWeight w x*(a0 S)^3*‖∑ j,f j‖ ≤ 4*D := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (mul_nonneg (hw.1 _).le (pow_nonneg (a0_pos S).le 3))).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => hD j).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat])
  rw [hs]
  constructor
  · unfold Ds2
    refine (hSum _ (D := (1+Real.exp (6*δ))*(2*P)) (fun j => ?_)).trans_eq (by dsimp only [C]; ring)
    by_cases hj : j = i
    · rw [if_neg (not_not_intro hj),norm_zero,mul_zero]
      positivity
    · rw [if_pos hj]
      exact hOne j
  · unfold Lap
    have he : 0 ≤ 1+Real.exp (6*δ) := by positivity
    have h : 4*(1+Real.exp (6*δ)) ≤ C := mul_le_mul_of_nonneg_right (by norm_num) he
    exact ((hSum _ hTwo).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h hP)


/-- The local curl and curvature estimates plus the physical Landau constraint
give both global weighted second differences of a supported form. -/
theorem retained_supported_second_differences_of_interior (hG : G.LieInput)
    (ΩD : Set Torus) (hΩ : S.IsWide ΩD) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hComplex : G.carrier ≤ G.complexified) (K : Forms) (hK : ∀ i x, K i x ∈ G.lieC)
    (hLandau : InLandauGauge S hG ΩD U K)
    (w : Bp S → ℝ) {δ r B CD CK : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r/8) (hw : landauWeightOfRate δ w)
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)) (hGreen : RetainedGlobalGreenClaims hG ΩD U r B) :
    let P := landauFieldNorm U w K
    let e := Real.exp (6*δ)
    let CE := 8*(1+e)
    let CG := max B (1+e)*(4*(S.L : ℝ)^2*e)
    (∀ i x, x ∈ bondsOf (S.ef ⁻¹' ΩD) i →
      let s := landauSiteWeight w x*vectorBlockSpacing S x^3
      s*‖Ds2 (aC S) U (D1 (aC S) U K) i x‖ ≤ CD*P ∧
      s*‖Kop (aC S) U K i x‖ ≤ CK*P) →
    landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ max CE CD*P ∧
    landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ max CE (CD+CG+CK)*P := by
  intro P e CE CG hInterior
  let D := Ds2 (aC S) U (D1 (aC S) U K)
  let V : Forms := fun i => Dfw (aC S) U i (Ds1 (aC S) U K)
  let T := Kop (aC S) U K
  have hP : 0 ≤ P := landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) K
  have hDiv := retained_background_divergence_gradient_regional hG ΩD U hΩ hU hComplex K hK hLandau
    w hδ hδr hw hRM hGreen
  have hDV (i : Fin 4) (x : Fine) : landauSiteWeight w x*vectorBlockSpacing S x^3*‖V i x‖ ≤ CG*P := by
    have h := (landauValue_sample_le w (-3) V i x).trans hDiv
    rw [neg_neg,Real.rpow_ofNat] at h
    exact h.trans_eq (by dsimp only [CG]; ring)
  have hSum (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i) :
      landauSiteWeight w x*vectorBlockSpacing S x^3*‖Lap (aC S) U (K i) x‖ ≤ (CD+CG+CK)*P := by
    have hEq : Lap (aC S) U (K i) x = (D i x+V i x)-T i x :=
      (sub_sub_cancel _ _).symm
    have hNorm : ‖(D i x+V i x)-T i x‖ ≤ ‖D i x‖+‖V i x‖+‖T i x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hPos : 0 ≤ landauSiteWeight w x*vectorBlockSpacing S x^3 :=
      mul_nonneg (hw.1 _).le (pow_nonneg (vectorBlockSpacing_pos S x).le _)
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left hNorm hPos).trans ?_
    rw [mul_add,mul_add,add_mul,add_mul]
    exact add_le_add (add_le_add (hInterior i x hx).1 (hDV i x)) (hInterior i x hx).2
  constructor
  · apply landauValueNorm_le
    intro i x
    rw [neg_neg,Real.rpow_ofNat]
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · exact (hInterior i x hx).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
    · exact (retained_supported_boundary_second_differences ΩD hΩ U hU K w hδ hw hRM i x hx).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
  · apply landauValueNorm_le
    intro i x
    rw [neg_neg,Real.rpow_ofNat]
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · exact (hSum i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
    · exact (retained_supported_boundary_second_differences ΩD hΩ U hU K w hδ hw hRM i x hx).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)

/-- The two weighted second differences of the actual derivative.
Only the current projected on the inner domain is needed. -/
theorem retained_supported_second_differences (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (W : Set Fine)
    (hW : ∀ x : Fine, S.ef x ∈ ΩD → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hA : ∀ i x, φ 0 i x ∈ G.lieC) (hK : ∀ i x, K i x ∈ G.lieC)
    (hNear : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i x, φ t i x ∈ G.lieC)
    (hLandau : InLandauGauge S hG ΩD U K)
    {α ρ R : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hαs : α ≤ 1/(48*Real.sqrt N)) (hρs : 2*ρ ≤ 1/(48*Real.sqrt N))
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2))
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2*landauFieldNorm U (fun _ => 1) (φ 0) ≤ ρ)
    (hCurrent : landauFieldNorm U (fun _ => 1) (φ 0) < R)
    (Jhat : Lie[hG] → Forms)
    (hJ : AnalyticAt ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)))
    (hId : (fun t => piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG (AverageHolo.moveC U (aC S•φ t)))) =ᶠ[𝓝 0]
      fun t => Jhat (retainedBackgroundLieCompress hG (φ t)))
    (w : Bp S → ℝ) {δ r B C : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r/8)
    (hw : landauWeightOfRate δ w) (hC : 0 ≤ C)
    (hLip : ∀ A B : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ R →
      landauFieldNorm U (fun _ => 1) B.val ≤ R →
      landauValueNorm w (-3) (Jhat A-Jhat B) ≤ C*landauFieldNorm U w (A.val-B.val))
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B) :
    let E := (S.L : ℝ)^5*Real.exp (6*δ)
    let C_rem := 512*N*(3*(2*ρ)*(2*ρ)+3*(2*ρ)*α+(2*ρ)^3)/ρ
    let C_D := C+C_rem*E
    let CE := 8*(1+Real.exp (6*δ))
    let C_Δ := C_D+max B (1+Real.exp (6*δ))*(4*(S.L : ℝ)^2*Real.exp (6*δ))+(60*Real.sqrt N*α)*E
    landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ max CE C_D*landauFieldNorm U w K ∧
    landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ max CE C_Δ*landauFieldNorm U w K := by
  intro E C_rem C_D CE C_Δ
  let A := retainedBackgroundLieCompress hG (φ 0)
  let K' : Lie[hG] := ⟨K,hK⟩
  let P := landauFieldNorm U w K
  have hA' : landauFieldNorm U (fun _ => 1) A.val < R := by
    simpa only [A,retainedBackgroundLieCompress_eq hG _ hA] using hCurrent
  have hJB := retained_background_current_line_derivative hG U Jhat A K' w hw.1 hC hA' hJ
    (fun B hB => hLip B A hB hA'.le)
  refine retained_supported_second_differences_of_interior hG ΩD hΩ U hU
    (AverageHolo.carrier_le_complexified G hGc hconn) K hK hLandau w hδ hδr hw hRM hGreen ?_
  intro i x hx
  have hPlaq := retained_background_stencil_plaquette_of_region U W hRM hP x (hW x hx.1)
  obtain ⟨hRem,hKop⟩ := retained_background_weighted_remainder_at hG hGc hconn U (φ 0) K hA hK
    hα hρ hδ hαs hρs hU hRM hSmall w hw i x hPlaq
  have he : (fun t => current (aC S) hG (AverageHolo.moveC U (aC S•φ t)) i x) =ᶠ[𝓝 (0 : ℂ)]
      fun t => Jhat (retainedBackgroundLieCompress hG (φ t)) i x := by
    filter_upwards [hId,hNear] with t ht hLie
    let Q := current (aC S) hG (AverageHolo.moveC U (aC S•φ t))
    have hProj : piF1 hG (S.ef ⁻¹' ΩD) Q i x = Q i x := by
      change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun y => piProj hG (Q i y)) x = Q i x
      rw [Set.indicator_of_mem hx,RelativeAverage.piProj_self hG (complexCurrent_moved_mem S hG U hU _ hLie i x)]
    exact hProj.symm.trans (congrFun (congrFun ht i) x)
  have hEq := retained_background_current_second_eq_at hG U φ K hφ hK Jhat hJ i x he
  have hs : 0 ≤ landauSiteWeight w x*vectorBlockSpacing S x^3 :=
    mul_nonneg (hw.1 _).le (pow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hJAt : landauSiteWeight w x*vectorBlockSpacing S x^3*‖fderiv ℂ Jhat A K' i x‖ ≤ C*P := by
    have h := (landauValue_sample_le w (-3) (fderiv ℂ Jhat A K') i x).trans hJB
    simpa only [neg_neg,Real.rpow_ofNat] using h
  constructor
  · rw [hEq]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs).trans ?_
    rw [mul_add]
    exact (add_le_add hJAt hRem).trans_eq (by dsimp only [C_D,E,C_rem,P]; ring)
  · exact hKop.trans_eq (by dsimp only [E,P]; ring)



/-- The two unweighted value estimates use the actual change of the
compressed current and the same local stencil bounds. -/
theorem retained_supported_second_difference_values (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (W : Set Fine)
    (hW : ∀ x : Fine, S.ef x ∈ ΩD → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hLandau : InLandauGauge S hG ΩD U A)
    {α ρ r B C : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hαs : α ≤ 1/(48*Real.sqrt N)) (hρs : 2*ρ ≤ 1/(48*Real.sqrt N))
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2))
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2*landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (hChange : landauValueNorm (fun _ => 1) (-3)
      (piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG (AverageHolo.moveC U (aC S•A)) - current (aC S) hG U)) ≤
        C*landauFieldNorm U (fun _ => 1) A)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B) :
    let C_D := C+512*(N : ℝ)*(3*ρ+3*α+ρ^2)*(S.L : ℝ)^5
    let C_Δ := C_D+max B 2*(4*(S.L : ℝ)^2)+(60*Real.sqrt N*α)*(S.L : ℝ)^5
    landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤ max 16 C_D*landauFieldNorm U (fun _ => 1) A ∧
    landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) ≤ max 16 C_Δ*landauFieldNorm U (fun _ => 1) A := by
  intro C_D C_Δ
  let w : Bp S → ℝ := fun _ => 1
  have hw : landauWeightOfRate 0 w := retainedLinearisingWeight_one 0 le_rfl
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have h := retained_supported_second_differences_of_interior hG ΩD hΩ U hU hComplex A hA hLandau w
    (δ := 0) le_rfl (div_nonneg hr (by norm_num)) hw hRM hGreen
    (CD := C_D) (CK := (60*Real.sqrt N*α)*(S.L : ℝ)^5)
  simp only [mul_zero,Real.exp_zero,mul_one,show (1 : ℝ)+1 = 2 by norm_num,show (8 : ℝ)*2 = 16 by norm_num] at h
  apply h
  intro i x hx
  let P := landauFieldNorm U w A
  let J := current (aC S) hG (AverageHolo.moveC U (aC S•A))
  let J₀ := current (aC S) hG U
  let F := retainedBackgroundCurrentRemainder hG U i x A
  let s := landauSiteWeight w x*vectorBlockSpacing S x^3
  have hPlaq := retained_background_stencil_plaquette_of_region U W hRM hP x (hW x hx.1)
  have hJLie := complexCurrent_moved_mem S hG U hU A hA
  have hJ₀Lie : ∀ j y, J₀ j y ∈ G.lieC := by
    have he := complexCurrent_moved_mem S hG U hU (0 : Forms)
      (fun _ _ => (G.lieCSubmodule hG).zero_mem)
    simp only [smul_zero,RelativeAverage.moveC_zero] at he
    exact he
  have hProj : piF1 hG (S.ef ⁻¹' ΩD) (J-J₀) i x = J i x-J₀ i x := by
    have hL : (J-J₀) i x ∈ G.lieC := (G.lieCSubmodule hG).sub_mem (hJLie i x) (hJ₀Lie i x)
    change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun y => piProj hG ((J-J₀) i y)) x = _
    exact (Set.indicator_of_mem hx _).trans (RelativeAverage.piProj_self hG hL)
  have hJV : s*‖J i x-J₀ i x‖ ≤ C*P := by
    have h := (landauValue_sample_le w (-3) (piF1 hG (S.ef ⁻¹' ΩD) (J-J₀)) i x).trans hChange
    rw [neg_neg,Real.rpow_ofNat,hProj] at h
    exact h
  have hF := retained_background_remainder_value_at hG hGc hconn U A hA hα hαs
    (by linarith only [hρs,hρ]) hU hRM hSmall i x hPlaq
  rw [neg_neg,Real.rpow_ofNat] at hF
  have hK := (retained_background_weighted_remainder_at hG hGc hconn U A A hA hA hα hρ le_rfl hαs hρs
    hU hRM hSmall w hw i x hPlaq).2
  rw [show (6 : ℝ)*0 = 0 by norm_num,Real.exp_zero,mul_one] at hK
  refine ⟨?_,hK.trans_eq (by ring)⟩
  have he : Ds2 (aC S) U (D1 (aC S) U A) i x = J i x-J₀ i x-F := by
    change _ = J i x-J₀ i x-(J i x-J₀ i x-Ds2 (aC S) U (D1 (aC S) U A) i x)
    exact (sub_sub_cancel _ _).symm
  rw [he]
  have hwx : 0 ≤ landauSiteWeight w x := by
    simp only [landauSiteWeight,w,zero_le_one]
  have hs : 0 ≤ s := mul_nonneg hwx (pow_nonneg (vectorBlockSpacing_pos S x).le _)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs).trans ?_
  rw [mul_add]
  exact (add_le_add hJV hF).trans_eq (by dsimp only [C_D,P]; ring)


end

end CoreLean.RetainedVariational

