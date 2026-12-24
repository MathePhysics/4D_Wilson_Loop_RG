module

public import CoreLean.RetainedTripleSetAveraging
public import CoreLean.RetainedConstraintRemainderBounds

@[expose] public section

/-! The nonlinear estimates at each row read by a triple on a set. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds RetainedGauge BlockFormDirichlet MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))
local notation "Kvol[" c "]" => ((a0 S)^4 / (LBond.ac c)^4)

/-- The quantitative remainder properties of one actual layer bond. -/
structure RetainedTripleSetRemainderRowBounds (U : Cfg) (c : LBond S) (ε C₂ C₃ C_Q C_K : ℝ) : Prop where
  local_value : ∀ A B, (∀ b ∈ layerAverageSupport S c, A b.2 b.1 = B b.2 b.1) →
    constraintRemainderRow U c A = constraintRemainderRow U c B
  analytic_zero : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0
  analytic : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    AnalyticAt ℂ (constraintRemainderRow U c) A
  value : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ‖constraintRemainderRow U c A‖ ≤ C₂*t^2/c.ac
  derivative : ∀ (A B : Forms) t m, 0 ≤ t → t ≤ ε → 0 ≤ m →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    (∀ b ∈ layerAverageSupport S c, ‖B b.2 b.1‖ ≤ m) →
    ‖fderiv ℂ (constraintRemainderRow U c) A B‖ ≤ C₃*m*t
  derivative_single : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ∀ i x (Z : Mat), ‖fderiv ℂ (constraintRemainderRow U c) A (sgl S i x Z)‖ ≤
      (if (x,i) ∈ layerAverageSupport S c then C_K*Kvol[c]*‖Z‖ else 0)*t
  quadratic_single : ∀ (A : Forms) t, 0 ≤ t →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ∀ i x (Z : Mat), ‖C2 S (fun _ => True) logUnit U (sgl S i x Z) A c‖ ≤
      if (x,i) ∈ layerAverageSupport S c then C_Q*t*Kvol[c]*‖Z‖ else 0

private theorem tripleSet_row_local_value (U : Cfg) (c : LBond S)
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hDiff : DifferentiableAt ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) 0)
    (hZero : ∀ (E : Forms), (∀ b ∈ layerAverageSupport S c, E b.2 b.1 = 0) →
      fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) 0 E = 0)
    (A B : Forms) (hAB : ∀ b ∈ layerAverageSupport S c, A b.2 b.1 = B b.2 b.1) :
    constraintRemainderRow U c A = constraintRemainderRow U c B := by
  let R := RemainderLink.Cseq S (fun _ => True) logUnit U c
  let L := RemainderLink.Lseq S (fun _ => True) logUnit U c
  let F := remMap S (fun _ => True) logUnit U c
  let E := A-B
  have hE : ∀ b ∈ layerAverageSupport S c, E b.2 b.1 = 0 := by
    intro b hb
    change A b.2 b.1 - B b.2 b.1 = 0
    rw [hAB b hb,sub_self]
  have hF : HasFDerivAt F (fderiv ℂ R 0 + L) 0 := by
    have h := hDiff.hasFDerivAt.add (L.hasFDerivAt (x := 0))
    have hfun : (fun W => R W + L W) = F := by
      funext W
      exact sub_add_cancel (F W) (L W)
    change HasFDerivAt (fun W => R W + L W) (fderiv ℂ R 0 + L) 0 at h
    rwa [hfun] at h
  let ray : ℂ →L[ℂ] Forms := (ContinuousLinearMap.id ℂ ℂ).smulRight E
  have hF' : HasFDerivAt F (fderiv ℂ R 0 + L) (ray 0) := by rw [map_zero]; exact hF
  have hD : deriv (fun s : ℂ => F (s • E)) 0 = (fderiv ℂ R 0 + L) E := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ray,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using
      (hF'.comp (0 : ℂ) ray.hasFDerivAt).hasDerivAt.deriv
  have hConst : (fun s : ℂ => F (s • E)) = fun _ => F 0 := by
    funext s
    apply layer_remMap_congr_support S U c hn
    intro b hb
    change s • E b.2 b.1 = 0
    rw [hE b hb,smul_zero]
  rw [hConst,deriv_const,ContinuousLinearMap.add_apply,hZero E hE,zero_add] at hD
  have hLin : L A = L B := by
    exact sub_eq_zero.1 ((map_sub L A B).symm.trans hD.symm)
  have hAB' : F A = F B := layer_remMap_congr_support S U c hn A B hAB
  change (c.ac : ℂ)⁻¹ • (F A - L A) = (c.ac : ℂ)⁻¹ • (F B - L B)
  rw [hAB',hLin]

/-- The previously proved pointwise analytic and kernel estimates need
only the level chart of the row on which they are applied. -/
theorem retainedTripleSet_remainder_row_bounds_of_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε C₂ C₃ C_Q C_K : ℝ, 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
      ∀ S : SeqDom, hS S = h → ∀ (U : Config N (SequenceAverages.N0 S)) (b : LBond S),
      (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) →
      LayerAverageLevelData S U b ε → RetainedTripleSetRemainderRowBounds U b ε C₂ C₃ C_Q C_K := by
  obtain ⟨εA,hεA,hAnalytic⟩ := constraintRemainder_row_analytic (N := N) h hh
  obtain ⟨εR,C₂,hεR,hC₂,hValue⟩ := RetainedGauge.relative_remainder_bound_of_level_data (N := N) h hh
  obtain ⟨εD,C₃,C_K,hεD,hC₃,hC_K,hKernel⟩ := constraintRemainder_row_kernel (N := N) h hh
  obtain ⟨εQ,C_Q,hεQ,hC_Q,hProbe⟩ := C2_single_le_of_small_level_data_uniform (N := N) h hh
  let ε := min (min εA εR) (min εD εQ)
  have hε := lt_min (lt_min hεA hεR) (lt_min hεD hεQ)
  have hA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hR : ε ≤ εR := (min_le_left _ _).trans (min_le_right _ _)
  have hD : ε ≤ εD := (min_le_right _ _).trans (min_le_left _ _)
  have hQ : ε ≤ εQ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,C₂,C₃,C_Q,C_K,hε,hC₂,hC₃,hC_Q,hC_K,?_⟩
  intro S hSame U b hn d
  let C := RemainderLink.Cseq S (fun _ => True) logUnit U b
  have hZeroSize : ∀ c ∈ layerAverageSupport S b, b.ac * ‖(0 : Form1 N (SequenceAverages.N0 S)) c.2 c.1‖ ≤ 0 := by
    intro c _
    simp
  have hAn₀ : AnalyticAt ℂ C 0 :=
    hAnalytic S hSame U b hn ε hε.le hA d 0 0 le_rfl (hε.le.trans hA) hZeroSize
  have hZero (E : Form1 N (SequenceAverages.N0 S))
      (hE : ∀ c ∈ layerAverageSupport S b, E c.2 c.1 = 0) :
      fderiv ℂ C 0 E = 0 := by
    apply norm_le_zero_iff.1
    have he : ∀ c ∈ layerAverageSupport S b, ‖E c.2 c.1‖ ≤ 0 := by
      intro c hc
      rw [hE c hc,norm_zero]
    have h := (hKernel S hSame U b hn ε hε.le hD d 0 0 le_rfl (hε.le.trans hD) hZeroSize).1
      E 0 le_rfl he
    simpa only [mul_zero,zero_mul] using h
  refine ⟨tripleSet_row_local_value U b hn hAn₀.differentiableAt hZero,?_,?_,?_,?_,?_,?_⟩
  · have hg : remMap S (fun _ => True) logUnit U b = fun W =>
        C W + RemainderLink.Lseq S (fun _ => True) logUnit U b W := by
      funext W
      exact (sub_add_cancel _ _).symm
    rw [hg]
    exact hAn₀.add ((RemainderLink.Lseq S (fun _ => True) logUnit U b).analyticAt 0)
  · intro A t ht hte hAt
    exact (hAnalytic S hSame U b hn ε hε.le hA d A t ht (hte.trans hA) hAt).fun_const_smul
      (c := (b.ac : ℂ)⁻¹)
  · intro A t ht hte hAt
    change ‖(b.ac : ℂ)⁻¹ • C A‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg b.ac_pos.le,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hValue S hSame U b hn ε hε.le hR d A t ht (hte.trans hR) hAt)
      b.ac_pos.le
  · intro A B t m ht hte hm hAt hBt
    have h := (hKernel S hSame U b hn ε hε.le hD d A t ht (hte.trans hD) hAt).1 B m hm hBt
    rw [constraintRemainderRow_deriv,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg b.ac_pos.le,mul_comm,← div_eq_mul_inv,div_le_iff₀ b.ac_pos]
    exact h.trans_eq (by ring)
  · intro A t ht hte hAt i x Z
    have h := (hKernel S hSame U b hn ε hε.le hD d A t ht (hte.trans hD) hAt).2 i x Z
    rw [constraintRemainderRow_deriv,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg b.ac_pos.le,mul_comm,← div_eq_mul_inv,div_le_iff₀ b.ac_pos]
    exact h.trans_eq (by split_ifs <;> ring)
  · intro A t ht hAt i x Z
    have h := (hProbe S hSame U b hn hε.le hQ d).2 A i x Z (t/b.ac)
      (div_nonneg ht b.ac_pos.le) (fun e he =>
        (le_div_iff₀ b.ac_pos).2 ((mul_comm _ _).trans_le (hAt e he)))
    exact h.trans_eq (by
      split_ifs
      · field_simp [b.ac_pos.ne'] <;> ring
      · rfl)

/-- On the pair given on a set, the selected rows have the actual
remainder bounds at a cutoff uniform in the sequence and support. -/
theorem retainedTripleSet_remainder_row_bounds (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c ε C₂ C₃ C_Q C_K : ℝ, 0 < c ∧ 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
      ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 4*S.L ≤ S.R*S.L^S.mM →
      ∀ (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
        (εp α₁ : ℝ) (trivial : Prop),
        0 ≤ εp → (S.L : ℝ)^2*εp ≤ c → 0 ≤ α₁ → (S.L : ℝ)*α₁ ≤ c →
        RetainedTripleSetBackground (G := G) Z V εp α₁ trivial →
        ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K := by
  obtain ⟨ε,C₂,C₃,C_Q,C_K,hε,hC₂,hC₃,hC_Q,hC_K,hBounds⟩ :=
    retainedTripleSet_remainder_row_bounds_of_level_data (N := N) ((L-1)/2) (by omega)
  obtain ⟨c,hc,hLevels⟩ := retainedTripleSet_average_levels_lie G hGc hconn L hL hε
  refine ⟨c,ε,C₂,C₃,C_Q,C_K,hc,hε,hC₂,hC₃,hC_Q,hC_K,?_⟩
  intro S hSL hm hRM Z V εp α₁ trivial hεp hεc hα hαc hBg b
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hSame : hS S = (L-1)/2 := by simp only [hS,hSL]
  obtain ⟨⟨d,_,_⟩⟩ := (hLevels S hSL hm hRM Z V εp α₁ trivial hεp hεc hα hαc hBg b).2.2
  exact hBounds S hSame V b.val hn d

end CoreLean.WalkLocal

end
