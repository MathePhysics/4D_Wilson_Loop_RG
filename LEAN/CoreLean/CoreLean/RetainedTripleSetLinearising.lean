module

public import CoreLean.RetainedTripleSetRemainderJoint
public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.RetainedLinearisingPairData
public import CoreLean.RetainedLinearisingLieFixedPoint
public import CoreLean.RetainedTripleOperators
public import CoreLean.Linearising

@[expose] public section

/-! The actual linearising equation of a triple on its supported rows. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" Z "," ν "]" => retainedTripleSetLayerNorm Z (fun _ => 1) ν

/-- Coordinates scaled by the layer spacings of the rows read by the triple. -/
def retainedTripleSetLayerScale (Z : Set Torus) : Rows[Z] ≃L[ℂ] Rows[Z] :=
  (LinearEquiv.piCongrRight fun b : retainedTripleSetRows Z =>
    (LinearEquiv.smulOfUnit (Units.mk0 (b.val.ac : ℂ)
      (by exact_mod_cast b.val.ac_pos.ne')) : Mat ≃ₗ[ℂ] Mat)).toContinuousLinearEquiv

omit [NeZero N] in
private theorem tripleSet_scale_component (Z : Set Torus) (ν : Rows[Z]) (b : retainedTripleSetRows Z) :
    ‖retainedTripleSetLayerScale Z ν b‖ = b.val.ac * ‖ν b‖ := by
  change ‖(b.val.ac : ℂ) • ν b‖ = _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg b.val.ac_pos.le]

omit [NeZero N] in
private theorem tripleSet_layer_sample (Z : Set Torus) (ν : Rows[Z]) (b : retainedTripleSetRows Z) :
    b.val.ac * ‖ν b‖ ≤ n[Z,ν] := by
  let f (c : retainedTripleSetRows Z) := c.val.ac * ‖ν c‖
  have hRange : {t | ∃ b : retainedTripleSetRows Z, t = f b} = Set.range f := by
    ext t
    exact exists_congr fun _ => eq_comm
  have he : n[Z,ν] = sSup (Set.range f) := by
    unfold retainedTripleSetLayerNorm
    simp only [retainedAverageLayerWeight,neg_neg,Real.rpow_one,one_mul]
    exact congrArg sSup hRange
  rw [he]
  exact le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self b)

theorem retainedTripleSetLayerScale_norm (Z : Set Torus) (ν : Rows[Z]) :
    ‖retainedTripleSetLayerScale Z ν‖ = n[Z,ν] := by
  have hn : 0 ≤ n[Z,ν] := by
    apply Real.sSup_nonneg
    rintro _ ⟨b,rfl⟩
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg b.val.ac_pos.le _)) (norm_nonneg _)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hn).2 fun b => ?_) ?_
  · rw [tripleSet_scale_component]
    exact tripleSet_layer_sample Z ν b
  · apply Real.sSup_le _ (norm_nonneg _)
    rintro _ ⟨b,rfl⟩
    simp only [retainedAverageLayerWeight,neg_neg,Real.rpow_one,one_mul,← tripleSet_scale_component]
    exact norm_le_pi_norm _ b

/-- The physical layer lift has its value bound in scaled
coordinates, with the ordinary complex Lie projection on the input. -/
theorem retainedTripleSet_lift_scaled_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {β B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ) (ν : Rows[Z]) :
    u[retainedTripleSetLift hG Z op ν] ≤ B * Real.sqrt N * n[Z,ν] := by
  let π := piFun hG (retainedTripleSetRows Z)
  have hPi : n[Z,π ν] ≤ Real.sqrt N*n[Z,ν] := by
    rw [← retainedTripleSetLayerScale_norm,← retainedTripleSetLayerScale_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
    intro b
    rw [tripleSet_scale_component]
    change b.val.ac * ‖piProj hG (ν b)‖ ≤ _
    calc
      _ ≤ b.val.ac*(Real.sqrt N * ‖ν b‖) :=
        mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) b.val.ac_pos.le
      _ = Real.sqrt N*(b.val.ac*‖ν b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [← tripleSet_scale_component]; exact norm_le_pi_norm _ b) (Real.sqrt_nonneg _)
  have hLift := (hOp.lift (fun _ => 1) (retainedLinearisingWeight_one θ hθ) (π ν)
    (fun b => proj_mem hG _)).1
  have hField := retainedTripleResponseNorm_field_le V (fun _ => 1) (fun _ => one_pos) β
    (retainedTripleSetLift hG Z op ν)
  exact ((le_max_left _ _).trans (hField.trans hLift)).trans
    ((mul_le_mul_of_nonneg_left hPi hB).trans_eq (by ring))

omit [NeZero N] in
private theorem tripleSet_row_fderiv (Z : Set Torus) (V : Cfg) (A B : Forms)
    (hA : DifferentiableAt ℂ (retainedTripleSetRemainder Z V) A) (b : retainedTripleSetRows Z) :
    fderiv ℂ (retainedTripleSetRemainder Z V) A B b =
      fderiv ℂ (constraintRemainderRow V b.val) A B := by
  let π : Rows[Z] →L[ℂ] Mat := ContinuousLinearMap.proj b
  have h := (π.hasFDerivAt.comp A hA.hasFDerivAt).fderiv
  exact (congrArg (fun F : Forms →L[ℂ] Mat => F B) h).symm

/-- The normalized quadratic value and linearized remainder bounds,
assembled over the actual rows read by the triple. -/
theorem retainedTripleSet_remainder_scaled_bounds (Z : Set Torus) (V : Cfg)
    {ε C₂ C₃ C_Q C_K : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hRow : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (A : Forms) (hSize : (S.L : ℝ)*u[A] ≤ ε) :
    AnalyticAt ℂ (retainedTripleSetRemainder Z V) A ∧
    n[Z,retainedTripleSetRemainder Z V A] ≤ C₂*(S.L : ℝ)^2*u[A]^2 ∧
    ∀ B : Forms, n[Z,fderiv ℂ (retainedTripleSetRemainder Z V) A B] ≤
      C₃*(S.L : ℝ)^2*u[A]*u[B] := by
  let t := (S.L : ℝ)*u[A]
  have ht : 0 ≤ t := constraintSize_nonneg A
  have hSup (b : retainedTripleSetRows Z) (e : Fine × Fin 4) (he : e ∈ layerAverageSupport S b.val) :
      b.val.ac * ‖A e.2 e.1‖ ≤ t := constraintSize_le_on_support hRM A b.val e he
  have hA : AnalyticAt ℂ (retainedTripleSetRemainder Z V) A :=
    analyticAt_pi_iff.2 fun b => (hRow b).analytic A t ht hSize (hSup b)
  refine ⟨hA,?_,?_⟩
  · rw [← retainedTripleSetLayerScale_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro b
    rw [tripleSet_scale_component]
    have h := (hRow b).value A t ht hSize (hSup b)
    change ‖retainedTripleSetRemainder Z V A b‖ ≤ _ at h
    calc
      _ = ‖retainedTripleSetRemainder Z V A b‖ * b.val.ac := mul_comm _ _
      _ ≤ C₂*t^2 := (le_div_iff₀ b.val.ac_pos).1 h
      _ = _ := by dsimp only [t]; ring
  · intro B
    rw [← retainedTripleSetLayerScale_norm]
    have hB₀ : 0 ≤ u[B] := retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) B
    have hA₀ : 0 ≤ u[A] := retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) A
    have hp : 0 ≤ C₃*(S.L : ℝ)^2*u[A]*u[B] :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₃ (sq_nonneg _)) hA₀) hB₀
    apply (pi_norm_le_iff_of_nonneg hp).2
    intro b
    rw [tripleSet_scale_component,tripleSet_row_fderiv Z V A B hA.differentiableAt b]
    let m := (S.L : ℝ)*u[B]/b.val.ac
    have hm : 0 ≤ m := div_nonneg (constraintSize_nonneg B) b.val.ac_pos.le
    have hBs (e : Fine × Fin 4) (he : e ∈ layerAverageSupport S b.val) : ‖B e.2 e.1‖ ≤ m :=
      (le_div_iff₀ b.val.ac_pos).2
        ((mul_comm _ _).trans_le (constraintSize_le_on_support hRM B b.val e he))
    have h := (hRow b).derivative A B t m ht hSize hm (hSup b) hBs
    refine (mul_le_mul_of_nonneg_left h b.val.ac_pos.le).trans_eq ?_
    dsimp only [m,t]
    field_simp [b.val.ac_pos.ne']

/-- The physical remainder in the norm coordinates of the contraction. -/
def retainedTripleSetScaledRemainder (Z : Set Torus) (V : Cfg) (A : Forms) : Rows[Z] :=
  retainedTripleSetLayerScale Z
    (retainedTripleSetRemainder Z V ((retainedLinearisingFineScale S).symm A))

theorem retainedTripleSetScaledRemainder_bounds (Z : Set Torus) (V : Cfg)
    {ε C₂ C₃ C_Q C_K : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hRow : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (A : Forms) (hA : (S.L : ℝ)*‖A‖ ≤ ε) :
    AnalyticAt ℂ (retainedTripleSetScaledRemainder Z V) A ∧
    ‖retainedTripleSetScaledRemainder Z V A‖ ≤ C₂*(S.L : ℝ)^2*‖A‖^2 ∧
    ‖fderiv ℂ (retainedTripleSetScaledRemainder Z V) A‖ ≤ C₃*(S.L : ℝ)^2*‖A‖ := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedTripleSetLayerScale (N := N) Z
  let R := retainedTripleSetRemainder Z V
  have hFine (B : Forms) : u[X.symm B] = ‖B‖ := by
    rw [← retainedLinearisingFineScale_norm,show X (X.symm B) = B from X.apply_symm_apply B]
  obtain ⟨hAn,hVal,hD⟩ := retainedTripleSet_remainder_scaled_bounds Z V hC₂ hC₃ hRM hRow
    (X.symm A) (by rwa [hFine])
  have hC : AnalyticAt ℂ (retainedTripleSetScaledRemainder Z V) A :=
    (Y.analyticAt _).comp (hAn.comp (X.symm.analyticAt A))
  refine ⟨hC,?_,?_⟩
  · change ‖Y (R (X.symm A))‖ ≤ _
    rwa [retainedTripleSetLayerScale_norm,← hFine]
  · have hdY : HasFDerivAt (retainedTripleSetScaledRemainder Z V)
        (Y.toContinuousLinearMap.comp ((fderiv ℂ R (X.symm A)).comp X.symm.toContinuousLinearMap)) A :=
      Y.toContinuousLinearMap.hasFDerivAt.comp A
        (hAn.differentiableAt.hasFDerivAt.comp A X.symm.toContinuousLinearMap.hasFDerivAt)
    rw [hdY.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro B
    change ‖Y (fderiv ℂ R (X.symm A) (X.symm B))‖ ≤ _
    rw [retainedTripleSetLayerScale_norm,← hFine B,← hFine A]
    exact hD (X.symm B)

/-- The actual unweighted linearising contraction on the rows read by
the triple, expressed in the existing Banach coordinates. -/
def retainedTripleSetLinearisingData (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {ε C₂ C₃ C_Q C_K β B θ : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hRow : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ) : Linearising.Data Forms Rows[Z] := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedTripleSetLayerScale (N := N) Z
  let H := retainedTripleSetLift hG Z op
  let B' := B*Real.sqrt N
  let κ := (C₂+1)*(S.L : ℝ)^2
  let κ' := (C₃+1)*(S.L : ℝ)^2
  let a := retainedLinearisingRadius S.L ε κ κ' B'
  let r := ε/(2*(S.L : ℝ))
  let C := retainedTripleSetScaledRemainder Z V
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.sqrt_nonneg _)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ']; positivity
  obtain ⟨ha,h₁,h₂,h₃⟩ := retainedLinearisingRadius_conditions (S := S) hB' hε hκ hκ'
  have hScale (A : Forms) (hA : ‖A‖ ≤ r) : (S.L : ℝ)*‖A‖ ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(S.L : ℝ))).1 hA
    nlinarith only [h,hε]
  refine ⟨X.toContinuousLinearMap.comp (H.toContinuousLinearMap.comp Y.symm.toContinuousLinearMap),
    C,fderiv ℂ C,B',κ,κ',r,a,hB',hκ.le,hκ'.le,ha,?_,?_,?_,?_,h₁,h₂,h₃⟩
  · intro ν
    change ‖X (H (Y.symm ν))‖ ≤ B' * ‖ν‖
    have h := retainedTripleSet_lift_scaled_bound hG Z V op hB hθ hOp (Y.symm ν)
    rwa [← retainedTripleSetLayerScale_norm,show Y (Y.symm ν) = ν from Y.apply_symm_apply ν,
      ← retainedLinearisingFineScale_norm] at h
  · intro A hA
    have h := (retainedTripleSetScaledRemainder_bounds Z V hC₂ hC₃ hRM hRow A (hScale A hA)).2.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (sq_nonneg _))
  · intro A hA
    exact (retainedTripleSetScaledRemainder_bounds Z V hC₂ hC₃ hRM hRow A
      (hScale A hA)).1.differentiableAt.hasFDerivAt
  · intro A hA
    have h := (retainedTripleSetScaledRemainder_bounds Z V hC₂ hC₃ hRM hRow A (hScale A hA)).2.2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (norm_nonneg _))

/-- The fixed point in physical layer coordinates. -/
def retainedTripleSetLinearisingFix (Z : Set Torus) (P : Linearising.Data Forms Rows[Z])
    (A : Forms) : Rows[Z] :=
  (retainedTripleSetLayerScale Z).symm (P.extendedFix (retainedLinearisingFineScale S A))

/-- The correction has the quadratic bound in the physical fine and
selected-layer coordinates. -/
theorem retainedTripleSetLinearisingFix_quadratic (Z : Set Torus) (P : Linearising.Data Forms Rows[Z])
    (A : Forms) (hA : u[A] ≤ P.a₃) :
    n[Z,retainedTripleSetLinearisingFix Z P A] ≤ 2*P.κ*u[A]^2 := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedTripleSetLayerScale (N := N) Z
  have hSize : ‖X A‖ ≤ P.a₃ := (retainedLinearisingFineScale_norm A).trans_le hA
  change n[Z,Y.symm (P.extendedFix (X A))] ≤ _
  rw [← retainedTripleSetLayerScale_norm,Y.apply_symm_apply,P.extendedFix_eq hSize,
    ← retainedLinearisingFineScale_norm A]
  exact (P.fix_spec hSize).2.2

/-- The contraction gives the physical correction, including uniqueness
and preservation of the Lie rows at every small Lie-valued fine form. -/
theorem retainedTripleSet_linearising_fixed (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {ε C₂ C₃ C_Q C_K β B θ : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hRow : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hLie : ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
      ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z V A b ∈ G.lieC) :
    let P := retainedTripleSetLinearisingData hG Z V op hε hC₂ hC₃ hB hθ hRM hRow hOp
    let D := retainedTripleSetLinearisingFix Z P
    ∀ A : Forms, A ∈ lieForms hG → u[A] ≤ P.a₃ →
      n[Z,D A] ≤ P.a₃ ∧ (∀ b, D A b ∈ G.lieC) ∧
      D A = retainedTripleSetRemainder Z V (A - (op.H (D A)).val) ∧
      ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → n[Z,ν] ≤ P.a₃ →
        ν = retainedTripleSetRemainder Z V (A - (op.H ν).val) → ν = D A := by
  intro P D A hA hSize
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedTripleSetLayerScale (N := N) Z
  let H := retainedTripleSetLift hG Z op
  let K : Set Rows[Z] := {z | ∀ b, Y.symm z b ∈ G.lieC}
  have hK : IsClosed K := by
    have hClosed : IsClosed (G.lieCSubmodule hG : Set Mat) := Submodule.isClosed_of_finiteDimensional _
    have hEq : K = ⋂ b : retainedTripleSetRows Z, (fun z : Rows[Z] => Y.symm z b) ⁻¹' G.lieC := by
      ext z; simp [K]
    rw [hEq]
    exact isClosed_iInter fun b => hClosed.preimage
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedTripleSetRows Z => Mat) b).continuous.comp Y.symm.continuous)
  have hK₀ : (0 : Rows[Z]) ∈ K := by
    intro b
    rw [map_zero]
    exact (G.lieCSubmodule hG).zero_mem
  have hSize' : ‖X A‖ ≤ P.a₃ := (retainedLinearisingFineScale_norm A).trans_le hSize
  have hH (ν : Rows[Z]) : H ν ∈ lieForms hG :=
    retainedTripleFineSpace_mem_lie hG Z (op.H (piFun hG (retainedTripleSetRows Z) ν))
  have hH' (ν : Rows[Z]) (hν : ∀ b, ν b ∈ G.lieC) : H ν = (op.H ν).val := by
    have hProj : piFun hG (retainedTripleSetRows Z) ν = ν := by
      funext b
      exact proj_eq hG (hν b) (by simp [ntr])
    change (op.H (piFun hG (retainedTripleSetRows Z) ν)).val = _
    rw [hProj]
  have hCoord (ν : Rows[Z]) : X (A - H (Y.symm ν)) = X A - P.H ν := map_sub X _ _
  have hC (ν : Rows[Z]) : P.C (X A - P.H ν) =
      Y (retainedTripleSetRemainder Z V (A - H (Y.symm ν))) := by
    rw [← hCoord]
    change Y (retainedTripleSetRemainder Z V (X.symm (X (A - H (Y.symm ν))))) = _
    rw [X.symm_apply_apply]
  have hInvariant (ν : Rows[Z]) (_ : ν ∈ K) (hν : ‖ν‖ ≤ P.a₃) : P.C (X A - P.H ν) ∈ K := by
    let W := A-H (Y.symm ν)
    have hW := (P.norm_arg_le hSize' hν).trans P.cond₁
    rw [← hCoord,retainedLinearisingFineScale_norm] at hW
    change u[W] ≤ ε/(2*(S.L : ℝ)) at hW
    have hεW : (S.L : ℝ)*u[W] ≤ ε := by
      have hl : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      have hx := (le_div_iff₀ (by positivity : 0 < 2*(S.L : ℝ))).1 hW
      nlinarith only [hx,hε]
    have hWL (i : Fin 4) (x : Fine) : W i x ∈ G.lieC :=
      (G.lieCSubmodule hG).sub_mem (hA i x) (hH (Y.symm ν) i x)
    intro b
    rw [hC,Y.symm_apply_apply]
    exact hLie W hWL hεW b
  have hFixLie := P.fix_mem_of_closed hK hK₀ hSize' hInvariant
  have hFixData := P.fix_spec hSize'
  have hDef : D A = Y.symm (P.fix (X A)) := by
    change Y.symm (P.extendedFix (X A)) = _
    rw [P.extendedFix_eq hSize']
  have hD : ∀ b, D A b ∈ G.lieC := by rw [hDef]; exact hFixLie
  have hSol : D A = retainedTripleSetRemainder Z V (A-H (D A)) := by
    rw [hDef]
    have h := congrArg Y.symm hFixData.2.1
    simpa only [hC,Y.symm_apply_apply] using h
  have hBound : n[Z,D A] ≤ P.a₃ := by
    rw [hDef,← retainedTripleSetLayerScale_norm,Y.apply_symm_apply]
    exact hFixData.1
  refine ⟨hBound,hD,by rwa [hH' _ hD] at hSol,?_⟩
  intro ν hν hνBound hνSol
  have hν' : ‖Y ν‖ ≤ P.a₃ := (retainedTripleSetLayerScale_norm Z ν).trans_le hνBound
  have hFixν : Y ν = P.C (X A - P.H (Y ν)) := by
    rw [hC,Y.symm_apply_apply,hH' _ hν,← hνSol]
  have h := P.linearising_unique hSize' hν' hFixData.1 hFixν hFixData.2.1
  simpa only [Y.symm_apply_apply,hDef] using congrArg Y.symm h

end

end CoreLean.WalkLocal
