module

public import CoreLean.RetainedTripleSetLinearising
public import CoreLean.RetainedLinearisingPairFamilyExtension
public import CoreLean.RetainedTripleGradientJoint

@[expose] public section

/-! Joint holomorphy of the actual supported linearising correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators SFBounds SFAnalytic
  BlockFormDirichlet Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" Z "," ν "]" => retainedTripleSetLayerNorm Z (fun _ => 1) ν

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem tripleSet_lift_analyticAt (hG : G.LieInput) (Z : Set Torus)
    (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀) :
    AnalyticAt ℂ (fun q => (retainedTripleSetLift hG Z (op q)).toContinuousLinearMap) q₀ := by
  apply triple_linear_family_analyticAt
  intro ν
  exact ((Space[hG,Z]).subtypeL.analyticAt _).comp (hH (piFun hG (retainedTripleSetRows Z) ν))

private theorem tripleSet_scaled_family_analyticAt (Z : Set Torus) (V : E → Cfg)
    (H : E → Rows[Z] →L[ℂ] Forms) (p : (E × Forms) × Rows[Z])
    (hH : AnalyticAt ℂ H p.1.1) :
    let X := retainedLinearisingFineScale (N := N) S
    let Y := retainedTripleSetLayerScale (N := N) Z
    let T := fun q : (E × Forms) × Rows[Z] => X.symm q.1.2 - H q.1.1 (Y.symm q.2)
    AnalyticAt ℂ (fun q : E × Forms => retainedTripleSetRemainder Z (V q.1) q.2) (p.1.1,T p) →
    AnalyticAt ℂ (fun q => Y (retainedTripleSetRemainder Z (V q.1.1) (T q))) p := by
  intro X Y T hR
  have hq : AnalyticAt ℂ (fun q : (E × Forms) × Rows[Z] => q.1.1) p :=
    analyticAt_fst.comp_of_eq analyticAt_fst rfl
  have hHq : AnalyticAt ℂ (fun q : (E × Forms) × Rows[Z] => H q.1.1) p := hH.comp_of_eq hq rfl
  have hA : AnalyticAt ℂ (fun q : (E × Forms) × Rows[Z] => X.symm q.1.2) p :=
    (X.symm.toContinuousLinearMap.analyticAt _).comp_of_eq (analyticAt_snd.comp_of_eq analyticAt_fst rfl) rfl
  have hD : AnalyticAt ℂ (fun q : (E × Forms) × Rows[Z] => Y.symm q.2) p :=
    (Y.symm.toContinuousLinearMap.analyticAt _).comp_of_eq analyticAt_snd rfl
  have hT : AnalyticAt ℂ T p := hA.sub (clm_apply_analyticAt hHq hD)
  let coord (z : (E × Forms) × Rows[Z]) := (z.1.1,T z)
  let R (z : E × Forms) := retainedTripleSetRemainder Z (V z.1) z.2
  have hCoord : AnalyticAt ℂ coord p := hq.prod hT
  have hComp : AnalyticAt ℂ (R ∘ coord) p :=
    (show AnalyticAt ℂ R (coord p) from hR).comp (f := coord) hCoord
  exact (Y.toContinuousLinearMap.analyticAt (R (coord p))).comp (f := R ∘ coord) hComp

/-- Joint implicit inversion for the actual local remainder and lift.
The radius is any smaller closed ball on which the quadratic bound
keeps the correction in that same ball. -/
theorem retainedTripleSet_linearising_joint_ambient (hG : G.LieInput) (Z : Set Torus)
    (V : E → Cfg) (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    {ε C₂ C₃ C_Q C_K β B θ a : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hData : ∀ᶠ q in 𝓝 q₀,
      (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
      RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ ∧
      ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
        ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC)
    (hR : ∀ A : Forms, (S.L : ℝ)*u[A] ≤ ε →
      AnalyticAt ℂ (fun p : E × Forms => retainedTripleSetRemainder Z (V p.1) p.2) (q₀,A))
    (ha : 0 ≤ a)
    (haRad : a < retainedLinearisingRadius S.L ε ((C₂+1)*(S.L : ℝ)^2)
      ((C₃+1)*(S.L : ℝ)^2) (B*Real.sqrt N))
    (haSmall : 2*((C₂+1)*(S.L : ℝ)^2)*a ≤ 1) :
    ∃ D : E × Forms → Rows[Z],
      ∀ A : Forms, u[A] ≤ a →
        AnalyticAt ℂ D (q₀,A) ∧
        (∀ᶠ z in 𝓝 (q₀,A),
          D z = retainedTripleSetRemainder Z (V z.1) (z.2-retainedTripleSetLift hG Z (op z.1) (D z)) ∧
          (z.2 ∈ lieForms hG → ∀ b, D z b ∈ G.lieC)) ∧
        n[Z,D (q₀,A)] ≤ a ∧
        n[Z,D (q₀,A)] ≤ 2*((C₂+1)*(S.L : ℝ)^2)*u[A]^2 ∧
        (A ∈ lieForms hG → ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → n[Z,ν] ≤ a →
          ν = retainedTripleSetRemainder Z (V q₀) (A-((op q₀).H ν).val) → ν = D (q₀,A)) := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedTripleSetLayerScale (N := N) Z
  let H (q : E) := (retainedTripleSetLift hG Z (op q)).toContinuousLinearMap
  let valid (q : E) :=
    (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
    RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ ∧
    ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
      ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC
  have hValid : ∀ᶠ q in 𝓝 q₀, valid q := hData
  have h₀ := hValid.self_of_nhds
  let make (q : E) (hq : valid q) :=
    retainedTripleSetLinearisingData hG Z (V q) (op q) hε hC₂ hC₃ (zero_le_one.trans hB) hθ hRM hq.1 hq.2.1
  let P (q : E) := if hq : valid q then make q hq else make q₀ h₀
  have hP (q : E) (hq : valid q) : P q = make q hq := dite_eq_left hq
  have hP₀ : P q₀ = make q₀ h₀ := hP q₀ h₀
  let D (z : E × Forms) := retainedTripleSetLinearisingFix Z (P z.1) z.2
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hB' : 1 ≤ (P q₀).B := by
    rw [hP₀]
    change 1 ≤ B * Real.sqrt N
    have hN : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      norm_num
      exact_mod_cast NeZero.pos N
    exact one_le_mul_of_one_le_of_one_le hB hN
  have hHa := tripleSet_lift_analyticAt hG Z op q₀ hH
  have hWide : ∀ᶠ q in 𝓝 q₀, ∀ A, ‖A‖ ≤ 3*(P q).r₀/2 →
      HasFDerivAt (P q).C ((P q).C' A) A ∧ ‖(P q).C' A‖ ≤ (P q).κ'*‖A‖ := by
    filter_upwards [hValid] with q hq A hA
    rw [hP q hq] at hA ⊢
    change ‖A‖ ≤ 3*(ε/(2*(S.L : ℝ)))/2 at hA
    have hZ : (S.L : ℝ)*‖A‖ ≤ ε := by
      have h' := mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*(S.L : ℝ) by positivity)
      have hε' : 3*(ε/(2*(S.L : ℝ)))/2*(2*S.L) = 3*ε/2 := by field_simp [hL.ne']
      rw [hε'] at h'
      nlinarith only [h',hε]
    have hb := retainedTripleSetScaledRemainder_bounds Z (V q) hC₂ hC₃ hRM hq.1 A hZ
    exact ⟨hb.1.differentiableAt.hasFDerivAt,hb.2.2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (norm_nonneg _))⟩
  have hRadius : ∀ᶠ q in 𝓝 q₀, (P q).a₃ = (P q₀).a₃ := by
    filter_upwards [hValid] with q hq
    rw [hP q hq,hP₀]
    rfl
  have hNear : a < (P q₀).a₃ := by rw [hP₀]; exact haRad
  refine ⟨D,?_⟩
  intro A hA
  let A₀ := X A
  let D₀ := (P q₀).fix A₀
  let p : (E × Forms) × Rows[Z] := ((q₀,A₀),D₀)
  have hA₀ : ‖A₀‖ ≤ (P q₀).a₃ := (retainedLinearisingFineScale_norm A).trans_le (hA.trans hNear.le)
  let T (z : (E × Forms) × Rows[Z]) := X.symm z.1.2 - H z.1.1 (Y.symm z.2)
  have hCoord : X (T p) = A₀ - (P q₀).H D₀ := by
    rw [hP₀]
    change X (X.symm A₀ - H q₀ (Y.symm D₀)) = A₀ - X (H q₀ (Y.symm D₀))
    rw [map_sub,X.apply_symm_apply]
  have hSmall : (S.L : ℝ)*u[T p] ≤ ε := by
    have h := ((P q₀).norm_arg_le hA₀ ((P q₀).fix_spec hA₀).1).trans (P q₀).cond₁
    rw [← hCoord,retainedLinearisingFineScale_norm,hP₀] at h
    change u[T p] ≤ ε/(2*(S.L : ℝ)) at h
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(S.L : ℝ))).1 h
    nlinarith only [h',hε]
  have hAn := tripleSet_scaled_family_analyticAt Z V H p hHa (hR (T p) hSmall)
  have hJ : AnalyticAt ℂ (fun z : (E × Forms) × Rows[Z] =>
      (P z.1.1).C (z.1.2 - (P z.1.1).H z.2)) p := by
    apply hAn.congr
    have ht : Tendsto (fun z : (E × Forms) × Rows[Z] => z.1.1) (𝓝 p) (𝓝 q₀) :=
      (continuous_fst.comp continuous_fst).continuousAt
    filter_upwards [ht.eventually hValid] with z hz
    rw [hP z.1.1 hz]
    change Y (retainedTripleSetRemainder Z (V z.1.1) (T z)) =
      Y (retainedTripleSetRemainder Z (V z.1.1)
        (X.symm (z.1.2 - X (H z.1.1 (Y.symm z.2)))))
    rw [map_sub,X.symm_apply_apply]
  have hFix := Linearising.Data.extendedFix_family P hB' hA₀ hRadius hWide hJ
  have hArg : AnalyticAt ℂ (fun z : E × Forms => (z.1,X z.2)) (q₀,A) :=
    analyticAt_fst.prod ((X.toContinuousLinearMap.analyticAt _).comp_of_eq analyticAt_snd rfl)
  let dScaled (z : E × Forms) := (P z.1).extendedFix (X z.2)
  have hScaled : AnalyticAt ℂ dScaled (q₀,A) := hFix.comp_of_eq hArg rfl
  have hDa : AnalyticAt ℂ D (q₀,A) :=
    (Y.symm.toContinuousLinearMap.analyticAt (dScaled (q₀,A))).comp (f := dScaled) hScaled
  have hSize (q : E) (hq : valid q) : a < (make q hq).a₃ := haRad
  have hSame : D (q₀,A) = retainedTripleSetLinearisingFix Z (make q₀ h₀) A :=
    congrArg (fun Q => retainedTripleSetLinearisingFix Z Q A) hP₀
  refine ⟨hDa,?_,?_,?_,?_⟩
  · have hCont : Continuous (fun z : E × Forms => u[z.2]) := by
      have hEq : (fun z : E × Forms => u[z.2]) = fun z => ‖X z.2‖ :=
        funext fun z => (retainedLinearisingFineScale_norm z.2).symm
      rw [hEq]
      exact continuous_norm.comp
        (X.toContinuousLinearMap.continuous.comp continuous_snd)
    let R := retainedLinearisingRadius S.L ε ((C₂+1)*(S.L : ℝ)^2)
      ((C₃+1)*(S.L : ℝ)^2) (B*Real.sqrt N)
    have hLt : u[A] < R := hA.trans_lt haRad
    have hC' : ContinuousAt (fun z : E × Forms => u[z.2]) (q₀,A) := hCont.continuousAt
    have hBall : ∀ᶠ z : E × Forms in 𝓝 (q₀,A), u[z.2] < R :=
      hC'.eventually_lt continuousAt_const hLt
    filter_upwards [(continuous_fst.continuousAt.tendsto :
      Tendsto (fun p : E × Forms => p.1) (𝓝 (q₀,A)) (𝓝 q₀)).eventually hValid,
      hBall] with z hz hzBall
    have hZ : u[z.2] ≤ (make z.1 hz).a₃ := hzBall.le
    have hZX : ‖X z.2‖ ≤ (make z.1 hz).a₃ := (retainedLinearisingFineScale_norm z.2).trans_le hZ
    let Pz := make z.1 hz
    let u := Pz.fix (X z.2)
    have hDef : D z = Y.symm u := by
      change Y.symm ((P z.1).extendedFix (X z.2)) = _
      rw [hP z.1 hz,Pz.extendedFix_eq hZX]
    constructor
    · rw [hDef]
      have h := congrArg Y.symm (Pz.fix_spec hZX).2.1
      change Y.symm u = Y.symm (Y (retainedTripleSetRemainder Z (V z.1)
        (X.symm (X z.2-X (H z.1 (Y.symm u)))))) at h
      rw [Y.symm_apply_apply,map_sub,X.symm_apply_apply,X.symm_apply_apply] at h
      exact h
    · intro hL
      have hh := retainedTripleSet_linearising_fixed hG Z (V z.1) (op z.1) hε hC₂ hC₃
        (zero_le_one.trans hB) hθ hRM hz.1 hz.2.1 hz.2.2 z.2 hL hZ
      change ∀ b, retainedTripleSetLinearisingFix Z (P z.1) z.2 b ∈ G.lieC
      rw [hP z.1 hz]
      exact hh.2.1
  · have hSpec := (P q₀).fix_spec hA₀
    have hDnorm : n[Z,D (q₀,A)] = ‖D₀‖ := by
      change n[Z,Y.symm ((P q₀).extendedFix (X A))] = _
      rw [← retainedTripleSetLayerScale_norm,Y.apply_symm_apply,(P q₀).extendedFix_eq hA₀]
    rw [hDnorm]
    calc
      ‖D₀‖ ≤ 2*(P q₀).κ*‖A₀‖^2 := hSpec.2.2
      _ ≤ 2*(P q₀).κ*a^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((retainedLinearisingFineScale_norm A).trans_le hA) 2)
        (mul_nonneg (by norm_num) (P q₀).κ_nonneg)
      _ = (2*(P q₀).κ*a)*a := by ring
      _ ≤ 1*a := mul_le_mul_of_nonneg_right (by rw [hP₀]; exact haSmall) ha
      _ = a := one_mul _
  · rw [hSame]
    exact retainedTripleSetLinearisingFix_quadratic Z (make q₀ h₀) A (hA.trans (hSize q₀ h₀).le)
  · intro hL ν hν hνSize hνEq
    rw [hSame]
    have hBound := retainedTripleSet_linearising_fixed hG Z (V q₀) (op q₀) hε hC₂ hC₃
      (zero_le_one.trans hB) hθ hRM h₀.1 h₀.2.1 h₀.2.2 A hL (hA.trans (hSize q₀ h₀).le)
    exact hBound.2.2.2 ν hν (hνSize.trans (hSize q₀ h₀).le) hνEq

/-- Joint implicit inversion for the actual local remainder and lift.
The radius is any smaller closed ball on which the quadratic bound
keeps the correction in that same ball. -/
theorem retainedTripleSet_linearising_joint_quadratic (hG : G.LieInput) (Z : Set Torus)
    (V : E → Cfg) (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    {ε C₂ C₃ C_Q C_K β B θ a : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hData : ∀ᶠ q in 𝓝 q₀,
      (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
      RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ ∧
      ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
        ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC)
    (hR : ∀ A : Forms, (S.L : ℝ)*u[A] ≤ ε →
      AnalyticAt ℂ (fun p : E × Forms => retainedTripleSetRemainder Z (V p.1) p.2) (q₀,A))
    (ha : 0 ≤ a)
    (haRad : a < retainedLinearisingRadius S.L ε ((C₂+1)*(S.L : ℝ)^2)
      ((C₃+1)*(S.L : ℝ)^2) (B*Real.sqrt N))
    (haSmall : 2*((C₂+1)*(S.L : ℝ)^2)*a ≤ 1) :
    ∃ D : E × Space[hG,Z] → Rows[Z],
      ∀ A : Space[hG,Z], u[A.val] ≤ a →
        AnalyticAt ℂ D (q₀,A) ∧
        (∀ᶠ z in 𝓝 (q₀,A),
          D z = retainedTripleSetRemainder Z (V z.1) (z.2 - (op z.1).H (D z)).val) ∧
        (∀ b, D (q₀,A) b ∈ G.lieC) ∧ n[Z,D (q₀,A)] ≤ a ∧
        n[Z,D (q₀,A)] ≤ 2*((C₂+1)*(S.L : ℝ)^2)*u[A.val]^2 ∧
        ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → n[Z,ν] ≤ a →
          ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val → ν = D (q₀,A) := by
  obtain ⟨D,hD⟩ := retainedTripleSet_linearising_joint_ambient hG Z V op q₀ hε hC₂ hC₃
    hB hθ hRM hH hData hR ha haRad haSmall
  let Ψ (z : E × Space[hG,Z]) := (z.1,z.2.val)
  refine ⟨D ∘ Ψ,fun A hA => ?_⟩
  obtain ⟨hAn,hEq,hBound,hQuad,hUnique⟩ := hD A.val hA
  have hΨ : AnalyticAt ℂ Ψ (q₀,A) := analyticAt_fst.prod
    ((Space[hG,Z]).subtypeL.analyticAt A |>.comp_of_eq analyticAt_snd rfl)
  have hLie := hEq.self_of_nhds.2 (retainedTripleFineSpace_mem_lie hG Z A)
  refine ⟨hAn.comp (f := Ψ) hΨ,?_,hLie,hBound,hQuad,hUnique (retainedTripleFineSpace_mem_lie hG Z A)⟩
  filter_upwards [hΨ.continuousAt.tendsto.eventually hEq] with z hz
  have hZ := hz.2 (retainedTripleFineSpace_mem_lie hG Z z.2)
  have hπ : piFun hG (retainedTripleSetRows Z) (D (Ψ z)) = D (Ψ z) := by
    funext b
    exact proj_eq hG (hZ b) (by simp [ntr])
  change D (Ψ z) = retainedTripleSetRemainder Z (V z.1) (z.2.val-((op z.1).H (D (Ψ z))).val)
  have hh := hz.1
  change D (Ψ z) = retainedTripleSetRemainder Z (V z.1)
    (z.2.val-((op z.1).H (piFun hG (retainedTripleSetRows Z) (D (Ψ z)))).val) at hh
  rwa [hπ] at hh
/-- Joint implicit inversion with the original physical existence and uniqueness interface. -/
theorem retainedTripleSet_linearising_joint (hG : G.LieInput) (Z : Set Torus)
    (V : E → Cfg) (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    {ε C₂ C₃ C_Q C_K β B θ a : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hData : ∀ᶠ q in 𝓝 q₀,
      (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
      RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ ∧
      ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
        ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC)
    (hR : ∀ A : Forms, (S.L : ℝ)*u[A] ≤ ε →
      AnalyticAt ℂ (fun p : E × Forms => retainedTripleSetRemainder Z (V p.1) p.2) (q₀,A))
    (ha : 0 ≤ a)
    (haRad : a < retainedLinearisingRadius S.L ε ((C₂+1)*(S.L : ℝ)^2)
      ((C₃+1)*(S.L : ℝ)^2) (B*Real.sqrt N))
    (haSmall : 2*((C₂+1)*(S.L : ℝ)^2)*a ≤ 1) :
    ∃ D : E × Space[hG,Z] → Rows[Z],
      ∀ A : Space[hG,Z], u[A.val] ≤ a →
        AnalyticAt ℂ D (q₀,A) ∧
        (∀ᶠ z in 𝓝 (q₀,A),
          D z = retainedTripleSetRemainder Z (V z.1) (z.2 - (op z.1).H (D z)).val) ∧
        (∀ b, D (q₀,A) b ∈ G.lieC) ∧ n[Z,D (q₀,A)] ≤ a ∧
        ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → n[Z,ν] ≤ a →
          ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val → ν = D (q₀,A) := by
  obtain ⟨D,hD⟩ := retainedTripleSet_linearising_joint_quadratic hG Z V op q₀ hε hC₂ hC₃
    hB hθ hRM hH hData hR ha haRad haSmall
  refine ⟨D,fun A hA => ?_⟩
  obtain ⟨hAn,hEq,hLie,hBound,_,hUnique⟩ := hD A hA
  exact ⟨hAn,hEq,hLie,hBound,hUnique⟩
end

end CoreLean.WalkLocal
