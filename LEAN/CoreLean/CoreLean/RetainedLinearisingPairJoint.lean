module

public import CoreLean.RetainedLinearisingPair
public import CoreLean.RetainedLinearisingPairJointStatement
public import CoreLean.RetainedLinearisingPairFamilyExtension
public import CoreLean.RetainedConstraintRemainderJoint

@[expose] public section

/-! Joint holomorphy of the linearising transformation in the physical pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology SFAnalytic
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

theorem retainedConstraintRemainder_shrink {ΩD : Set Torus} {U : Cfg}
    {δ ε c₄ η C₂ C₃ C_Q C_K : ℝ} (hε : 0 < ε) (hεc : ε ≤ c₄) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ η C₂ C₃ C_Q C_K) :
    RetainedConstraintRemainderAt ΩD U δ ε η C₂ C₃ C_Q C_K := by
  refine ⟨fun A hA => hR.analytic A (hA.trans_le hεc), hR.local_value, hR.zero_layer,
    hR.quadratic_symmetric, fun A hA => hR.value_bound A (hA.trans_le hεc),
    fun w hw A B hA => hR.derivative_bound w hw A B (hA.trans_le hεc), hR.second_bound,
    ?_, hR.derivative_transpose_bound, hR.second_transpose_bound, hR.third_transpose_bound⟩
  intro w hw A B hA c
  have hA' : (S.L : ℝ) * V[A] ≤ c₄ / 2 := hA.trans (div_le_div_of_nonneg_right hεc (by norm_num))
  have h := hR.third_bound w hw A B hA' c
  have hK : 0 ≤ C₃ * S.L * retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have hB := retainedLinearisingValue_nonneg w (fun _ => (hw.1 _).le) B
  have hCo : 2 * (S.L : ℝ) / c₄ ≤ 2 * (S.L : ℝ) / ε :=
    div_le_div_of_nonneg_left (by positivity) hε hεc
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCo hK) (sq_nonneg _)) hB)

/-- The moving relative-average remainder in the physical spacing coordinates. -/
theorem analyticAt_scaledRemainder_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ΩD : Set Torus) (U : E → Cfg) (H : E → Rows[ΩD] →L[ℂ] Forms) (p : (E × Forms) × Rows[ΩD])
    (hHa : AnalyticAt ℂ H p.1.1) :
    let X := retainedLinearisingFineScale (N := N) S
    let Y := retainedLinearisingLayerScale (N := N) ΩD
    let T := fun q : (E × Forms) × Rows[ΩD] => X.symm q.1.2 - H q.1.1 (Y.symm q.2)
    AnalyticAt ℂ (fun q : E × Forms => retainedConstraintRemainder ΩD (U q.1) q.2) (p.1.1,T p) →
    AnalyticAt ℂ (fun q => Y (retainedConstraintRemainder ΩD (U q.1.1) (T q))) p := by
  intro X Y T hR
  let Coord (q : (E × Forms) × Rows[ΩD]) := (q.1.1, T q)
  let C (q : E × Forms) := retainedConstraintRemainder ΩD (U q.1) q.2
  have hfst : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] => q.1.1) p :=
    analyticAt_fst.comp_of_eq analyticAt_fst rfl
  have hHq : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] => H q.1.1) p := hHa.comp_of_eq hfst rfl
  have hA : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] => X.symm q.1.2) p :=
    (X.symm.toContinuousLinearMap.analyticAt _).comp_of_eq (analyticAt_snd.comp_of_eq analyticAt_fst rfl) rfl
  have hD : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] => Y.symm q.2) p :=
    (Y.symm.toContinuousLinearMap.analyticAt _).comp_of_eq analyticAt_snd rfl
  have hT : AnalyticAt ℂ T p := hA.sub (clm_apply_analyticAt hHq hD)
  have hCoord : AnalyticAt ℂ Coord p := hfst.prod hT
  have hC : AnalyticAt ℂ C (Coord p) := hR
  have hComp : AnalyticAt ℂ (C ∘ Coord) p := hC.comp hCoord
  exact (Y.toContinuousLinearMap.analyticAt (C (Coord p))).comp (f := C ∘ Coord) hComp

theorem retainedLinearising_joint_with_pointwise_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ΩD : Set Torus) (U : E → Cfg) (H : E → Rows[ΩD] →L[ℂ] Forms) (p₀ : E)
    {B θ δ c₄ η C₂ C₃ C_Q C_K : ℝ} (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8)
    (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hHa : AnalyticAt ℂ H p₀)
    (hData : ∀ᶠ p in 𝓝 p₀,
      RetainedLinearisingHBound ΩD (U p) (H p).toLinearMap B θ ∧
      RetainedConstraintRemainderAt ΩD (U p) δ c₄ η C₂ C₃ C_Q C_K)
    (hRa : ∀ A : Forms, (S.L : ℝ) * V[A] ≤ c₄ →
      AnalyticAt ℂ (fun q : E × Forms => retainedConstraintRemainder ΩD (U q.1) q.2) (p₀,A)) :
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    ∃ D : E × Forms → Rows[ΩD],
      (∀ᶠ p in 𝓝 p₀, ∀ A : Forms, V[A] ≤ a₃ →
        retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (p,A)) ≤ a₃ ∧
        D (p,A) = retainedConstraintRemainder ΩD (U p) (A - H p (D (p,A)))) ∧
      (∀ A : Forms, V[A] ≤ a₃ → AnalyticAt ℂ D (p₀,A)) ∧
      ∀ᶠ p in 𝓝 p₀,
        ∃ (hHp : RetainedLinearisingHBound ΩD (U p) (H p).toLinearMap B θ)
          (hRp : RetainedConstraintRemainderAt ΩD (U p) δ c₄ η C₂ C₃ C_Q C_K),
        (fun A => D (p,A)) = retainedLinearisingFixedPoint ΩD
          (retainedLinearisingData ΩD (H p).toLinearMap (zero_le_one.trans hB) hθ hθδ hc₄ hC₂ hC₃ hHp hRp) := by
  intro κ κ' a₃
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let valid (p : E) := RetainedLinearisingHBound ΩD (U p) (H p).toLinearMap B θ ∧
    RetainedConstraintRemainderAt ΩD (U p) δ c₄ η C₂ C₃ C_Q C_K
  have hvalid₀ : valid p₀ := hData.self_of_nhds
  let make (p : E) (hp : valid p) := retainedLinearisingData ΩD (H p).toLinearMap
    (zero_le_one.trans hB) hθ hθδ hc₄ hC₂ hC₃ hp.1 hp.2
  let P (p : E) := if hp : valid p then make p hp else make p₀ hvalid₀
  let D (q : E × Forms) := Y.symm ((P q.1).extendedFix (X q.2))
  have hP (p : E) (hp : valid p) : P p = make p hp := dif_pos hp
  have hP₀ : P p₀ = make p₀ hvalid₀ := hP p₀ hvalid₀
  refine ⟨D, ?_, ?_, ?_⟩
  · filter_upwards [hData] with p hp A hA
    change retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLinearisingFixedPoint ΩD (P p) A) ≤ a₃ ∧
      retainedLinearisingFixedPoint ΩD (P p) A = retainedConstraintRemainder ΩD (U p)
        (A - H p (retainedLinearisingFixedPoint ΩD (P p) A))
    rw [hP p hp]
    have h := (retainedLinearisingFixedPoint_spec ΩD (H p).toLinearMap hB hθ hθδ hc₄ hC₂ hC₃ hp.1 hp.2 A hA).2.1
    exact ⟨h.1, h.2.1⟩
  · intro A hA
    let A₀ := X A
    let D₀ := (P p₀).fix A₀
    let p : (E × Forms) × Rows[ΩD] := ((p₀,A₀),D₀)
    have hP₀B : 1 ≤ (P p₀).B := by rw [hP₀]; exact hB
    have hA₀ : ‖A₀‖ ≤ (P p₀).a₃ := by rw [hP₀]; exact (retainedLinearisingFineScale_norm A).trans_le hA
    have hRad : ∀ᶠ p in 𝓝 p₀, (P p).a₃ = (P p₀).a₃ := by
      filter_upwards [hData] with q hq
      rw [hP q hq, hP₀]
      rfl
    have hWide : ∀ᶠ p in 𝓝 p₀, ∀ Z, ‖Z‖ ≤ 3 * (P p).r₀ / 2 →
        HasFDerivAt (P p).C ((P p).C' Z) Z ∧ ‖(P p).C' Z‖ ≤ (P p).κ' * ‖Z‖ := by
      filter_upwards [hData] with q hq Z hZ
      rw [hP q hq] at hZ ⊢
      change ‖Z‖ ≤ 3 * (c₄ / (2 * (S.L : ℝ))) / 2 at hZ
      have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
      have hh := mul_le_mul_of_nonneg_right hZ (show 0 ≤ 2 * (S.L : ℝ) by positivity)
      have heq : (3 * (c₄ / (2 * (S.L : ℝ))) / 2) * (2 * S.L) = 3 * c₄ / 2 := by
        field_simp [hL.ne'] <;> ring
      rw [heq] at hh
      have hSmall : (S.L : ℝ) * ‖Z‖ < c₄ := by nlinarith only [hh, hc₄]
      exact ⟨(retainedLinearisingScaledRemainder_analytic ΩD hq.2 hSmall).differentiableAt.hasFDerivAt,
        retainedLinearisingScaledRemainder_fderiv_le ΩD hθ hθδ hC₃ hq.2 hSmall⟩
    let T (q : (E × Forms) × Rows[ΩD]) := X.symm q.1.2 - H q.1.1 (Y.symm q.2)
    have hT₀ : X (T p) = (P p₀).T A₀ := by
      rw [hP₀]
      change X (X.symm A₀ - H p₀ (Y.symm D₀)) = A₀ - X (H p₀ (Y.symm ((make p₀ hvalid₀).fix A₀)))
      rw [map_sub, X.apply_symm_apply]
      dsimp only [D₀]
      rw [hP₀]
    have hTSize : (S.L : ℝ) * V[T p] ≤ c₄ := by
      have h := ((P p₀).norm_arg_le hA₀ ((P p₀).fix_spec hA₀).1).trans (P p₀).cond₁
      change ‖(P p₀).T A₀‖ ≤ (P p₀).r₀ at h
      rw [← hT₀, show ‖X (T p)‖ = V[T p] from retainedLinearisingFineScale_norm (T p), hP₀] at h
      have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
      change V[T p] ≤ c₄ / (2 * (S.L : ℝ)) at h
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ))).1 h
      linarith only [h, hc₄]
    have hR : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] =>
        Y (retainedConstraintRemainder ΩD (U q.1.1) (T q))) p :=
      analyticAt_scaledRemainder_family ΩD U H p hHa (hRa (T p) hTSize)
    have hJ : AnalyticAt ℂ (fun q : (E × Forms) × Rows[ΩD] =>
        (P q.1.1).C (q.1.2 - (P q.1.1).H q.2)) p := by
      apply hR.congr
      have ht : Tendsto (fun q : (E × Forms) × Rows[ΩD] => q.1.1) (𝓝 p) (𝓝 p₀) :=
        (continuous_fst.comp continuous_fst).continuousAt
      filter_upwards [ht.eventually hData] with q hq
      rw [hP q.1.1 hq]
      change Y (retainedConstraintRemainder ΩD (U q.1.1) (T q)) =
        Y (retainedConstraintRemainder ΩD (U q.1.1) (X.symm (q.1.2 - X (H q.1.1 (Y.symm q.2)))))
      rw [map_sub, X.symm_apply_apply]
    have hj := Linearising.Data.extendedFix_family P hP₀B hA₀ hRad hWide hJ
    have hScaled : AnalyticAt ℂ (fun q : E × Forms => (q.1, X q.2)) (p₀,A) :=
      analyticAt_fst.prod ((X.toContinuousLinearMap.analyticAt A).comp_of_eq analyticAt_snd rfl)
    let Dscaled (q : E × Forms) := (P q.1).extendedFix (X q.2)
    have hDscaled : AnalyticAt ℂ Dscaled (p₀,A) := hj.comp_of_eq hScaled rfl
    exact (Y.symm.toContinuousLinearMap.analyticAt (Dscaled (p₀,A))).comp (f := Dscaled) hDscaled
  · filter_upwards [hData] with p hp
    refine ⟨hp.1,hp.2,?_⟩
    funext A
    change retainedLinearisingFixedPoint ΩD (P p) A = retainedLinearisingFixedPoint ΩD (make p hp) A
    rw [hP p hp]

theorem retainedLinearising_joint_of_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ΩD : Set Torus) (U : E → Cfg) (H : E → Rows[ΩD] →L[ℂ] Forms) (p₀ : E)
    {B θ δ c₄ η C₂ C₃ C_Q C_K : ℝ} (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8)
    (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hHa : AnalyticAt ℂ H p₀)
    (hData : ∀ᶠ p in 𝓝 p₀,
      RetainedLinearisingHBound ΩD (U p) (H p).toLinearMap B θ ∧
      RetainedConstraintRemainderAt ΩD (U p) δ c₄ η C₂ C₃ C_Q C_K)
    (hRa : ∀ A : Forms, (S.L : ℝ) * V[A] ≤ c₄ →
      AnalyticAt ℂ (fun q : E × Forms => retainedConstraintRemainder ΩD (U q.1) q.2) (p₀,A)) :
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    ∃ D : E × Forms → Rows[ΩD],
      (∀ᶠ p in 𝓝 p₀, ∀ A : Forms, V[A] ≤ a₃ →
        retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (p,A)) ≤ a₃ ∧
        D (p,A) = retainedConstraintRemainder ΩD (U p) (A - H p (D (p,A)))) ∧
      ∀ A : Forms, V[A] ≤ a₃ → AnalyticAt ℂ D (p₀,A) := by
  dsimp only
  obtain ⟨D,hD,hAnalytic,_⟩ := retainedLinearising_joint_with_pointwise_fixed ΩD U H p₀
    hB hθ hθδ hc₄ hC₂ hC₃ hHa hData hRa
  exact ⟨D,hD,hAnalytic⟩

/-- The holomorphic family refinement of the physical linearising proposition. -/
theorem retained_linearising_pair_joint (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedLinearisingPairJointTheorem G L := by
  unfold RetainedLinearisingPairJointTheorem
  obtain ⟨aR, cR, η, C₂, C₃, C_Q, C_K, haR, hcR, hη, hηc, hC₂, hC₃, hCQ, hCK, hR⟩ :=
    retained_constraint_remainder G hGc hconn L hL
  obtain ⟨aJ, εJ, haJ, hεJ, hJoint⟩ := retained_constraint_remainder_joint_chart G hGc hconn L hL
  let a := min aR aJ
  let c₄ := min cR εJ
  have hc₄ : 0 < c₄ := lt_min hcR hεJ
  have hcR' : c₄ ≤ cR := min_le_left _ _
  have hcJ' : c₄ ≤ εJ := min_le_right _ _
  refine ⟨a, c₄, C₂ + 1, C₃ + 1, lt_min haR haJ, hc₄, by positivity, by positivity, ?_⟩
  intro S hSL hm hRS hRM ΩD hWide U α₀ εp hα₀ hεp hU hReg hPlaq α₁ δ B θ hα₁ hδ hB hθ hθδ
    hSmall hεp' hα₁' E _ _ _ p₀ X H hXa hHa V hData
  have hData' : ∀ᶠ p in 𝓝 p₀, RetainedLinearisingHBound ΩD (V p) (H p).toLinearMap B θ ∧
      RetainedConstraintRemainderAt ΩD (V p) δ c₄ η C₂ C₃ C_Q C_K := by
    filter_upwards [hData] with p hp
    have h := hR S hSL hm hRS hRM ΩD hWide U α₀ εp hα₀ hεp hU hReg hPlaq (X p) α₁ δ hα₁ hδ
      hp.1 hp.2.1 (hSmall.trans (min_le_left _ _)) (hεp'.trans hcR') (hα₁'.trans hcR')
    exact ⟨hp.2.2, retainedConstraintRemainder_shrink hc₄ hcR' hC₃ h⟩
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL' : S.L ≤ S.L ^ 2 := Nat.le_self_pow (by omega) _
    have h₁ := (Nat.mul_le_mul_left 2 hL').trans (show 2 * S.L^2 ≤ 4 * S.L^2 by omega)
    have h₂ : ((2 * S.L : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_le.2 (h₁.trans hRM)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h₂
  obtain ⟨hX₀,hReg₀,-⟩ := hData.self_of_nhds
  refine retainedLinearising_joint_of_chart ΩD V H p₀ hB hθ.le hθδ hc₄ hC₂ hC₃ hHa hData' ?_
  intro A hA
  let R (q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
    retainedConstraintRemainder ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) q.1)) q.2
  let F (q : E × Form1 N (SequenceAverages.N0 S)) := (X q.1,q.2)
  have h : AnalyticAt ℂ R (X p₀,A) :=
    hJoint S hSL hm hRS hRM' ΩD hWide U α₀ hα₀ hU hReg (X p₀) α₁ hα₁ hX₀ hReg₀
      (hSmall.trans (min_le_right _ _)) A (hA.trans hcJ')
  have hXf : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => X q.1) (p₀,A) :=
    hXa.comp (f := Prod.fst) analyticAt_fst
  have hParam : AnalyticAt ℂ F (p₀,A) := hXf.prod analyticAt_snd
  exact h.comp (f := F) hParam

end

end CoreLean.WalkLocal
