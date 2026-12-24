module

public import CoreLean.RetainedLinearisingPairJoint
public import CoreLean.RetainedDivergenceFixedAnalytic

@[expose] public section

/-! Its analytic germ for the moving physical linearising map. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- Joint analyticity of the actual linearising map at the regular
entry needs a contraction on the base chart only. -/
theorem retainedDivergence_linearising_of_moving_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
    (ΩD : Set Torus) (U : E → Cfg) (H : E → Rows[ΩD] →L[ℂ] Forms) (p₀ : E)
    {B θ δ r r₃ C₂ C₃ C_Q C_Q' : ℝ} (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8)
    (hr : 0 < r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD (U p₀) (H p₀).toLinearMap B θ)
    (hR : RetainedConstraintRemainderAt ΩD (U p₀) δ r r₃ C₂ C₃ C_Q C_Q')
    (hHA : AnalyticAt ℂ H p₀)
    (hRA : ∀ A : Forms, (S.L : ℝ) * V[A] ≤ r →
      AnalyticAt ℂ (fun q : E × Forms => retainedConstraintRemainder ΩD (U q.1) q.2) (p₀,A)) :
    let P := retainedLinearisingData ΩD (H p₀).toLinearMap (zero_le_one.trans hB)
      hθ hθδ hr hC₂ hC₃ hH hR
    ∃ D : E × Forms → Rows[ΩD], (∀ A, D (p₀,A) = retainedLinearisingFixedPoint ΩD P A) ∧
      ∀ A : Forms, V[A] ≤ P.a₃ →
      AnalyticAt ℂ D (p₀,A) ∧
      ∀ᶠ q in 𝓝 (p₀,A), D q = retainedConstraintRemainder ΩD (U q.1) (q.2 - H q.1 (D q)) := by
  intro P
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let Ψ (q : (E × Forms) × Rows[ΩD]) :=
    Y (retainedConstraintRemainder ΩD (U q.1.1) (X.symm q.1.2 - H q.1.1 (Y.symm q.2)))
  let F := retainedDivergenceSelectedFixed Ψ P.a₃
  let D (q : E × Forms) := Y.symm (F (q.1,X q.2))
  have hPH (ν : Rows[ΩD]) : X (H p₀ (Y.symm ν)) = P.H ν := rfl
  have hPC (z : Forms) : Y (retainedConstraintRemainder ΩD (U p₀) (X.symm z)) = P.C z := rfl
  have he (a : Forms) (ν : Rows[ΩD]) : Ψ ((p₀,a),ν) = P.C (a - P.H ν) := by
    change Y (retainedConstraintRemainder ΩD (U p₀) (X.symm a - H p₀ (Y.symm ν))) = P.C (a - P.H ν)
    have hz : X.symm (a - P.H ν) = X.symm a - H p₀ (Y.symm ν) := by
      rw [← hPH ν, map_sub, X.symm_apply_apply]
    exact (congrArg (fun z => Y (retainedConstraintRemainder ΩD (U p₀) z)) hz.symm).trans (hPC (a - P.H ν))
  have hBase (a : Forms) : F (p₀,a) = P.extendedFix a := by
    let Q (ν : Rows[ΩD]) := ‖ν‖ ≤ P.a₃ ∧ Ψ ((p₀,a),ν) = ν
    let R (ν : Rows[ΩD]) := ‖ν‖ ≤ P.a₃ ∧ ν = P.C (a - P.H ν)
    have hQR (ν : Rows[ΩD]) : Q ν ↔ R ν := by
      unfold Q R
      rw [he a ν,eq_comm]
    have hiff : (∃! ν, Q ν) ↔ ∃! ν, R ν := existsUnique_congr hQR
    unfold F retainedDivergenceSelectedFixed Linearising.Data.extendedFix
    by_cases hQ : ∃! ν, Q ν
    · have hR := hiff.1 hQ
      rw [dite_eq_left hQ,dite_eq_left hR]
      exact hR.unique ((hQR _).1 (Classical.choose_spec hQ.exists)) (Classical.choose_spec hR.exists)
    · have hR : ¬ ∃! ν, R ν := fun h => hQ (hiff.2 h)
      rw [dite_eq_right hQ,dite_eq_right hR]
  refine ⟨D,?_,?_⟩
  · intro A
    change Y.symm (F (p₀,X A)) = Y.symm (P.extendedFix (X A))
    rw [hBase]
  intro A hA
  let a := X A
  have ha : ‖a‖ ≤ P.a₃ := (retainedLinearisingFineScale_norm A).trans_le hA
  have hT (ν : Rows[ΩD]) (hν : ‖ν‖ ≤ P.a₃) :
      (S.L : ℝ) * V[X.symm a - H p₀ (Y.symm ν)] < r := by
    have h := (P.norm_arg_le ha hν).trans P.cond₁
    have hE : X (X.symm a - H p₀ (Y.symm ν)) = a - P.H ν := by
      rw [map_sub,X.apply_symm_apply,hPH]
    rw [← hE,retainedLinearisingFineScale_norm] at h
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    change _ ≤ r / (2 * (S.L : ℝ)) at h
    have h₀ := (le_div_iff₀ (show 0 < 2 * (S.L : ℝ) by positivity)).1 h
    linarith [hr]
  have hAΨ (ν : Rows[ΩD]) (hν : ‖ν‖ ≤ P.a₃) : AnalyticAt ℂ Ψ ((p₀,a),ν) :=
    analyticAt_scaledRemainder_family ΩD U H ((p₀,a),ν) hHA
      (hRA _ (hT ν hν).le)
  have hB₀ : 0 ≤ P.B := P.B_nonneg
  have hrad : 0 < (1 + P.B) * P.a₃ := mul_pos (by positivity) P.a₃_pos
  have hMap (ν : Rows[ΩD]) (hν : ‖ν‖ ≤ P.a₃) : ‖Ψ ((p₀,a),ν)‖ < P.a₃ := by
    let T := X.symm a - H p₀ (Y.symm ν)
    have hs : V[T] ≤ (1 + P.B) * P.a₃ := by
      have h := P.norm_arg_le ha hν
      have he : X T = a - P.H ν := by rw [show T = _ from rfl,map_sub,X.apply_symm_apply,hPH]
      rwa [← he,retainedLinearisingFineScale_norm] at h
    have hC : ‖Ψ ((p₀,a),ν)‖ ≤ C₂ * (S.L : ℝ)^2 * V[T]^2 := by
      change ‖Y (retainedConstraintRemainder ΩD (U p₀) T)‖ ≤ _
      rw [retainedLinearisingLayerScale_norm]
      exact (retainedLinearisingLayerNorm_le ΩD _ _ (by positivity)).2 (hR.value_bound T (hT ν hν))
    have hs₀ := retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) T
    have hL₀ : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hL : 0 < (S.L : ℝ)^2 := pow_pos hL₀ 2
    refine hC.trans_lt ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs₀ hs 2) (by positivity : 0 ≤ C₂ * (S.L : ℝ)^2)).trans_lt ?_)
    have hκ : C₂ * (S.L : ℝ)^2 < P.κ := by
      change C₂ * (S.L : ℝ)^2 < (C₂ + 1) * (S.L : ℝ)^2
      exact mul_lt_mul_of_pos_right (by linarith) hL
    refine (mul_lt_mul_of_pos_right hκ (pow_pos hrad 2)).trans_le ?_
    calc
      _ = (P.κ * (1 + P.B)^2 * P.a₃) * P.a₃ := by ring
      _ ≤ 1 * P.a₃ := mul_le_mul_of_nonneg_right P.cond₂ P.a₃_pos.le
      _ = _ := one_mul _
  have hDer (ν : Rows[ΩD]) (hν : ‖ν‖ ≤ P.a₃) :
      ‖fderiv ℂ (fun z => Ψ ((p₀,a),z)) ν‖ ≤ 1 / 2 := by
    let R := a - P.H ν
    have hR₀ : ‖R‖ ≤ (1 + P.B) * P.a₃ := P.norm_arg_le ha hν
    have hDr : HasFDerivAt (fun z => P.C (a - P.H z)) ((P.C' R).comp (-P.H)) ν :=
      (P.deriv_C R (hR₀.trans P.cond₁)).comp ν (P.H.hasFDerivAt.neg.const_add a)
    have he' := (hDr.congr_of_eventuallyEq (Filter.Eventually.of_forall (he a))).fderiv
    rw [he']
    have hHn : ‖P.H‖ ≤ P.B := P.H.opNorm_le_bound hB₀ P.norm_H
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_neg]
    have hC' := (P.norm_C' R (hR₀.trans P.cond₁)).trans (mul_le_mul_of_nonneg_left hR₀ P.κ'_nonneg)
    refine (mul_le_mul hC' hHn (norm_nonneg _) (by have := P.κ'_nonneg; positivity)).trans ?_
    have hK : P.κ' * ((1 + P.B) * P.a₃) * P.B ≤ P.κ' * (1 + P.B)^2 * P.a₃ := by
      have h := mul_le_mul_of_nonneg_left (show P.B ≤ 1 + P.B by linarith)
        (by have := P.κ'_nonneg; positivity : 0 ≤ P.κ' * ((1 + P.B) * P.a₃))
      exact h.trans_eq (by ring)
    exact hK.trans (by linarith only [P.cond₃])
  obtain ⟨hF,hFfix⟩ := retainedDivergence_selected_fixed_analytic Ψ P.a₃_pos hAΨ hMap hDer
  have hEnter : AnalyticAt ℂ (fun q : E × Forms => (q.1,X q.2)) (p₀,A) :=
    analyticAt_fst.prod ((X.toContinuousLinearMap.analyticAt A).comp (f := Prod.snd) analyticAt_snd)
  have hD : AnalyticAt ℂ D (p₀,A) := (Y.symm.toContinuousLinearMap.analyticAt _).comp
    (f := fun q : E × Forms => F (q.1,X q.2)) (hF.fun_comp (f := fun q : E × Forms => (q.1,X q.2)) hEnter)
  refine ⟨hD,?_⟩
  have hEvent := hEnter.continuousAt.eventually hFfix
  filter_upwards [hEvent] with q hq
  apply Y.injective
  change Y (Y.symm (F (q.1,X q.2))) = Y (retainedConstraintRemainder ΩD (U q.1) (q.2 - H q.1 (D q)))
  rw [Y.apply_symm_apply]
  change Y (retainedConstraintRemainder ΩD (U q.1) (X.symm (X q.2) - H q.1 (D q))) = F (q.1,X q.2) at hq
  rw [X.symm_apply_apply] at hq
  exact hq.symm

end

end CoreLean.WalkLocal
