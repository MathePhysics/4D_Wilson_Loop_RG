module

public import Mathlib.Analysis.Analytic.Uniqueness
public import CoreLean.RetainedCriticalConverse
public import CoreLean.RetainedLinearisingLieFixedPoint

@[expose] public section

/-! Reality of the actual linearising transformation at a real pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  BlockFormDirichlet SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The invariant real subspace gives reality of D, then of T. The
fixed-point uniqueness identifies this real solution with the supplied D. -/
theorem retained_critical_linearising_real_on_domain (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (H : (retainedLayerBonds S ΩD → Mat) →ₗ[ℂ] Forms)
    {B θ δ c₄ c₄Base η C₂ C₃ C_Q C_K : ℝ}
    (hc : c₄ ≤ c₄Base) (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ η C₂ C₃ C_Q C_K)
    (hHreal : ∀ ν, (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie)
    (hCreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → (S.L : ℝ) * 𝑣[A] ≤ c₄ →
      ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie)
    (D : Forms → retainedLayerBonds S ΩD → Mat) :
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    RetainedLinearisingPairAt ΩD U H B θ c₄Base κ κ' D →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] ≤ r →
      (∀ c, D A c ∈ G.lie) ∧ ∀ i x, (A - H (D A)) i x ∈ G.lie := by
  intro κ κ' r hD A hA hSize
  let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ.le hθδ hc₄ hC₂ hC₃ hH hR
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let K : Set (retainedLayerBonds S ΩD → Mat) := {z | ∀ c, Y.symm z c ∈ G.lie}
  have hK : IsClosed K := by
    have hEq : K = ⋂ c : retainedLayerBonds S ΩD, (fun z => Y.symm z c) ⁻¹' G.lie := by
      ext z
      simp [K]
    rw [hEq]
    exact isClosed_iInter fun c => (G.isClosed_lie hGc).preimage
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedLayerBonds S ΩD => Mat) c).continuous.comp
        Y.symm.continuous)
  have hK₀ : 0 ∈ K := by
    intro c
    rw [map_zero]
    exact G.zero_mem_lie
  have hA' : ‖X A‖ ≤ P.a₃ := (retainedLinearisingFineScale_norm A).trans_le hSize
  have hNext (z : retainedLayerBonds S ΩD → Mat) (hz : z ∈ K) (hZ : ‖z‖ ≤ P.a₃) : P.C (X A - P.H z) ∈ K := by
    let W := A - H (Y.symm z)
    have hw : X W = X A - P.H z := map_sub X A (H (Y.symm z))
    have hWvalue : (S.L : ℝ) * 𝑣[W] ≤ c₄ := by
      have ht := (P.norm_arg_le hA' hZ).trans P.cond₁
      rw [← hw, retainedLinearisingFineScale_norm] at ht
      change 𝑣[W] ≤ c₄ / (2 * (S.L : ℝ)) at ht
      have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
      have ht' := (le_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ))).1 ht
      linarith only [ht', hc₄]
    have hWreal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : W i x ∈ G.lie :=
      show A i x - H (Y.symm z) i x ∈ G.lie by
        rw [sub_eq_add_neg]
        exact hG.add_mem _ (hA i x) _ (G.neg_mem_lie (hHreal (Y.symm z) hz i x))
    intro c
    rw [← hw]
    change Y.symm (Y (retainedConstraintRemainder ΩD U (X.symm (X W)))) c ∈ G.lie
    rw [X.symm_apply_apply, Y.symm_apply_apply]
    exact hCreal W hWreal hWvalue c
  have hRealFix := P.fix_mem_of_closed hK hK₀ hA' hNext
  let ν := retainedLinearisingFixedPoint ΩD P A
  have hCanon : RetainedLinearisingPairAt ΩD U H B θ c₄ κ κ'
      (retainedLinearisingFixedPoint ΩD P) :=
    retainedLinearisingPairAt_fixedPoint ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hR
  have hDspec := hCanon.solves A hSize
  have hν (c : retainedLayerBonds S ΩD) : ν c ∈ G.lie := by
    change Y.symm (P.extendedFix (X A)) c ∈ G.lie
    rw [P.extendedFix_eq hA']
    exact hRealFix c
  have hrBase : r ≤ retainedLinearisingRadius S.L c₄Base κ κ' B := by
    unfold r retainedLinearisingRadius
    have hL : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
    exact min_le_min (div_le_div_of_nonneg_right hc (by positivity)) le_rfl
  have hSizeBase := hSize.trans hrBase
  have hDV := hD.solves A hSizeBase
  obtain ⟨v, _, hUnique⟩ := hD.fixed A hSizeBase
  have hEq : D A = ν := (hUnique _ hDV).trans (hUnique _ ⟨hDspec.1.trans hrBase, hDspec.2⟩).symm
  have hRealD (c : retainedLayerBonds S ΩD) : D A c ∈ G.lie := by rw [hEq]; exact hν c
  refine ⟨hRealD, fun i x => ?_⟩
  change A i x - H (D A) i x ∈ G.lie
  rw [sub_eq_add_neg]
  exact hG.add_mem _ (hA i x) _ (G.neg_mem_lie (hHreal _ hRealD i x))

/-- The real linearising transform on the smaller chart on the torus. -/
theorem retained_critical_linearising_real_on_smaller_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (U : Cfg) (H : Rows →ₗ[ℂ] Forms) {B θ δ c₄ c₄Base η C₂ C₃ C_Q C_K : ℝ}
    (hc : c₄ ≤ c₄Base) (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound Ω U H B θ)
    (hR : RetainedConstraintRemainderAt Ω U δ c₄ η C₂ C₃ C_Q C_K)
    (hHreal : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie)
    (hCreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → (S.L : ℝ) * 𝑣[A] ≤ c₄ →
      ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie)
    (D : Forms → Rows) :
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    RetainedLinearisingPairAt Ω U H B θ c₄Base κ κ' D →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] ≤ r →
      (∀ c, D A c ∈ G.lie) ∧ ∀ i x, (A - H (D A)) i x ∈ G.lie :=
  retained_critical_linearising_real_on_domain hG hGc Ω U H hc hB hθ hθδ hc₄ hC₂ hC₃ hH hR hHreal hCreal D

/-- Reality on the original chart whenever the real remainder is available there. -/
theorem retained_critical_linearising_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (U : Cfg) (H : Rows →ₗ[ℂ] Forms) {B θ δ c₄ η C₂ C₃ C_Q C_K : ℝ}
    (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound Ω U H B θ)
    (hR : RetainedConstraintRemainderAt Ω U δ c₄ η C₂ C₃ C_Q C_K)
    (hHreal : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie)
    (hCreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → (S.L : ℝ) * 𝑣[A] ≤ c₄ →
      ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie)
    (D : Forms → Rows) :
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    RetainedLinearisingPairAt Ω U H B θ c₄ κ κ' D →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] ≤ r →
      (∀ c, D A c ∈ G.lie) ∧ ∀ i x, (A - H (D A)) i x ∈ G.lie := by
  exact retained_critical_linearising_real_on_smaller_chart hG hGc U H le_rfl hB hθ hθδ hc₄
    hC₂ hC₃ hH hR hHreal hCreal D


/-- The real fixed point on the small chart determines reality on the
full open linearising ball by analytic continuation along each real line. -/
theorem retained_critical_linearising_real_of_small_ball_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (J : Forms)
    {r θ C₅ ε : ℝ} (D : Forms → retainedLayerBonds S ΩD → Mat)
    (hLin : RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D)
    (hε : 0 < ε)
    (hSmallReal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < ε →
      ∀ c, D A c ∈ G.lie)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie)
    (hSize : 𝑣[A] < r) :
    ∀ c, D A c ∈ G.lie := by
  intro c
  let X := retainedLinearisingFineScale (N := N) S
  let f (t : ℝ) := D ((t : ℂ) • A) c
  let adj := (Matrix.conjTransposeLinearEquiv (Fin N) (Fin N) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have hAdj (Z : Mat) : adj Z = Z.conjTranspose := rfl
  have hV (t : ℝ) : 𝑣[(t : ℂ) • A] = |t| * 𝑣[A] := by
    rw [← retainedLinearisingFineScale_norm, map_smul, norm_smul, retainedLinearisingFineScale_norm,
      Complex.norm_real, Real.norm_eq_abs]
  have hAnalytic : AnalyticOnNhd ℝ f (Set.Icc 0 1) := by
    intro t ht
    have ht₁ : |t| ≤ 1 := abs_le.2 ⟨by linarith only [ht.1], ht.2⟩
    have hv₀ := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
    have hBound : 𝑣[(t : ℂ) • A] ≤ 𝑣[A] := by rw [hV]; exact mul_le_of_le_one_left hv₀ ht₁
    have hD : AnalyticAt ℂ D ((t : ℂ) • A) := hLin.2.1 _ (hBound.trans hSize.le)
    let C := ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : retainedLayerBonds S ΩD => Mat) c
    have hRay : AnalyticAt ℂ (fun z : ℂ => z • A) (t : ℂ) := analyticAt_id.smul analyticAt_const
    have hDZ : AnalyticAt ℂ (fun z : ℂ => D (z • A)) (t : ℂ) := hD.comp_of_eq hRay rfl
    have hC : AnalyticAt ℂ (fun z : ℂ => D (z • A) c) (t : ℂ) :=
      (C.analyticAt (D ((t : ℂ) • A))).comp_of_eq hDZ rfl
    have hCR : AnalyticAt ℝ (fun z : ℂ => D (z • A) c) (t : ℂ) := hC.restrictScalars
    exact hCR.comp (Complex.ofRealCLM.analyticAt t)
  have hSecond : AnalyticOnNhd ℝ (fun t : ℝ => adj (f t)) (Set.Icc 0 1) :=
    fun t ht => (adj.analyticAt (f t)).comp (hAnalytic t ht)
  have hEqSmall : f =ᶠ[𝓝 (0 : ℝ)] fun t => adj (f t) := by
    have hc : ContinuousAt (fun t : ℝ => |t| * 𝑣[A]) 0 := continuous_abs.continuousAt.mul continuousAt_const
    have hh : |(0 : ℝ)| * 𝑣[A] < ε := by simpa only [abs_zero, zero_mul] using hε
    filter_upwards [hc.eventually_lt continuousAt_const hh] with t ht
    have hAreal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : ((t : ℂ) • A) i x ∈ G.lie :=
      G.smul_mem_lie (hA i x) t
    exact ((hSmallReal ((t : ℂ) • A) hAreal (by rwa [hV]) c).1).symm
  have hOne : f 1 = adj (f 1) := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAnalytic hSecond
    (convex_Icc (0 : ℝ) 1).isPreconnected (by norm_num) hEqSmall (by norm_num)
  have hHerm : (D A c).conjTranspose = D A c := by
    simpa only [f, Complex.ofReal_one, one_smul, hAdj] using hOne.symm
  have hBase := hLin.1
  have hComplex : D A c ∈ G.lieC :=
    (hBase A (fun i x => G.lie_subset_lieC (hA i x)) hSize.le).2.2.2.1 c
  exact retained_lie_of_hermitian hComplex hHerm

/-- The real fixed point on the small chart determines reality on the
full open linearising ball by analytic continuation along each real line. -/
theorem retained_critical_linearising_real_of_small_ball (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ ε : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hε : 0 < ε)
    (hSmallReal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < ε →
      ∀ c, d.D A c ∈ G.lie)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie)
    (hSize : 𝑣[A] < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) :
    ∀ c, d.D A c ∈ G.lie := by
  with_reducible
    exact retained_critical_linearising_real_of_small_ball_on_domain hG Ω U (current (aC S) hG U)
      d.D d.base_linearising hε hSmallReal A hA hSize

end

end CoreLean.WalkLocal
