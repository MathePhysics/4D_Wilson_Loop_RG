module

public import CoreLean.RetainedAdmissiblePair
public import CoreLean.RealPoints

@[expose] public section

/-! Complexified-group membership for the admissible transformation of a pair. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages RelativeAverage RetainedGauge WalkLocal Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
-- Continue the logarithm from real pairs on the same open convex domain.
/-- A near-identity holomorphic pair transformation that lies in (G)
on the real points takes values in the complexified group. -/
theorem pairTransformation_mem_complexified_of_real_chart (G : GaugeGroup N)
    (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (S : SeqDom) (U₀ : Cfg[S])
      (D : Set (Forms[S] × Forms[S])), IsOpen D → Convex ℝ D → (0 : Forms[S] × Forms[S]) ∈ D →
      ∀ x : Fine[S],
      (∀ Z ∈ D, AnalyticAt ℂ (fun Z : Forms[S] × Forms[S] =>
        (pairTransformation S U₀ Z.1 Z.2 x : Mat)) Z) →
      (∀ Z : Forms[S] × Forms[S], Z ∈ D → ‖(pairTransformation S U₀ Z.1 Z.2 x : Mat) - 1‖ ≤ r) →
      (∀ Z : Forms[S] × Forms[S], Z ∈ D →
        (∀ μ y, Z.1 μ y ∈ G.lie) → (∀ μ y, Z.2 μ y ∈ G.lie) →
        pairTransformation S U₀ Z.1 Z.2 x ∈ G.carrier) →
      ∀ Z : Forms[S] × Forms[S], Z ∈ D →
        (∀ μ y, Z.1 μ y ∈ G.lieC) → (∀ μ y, Z.2 μ y ∈ G.lieC) →
        pairTransformation S U₀ Z.1 Z.2 x ∈ G.complexified := by
  obtain ⟨r, hr, hr', hLog⟩ := log_mem_lie G hGc
  have hr₁ : r < 1 := hr'.trans_lt (by norm_num)
  refine ⟨r, hr, hr₁, ?_⟩
  intro S U₀ D hD hDc h0 x hAnalytic hSmall hReal Z hZ hZ₁ hZ₂
  let ι := Bool × Fin 4 × Fine[S]
  let e₁ : (ι → Mat) →L[ℂ] Forms[S] :=
    ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun y =>
      ContinuousLinearMap.proj (false, μ, y)
  let e₂ : (ι → Mat) →L[ℂ] Forms[S] :=
    ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun y =>
      ContinuousLinearMap.proj (true, μ, y)
  let e := e₁.prod e₂
  let D' := e ⁻¹' D
  let V : Set (ι → Mat) := {T | T ∈ D' ∧ ∀ i, T i ∈ G.lie}
  let u (T : Forms[S] × Forms[S]) := pairTransformation S U₀ T.1 T.2 x
  let F (T : ι → Mat) := (1 / Complex.I : ℂ) • LogM (u (e T) : Mat)
  have hDo : IsOpen D' := hD.preimage e.continuous
  have hD'c : Convex ℝ D' := hDc.linear_preimage (e.toLinearMap.restrictScalars ℝ)
  have hVne : V.Nonempty := ⟨0, by change e 0 ∈ D; rw [map_zero]; exact h0,
    fun _ => G.zero_mem_lie⟩
  have hVo (T₀ : ι → Mat) (hT₀ : T₀ ∈ V) :
      ∃ ε > 0, ∀ T : ι → Mat, (∀ i, T i ∈ G.lie) → ‖T - T₀‖ < ε → T ∈ V := by
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hDo T₀ hT₀.1
    exact ⟨ε, hε, fun T hLie hT => ⟨hBall (by rwa [mem_ball, dist_eq_norm]), hLie⟩⟩
  have hF : DifferentiableOn ℂ F D' := by
    intro T hT
    have hU : AnalyticAt ℂ (fun T : ι → Mat => (u (e T) : Mat)) T :=
      (hAnalytic (e T) hT).comp (e.analyticAt T)
    have hL := analyticOnNhd_LogM (u (e T) : Mat) ((hSmall (e T) hT).trans_lt hr₁)
    have hComp : AnalyticAt ℂ (fun T : ι → Mat => LogM (u (e T) : Mat)) T :=
      hL.comp_of_eq hU rfl
    have hF₀ : AnalyticAt ℂ F T := hComp.fun_const_smul (c := (1 / Complex.I : ℂ))
    exact hF₀.differentiableAt.differentiableWithinAt
  have hFV (T : ι → Mat) (hT : T ∈ V) : F T ∈ G.lie := by
    have hMem : u (e T) ∈ G.carrier :=
      hReal (e T) hT.1 (fun μ y => hT.2 (false, μ, y)) (fun μ y => hT.2 (true, μ, y))
    exact (hLog _ hMem r (hSmall (e T) hT.1) le_rfl).1
  let T : ι → Mat := fun i => if i.1 then Z.2 i.2.1 i.2.2 else Z.1 i.2.1 i.2.2
  have hT : e T = Z := by
    apply Prod.ext
    · rfl
    · rfl
  have hTD : T ∈ D' := by change e T ∈ D; rwa [hT]
  have hTC (i : ι) : T i ∈ G.lieC := by
    rcases i with ⟨b, μ, y⟩
    cases b
    · exact hZ₁ μ y
    · exact hZ₂ μ y
  have hFLie := RealPoints.real_points_ii G hGc hDo hD'c (V := V)
    (fun _ hT => hT.1) (fun _ hT => hT.2) hVo hVne hF hFV T hTD hTC
  apply Subgroup.subset_closure
  refine ⟨F T, hFLie, ?_⟩
  apply Units.ext
  change (u Z : Mat) = NormedSpace.exp (Complex.I • F T)
  have hI : Complex.I * (1 / Complex.I) = 1 := mul_div_cancel₀ _ Complex.I_ne_zero
  rw [show Complex.I • F T = LogM (u Z : Mat) by
    dsimp only [F]
    rw [smul_smul, hI, one_smul, hT]]
  exact (exp_LogM ((hSmall Z hZ).trans_lt hr₁)).symm

/-- The open convex chart defined by the weighted values of both forms. -/
theorem exists_pair_weighted_open_chart (S : SeqDom) (q : ℝ) (hq : 0 < q) :
    ∃ D : Set (Forms[S] × Forms[S]),
      IsOpen D ∧ Convex ℝ D ∧ (0 : Forms[S] × Forms[S]) ∈ D ∧
        ∀ Z : Forms[S] × Forms[S], Z ∈ D ↔ ∀ μ x,
          vectorBlockSpacing S x * ‖Z.1 μ x‖ < q ∧
          vectorBlockSpacing S x * ‖Z.2 μ x‖ < q := by
  let ev (i : Fin 4 × Fine[S]) : Forms[S] →L[ℂ] Mat :=
    ((vectorBlockSpacing S i.2 : ℝ) : ℂ) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) i.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) i.1)
  let L (i : Fin 4 × Fine[S]) := (ev i).comp (ContinuousLinearMap.fst ℂ (Forms[S]) (Forms[S]))
  let R (i : Fin 4 × Fine[S]) := (ev i).comp (ContinuousLinearMap.snd ℂ (Forms[S]) (Forms[S]))
  let D := ⋂ i : Fin 4 × Fine[S], (L i) ⁻¹' ball 0 q ∩ (R i) ⁻¹' ball 0 q
  have hEval (Z : Forms[S] × Forms[S]) (i : Fin 4 × Fine[S]) :
      ‖L i Z‖ = vectorBlockSpacing S i.2 * ‖Z.1 i.1 i.2‖ ∧
      ‖R i Z‖ = vectorBlockSpacing S i.2 * ‖Z.2 i.1 i.2‖ := by
    change ‖((vectorBlockSpacing S i.2 : ℝ) : ℂ) • Z.1 i.1 i.2‖ = _ ∧
      ‖((vectorBlockSpacing S i.2 : ℝ) : ℂ) • Z.2 i.1 i.2‖ = _
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (vectorBlockSpacing_pos S i.2).le,
      and_self]
  have hMem (Z : Forms[S] × Forms[S]) : Z ∈ D ↔ ∀ μ x,
      vectorBlockSpacing S x * ‖Z.1 μ x‖ < q ∧ vectorBlockSpacing S x * ‖Z.2 μ x‖ < q := by
    simp only [D, mem_iInter, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
    constructor
    · intro H μ x
      have hi := H (μ, x)
      rw [(hEval Z (μ, x)).1, (hEval Z (μ, x)).2] at hi
      exact hi
    · intro H i
      rw [(hEval Z i).1, (hEval Z i).2]
      exact H i.1 i.2
  refine ⟨D, ?_, ?_, (hMem 0).2 (by simp [hq]), hMem⟩
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_ball.preimage (L i).continuous).inter (isOpen_ball.preimage (R i).continuous)
  · exact convex_iInter fun i =>
      ((convex_ball (0 : Mat) q).linear_preimage ((L i).toLinearMap.restrictScalars ℝ)).inter
        ((convex_ball (0 : Mat) q).linear_preimage ((R i).toLinearMap.restrictScalars ℝ))

end

end CoreLean.RetainedAdmissiblePair
