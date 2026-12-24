module

public import CoreLean.RetainedDivergenceFixedQuadratic
public import CoreLean.RetainedDivergenceFixedPotentialChart
public import CoreLean.RetainedDivergenceFixedGradientsAt
public import CoreLean.RetainedDivergenceFixedMapsAt
public import CoreLean.RetainedDivergenceFixedBoundaryLifts

@[expose] public section

/-! Assemble the four conclusions at the physical pair. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Chart" => Forms × Tensors × Scalars × Forms
local notation "Source" => Tensors × Scalars × Forms
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The fixed-point proposition at the actual divergence entry with
the numerical radii and coefficients determined before the field. -/
theorem retained_divergence_fixed_points_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ r r₃ C₂ C₃ C_Q C_Q' ε a' a₄ Csum C₆ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 < θ) (hθδ : θ / 2 ≤ δ / 8) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hCQ : 0 ≤ CQ) (hBg : 0 ≤ Bg) (hr : 0 < r) (hr₃ : 0 < r₃)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ₁ : 0 ≤ C_Q) (hCQ₂ : 0 ≤ C_Q')
    (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2) (ha' : 0 < a') (ha₄ : 0 < a₄) (ha₄₁ : a₄ ≤ 1)
    (hCsum : 0 ≤ Csum) (hC₆ : 1 ≤ C₆) (haRadius : 4 * a₄ ≤ a')
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM' : 1 ≤ S.toDomSeq.RM) (hRM₀ : S.L ≤ S.R * S.L^S.mM)
    (hεsmall : (S.L : ℝ)^2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hsmall₀ : 3 * a' ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L))
    (hsmall₁ : (S.L : ℝ) * (3 * a') < r) (hsmall₃ : (S.L : ℝ) * (3 * a') ≤ r₃ / 2)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ / 2) * dB S y c))) ≤ Csum)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ)
    (hAvg : RetainedPairAverageAnalytic ΩD U X) :
    let q₀ : Chart := (X,K,ψ,p)
    let W := S.ef ⁻¹' ΩD
    let V (q : Chart) := AverageHolo.moveC U (truncD S W q.1)
    let J (q : Chart) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
    let P := piF1 hG W
    let B := max 1 Bd
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L r κ κ' B
    let C₄raw := retainedDivergenceFixedQuadraticCoefficient S.L N δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum
    let C₄ := Real.sqrt N * C₄raw
    let C := Bd * C₄
    let C_F := 3 * Bd + Bd^2 * retainedAverageWeightLoss S δ ^ 2
    let C_R := C_F + 2 * C * (2 * a₄ * (C_F + C) + 1)
    let C_H := (1 + 4 * κ * B * a₄) * (C_R + (C_R * a₄ + 1) * B)
    a' < a₃ → κ * B * a' ≤ 1 →
    (4 * (N : ℝ) * B * Csum) * (16 * (N : ℝ) * C_Q' * S.L) * (3 * a') ≤ 1 / 2 →
    16 * C * a₄ ≤ 1 → 4 * C_F ≤ C₆ → C_R ≤ C₆ → C_H ≤ C₆ →
    (∀ i x, V q₀ i x ∈ G.complexified) →
    (∀ y : Bp S, VectorBlockTransports S (V q₀) y 2) →
    (∀ i x (Z : Mat), ‖Ad (V q₀ i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V q₀ i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    (∀ j ≤ S.k, PlaqBound (V q₀) (S.toDomSeq.Ω j ∩ nearD S W)
      (ε * (a0 S / sp S.L S.k j)^2)) →
    RetainedPairDivergenceWitness G (V q₀) (J q₀) β γ K ψ p →
    RetainedConstraintRemainderAt ΩD (V q₀) δ r r₃ C₂ C₃ C_Q C_Q' →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * v[A] ≤ r →
      ∀ c, retainedConstraintRemainder ΩD (V q₀) A c ∈ G.lieC) →
    (∀ A : Forms, (S.L : ℝ) * v[A] ≤ r →
      AnalyticAt ℂ (fun z : Chart × Forms => retainedConstraintRemainder ΩD (V z.1) z.2) (q₀,A)) →
    (∀ A : Forms, P A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) LogU (V q₀) A c.val ∈ G.lieC) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => Gp S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => PsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => RsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    RetainedDivergenceFixedPointsAt hG ΩD U X K ψ p β γ B (θ / 2) r κ κ' a' a₄ C₄ C₆ := by
  intro q₀ W V J P B κ κ' a₃ C₄raw C₄ C C_F C_R C_H
    ha₃ hκSmall hBT hCap hFCap hRCap hHCap hV hTrans hAd hP hWit hR hLie hRA hQ hGp hPs hRs
  let n := landauFieldNorm (V q₀) (fun _ => 1)
  let nr := retainedDivergenceFixedResponse (V q₀) β
  let nb : Rows[ΩD] → ℝ := retainedLinearisingLayerNorm ΩD (fun _ => 1)
  obtain ⟨D,hPair,hLine,hJoint,hT⟩ := retainedDivergence_fixed_linearising_first hG ΩD U X K ψ p
    hθ hθδ hr hC₂ hC₃ hOps hR hLie hQ hRA
  have hQuad := retainedDivergence_fixed_sources_quadratic hG ΩD U X K ψ p (fun A => D (q₀,A))
    hδ hθ.le hBd hγ hγ₁ hCQ hBg hr₃ hC₂ hC₃ hCQ₁ hCQ₂ hε hεh ha' hCsum hRM hRM' hRM₀
    hεsmall hsmall₀ hsmall₁ hsmall₃ hSum hOps hV hTrans hAd hP hWit hR hPair ha₃ hκSmall hBT
  have hC₄ : 0 ≤ C₄ := mul_nonneg (Real.sqrt_nonneg _) hQuad.1
  have hPot (A : Lie[hG]) (hA : n A.val ≤ a') :=
    retainedDivergence_fixed_potential_chart hG ΩD U X K ψ p D hOps hAvg A hGp hRs
      (hJoint A.val ((le_max_left _ _).trans ((hA.trans_lt ha₃).le))).1
  have hSources := retainedDivergence_fixed_gradients_at hG ΩD U X K ψ p D
    (a' := a') (C₄ := C₄raw) hOps hV hGp hPs hRs
  have hInput (A : Lie[hG]) (hA : n A.val ≤ a') := by
    have hAval : v[A.val] ≤ a₃ := (le_max_left _ _).trans (hA.trans_lt ha₃).le
    exact And.intro (hPair.analytic A.val hAval) (And.intro (hJoint A.val hAval).1 (hPot A hA))
  with_reducible specialize hSources hInput hQuad.2
  obtain ⟨s₀,s₁,hSrc⟩ := hSources
  refine ⟨D,hPair,hLine,fun A hA => ⟨(hJoint A.val hA).1,(hJoint A.val hA).2,hT A hA⟩,s₀,s₁,hSrc,?_⟩
  intro hγ₄
  have hC₆' : 0 < C₆ := zero_lt_one.trans_le hC₆
  have hSmall : C_F * γ ≤ a₄ / 4 := by
    have h := mul_le_mul_of_nonneg_right hFCap hγ
    have hγ' := (le_div_iff₀ hC₆').1 hγ₄
    linarith only [h,hγ']
  have hQAn (A : Forms) : AnalyticAt ℂ (fun q => Qseq S (fun _ => True) LogU (V q) A) q₀ :=
    (hAvg.average A).fun_comp_of_eq (analyticAt_fst : AnalyticAt ℂ (Prod.fst : Chart → Forms) q₀) rfl
  obtain ⟨F₀,F₁,hF⟩ := retainedDivergence_fixed_maps_at hG ΩD U X K ψ p D hδ hθ.le hBd hγ hC₄
    ha₄ ha₄₁ haRadius hCap hOps hWit hRs hQAn hQ
    (fun A hA => hPot A (hA.trans haRadius))
    (fun A hA =>
      have hs := hSrc A hA
      ⟨s₀ (q₀,A),s₁ (q₀,A),hs.2.2.1.self_of_nhds.symm,hs.2.2.2.1.self_of_nhds.symm,
        hs.2.2.2.2.1,hs.2.2.2.2.2⟩) hSmall
  refine ⟨F₀,F₁,?_,?_⟩
  · intro A hA
    have h := hF A hA
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,?_,?_⟩
    · exact h.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hRCap (by positivity))
    · exact h.2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hRCap (by positivity))
  intro ν hν hνb
  let H₀ (q : Chart) := dirichletH0 hG ΩD (V q) ∘ₗ retainedLayerExtendL ΩD
  let H₁ (q : Chart) := dirichletH1 hG ΩD (V q) (J q) ∘ₗ retainedLayerExtendL ΩD
  have hH₀ (μ : Rows[ΩD]) : AnalyticAt ℂ (fun q => H₀ q μ) q₀ := by
    change AnalyticAt ℂ (fun q => dirichletH0 hG ΩD (V q) (retainedLayerExtendL ΩD μ)) q₀
    rw [retainedLayerExtendL_eq ΩD μ]
    exact (hOps.1.2.2 μ).2.2
  have hH₁ (μ : Rows[ΩD]) : AnalyticAt ℂ (fun q => H₁ q μ) q₀ := by
    change AnalyticAt ℂ (fun q => dirichletH1 hG ΩD (V q) (J q) (retainedLayerExtendL ΩD μ)) q₀
    rw [retainedLayerExtendL_eq ΩD μ]
    exact (hOps.1.2.2 μ).2.1
  have hHπ (μ : Rows[ΩD]) : AnalyticAt ℂ (fun q => retainedLinearisingHpi hG ΩD (V q) (J q) μ) q₀ := by
    change AnalyticAt ℂ (fun q => dirichletHpi hG ΩD (V q) (J q) (retainedLayerExtendL ΩD μ)) q₀
    rw [retainedLayerExtendL_eq ΩD μ]
    exact (hOps.1.2.2 μ).1
  obtain ⟨hLift,hInv⟩ := retainedDivergence_fixed_boundary_lifts hG ΩD U X K ψ p hθ.le hOps hQ
  have hLiftπ := (retainedDivergence_linearising_lift_from_operators hG ΩD U X K ψ p hθ.le hOps).2
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hCR : 0 ≤ C_R := by dsimp only [C_R,C_F,C]; positivity
  have ha₂ : 2 * a₄ ≤ a₃ := by linarith only [ha₄,haRadius,ha₃]
  have hnb (μ : Rows[ΩD]) : 0 ≤ nb μ :=
    retainedLinearisingLayerNorm_nonneg ΩD _ (fun _ => zero_le_one) μ
  have hν' : 0 ≤ γ + nb ν := add_nonneg hγ (hnb ν)
  have hL₀ (μ : Rows[ΩD]) : nr (H₀ q₀ μ) ≤ B * nb μ :=
    (hLift μ).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnb μ))
  have hL₁ (μ : Rows[ΩD]) : nr (H₁ q₀ μ) ≤ B * nb μ :=
    (hLift μ).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnb μ))
  obtain ⟨hG₀,hGh₀⟩ := retainedDivergence_reconstruction_at hG ΩD V J D F₀ H₀ q₀
    hγ ha₄.le hκ hB hCR ha₂ hH₀ hHπ (fun A hA => (hJoint A hA).1) hPair.value_bound
    (fun μ => (hLift μ).1) hL₀ hLiftπ (fun A hA =>
      let hd := hF A hA
      ⟨hd.1.2.2.2.1,hd.2.2.1,hd.2.2.2.2.2.2.2.1⟩) ν hνb
  obtain ⟨hG₁,hGh₁⟩ := retainedDivergence_reconstruction_at hG ΩD V J D F₁ H₁ q₀
    hγ ha₄.le hκ hB hCR ha₂ hH₁ hHπ (fun A hA => (hJoint A hA).1) hPair.value_bound
    (fun μ => (hLift μ).2.1) hL₁ hLiftπ (fun A hA =>
      let hd := hF A hA
      ⟨hd.2.1.2.2.2.1,hd.2.2.2.1,hd.2.2.2.2.2.2.2.2⟩) ν hνb
  let B₀ : Lie[hG] := ⟨H₀ q₀ ν,(hLift ν).1⟩
  have hBP : retainedLieProjection hG (H₀ q₀ ν) = B₀ := retainedLieProjection_self hG B₀
  have hBn : n B₀.val ≤ a₄ :=
    ((retainedDivergenceFixedResponse_field_le (V q₀) β _).trans (hL₀ ν)).trans hνb
  let A₀ : Lie[hG] := ⟨F₀ (q₀,B₀),(hF B₀ hBn).1.2.2.1⟩
  have hAn : n A₀.val ≤ a₄ := (hF B₀ hBn).1.2.2.2.1
  have hTn : v[(A₀ + B₀).val] ≤ a₃ := by
    have h := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) A₀.val B₀.val
    exact (le_max_left _ _).trans (h.trans (by linarith only [hBn,hAn,ha₂]))
  have hConstraint := retainedDivergence_reconstruction_constraint hG ΩD (V q₀) (J q₀) (fun A => D (q₀,A))
    A₀.val B₀.val ν (hF B₀ hBn).2.2.2.2.2.2.1 (hInv ν hν) (hT (A₀ + B₀) hTn).2
  refine ⟨hG₀,hG₁,?_,hGh₀.trans (mul_le_mul_of_nonneg_right hHCap hν'),
    hGh₁.trans (mul_le_mul_of_nonneg_right hHCap hν')⟩
  change retainedLinearisingConstraint ΩD (V q₀)
    (F₀ (q₀,retainedLieProjection hG (H₀ q₀ ν)) + H₀ q₀ ν -
      retainedLinearisingHpi hG ΩD (V q₀) (J q₀) (D (q₀,F₀ (q₀,retainedLieProjection hG (H₀ q₀ ν)) + H₀ q₀ ν))) = _
  rw [hBP]
  exact hConstraint

end

end CoreLean.WalkLocal
