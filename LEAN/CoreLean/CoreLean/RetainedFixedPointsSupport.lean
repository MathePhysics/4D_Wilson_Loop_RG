import CoreLean.RetainedDivergenceFixedPoints
import CoreLean.RetainedFluctuationPropagator

/-! Comparing the physical maps and their constraints on the bounded-current chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet WalkBridge Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

theorem retained_value_only_current (V : Cfg) (J : Forms) :
    landauDivergenceCurrent V 0 0 J = J := by
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

/-- A bounded second entry is represented by a pure value source. -/
theorem retained_bounded_current_source (hG : G.LieInput) (V : Cfg) (J : Forms) (β γ : ℝ)
    (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hBound : ∀ i x, vectorBlockSpacing S x^3*‖J i x‖ ≤ γ) :
    RetainedPairDivergenceWitness G V (landauDivergenceCurrent V 0 0 J) β γ 0 0 J := by
  refine ⟨fun _ _ _ => (G.lieCSubmodule hG).zero_mem,?_,
    fun _ => (G.lieCSubmodule hG).zero_mem,hJ,rfl,?_,?_,hBound⟩
  · intro i j x
    simp
  all_goals
    intro y
    refine ⟨0,0,le_rfl,le_rfl,?_,?_,?_⟩
    · simpa only [add_zero,mul_zero] using hγ
    · intros
      simp
    · intros
      simp [Ad]

/-- The two linearising corrections coincide throughout the common
closed ball by uniqueness of the physical equation. -/
theorem retained_bounded_linearising_agree (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X J : Forms) (D D' : Forms → Rows[ΩD]) {r r' θ θ' C C' : ℝ}
    (hD : RetainedLinearisingAt hG ΩD U X J r θ C D)
    (hD' : RetainedLinearisingAt hG ΩD U X J r' θ' C' D') (A : Lie[hG])
    (hA : u[A.val] ≤ min r r') : D A.val = D' A.val := by
  have hMaps := hD.1 A.val A.property (hA.trans (min_le_left _ _))
  have hMaps' := hD'.1 A.val A.property (hA.trans (min_le_right _ _))
  rcases le_total r r' with hr | hr
  · obtain ⟨d,_,hUnique⟩ := hMaps'.1
    exact (hUnique _ ⟨hMaps.2.1.trans hr,hMaps.2.2.1⟩).trans
      (hUnique _ ⟨hMaps'.2.1,hMaps'.2.2.1⟩).symm
  · obtain ⟨d,_,hUnique⟩ := hMaps.1
    exact (hUnique _ ⟨hMaps.2.1,hMaps.2.2.1⟩).trans
      (hUnique _ ⟨hMaps'.2.1.trans hr,hMaps'.2.2.1⟩).symm

/-- The physical maps agree when their argument plus the base field
lies in the interior of the common linearising ball. -/
theorem retained_bounded_fixed_maps_agree (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D D' : Forms → Rows[ΩD]) {r : ℝ}
    (hEq : ∀ A : Lie[hG], u[A.val] ≤ r → D A.val = D' A.val)
    (A B : Lie[hG]) (hA : u[(A+B).val] < r) :
    retainedDivergenceFixedMapZero hG ΩD V J D B A =
      retainedDivergenceFixedMapZero hG ΩD V J D' B A ∧
    retainedDivergenceFixedMapOne hG ΩD V J D B A =
      retainedDivergenceFixedMapOne hG ΩD V J D' B A := by
  have hNorm : Continuous (fun W : Forms => u[W]) := by
    have he : (fun W : Forms => u[W]) = (fun W : Forms => ‖W‖) ∘ retainedLinearisingFineScale S :=
      funext fun W => (retainedLinearisingFineScale_norm W).symm
    rw [he]
    exact continuous_norm.comp (retainedLinearisingFineScale S).continuous
  have hU : ContinuousAt (fun W : Lie[hG] => u[W.val]) (A+B) :=
    (hNorm.comp ((lieForms hG).subtypeL.continuous)).continuousAt
  have hNear : ∀ᶠ W : Lie[hG] in 𝓝 (A+B), D W.val = D' W.val :=
    (hU.eventually_lt continuousAt_const hA).mono fun W hW => hEq W hW.le
  have h₀ : (fun W : Lie[hG] => retainedPotential hG ΩD V J D W.val) =ᶠ[𝓝 (A+B)]
      (fun W : Lie[hG] => retainedPotential hG ΩD V J D' W.val) := by
    filter_upwards [hNear] with W hW
    dsimp only [retainedPotential,Vpot]
    rw [hW]
  have h₁ : (fun W : Lie[hG] => retainedPotentialPi hG ΩD V J D W.val) =ᶠ[𝓝 (A+B)]
      (fun W : Lie[hG] => retainedPotentialPi hG ΩD V J D' W.val) := by
    filter_upwards [hNear] with W hW
    dsimp only [retainedPotentialPi,Vpot]
    rw [hW]
  have hgrad₀ : retainedPotentialGradient hG (fun W : Lie[hG] => retainedPotential hG ΩD V J D W.val) (A+B) =
      retainedPotentialGradient hG (fun W : Lie[hG] => retainedPotential hG ΩD V J D' W.val) (A+B) := by
    unfold retainedPotentialGradient
    rw [h₀.fderiv_eq (𝕜 := ℂ)]
  have hgrad₁ : retainedPotentialGradient hG (fun W : Lie[hG] => retainedPotentialPi hG ΩD V J D W.val) (A+B) =
      retainedPotentialGradient hG (fun W : Lie[hG] => retainedPotentialPi hG ΩD V J D' W.val) (A+B) := by
    unfold retainedPotentialGradient
    rw [h₁.fderiv_eq (𝕜 := ℂ)]
  exact ⟨by dsimp only [retainedDivergenceFixedMapZero]; rw [hgrad₀],
    by dsimp only [retainedDivergenceFixedMapOne]; rw [hgrad₁]⟩

/-- The fixed point in the larger ball is the fixed point of the small
ball, provided its bound leaves the margin needed for the map. -/
theorem retained_bounded_fixed_on_smaller_ball (hG : G.LieInput) (V : Cfg)
    (Φ Φ' : Lie[hG] → Forms) (F : Forms) {a a' : ℝ} (haa : a ≤ a')
    (hEq : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ a → Φ A = Φ' A)
    (hF : RetainedDivergenceFixedOnBall hG V a' Φ' F)
    (hSmall : landauFieldNorm V (fun _ => 1) F ≤ a/3) :
    RetainedDivergenceFixedOnBall hG V a Φ F := by
  let n := landauFieldNorm V (fun _ => 1)
  obtain ⟨hMap,hLip,hLie,hFa,hUnique,hFix⟩ := hF
  have ha : 0 ≤ a := by linarith only [hSmall,landauFieldNorm_nonneg V _ (fun _ => zero_le_one) F]
  have hF₀ : n F ≤ a := hSmall.trans (by linarith only [ha])
  let Fl : Lie[hG] := ⟨F,hLie⟩
  have hFl : retainedLieProjection hG F = Fl := retainedLieProjection_self hG Fl
  have hFfix : Φ' Fl = F := by simpa only [hFl] using hFix
  have hSub (A B : Forms) : n (A-B) ≤ n A+n B :=
    landauFieldNorm_sub_le V (fun _ => 1) (fun _ => zero_le_one) A B
  have hAdd (A B : Forms) : n (A+B) ≤ n A+n B := by
    have h := hSub A (-B)
    simpa only [n,sub_neg_eq_add,landauFieldNorm_neg] using h
  refine ⟨?_,?_,hLie,hF₀,?_,?_⟩
  · intro A hA
    rw [hEq A hA]
    refine ⟨(hMap A (hA.trans haa)).1,?_⟩
    have hL := hLip A Fl (hA.trans haa) hFa
    change n (Φ' A - Φ' Fl) ≤ 1/2 * n (A.val - F) at hL
    rw [hFfix] at hL
    have h := ((hAdd (Φ' A-F) F).trans
      (add_le_add (hL.trans (mul_le_mul_of_nonneg_left (hSub A.val F) (by norm_num))) (le_refl (n F))))
    rw [sub_add_cancel] at h
    exact h.trans (by linarith only [hA,hSmall])
  · intro A B hA hB
    rw [hEq A hA,hEq B hB]
    exact hLip A B (hA.trans haa) (hB.trans haa)
  · intro A hA hFixA
    exact hUnique A (hA.trans haa) ((hEq A hA).symm.trans hFixA)
  · rw [hFl,hEq Fl hF₀]
    exact hFfix

/-- The fluctuation response has zero linear average and zero gauge
divergence at the current of the configuration. -/
theorem retained_bounded_fluctuation_range (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {B₁ δ₁ : ℝ} (hFluct : RetainedFluctuationClaims hG ΩD U X J B₁ δ₁) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let C := retainedFluctuationCovariance hG ΩD V J
    (∀ f : Forms, piF1 hG (S.ef ⁻¹' ΩD) f = f → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) LogU V f c.val ∈ G.lieC) →
    J = current (aC S) hG V →
    ∀ f : Forms, retainedLinearisingAverage ΩD V (C f) = 0 ∧
      RsD S hG (fun _ => True) LogU V 1 (S.ef ⁻¹' ΩD) (retainedFluctuationDs hG ΩD V (C f)) = 0 := by
  intro V C hLie hJ f
  let P := retainedFluctuationProjection hG ΩD V J
  let F := dirichletG1 hG ΩD V J
  let Q := retainedFluctuationQ hG ΩD V
  let R := RsD S hG (fun _ => True) LogU V 1 (S.ef ⁻¹' ΩD)
  let Ds := retainedFluctuationDs hG ΩD V
  have h := hFluct.2.1 hJ
  have hQP : Q ∘ₗ P = 0 := h.2.2.2.1
  have hR : R ∘ₗ Ds ∘ₗ P = 0 := h.2.2.2.2.1
  have hC : C = P ∘ₗ F := h.2.2.2.2.2.2.2.1
  have hQ : Q (C f) = 0 := by
    rw [hC]
    exact congrArg (fun L : Forms →ₗ[ℂ] (LBond S → Mat) => L (F f)) hQP
  have hSup := (retainedDivergence_projected_green_support hG ΩD V J f).2.2.1
  have hAvg : retainedLinearisingAverage ΩD V (C f) = 0 := by
    funext c
    have hc := congrFun hQ c.val
    dsimp only [Q,retainedFluctuationQ,LinearMap.comp_apply] at hc
    rw [hSup,retainedLayerExtendL_eq] at hc
    have hh : piFun hG (retainedLayerBonds S ΩD)
        (retainedLayerRestrictL ΩD (Qseq S (fun _ => True) LogU V (C f))) c =
        Qseq S (fun _ => True) LogU V (C f) c.val :=
      RelativeAverage.piProj_self hG (hLie (C f) hSup c)
    simp only [extendLayerData,dite_eq_left c.property] at hc
    change piFun hG (retainedLayerBonds S ΩD)
      (retainedLayerRestrictL ΩD (Qseq S (fun _ => True) LogU V (C f))) c = 0 at hc
    rw [hh] at hc
    exact hc
  refine ⟨hAvg,?_⟩
  change R (Ds (C f)) = 0
  rw [hC]
  exact congrArg (fun L : Forms →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) => L (F f)) hR

end

end CoreLean.WalkLocal
