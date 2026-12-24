module

public import CoreLean.RetainedDivergenceFixedReconstructionAt
public import CoreLean.RetainedLandauOperatorsLayerAlgebra

@[expose] public section

/-! Physical boundary lifts for the reconstructed fields. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds CompressedInverse
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- Both boundary lifts are Lie-valued and bounded in the combined norm.
The uncorrected lift has the prescribed retained average. -/
theorem retainedDivergence_fixed_boundary_lifts (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ : ℝ} (hθ : 0 ≤ θ)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let W := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S W X)
    let J := landauDivergenceCurrent V K ψ p
    let P := piF1 hG W
    let H₀ := dirichletH0 hG ΩD V ∘ₗ retainedLayerExtendL ΩD
    let H₁ := dirichletH1 hG ΩD V J ∘ₗ retainedLayerExtendL ΩD
    let nr := retainedDivergenceFixedResponse V β
    let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
    (∀ A : Forms, P A = A → ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) LogU V A c.val ∈ G.lieC) →
    (∀ ν : Rows[ΩD], H₀ ν ∈ lieForms hG ∧ H₁ ν ∈ lieForms hG ∧
      nr (H₀ ν) ≤ Bd * nb ν ∧ nr (H₁ ν) ≤ Bd * nb ν) ∧
    (∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) → retainedLinearisingAverage ΩD V (H₀ ν) = ν) := by
  intro W V J P H₀ H₁ nr nb hQ
  let F := GsD S hG (fun _ => True) LogU V 1 W (aC_ne S)
  have hPF (f : Forms) : P (F f) = F f :=
    P_cinv (P := P) (T := DeltaAD S hG (fun _ => True) LogU V 1 W (aC_ne S)) (piF1_idem hG W) f
  have hP₁ (f : Forms) : P (dirichletG1 hG ΩD V J f) = dirichletG1 hG ΩD V J f :=
    P_cinv (P := P) (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG W) f
  have hL₀ (ν : Rows[ΩD]) : H₀ ν ∈ lieForms hG := by
    have h : P (H₀ ν) = H₀ ν := hPF _
    rw [← h]
    exact QLieC.piF1_mem hG W _
  have hL₁ (ν : Rows[ΩD]) : H₁ ν ∈ lieForms hG := by
    have h : P (H₁ ν) = H₁ ν := hP₁ _
    rw [← h]
    exact QLieC.piF1_mem hG W _
  constructor
  · intro ν
    let w : Bp S → ℝ := fun _ => 1
    have hw : landauWeightOfRate (S := S) 0 w := retainedLinearisingWeight_one 0 le_rfl
    have hm : 0 ≤ nb ν := retainedLinearisingLayerNorm_nonneg ΩD _ (fun _ => zero_le_one) ν
    have hν := (retainedLinearisingLayerNorm_le ΩD w ν hm).1 le_rfl
    let Hπ := dirichletHpi hG ΩD V J
    let F₀ := dirichletGc hG ΩD V J
    let Hc := F₀ ∘ₗ QseqStar S (fun _ => True) LogU V ∘ₗ retainedLayerInverseL hG ΩD V F₀
    have h₀ : dirichletH0 hG ΩD V ∈ [Hπ,dirichletH1 hG ΩD V J,dirichletH0 hG ΩD V,Hc] :=
      by exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))
    have h₁ : dirichletH1 hG ΩD V J ∈ [Hπ,dirichletH1 hG ΩD V J,dirichletH0 hG ΩD V,Hc] :=
      by exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
    have hB₀ := hOps.2.2.1 _ h₀ w 0 le_rfl (div_nonneg hθ (by norm_num)) hw ν (nb ν) hm hν
    have hB₁ := hOps.2.2.1 _ h₁ w 0 le_rfl (div_nonneg hθ (by norm_num)) hw ν (nb ν) hm hν
    refine ⟨hL₀ ν,hL₁ ν,?_,?_⟩
    · change nr (dirichletH0 hG ΩD V (retainedLayerExtendL ΩD ν)) ≤ _
      rw [retainedLayerExtendL_eq ΩD ν]
      exact hB₀
    · change nr (dirichletH1 hG ΩD V J (retainedLayerExtendL ΩD ν)) ≤ _
      rw [retainedLayerExtendL_eq ΩD ν]
      exact hB₁
  intro ν hν
  funext c
  change Qseq S (fun _ => True) LogU V (dirichletH0 hG ΩD V (retainedLayerExtendL ΩD ν)) c.val = ν c
  rw [retainedLayerExtendL_eq ΩD ν]
  exact retained_landau_layer_rightInverse hG ΩD V F hOps.1.1.2.1.1.unit hPF hQ ν hν c

end

end CoreLean.WalkLocal
