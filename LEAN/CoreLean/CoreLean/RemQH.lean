module

public import CoreLean.RetainedFluctuationPropagatorLayer
public import CoreLean.RAF21
public import CoreLean.RelativeAverageG

@[expose] public section

/-! # `QH₁μ = μ` on the torus

The input `hQH` of `unitForm_eq_gamma` (`eq:unit-first-term` uses `QH₁ = I` at the background): on the torus every bond
of the layers is retained, and the layer equation (`retainedFluctuation_QH1`: `Q_πH₁ = extend ∘ π ∘ restrict`, with
`Q_π = extend ∘ π ∘ restrict ∘ Q ∘ π_{fine}`) gives `QH₁μ = μ` for `𝔤^c`-valued `μ`, where `H₁μ` is `𝔤^c`-valued and `Q`
keeps the `𝔤^c`-valued forms `𝔤^c`-valued at the rows.
* `QH1_self`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- **`QH₁μ = μ`** on the torus, for `𝔤^c`-valued `μ` with `H₁μ` `𝔤^c`-valued. -/
theorem QH1_self (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT)))) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletG1 hG Set.univ V J) (ΩD := Set.univ))))
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A = A →
      ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))), Qseq S (fun _ => True) logM V A c.val ∈ G.lieC)
    (μ : LBond S → Mat) (hμ : ∀ c, μ c ∈ G.lieC) (hH : ∀ i x, dirichletH1 hG Set.univ V J μ i x ∈ G.lieC)
    (c : LBond S) : Qseq S (fun _ => True) logM V (dirichletH1 hG Set.univ V J μ) c = μ c := by
  classical
  have hc : c ∈ retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hF : piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (dirichletH1 hG Set.univ V J μ) =
      dirichletH1 hG Set.univ V J μ := by
    rw [Set.preimage_univ]
    exact piF1_univ_lieC hG hH
  have h := congrArg (fun T : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat) => T μ c)
    (retainedFluctuation_QH1 hG Set.univ V J hLayer)
  simp only [retainedFluctuationQ, LinearMap.comp_apply, retainedLayerExtendL, retainedLayerRestrictL,
    LinearMap.pi_apply, dif_pos hc, LinearMap.proj_apply, piFun, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [hF, RelativeAverage.piProj_self hG (hμ c), RelativeAverage.piProj_self hG (hQc _ hF ⟨c, hc⟩)] at h
  exact h

end

end CoreLean.WalkLocal
