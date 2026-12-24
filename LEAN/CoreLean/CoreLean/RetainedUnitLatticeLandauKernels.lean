module

public import CoreLean.RetainedUnitLatticeInverse

@[expose] public section

/-! # `thm:unit-lattice`(ii): both kernel bounds of the Landau theorem at the background

`RetainedLandauOperatorsAt` at `X = 0` contains the layer kernel bound of `F₁ = G₁` (`eq:layer-kernel`) and the
minimiser kernel bound of `H₁`, with the same constants `δ, B`; `landau_kernels` extracts both (`landau_at_zero`
keeps only the second), and `landau_kernels_reblock` transfers them through the reblock to the block size `L^m`
(the green solve and the retained layer bonds are those of `S`; the distance of the blocks and their centres agree,
`reblock_dB`, `reblock_toDomSeq`). -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

/-- **The two kernel bounds of the Landau theorem at a pair**: at a regular pair `(e^{ia₀X}U, J)` with `X`, `J` with
values in `𝔤^c`, the layer kernel bound of `G₁` and the minimiser kernel bound of `H₁` at the configuration
`V = e^{i truncD X}U` of the theorem, with the current `J`. -/
theorem landau_kernels_at {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ), 0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ + γ ≤ a₂ →
      RetainedLandauLayerKernelBounds hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
        (dirichletG1 hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) δ B ∧
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
        (dirichletH1 hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) δ B Bβ ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        dirichletG1 hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2 A) (X, J)) ∧
      (∀ ν : LBond S → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        dirichletH1 hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2 ν) (X, J)) ∧
      IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
          (dirichletG1 hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) (ΩD := ΩD))) := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, hBpos, hall⟩ := hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S hL hM hR hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg X J α₁ γ hα₁ hγ hcov hX hJ hJγ hsmall
  have h := hall S hL hM hR hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg X J α₁ γ hα₁ hγ hcov hX hJ hJγ hsmall
  simp only [RetainedLandauOperatorsAt] at h
  obtain ⟨⟨-, -, -, -, hK1, hanA, hanν, -⟩, -, ⟨-, -, hL1, -, hMin⟩, -, -⟩ := h
  exact ⟨hL1, hMin, fun A => (hanA A).2.1, fun ν => (hanν ν).2, hK1⟩

/-- **The two kernel bounds of the Landau theorem at `X = 0`** (`landau_kernels_at`). -/
theorem landau_kernels {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ S.mM * α₀ + γ ≤ a₂ →
      RetainedLandauLayerKernelBounds hG ΩD U (dirichletG1 hG ΩD U (current (aC S) hG U)) δ B ∧
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U U (dirichletH1 hG ΩD U (current (aC S) hG U)) δ B Bβ := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, hker⟩ := landau_kernels_at hG hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S hL hM hR hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hcov : RegCovFieldOn S Set.univ U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have h := hker S hL hM hR hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg 0 (current (aC S) hG U) 0 γ le_rfl hγ hcov
    (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hJ hJγ (by simpa using hsmall)
  rw [moveC_truncD_zero S ΩD U] at h
  exact ⟨h.1, h.2.1⟩

omit [NeZero N] in
lemma reblock_layerKernelBounds (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) {δ B : ℝ}
    (h : RetainedLandauLayerKernelBounds (S := retainedBaseReblock S m hm hC) hG ΩD U F δ B) :
    RetainedLandauLayerKernelBounds (S := S) hG ΩD U F δ B := by
  have key : (dB (retainedBaseReblock S m hm hC) : Bp S → Bp S → ℝ) = dB S :=
    funext fun y => funext fun z => reblock_dB S m hm hC y z
  unfold RetainedLandauLayerKernelBounds at h ⊢
  rw [key] at h
  exact h

/-- **The two kernel bounds through the reblock, at a pair**: `landau_kernels_at` for the reblock of `S` to the block
size `L^m`, transferred to `S` (`reblock_dirichletG1`, `reblock_dirichletH1`, `reblock_layerKernelBounds`,
`reblock_minimiserKernelBounds'`). -/
theorem landau_kernels_reblock_at {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₁ ≤ S.L ^ m → R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ), 0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ) ^ m * α₀ + α₁ + γ ≤ a₂ →
      RetainedLandauLayerKernelBounds (S := S) hG ΩD
        (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
        (dirichletG1 (S := S) hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) δ B ∧
      RetainedLandauMinimiserKernelBounds (S := S) (G := G) ΩD U
        (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
        (dirichletH1 (S := S) hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) δ B Bβ ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        dirichletG1 (S := S) hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2 A) (X, J)) ∧
      (∀ ν : LBond S → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        dirichletH1 (S := S) hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2 ν) (X, J)) ∧
      IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X))
          (dirichletG1 (S := S) hG ΩD (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J) (ΩD := ΩD))) := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, hker⟩ := landau_kernels_at hG hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S m hm hL hM hRm hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg X J α₁ γ hα₁ hγ hcov hX hJ hJγ hsmall
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hR : R₁ ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R := by
    show R₁ ≤ S.R * S.L ^ (S.mM - m)
    have hLpos : 0 < S.L ^ m := pow_pos S.Lpos _
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m) * S.L ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [e] at hRm
    exact le_of_mul_le_mul_right hRm hLpos
  have hϱ' : ϱb ≤ (((retainedBaseReblock S m hm (retained_base_cells hm)).R *
      (retainedBaseReblock S m hm (retained_base_cells hm)).L ^
        (retainedBaseReblock S m hm (retained_base_cells hm)).mM : ℕ) : ℝ) := by
    rw [hprod]; exact hϱ
  have hcov' : RegCovFieldOn (retainedBaseReblock S m hm (retained_base_cells hm)) Set.univ U X α₁ :=
    ⟨fun i μ x hx h1 h2 => hcov.value i μ x hx h1 h2,
      fun i μ ν x hx hx' h1 h2 h3 h4 => hcov.difference i μ ν x hx hx' h1 h2 h3 h4⟩
  obtain ⟨hL1, hMin, hanG, hanH, hK1⟩ :=
    hker (retainedBaseReblock S m hm (retained_base_cells hm)) hL hM hR hϱ' h10 ΩD hW hD U α₀ hα₀ hUG hReg
      X J α₁ γ hα₁ hγ hcov' hX hJ hJγ hsmall
  have eG1 := reblock_dirichletG1 hG S m hm (retained_base_cells hm) ΩD
    (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J
  have eH1 := reblock_dirichletH1 hG S m hm (retained_base_cells hm) ΩD
    (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) X)) J
  refine ⟨reblock_layerKernelBounds hG S m hm (retained_base_cells hm) ΩD _ _ ?_, ?_, fun A => ?_, fun ν => ?_, ?_⟩
  · rw [← eG1]; exact hL1
  · rw [← eH1]
    exact reblock_minimiserKernelBounds' S m hm _ ΩD U _ _ hMin
  · refine (hanG A).congr (Filter.Eventually.of_forall fun q => ?_)
    exact congrFun (congrArg DFunLike.coe (reblock_dirichletG1 hG S m hm (retained_base_cells hm) ΩD
      (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2)) A
  · refine (hanH ν).congr (Filter.Eventually.of_forall fun q => ?_)
    exact congrFun (congrArg DFunLike.coe (reblock_dirichletH1 hG S m hm (retained_base_cells hm) ΩD
      (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) q.1)) q.2)) ν
  · rw [← eG1]; exact hK1

/-- **The two kernel bounds through the reblock** to the block size `L^m` (`landau_kernels_reblock_at` at `X = 0`). -/
theorem landau_kernels_reblock {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₁ ≤ S.L ^ m → R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ m * α₀ + γ ≤ a₂ →
      RetainedLandauLayerKernelBounds (S := S) hG ΩD U (dirichletG1 (S := S) hG ΩD U (current (aC S) hG U)) δ B ∧
      RetainedLandauMinimiserKernelBounds (S := S) (G := G) ΩD U U
        (dirichletH1 (S := S) hG ΩD U (current (aC S) hG U)) δ B Bβ := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, hker⟩ := landau_kernels_reblock_at hG hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S m hm hL hM hRm hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hcov : RegCovFieldOn S Set.univ U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have h := hker S m hm hL hM hRm hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg 0 (current (aC S) hG U) 0 γ le_rfl hγ hcov
    (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hJ hJγ (by simpa using hsmall)
  rw [moveC_truncD_zero S ΩD U] at h
  exact ⟨h.1, h.2.1⟩

end RetainedUnit
end CoreLean

end
