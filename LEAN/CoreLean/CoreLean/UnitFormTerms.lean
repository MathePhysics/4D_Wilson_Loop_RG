module

public import CoreLean.UnitFormAhat

@[expose] public section

/-! # `lem:unit-form-walks`, (UF4a): the terms of one cube

On the walk sequence `T` (the old sequence with the block size `M_w`, whose bonds of the layers and fine lattice are
those of the old sequence) with the torus as its Dirichlet domain, for a cube `□ ∈ 𝒟` and a quadruple `Φ` with
`V = Mⁿ(Φ.U)`, the terms of one cube of the core's proof are

`𝒞^U_□ = h̄_□²Ĉ`, `𝒞^T_□ = h̄_□²Ĉᵀ`, `𝒦^U_□ = h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})`,

`h̄_□(c) = h_□(c₋)`. Since `Σ_□h_□² = 1` on the torus (`hWDir_sum_D`), their sums over `□` are `Ĉ`, `Ĉᵀ` and
`liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)}` (`sum_hsq_comp`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}

/-- `h̄_□²`. -/
def hsq {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] (q : Cube T hM hR) (c : LBond T) : ℝ :=
  hWDir T hM hR hD q (cm c) ^ 2

/-- **`Σ_□h̄_□²A = A`** for an operator whose values vanish at the bonds with the base point outside `Ω_D`. -/
lemma sum_hsq_comp {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)]
    (A : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) (hA : ∀ f c, T.ef (cm c) ∉ ΩD → A f c = 0) :
    ∑ q : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q}, (hMul (hsq hD q.1)).comp A = A := by
  ext f c : 2
  rw [ContinuousLinearMap.sum_apply, Finset.sum_apply]
  simp only [ContinuousLinearMap.comp_apply, hMul_apply, hsq]
  by_cases hc : T.ef (cm c) ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hc, Complex.ofReal_one, one_smul]
  · simp only [hA f c hc, smul_zero, Finset.sum_const_zero]

/-- The terms of one cube sum to the operator: `Σ_□𝒯_□ = A` for `𝒯_□ = h̄_□²A`, as an expansion. -/
lemma hsq_expansion {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)]
    (A : Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)) (Φ : Quad T N)
    (hA : ∀ f c, T.ef (cm c) ∉ ΩD → A Φ f c = 0) :
    IsWalkExpansion (fun (q : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q}) Φ =>
      (hMul (hsq hD q.1)).comp (A Φ)) Φ (A Φ) := fun f => by
  have h := sum_hsq_comp hD (A Φ) hA
  have hs := hasSum_fintype (fun q : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} =>
    (hMul (hsq hD q.1)).comp (A Φ) f)
  rwa [← ContinuousLinearMap.sum_apply, h] at hs

/-- **(W1) the outputs of `h̄_□²A` vanish off `□̃⁴`**: the block point of a bond of the layers is its first end
(`layerInitialCenter_val`), at which `h_□` vanishes off `□̃⁰` (`hWDir_zero_of_not_mem0`). -/
lemma hsq_blk_zero (hRM : T.L ≤ T.R * T.L ^ T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] (q : Cube T hM hR)
    (A : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) (U : Config N (SequenceAverages.N0 T)) (f : LBond T → Mat)
    (y : WalkLocal.Bp T) (hy : y.1 ∉ enl q 4) :
    (dataKind T).blk U ((hMul (hsq hD q)).comp A f) y = 0 := by
  refine le_antisymm (dataKind_blk_le T U _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg T U _ y)
  have hc0 : cm c ∉ enl q 0 := by
    have e : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val T hRM c).symm
    rw [e]
    exact fun h' => hy (CoreLean.WalkFamilies.enl_mono q (show 0 ≤ 4 by norm_num) h')
  rw [ContinuousLinearMap.comp_apply, hMul_apply, hsq, hWDir_zero_of_not_mem0 hD hc0]
  simp

end WalkFamilies
end CoreLean

end
