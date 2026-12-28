module

public import CoreLean.GridSupT
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # `lem:derived-grid-maps`, DG4: supported configurations agree on the boxes about the sites of `X`

Two configurations supported on `W ⊂ X` and on `τ(W)`, equal at corresponding bonds of the supports, agree at equal
offsets from a site of `X` and from its image (`WGrid.supported_agree`): at an offset inside the support this is the
equality at corresponding bonds (`GridMap.map_ofs`), and at an offset outside it both are `1`, the bond at the image
offset lying outside the image support (`GridMap.ofs_mem_image_iff`). This is the hypothesis of `Mpow_agree`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField RetainedVariational SequenceOperators

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **Supported configurations equal at corresponding bonds agree on the boxes about a site of `X` and its image.** -/
theorem supported_agree {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (U : SupportedConfig G.T W N) (U' : SupportedConfig G.T' (G.τ.map '' W) N)
    (hUU : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' (G.τ.map '' W) U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {r : ℕ}
    (hr : 2 * (r + 1) < SequenceAverages.N0 G.T) (hr' : 2 * (r + 1) < SequenceAverages.N0 G.T') :
    AgreeP G.τ.σ (supportedConfigValue G.T W U) (supportedConfigValue G.T' (G.τ.map '' W) U') x₀ (G.τ.map x₀) r := by
  intro v hv μ
  -- the offsets `v` and `v + e_μ` are small in both tori
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (r + 1 : ℕ)) → (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) := fun w hw =>
    ⟨fun i => by
      have h1 := hw i
      have h2 : (2 * (r + 1 : ℕ) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast hr
      push_cast at h1 h2; linarith,
     fun i => by
      have h1 := hw i
      have h2 : (2 * (r + 1 : ℕ) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast hr'
      push_cast at h1 h2; linarith⟩
  have hv1 : ∀ i, |v i| ≤ ((r + 1 : ℕ) : ℤ) := fun i => by have := hv i; push_cast; linarith
  have hve : ∀ i, |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| ≤ ((r + 1 : ℕ) : ℤ) := fun i => by
    have := hv i
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; push_cast
      calc |v i + 1| ≤ |v i| + |1| := abs_add_le _ _
        _ ≤ _ := by simp; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; push_cast; linarith
  obtain ⟨hs1, hs1'⟩ := hsmall v hv1
  obtain ⟨hs2, hs2'⟩ := hsmall _ hve
  have hend : ∀ y : Site (SequenceAverages.N0 G.T), ofs y (v + Pi.single μ 1) = ofs y v + unit _ μ := fun y => by
    rw [ofs_add_single, one_smul]
  have hend' : ∀ y : Site (SequenceAverages.N0 G.T'), ofs y (v ∘ G.τ.σ.symm + Pi.single (G.τ.σ μ) 1) =
      ofs y (v ∘ G.τ.σ.symm) + unit _ (G.τ.σ μ) := fun y => by
    rw [ofs_add_single, one_smul]
  have hcs : (v + Pi.single μ (1 : ℤ)) ∘ G.τ.σ.symm = v ∘ G.τ.σ.symm + Pi.single (G.τ.σ μ) 1 :=
    congrArg (v ∘ G.τ.σ.symm + ·) (single_comp_symm G.τ.σ μ 1)
  by_cases hb : ofs x₀ v ∈ bondsOf W μ
  · have hm := G.τ.map_ofs hx₀ (hW hb.1) hs1 hs1'
    rw [← hm]
    exact hUU μ _ hb
  · have hb' : ofs (G.τ.map x₀) (v ∘ G.τ.σ.symm) ∉ bondsOf (G.τ.map '' W) (G.τ.σ μ) := by
      rintro ⟨h1, h2⟩
      apply hb
      refine ⟨(G.τ.ofs_mem_image_iff hW hx₀ hs1 hs1').1 h1, ?_⟩
      rw [← hend]
      rw [← hend', ← hcs] at h2
      exact (G.τ.ofs_mem_image_iff hW hx₀ hs2 hs2').1 h2
    have e1 : supportedConfigValue G.T W U μ (ofs x₀ v) = 1 := by
      unfold supportedConfigValue
      split_ifs with h
      · exact absurd h hb
      · rfl
    have e2 : supportedConfigValue G.T' (G.τ.map '' W) U' (G.τ.σ μ) (ofs (G.τ.map x₀) (v ∘ G.τ.σ.symm)) = 1 := by
      unfold supportedConfigValue
      split_ifs with h
      · exact absurd h hb'
      · rfl
    rw [e1, e2]

end WGrid

end GridMaps
end CoreLean
