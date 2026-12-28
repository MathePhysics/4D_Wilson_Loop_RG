module

public import CoreLean.GridSupT
public import CoreLean.LAConstituents
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The action terms under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the constituents of the second kind are formed from the weights
`φ_jh^{(j)}_z` and the configuration on the cube `X'` of the radius `a_j + a₀` about the base site `z`. The grid map
preserves the coordinate distances `|x_μ − y_μ|` of the sites of `X̂` (`GridMap.valMinAbs_sub`), so it carries the
functions `h^{(j)}_z` (`hBase_map`) and the cubes `X'` whose fine sites lie in `X̂` (`cubeX_map`: a site of the image
cube is `τ(z) + w` with `|w| ⩽ L^j + 1`, the image of `z + w`); the centre set of the constituent is the image of the
cube (`actCube`), whose fine sites are the sites of the cube (`fineSet_actCube`).
* `cd_map`, `hBase_map`, `cubeX_map`, `fineSet_actCube`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid}

/-- The coordinate distances of the sites of `X̂` are preserved. -/
lemma cd_map {x y : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hy : y ∈ G.X) (μ : Fin 4) :
    Blocks.cd (G.τ.map x (G.τ.σ μ) - G.τ.map y (G.τ.σ μ)) = Blocks.cd (x μ - y μ) := by
  unfold Blocks.cd
  rw [G.τ.valMinAbs_sub hx hy μ]

/-- **The functions `h^{(j)}_z` are carried.** -/
lemma hBase_map (j : ℕ) {z x : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) (hx : x ∈ G.X) :
    hBase G.T'.L j (G.τ.map z) (G.τ.map x) = hBase G.T.L j z x := by
  unfold hBase
  have hL : G.T'.L = G.T.L := G.hL
  rw [hL]
  refine (Equiv.prod_comp G.τ.σ _).symm.trans (Finset.prod_congr rfl fun μ _ => ?_)
  beta_reduce
  rw [cd_map hx hz μ]

/-- **The cubes `X'` are carried** (see the module documentation). -/
lemma cubeX_map (j : ℕ) {z : Site (SequenceAverages.N0 G.T)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X)
    (hsm : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map '' DirectAction.cubeX G.T.L j z = DirectAction.cubeX G.T'.L j (G.τ.map z) := by
  have hz : z ∈ G.X := by
    have := hdeep 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have hL : G.T'.L = G.S.L := G.hL
  have hL0 : G.T.L = G.S.L := rfl
  -- a site of a cube about a site is an offset by at most `L^j + 1`
  have hoff : ∀ {N0 : ℕ} [NeZero N0] (y c : Site N0), (∀ μ, Blocks.cd (y μ - c μ) ≤ G.S.L ^ j + 1) →
      y = ofs c (fun ν => (y ν - c ν).valMinAbs) ∧ ∀ ν, |(y ν - c ν).valMinAbs| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1 :=
    fun y c h => ⟨ofs_vma c y, fun ν => by
      have := h ν
      unfold Blocks.cd at this
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this⟩
  ext y'
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ μ, Blocks.cd (y μ - z μ) ≤ G.S.L ^ j + 1 := fun μ => by have := hy μ; rwa [hL0] at this
    obtain ⟨e, hw⟩ := hoff y z hy'
    have hyX : y ∈ G.X := by rw [e]; exact hdeep _ hw
    intro μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [cd_map hyX hz μ, hL, ← hL0]
    exact hy μ
  · intro hy'
    have hy'' : ∀ μ, Blocks.cd (y' μ - G.τ.map z μ) ≤ G.S.L ^ j + 1 := fun μ => by have := hy' μ; rwa [hL] at this
    obtain ⟨e, hw⟩ := hoff y' (G.τ.map z) hy''
    obtain ⟨w', hw'⟩ : ∃ w' : Fin 4 → ℤ, w' = fun ν => (y' ν - G.τ.map z ν).valMinAbs := ⟨_, rfl⟩
    rw [← hw'] at e
    replace hw : ∀ ν, |w' ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1 := fun ν => by rw [hw']; exact hw ν
    obtain ⟨w, hwdef⟩ : ∃ w : Fin 4 → ℤ, w = w' ∘ G.τ.σ := ⟨_, rfl⟩
    have hwσ : w ∘ G.τ.σ.symm = w' := by
      rw [hwdef, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    replace hw : ∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1 := fun ν => by rw [hwdef]; exact hw _
    have hzw : ofs z w ∈ G.X := hdeep w hw
    have hτ : G.τ.map (ofs z w) = y' := by
      rw [G.τ.map_ofs hz hzw (fun i => by linarith only [hw i, hsm, abs_nonneg (w i)])
        (fun i => by linarith only [hw i, hsm', abs_nonneg (w i)]), hwσ]
      exact e.symm
    refine ⟨ofs z w, fun μ => ?_, hτ⟩
    have := hy' (G.τ.σ μ)
    rw [← hτ, cd_map hzw hz μ, hL] at this
    rw [hL0]; exact this

/-- **The fine sites of `actCube` are the sites of the cube.** -/
lemma fineSet_actCube (S : SeqDom) (j : ℕ) (z : Site (SequenceAverages.N0 S)) :
    fineSet S (actCube S j z) = DirectAction.cubeX S.L j z := by
  ext y
  constructor
  · rintro ⟨y₀, hy₀, e⟩
    rw [← ef_inj (S := S) e]; exact hy₀
  · intro hy; exact ⟨y, hy, rfl⟩

end WGrid
end GridMaps
end CoreLean
