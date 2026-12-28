module

public import CoreLean.RetainedUnitForm
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:permuted-grid-maps`: the coordinate permutations of the torus

A permuted grid map with all signs positive (`def:grid-maps`(iii)) is the coordinate permutation
`θ_σ : 𝕋 → 𝕋`, `(θ_σ y)_ν = y_{σ⁻¹ν}`, followed by a grid map of `def:grid-maps`(i). The torus is a cube, so `θ_σ` is
an isometry of the `ℓ^∞`-distance (`dist_perm`); it maps the lattices `T^{(j)}` and the cells of the grids onto
themselves (`perm_lat`, `perm_cell`), and so the sequence of domains `θ_σΩ_j` is a sequence of domains with the same
numbers, block size, and separation (`permSeq`).
* `permT`, `permT_symm`, `dist_perm`, `perm_lat`, `perm_cell`, `setDist_perm`, `permSeq`. -/

noncomputable section

namespace CoreLean
namespace PermGrid

open Lattices Set

variable {p : ℝ}

/-- **The coordinate permutation of the torus**: `(θ_σ y)_ν = y_{σ⁻¹ν}`. -/
def permT (σ : Equiv.Perm (Fin 4)) (y : Tor p) : Tor p := fun ν => y (σ.symm ν)

lemma permT_symm (σ : Equiv.Perm (Fin 4)) (y : Tor p) : permT σ.symm (permT σ y) = y := by
  funext ν; simp [permT]

lemma permT_symm' (σ : Equiv.Perm (Fin 4)) (y : Tor p) : permT σ (permT σ.symm y) = y := by
  funext ν; simp [permT]

lemma permT_sub (σ : Equiv.Perm (Fin 4)) (y z : Tor p) : permT σ y - permT σ z = permT σ (y - z) := rfl

/-- **`θ_σ` is an isometry** of the `ℓ^∞`-distance. -/
lemma norm_perm (σ : Equiv.Perm (Fin 4)) (y : Tor p) : ‖permT σ y‖ = ‖y‖ := by
  have h : ∀ (τ : Equiv.Perm (Fin 4)) (z : Tor p), ‖permT τ z‖ ≤ ‖z‖ := fun τ z =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun ν => norm_le_pi_norm z (τ.symm ν)
  refine le_antisymm (h σ y) ?_
  have := h σ.symm (permT σ y)
  rwa [permT_symm] at this

lemma dist_perm (σ : Equiv.Perm (Fin 4)) (y z : Tor p) : dist (permT σ y) (permT σ z) = dist y z := by
  rw [dist_eq_norm, dist_eq_norm, permT_sub, norm_perm]

/-- **`θ_σ` maps the lattice `(aℤ/ℓℤ)^4` onto itself.** -/
lemma perm_lat (σ : Equiv.Perm (Fin 4)) (a : ℝ) (y : Tor p) : permT σ y ∈ Lat p a ↔ y ∈ Lat p a := by
  constructor
  · intro h ν
    have := h (σ ν)
    simpa [permT] using this
  · intro h ν
    exact h (σ.symm ν)

/-- **`θ_σ` maps the cell of side `a` about `c` onto the cell about `θ_σc`.** -/
lemma perm_cell (σ : Equiv.Perm (Fin 4)) (a : ℝ) (c y : Tor p) : permT σ y ∈ cell a (permT σ c) ↔ y ∈ cell a c := by
  rw [mem_cell, mem_cell, permT_sub, norm_perm]

/-- **The distances of sets are invariant under `θ_σ`.** -/
lemma setDist_perm (σ : Equiv.Perm (Fin 4)) (A B : Set (Tor p)) :
    setDist (permT σ '' A) (permT σ '' B) = setDist A B := by
  unfold setDist
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, dist_perm σ x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (dist_perm σ x y).symm⟩

lemma image_perm_compl (σ : Equiv.Perm (Fin 4)) (A : Set (Tor p)) : (permT σ '' A)ᶜ = permT σ '' Aᶜ := by
  ext y
  constructor
  · intro hy
    refine ⟨permT σ.symm y, fun h => hy ⟨_, h, permT_symm' σ y⟩, permT_symm' σ y⟩
  · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have := congrArg (permT σ.symm) he
    rw [permT_symm, permT_symm] at this
    exact hx (this ▸ hx')

/-- **The permuted sequence of domains** `θ_σΩ_j`, with the same numbers, block size, and separation. -/
def permSeq (S : SeqDom) (σ : Equiv.Perm (Fin 4)) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := S.mM
  mM_le := S.mM_le
  R := S.R
  one_le_R := S.one_le_R
  Ω j := permT σ '' S.Ω j
  Ω_zero := by
    rw [S.Ω_zero]
    exact eq_univ_of_forall fun y => ⟨permT σ.symm y, mem_univ _, permT_symm' σ y⟩
  Ω_succ j := image_mono (S.Ω_succ j)
  Ω_top j hj := by rw [S.Ω_top j hj, image_empty]
  cubes j h1 h2 := by
    obtain ⟨C, hC, hΩ⟩ := S.cubes j h1 h2
    refine ⟨permT σ '' C, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (perm_lat σ _ c).2 (hC hc)
    · rw [hΩ, image_iUnion₂]
      ext y
      simp only [mem_iUnion, mem_image, exists_prop]
      constructor
      · rintro ⟨c, hc, x, hx, rfl⟩
        exact ⟨permT σ c, ⟨c, hc, rfl⟩, (perm_cell σ _ c x).2 hx⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
        refine ⟨c, hc, permT σ.symm y, ?_, permT_symm' σ y⟩
        rw [← perm_cell σ _ c, permT_symm']
        exact hy
  sep j h1 h2 h3 h4 := by
    rw [image_perm_compl, setDist_perm]
    refine S.sep j h1 h2 ?_ ?_
    · obtain ⟨y, hy⟩ := h3
      rw [image_perm_compl] at hy
      obtain ⟨x, hx, -⟩ := hy
      exact ⟨x, hx⟩
    · obtain ⟨_, x, hx, -⟩ := h4
      exact ⟨x, hx⟩

/-- **The fine sites carried by `θ_σ`**: `ef(θ_σx) = θ_σ ef(x)`. -/
lemma ef_perm (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (x : Site (SequenceAverages.N0 S)) :
    (permSeq S σ).ef (AverageHolo.permSite σ x) = permT σ (S.ef x) := rfl

lemma mem_permSeq_Ω (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (j : ℕ) (y : Tor (ellT S.L S.mT)) :
    y ∈ (permSeq S σ).Ω j ↔ permT σ.symm y ∈ S.Ω j := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [permT_symm]
  · intro h; exact ⟨_, h, permT_symm' σ y⟩

lemma mem_oldSeq_permSeq_Ω (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (n j : ℕ) (y : Tor (ellT S.L S.mT)) :
    y ∈ (RetainedUnit.oldSeq (permSeq S σ) n).Ω j ↔ permT σ.symm y ∈ (RetainedUnit.oldSeq S n).Ω j := by
  show y ∈ (if j ≤ n then (permSeq S σ).Ω j else ∅) ↔ permT σ.symm y ∈ (if j ≤ n then S.Ω j else ∅)
  split_ifs
  · exact mem_permSeq_Ω S σ j y
  · exact Iff.rfl

/-- `θ_σ` maps a union of cells onto the union of the image cells. -/
lemma image_cells_perm (σ : Equiv.Perm (Fin 4)) {a : ℝ} (C : Set (Tor p)) :
    permT σ '' (⋃ c ∈ C, cell a c) = ⋃ c ∈ permT σ '' C, cell a c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨permT σ c, ⟨c, hc, rfl⟩, (perm_cell σ a c x).2 hxc⟩
  · intro h
    obtain ⟨_, ⟨c, hc, rfl⟩, hy⟩ := mem_iUnion₂.1 h
    refine ⟨permT σ.symm y, mem_iUnion₂.2 ⟨c, hc, ?_⟩, permT_symm' σ y⟩
    rw [← perm_cell σ a c, permT_symm']
    exact hy

lemma oldSeq_perm_Ω (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (n j : ℕ) :
    (RetainedUnit.oldSeq (permSeq S σ) n).Ω j = permT σ '' (RetainedUnit.oldSeq S n).Ω j := by
  show (if j ≤ n then permT σ '' S.Ω j else ∅) = permT σ '' (if j ≤ n then S.Ω j else ∅)
  split_ifs
  · rfl
  · rw [image_empty]

/-- **The cells of the walk grid of the permuted sequence**: `RetainedBaseCells` is carried. -/
lemma retainedBaseCells_perm (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (n m : ℕ)
    (hC : WalkLocal.RetainedBaseCells (RetainedUnit.oldSeq S n) m) :
    WalkLocal.RetainedBaseCells (RetainedUnit.oldSeq (permSeq S σ) n) m := by
  intro j h1 h2
  obtain ⟨C, hCL, hΩ⟩ := hC j h1 h2
  refine ⟨permT σ '' C, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (perm_lat σ _ c).2 (hCL hc)
  · rw [oldSeq_perm_Ω, hΩ, image_cells_perm]
    rfl

end PermGrid
end CoreLean
