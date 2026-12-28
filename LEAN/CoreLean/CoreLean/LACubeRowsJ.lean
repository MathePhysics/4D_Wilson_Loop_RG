module

public import CoreLean.GridDG21
public import CoreLean.LACubeData

@[expose] public section

/-! # The constraint rows of a transported form at a bond of the layers

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis `Q A' = 𝔟'` of the uniqueness
clause of `thm:critical`(ii) for the transported comparison solution, at one bond. Let `c` be a retained bond of the
inner domain of the first setting and `c' = τ(c)` (`minLbMap`). If the rows of a form `A` at `c` are the constraint field
`𝔟(e^{iB}V₀, V₀)(c)` of the data moved by `B` (the rows of the comparison solution, the field `cov` of a chart), then
the rows of a form `A'` agreeing with `A` about the initial sites are, at `c'`, the constraint field of the data `V₀'`
moved by the carried function `B' = rowMap B`: the rows agree (`constraint_minimal`), and so do the constraint fields of
the moved data (`constraintField_minimal`, the moved data corresponding by `movedData_push`, `B` vanishing off the
retained bonds of the support).
* `rlb_fine`, `rows_at_bond`, `rows_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages BlockFormDirichlet.LayerBump RetainedVariational RelativeAverage WalkLocal

variable {N : ℕ}

/-- **The retained bonds of a set are those of its fine sites**: the ends of a bond of the layers are the points of fine
sites (`rlb_ends`, `rlb_of_ends`). -/
lemma rlb_fine (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) :
    BlockFormDirichlet.retainedLayerBonds S ΩD = BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)) := by
  ext c
  constructor
  · intro hc
    obtain ⟨h1, h2⟩ := hc
    have e0 := ef_initialFine S c
    have e1 : S.ef (ofs (initialFine S c) (Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ))) =
        S.bend c.scale c.1.2.1 c.1.2.2 := by
      rw [ef_ofs_single S rfl, e0, CoreLean.SFBounds.bend_eq_step]; rfl
    refine rlb_of_ends S (L₀ := S.L) rfl ?_ ?_
    · show S.ef (initialFine S c) ∈ ΩD
      rw [e0]; exact h1
    · show S.ef _ ∈ ΩD
      rw [e1]; exact h2
  · intro hc
    obtain ⟨h1, h2⟩ := hc
    exact ⟨image_preimage_subset _ _ h1, image_preimage_subset _ _ h2⟩


namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **The rows of a transported form at the image of a bond** (see the module documentation). -/
theorem rows_at_bond [NeZero N] (hm₁ : m₁ ≤ mc)
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (V₀ : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (B : LBond (M) → Matrix (Fin N) (Fin N) ℂ) (hBz : zeroOff (M) W B = B)
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (hNbig : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hcR : c ∈ BlockFormDirichlet.retainedLayerBonds
      (retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁)) ΩD)
    (hcR' : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend ∈ BlockFormDirichlet.retainedLayerBonds
      (retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD')
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v))
    -- for permuted directions the transports in the averages do not depend on the first path
    (hrem : G.τ.σ = 1 ∨ RemBox (SequenceAverages.hS (M)) (M).mT (M).k (oneC : Config N (SequenceAverages.N0 G.T))
      (PairConcrete.aC (M) • A) c.1.1 (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0)
    (hgV : G.τ.σ = 1 ∨ DataGood (M) (retainedBackgroundMovedData V₀ B) ∧ DataGood (M) V₀)
    (hcM : c.1.1 ≤ G.T.mM + G.n + 1)
    (hRs : 2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : 2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hbox₁ : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
      (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) → ofs (initialFine (M) c) u ∈ G.X)
    (hbox₂ : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
      (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) →
      ofs (ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) u ∈ G.X)
    (hrow : WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁))
        ΩD (oneC : Config N (SequenceAverages.N0 G.T)) A ⟨c, hcR⟩ = retainedBackgroundConstraint V₀ B c) :
    WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD'
        (oneC : Config N (SequenceAverages.N0 G.T')) A'
        ⟨G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend, hcR'⟩ =
      retainedBackgroundConstraint V₀' (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B)
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) := by
  rw [G.constraint_minimal hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hsm hsm' c hc hend hNbig hNbig' ΩD ΩD' hcR hcR'
    A A' hA hrem, hrow]
  have hV : ∀ d hd hend', retainedBackgroundMovedData V₀' (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B)
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' d hd hend') = retainedBackgroundMovedData V₀ B d :=
    fun d hd hend' => by
      rw [G.movedData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' V₀ V₀' hV₀ B d hd hend', hBz]
  exact (G.constraintField_minimal hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hmM hsm hsm'
    (retainedBackgroundMovedData V₀ B) V₀
    (retainedBackgroundMovedData V₀' (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B)) V₀' hV hV₀ hgV
    c hc hend hcM hRs hRs' hbox₁ hbox₂).symm

/-- **The rows of a transported form are the constraint field of the carried data**, on all the retained bonds of the
inner domain `ΩD'` of the second setting: each is the image of a retained bond of `ΩD` (`rlb_preimage`, `rlb_fine`), at
which `rows_at_bond` applies. The conditions at the bonds of `ΩD` (sizes, boxes in `X`, agreement of the forms about the
initial sites) are hypotheses, discharged from the depth of the cube in `X`. -/
theorem rows_transport [NeZero N] (hm₁ : m₁ ≤ mc)
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hΩD : G.T'.ef ⁻¹' ΩD' = G.τ.map '' (G.T.ef ⁻¹' ΩD))
    (V₀ : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (B : LBond (M) → Matrix (Fin N) (Fin N) ℂ) (hBz : zeroOff (M) (G.T.ef ⁻¹' ΩD) B = B)
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (hA : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
        A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v))
    (hrem : G.τ.σ = 1 ∨ ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      RemBox (SequenceAverages.hS (M)) (M).mT (M).k (oneC : Config N (SequenceAverages.N0 G.T))
        (PairConcrete.aC (M) • A) c.1.1 (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0)
    (hgV : G.τ.σ = 1 ∨ DataGood (M) (retainedBackgroundMovedData V₀ B) ∧ DataGood (M) V₀)
    (hcM : ∀ c : LBond (M), c.1.1 ≤ G.T.mM + G.n + 1)
    (hRs : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hbox₁ : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
        (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) → ofs (initialFine (M) c) u ∈ G.X)
    (hbox₂ : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
        (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) →
        ofs (ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) u ∈ G.X)
    (hrows : ∀ (c : LBond (M)) (hcR : c ∈ BlockFormDirichlet.retainedLayerBonds
        (retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁)) ΩD),
      WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁))
        ΩD (oneC : Config N (SequenceAverages.N0 G.T)) A ⟨c, hcR⟩ = retainedBackgroundConstraint V₀ B c) :
    WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD'
        (oneC : Config N (SequenceAverages.N0 G.T')) A' =
      retainedLayerRestrictL (S := retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD'
        (retainedBackgroundConstraint V₀' (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' B)) := by
  funext c'
  obtain ⟨c', hc'R⟩ := c'
  -- `c'` is a retained bond of the fine sites of `ΩD'`, the image of those of `ΩD`
  have hc'R₂ : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' (G.T.ef ⁻¹' ΩD))) := by
    have h : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' ((M').ef ⁻¹' ΩD')) :=
      (rlb_fine (M') ΩD') ▸ hc'R
    have hΩD₂ : (M').ef ⁻¹' ΩD' = G.τ.map '' (G.T.ef ⁻¹' ΩD) := hΩD
    rwa [hΩD₂] at h
  obtain ⟨c, hc, hend, rfl, hcR₂⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' c' hc'R₂
  have hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD := (rlb_fine (M) ΩD).symm ▸ hcR₂
  exact G.rows_at_bond hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hWX V₀ V₀' hV₀ B hBz c hc hend
    (hNbig c) (hNbig' c) ΩD ΩD' hcR hc'R A A' (hA c hcR)
    (hrem.imp_right fun g => g c hcR) hgV (hcM c) (hRs c) (hRs' c) (hbox₁ c hcR) (hbox₂ c hcR)
    (hrows c hcR)

end WGrid
end GridMaps
end CoreLean

end
