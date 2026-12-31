module

public import CoreLean.WilsonLoop.Core.OuterOperationMargins

/-!
# The first collar for the domain of a piece

Core, `def:term-pieces`(i) and `def:chain-pair`. The first domain is
`D_*` enlarged by one layer of the finer grid. The next domain contains
`D_*` enlarged by one layer of the grid of the parameters.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.TermPieceChain

open Blocks Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The side of one coarse cube allows four sides of finer cubes and
the required clearance `(7 M_c + 3) a_n` (`def:chain-pair`). -/
private theorem outerPieceDepth (b : BoundaryParams C G) (hL : 28 ≤ C.L) :
    4 * (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).side +
      (7 * C.L ^ b.eMc + 3) * C.L ^ n ≤ (C.pi n ℓ.ord_le).side := by
  have he : b.eMc + 2 ≤ C.eM := b.eMc_add_two_le
  have h₁ : 1 ≤ C.L ^ b.eMc := Nat.one_le_pow _ _ C.L_pos
  have h₂ : C.L ^ b.eMc ≤ C.L ^ (C.eM - 1) := Nat.pow_le_pow_right C.L_pos (by omega)
  have h₃ : 28 * C.L ^ (C.eM - 1) ≤ C.M := by
    refine (Nat.mul_le_mul_right _ hL).trans_eq ?_
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ C.eM by omega)]
    rfl
  rw [Scales.grid_side, pow_add, C.pi_side, ← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The full domains of the chain on every stage, with the finer first
grid and the grid of the comparison theorem. The equation for `Y₁`
is the definition of `D_*^⊛` in `def:term-pieces`. -/
theorem IsPieceGeometry.outerStageCollars (hg : A.IsPieceGeometry)
    (hY : A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1
      ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)))
    {D : ℓ.ChainDomains} (hs : A.IsPieceStage D) :
    let π := C.pi n ℓ.ord_le
    let b := A.𝔫.toBoundaryParams
    ℓ.IsChainDomains b 𝒳 A.Y₁ (π.unionSites D.Y₂) (π.unionSites D.Y₃) (π.unionSites D.Y) ∧
      ∃ he, (C.grid (b.eMc + 1) he).IsUnion A.Y₁ := by
  intro π b
  let g := C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)
  let B := pieceBase (fun X : 𝒳 ↦ X.val) A.D
  let X := π.unionSites B
  let d := (7 * C.L ^ b.eMc + 3) * C.L ^ n
  have he : g.enlargeSites 1 X = A.Y₁ := hY.symm
  have hπ : π.enlargeSites 1 X ⊆ π.unionSites D.Y₂ := by
    obtain ⟨σ, k, rfl⟩ : ∃ σ k, D = A.pieceStages σ k := hs
    unfold X
    rw [π.enlargeSites_unionSites, enlargeIter_one]
    apply CubeGrid.unionSites_mono (g := π)
    simp only [pieceStages]
    split
    · exact enlarge_pieceDomain_subset (X := fun X : 𝒳 ↦ X.val) (D := A.D) (σ := σ) 0
    · exact subset_univ _
  have hsize : 4 * g.side + d ≤ π.side := outerPieceDepth (ℓ := ℓ) b A.hL
  have hnear : g.enlargeSites 1 A.Y₁ ⊆ siteNbhd X (4 * g.side) := by
    rw [← he]
    have hstep (Z : Finset (Site C.size)) : g.enlargeSites 1 Z ⊆ siteNbhd Z (2 * g.side) :=
      (g.enlargeSites_subset_siteNbhd 1 Z).trans (siteNbhd_mono (Subset.refl _) (by omega))
    exact (hstep _).trans ((siteNbhd_mono (hstep X) le_rfl).trans
      ((siteNbhd_siteNbhd_subset X _ _).trans (siteNbhd_mono (Subset.refl _) (by omega))))
  have hsub : siteNbhd X π.side ⊆ π.unionSites D.Y₂ := by
    simpa only [mul_one] using (π.siteNbhd_subset_enlargeSites 1 X).trans hπ
  have hg₁ : g.IsUnion A.Y₁ := he ▸ g.isUnion_enlargeSites 1 X
  have hdist : DistGE d (g.enlargeSites 1 A.Y₁) (π.unionSites D.Y₂)ᶜ := by
    intro x hx y hy
    obtain ⟨z, hz, hxz⟩ : ∃ z ∈ X, dinf x z ≤ 4 * g.side := mem_siteNbhd.1 (hnear hx)
    have hfar : π.side < dinf y z := by
      by_contra! h
      exact mem_compl.1 hy (hsub (mem_siteNbhd.2 ⟨z, hz, h⟩))
    have htri : dinf y z ≤ dinf x y + dinf x z :=
      (dinf_triangle y x z).trans_eq (by rw [dinf_comm y x])
    omega
  rcases hg.outerStageDomains (D := D) hs with ⟨-, -, h₂, h₃, -⟩
  have hdom : ℓ.IsChainDomains b 𝒳 A.Y₁ (π.unionSites D.Y₂) (π.unionSites D.Y₃)
      (π.unionSites D.Y) :=
    ⟨⟨.inr ⟨hg₁, hnear.trans ((siteNbhd_mono (Subset.refl X) (by omega)).trans hsub), hdist⟩,
      h₂, h₃⟩, isUnion_unionSites D.Y₂, isUnion_unionSites D.Y₃, hg.outerPieceSaturated⟩
  have hfit : b.eMc + 1 ≤ C.mT + C.k :=
    (Nat.le_add_right _ n).trans (b.eMc_add_one_add_le ℓ.ord_le)
  exact ⟨hdom, hfit, hdom.toHasChainCollars.isUnion₁.of_dvd
    (Scales.grid_side_dvd (S := C.toScales) hfit (b.eMc_add_one_add_le ℓ.ord_le)
      (Nat.le_add_right _ n))⟩

end CoreLean.WilsonLoop.Label.TermPieceChain

end
