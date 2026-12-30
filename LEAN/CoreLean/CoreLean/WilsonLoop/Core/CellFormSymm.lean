module

public import CoreLean.WilsonLoop.Core.CubeProblemSymm
public import CoreLean.WilsonLoop.Core.InvariantCore
public import CoreLean.WilsonLoop.Core.NearTermSymm

/-!
# The second-order form of the terms of a cell, and its covariance

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell": the second derivative at the trivial data of the terms with the base point in a cell and the domain in the box about its centre. The domains are those which fit into half the torus: for these the terms are covariant under the translations of the grid one by one
(`def:regular-terms`(v)); the domains which span the box are not covered by this clause and enter the error.

* `CubeGrid.cellTerms`: the pairs of the base points of a cell and the domains.
* `cellSecondForm`: the sum of their second derivatives.
* `RegularFamily.IsRegular.cellSecondForm_translate`: the forms of the cells are translates of each other (P).
* `RegularFamily.IsRegular.cellSecondForm_coordPerm`: the form of the cell at the origin is invariant under the permutations of the coordinates (Perm).
-/

@[expose] public section

open Finset
open scoped Topology Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

section Grid

variable {n : ℕ} [NeZero n]

/-- A translate of a set which fits into half the torus fits into half the torus. -/
theorem fitsHalfTorus_vadd_iff {v : Site n} {X : Finset (Site n)} : FitsHalfTorus (v +ᵥ X) ↔ FitsHalfTorus X := by
  have h1 : ∀ (v : Site n) (X : Finset (Site n)), FitsHalfTorus X → FitsHalfTorus (v +ᵥ X) := fun v X hX ↦ by
    rw [← LatticeSymm.image_translation_site]
    exact hX.image_site fun _ ↦ rfl
  exact ⟨fun h ↦ by simpa using h1 (-v) _ h, h1 v X⟩

variable (π c : CubeGrid n)

open scoped Classical in
/-- **The terms of a cell** (Core `lem:cell-energy`): the pairs of a point `z` in the cube `b` of the grid and a domain `X ∋ z` in the box of radius `ρ` about the centre of `b` which fits into half the torus. -/
def CubeGrid.cellTerms (b : π.Idx) (ρ : ℕ) : Finset (c.Idx × Finset π.Idx) :=
  univ.filter fun p ↦ p.2 ∈ Cubes.domains π.num ∧ p.1 ∈ c.pointsIn (π.unionSites p.2) ∧ p.1 ∈ c.pointsIn (π.sites b) ∧ π.unionSites p.2 ⊆ siteBox (π.centre b) ρ ∧ FitsHalfTorus (π.unionSites p.2)

variable {π c}

theorem CubeGrid.mem_cellTerms {b : π.Idx} {ρ : ℕ} {p : c.Idx × Finset π.Idx} :
    p ∈ π.cellTerms c b ρ ↔ p.2 ∈ Cubes.domains π.num ∧ p.1 ∈ c.pointsIn (π.unionSites p.2) ∧ p.1 ∈ c.pointsIn (π.sites b) ∧ π.unionSites p.2 ⊆ siteBox (π.centre b) ρ ∧ FitsHalfTorus (π.unionSites p.2) := by
  simp only [CubeGrid.cellTerms, mem_filter, mem_univ, true_and]

/-- The terms of the translated cell are the translates of the terms of the cell. -/
theorem CubeGrid.vadd_mem_cellTerms {b u : π.Idx} {t : c.Idx} (ht : c.centre t = π.centre u) {ρ : ℕ} {p : c.Idx × Finset π.Idx} :
    (t + p.1, u +ᵥ p.2) ∈ π.cellTerms c (u + b) ρ ↔ p ∈ π.cellTerms c b ρ := by
  have hc : c.centre (t + p.1) = π.centre u +ᵥ c.centre p.1 := by rw [c.centre_add, ht, vadd_eq_add]
  have h1 : (u +ᵥ p.2 : Finset π.Idx) ∈ Cubes.domains π.num ↔ p.2 ∈ Cubes.domains π.num := by
    rw [Cubes.mem_domains, Cubes.mem_domains, ← LatticeSymm.image_translation_site u p.2]
    exact (LatticeSymm.translation u).cubeMap.isConn_image (subset_univ _)
  have h2 : siteBox (π.centre (u + b)) ρ = π.centre u +ᵥ siteBox (π.centre b) ρ := by
    ext x
    rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, π.centre_add, ← mem_siteBox_add_right (z := π.centre u) (c := π.centre b) (x := -π.centre u + x), add_comm (π.centre u) (π.centre b), neg_add_cancel_comm]
  have h3 : c.centre (t + p.1) ∈ π.sites (u + b) ↔ c.centre p.1 ∈ π.sites b := by
    rw [hc, vadd_eq_add, mem_sites, mem_sites, add_comm (π.centre u), π.cubeOf_add_centre, add_comm u b, add_left_inj]
  rw [mem_cellTerms, mem_cellTerms, h1, h2]
  simp only [CubeGrid.mem_pointsIn, π.unionSites_vadd, h3, vadd_finset_subset_vadd_finset_iff, fitsHalfTorus_vadd_iff]
  rw [hc, vadd_mem_vadd_finset_iff]

/-- The terms of the cell at the origin are invariant under the permutations of the coordinates. -/
theorem CubeGrid.coordPerm_mem_cellTerms (σ : Equiv.Perm (Fin 4)) {ρ : ℕ} {p : c.Idx × Finset π.Idx} (hp : p ∈ π.cellTerms c 0 ρ) :
    ((LatticeSymm.coordPerm σ).site p.1, p.2.image (LatticeSymm.coordPerm σ).site) ∈ π.cellTerms c 0 ρ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_cellTerms.1 hp
  have hπ : π.liftSymm (LatticeSymm.coordPerm σ) = LatticeSymm.coordPerm σ := π.liftSymm_signedPerm σ _
  have hc : c.centre ((LatticeSymm.coordPerm σ).site p.1) = (LatticeSymm.coordPerm σ : LatticeSymm n).site (c.centre p.1) := by
    rw [CubeGrid.centre_site, show c.liftSymm (LatticeSymm.coordPerm σ) = LatticeSymm.coordPerm σ from c.liftSymm_signedPerm σ _]
  have h0 : ∀ m : ℕ, ∀ _ : NeZero m, (LatticeSymm.coordPerm σ : LatticeSymm m).site 0 = 0 := fun m _ ↦ by
    funext μ
    simp [LatticeSymm.site]
  have hX : π.unionSites (p.2.image (LatticeSymm.coordPerm σ).site) = (π.unionSites p.2).image (LatticeSymm.coordPerm σ : LatticeSymm n).site := by
    rw [π.unionSites_image_site, hπ]
  have hz : c.centre ((LatticeSymm.coordPerm σ).site p.1) ∈ (π.unionSites p.2).image (LatticeSymm.coordPerm σ : LatticeSymm n).site := hc ▸ mem_image_of_mem _ (mem_pointsIn.1 h2)
  refine mem_cellTerms.2 ⟨Cubes.mem_domains.2 (((LatticeSymm.coordPerm σ).cubeMap.isConn_image (subset_univ _)).2 (Cubes.mem_domains.1 h1)), mem_pointsIn.2 (hX ▸ hz), mem_pointsIn.2 (mem_sites.2 ?_), ?_, hX ▸ h5.image_site fun _ ↦ rfl⟩
  · rw [hc, CubeGrid.cubeOf_site_of_lift hπ, mem_sites.1 (mem_pointsIn.1 h3), h0]
  · rw [hX]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have h6 := mem_siteBox.1 (h4 hy)
    have h7 : (LatticeSymm.coordPerm σ : LatticeSymm n).site (π.centre 0) = π.centre 0 := by
      rw [← hπ, ← CubeGrid.centre_site, h0]
    rw [mem_siteBox, ← h7, LatticeSymm.dinf_site]
    exact h6

end Grid

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- **The second-order form of the terms of a cell** (Core, the proof of `lem:cell-energy`, "The kernel of the cell"): the sum of the second derivatives at the trivial data of the terms of the pairs `cellTerms` of the cell `b`. -/
def cellSecondForm (c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn) (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) (ρ : ℕ) (b : (C.pi (n + 1) hn).Idx) (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) : ℂ :=
  ∑ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b ρ, iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![B₁, B₂]

namespace RegularFamily

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P₀ : DerivedConstants P.setting.hG C.L} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The forms of the cells are translates of each other** (Core, the proof of `lem:cell-energy`, (P)). -/
theorem IsRegular.cellSecondForm_translate (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn)
    (ha : ∀ X ∈ Cubes.domains (C.pi (n + 1) hn).num, ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X), AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0)
    (ρ : ℕ) (b u : (C.pi (n + 1) hn).Idx) {t : (C.cells (n + 1) hn).Idx} (ht : (C.cells (n + 1) hn).centre t = (C.pi (n + 1) hn).centre u) (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    cellSecondForm c E ρ (u + b) (B₁ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.translation t)) (B₂ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.translation t)) = cellSecondForm c E ρ b B₁ B₂ := by
  refine (sum_equiv ((Equiv.addLeft t).prodCongr (AddAction.toPerm u)) (fun p ↦ (CubeGrid.vadd_mem_cellTerms ht (p := p)).symm) fun p hp ↦ ?_).symm
  have h1 := CubeGrid.mem_cellTerms.1 hp
  have h2 := CubeGrid.mem_cellTerms.1 ((CubeGrid.vadd_mem_cellTerms ht).2 hp)
  exact (hE.iteratedFDeriv_nearTerm_translate H hK hR hLe hP₀ hP hL hα₀ hα₁ c h1.1 h1.2.2.2.2 h2.1 ht h1.2.1 (by rw [CubeGrid.centre_add, ht]) (ha _ h1.1 _ h1.2.1) (ha _ h2.1 _ h2.2.1) B₁ B₂).symm

/-- **The form of the cell at the origin is invariant under the permutations of the coordinates** (Core, the proof of `lem:cell-energy`, (Perm)). -/
theorem IsRegular.cellSecondForm_coordPerm (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn)
    (ha : ∀ X ∈ Cubes.domains (C.pi (n + 1) hn).num, ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X), AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0)
    (ρ : ℕ) (σ : Equiv.Perm (Fin 4)) (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    cellSecondForm c E ρ 0 (B₁ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.coordPerm σ)) (B₂ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.coordPerm σ)) = cellSecondForm c E ρ 0 B₁ B₂ := by
  have hinj : Set.InjOn (fun p : (C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx ↦ ((LatticeSymm.coordPerm σ).site p.1, p.2.image (LatticeSymm.coordPerm σ).site)) ((C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 ρ) := fun p _ q _ h ↦
    Prod.ext ((LatticeSymm.coordPerm σ).site_injective (congrArg Prod.fst h)) (image_injective (LatticeSymm.coordPerm σ).site_injective (congrArg Prod.snd h))
  have hmem := fun p (hp : p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 ρ) ↦ CubeGrid.coordPerm_mem_cellTerms σ hp
  refine (sum_nbij _ hmem hinj (surjOn_of_injOn_of_card_le _ hmem hinj le_rfl) fun p hp ↦ ?_).symm
  have h1 := CubeGrid.mem_cellTerms.1 hp
  have h2 := CubeGrid.mem_cellTerms.1 (hmem p hp)
  refine (hE.iteratedFDeriv_nearTerm_coordPerm H hK hR hLe hP₀ hP hL hα₀ hα₁ c h1.1 σ h2.1 h1.2.1 ?_ h2.2.1 (ha _ h1.1 _ h1.2.1) (ha _ h2.1 _ h2.2.1) B₁ B₂).symm
  rw [CubeGrid.centre_site, show (C.cells (n + 1) hn).liftSymm (LatticeSymm.coordPerm σ) = LatticeSymm.coordPerm σ from (C.cells (n + 1) hn).liftSymm_signedPerm σ _]

end RegularFamily

end CoreLean.WilsonLoop

end
