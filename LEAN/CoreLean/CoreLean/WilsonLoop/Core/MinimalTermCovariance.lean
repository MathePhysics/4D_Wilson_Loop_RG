module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.FormPullback
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.RegularTermsLink

/-!
# One term at a moved configuration

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, (P) and (Perm): for a translation `r` by a vector of the grid or a permutation `r` of the coordinates the minimal configuration of the data `rB` lies in the orbit of `rU_j(e^{iB})`,
so the term of the domain `rX` and the point `rz` at the first is the term of `X` and `z` at `U_j(e^{iB})`. This follows from the covariance of the single terms (`def:regular-terms`(v), (vi)) and from their gauge invariance (`def:regular-terms`(ii)).

* `RegularFamily.IsRegular.apply_gauge_translate`: the translations of the grid, for the domains which fit into half the torus.
* `RegularFamily.IsRegular.apply_gauge_coordPerm`: the permutations of the coordinates.
-/

@[expose] public section

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ} [NeZero n] {N : ℕ} [NeZero N] {π c : CubeGrid n} {E : RegularFamily N π c} {G : GaugeGroup N} {𝔘 : PairSets N π} {E₀ κ : ℝ}

/-- **A term at a translated configuration, up to a gauge transformation** (Core, the proof of `lem:cell-energy`, (P)): `𝐄(u + X, ((r_u U)^w, J), z') = 𝐄(X, (U, J(U)), z)` for the translation `r_u` by the vector `u` of the grid and `z' = r_u z`. -/
theorem RegularFamily.IsRegular.apply_gauge_translate (h : E.IsRegular G 𝔘 E₀ κ) (a : ℂ) (hG : G.LieInput) {U : Config N n} (hU : LatticeKappa.IsGField G U) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hXs : FitsHalfTorus (π.unionSites X)) (u : π.Idx)
    {z z' : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hz' : c.centre z' = π.centre u + c.centre z) {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (hq : PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (hq' : PairOn.ofCurrent a hG (π.unionSites (u +ᵥ X)) (AverageHolo.act (LatticeSymm.translation (π.centre u))⁻¹.bond U) ∈ 𝔘 (u +ᵥ X)) :
    E (u +ᵥ X) (PairOn.ofCurrent a hG (π.unionSites (u +ᵥ X)) ((AverageHolo.act (LatticeSymm.translation (π.centre u))⁻¹.bond U).gauge w)) z' = E X (PairOn.ofCurrent a hG (π.unionSites X) U) z := by
  have h1 : (u +ᵥ X : Finset π.Idx) ∈ Cubes.domains π.num :=
    Cubes.mem_domains.2 (LatticeSymm.image_translation_site u X ▸ ((LatticeSymm.translation u).cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
  have h2 : z' ∈ c.pointsIn (π.unionSites (u +ᵥ X)) := by
    rw [CubeGrid.mem_pointsIn, π.unionSites_vadd, hz']
    exact Finset.vadd_mem_vadd_finset (CubeGrid.mem_pointsIn.1 hz)
  have h3 : (PairOn.ofCurrent a hG (π.unionSites X) U).translate (π.centre u) (π.unionSites_vadd u X) = PairOn.ofCurrent a hG (π.unionSites (u +ᵥ X)) (AverageHolo.act (LatticeSymm.translation (π.centre u))⁻¹.bond U) := by
    rw [← PairOn.transport_translation, PairOn.transport_ofCurrent _ _ a hG hU]
  rw [PairOn.ofCurrent_gauge_of_mem_carrier a hG _ hw, h.gauge_invariant _ h1 z' h2 _ hq' w hw, ← h3]
  exact h.translationCovariant X hX hXs u z hz z' hz' _ hq (h3 ▸ hq')

/-- **A term at a configuration moved by a permutation of the coordinates, up to a gauge transformation** (Core, the proof of `lem:cell-energy`, (Perm)): `𝐄(PX, ((rU)^w, J), z') = 𝐄(X, (U, J(U)), z)` for `r : x ↦ Px` and `z' = Pz`. -/
theorem RegularFamily.IsRegular.apply_gauge_coordPerm (h : E.IsRegular G 𝔘 E₀ κ) {a : ℂ} (ha : a.im = 0) (hG : G.LieInput) {U : Config N n} (hU : LatticeKappa.IsGField G U) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (σ : Equiv.Perm (Fin 4))
    {z z' : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hz' : c.centre z' = (LatticeSymm.coordPerm σ).site (c.centre z)) (hz'X : z' ∈ c.pointsIn (π.unionSites (X.image (LatticeSymm.coordPerm σ).site))) {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    (hq : PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (hq' : PairOn.ofCurrent a hG (π.unionSites (X.image (LatticeSymm.coordPerm σ).site)) (AverageHolo.act (π.liftSymm (.coordPerm σ))⁻¹.bond U) ∈ 𝔘 (X.image (LatticeSymm.coordPerm σ).site)) :
    E (X.image (LatticeSymm.coordPerm σ).site) (PairOn.ofCurrent a hG (π.unionSites (X.image (LatticeSymm.coordPerm σ).site)) ((AverageHolo.act (π.liftSymm (.coordPerm σ))⁻¹.bond U).gauge w)) z' = E X (PairOn.ofCurrent a hG (π.unionSites X) U) z := by
  have h1 : X.image (LatticeSymm.coordPerm σ).site ∈ Cubes.domains π.num :=
    Cubes.mem_domains.2 (((LatticeSymm.coordPerm σ).cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
  have h3 : (PairOn.ofCurrent a hG (π.unionSites X) U).transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X) =
      PairOn.ofCurrent a hG (π.unionSites (X.image (LatticeSymm.coordPerm σ).site)) (AverageHolo.act (π.liftSymm (.coordPerm σ))⁻¹.bond U) := PairOn.transport_ofCurrent _ _ a hG hU
  rw [PairOn.ofCurrent_gauge_of_mem_carrier a hG _ hw, h.gauge_invariant _ h1 z' hz'X _ hq' w hw, ← h3]
  exact h.permutationCovariant σ X hX z hz z' hz' _ hq (PairOn.isReal_ofCurrent hG ha hU) (h3 ▸ hq')

end WilsonLoop

end CoreLean

end
