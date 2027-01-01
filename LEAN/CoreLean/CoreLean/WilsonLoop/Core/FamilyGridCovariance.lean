module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
public import CoreLean.WilsonLoop.Core.FormPullback
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.InvariantFamily
public import CoreLean.WilsonLoop.Core.PieceSymmetry

/-!
# The covariance of a family of regular terms under the symmetries of its grid

The clauses (v) and (vi) of Core `def:regular-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
are the covariance of the terms under the translations of the grid, for the domains in less than
half the torus, and under the permutations of the coordinates, at the real pairs.  Here they are put
together: the covariance under every symmetry `x ↦ P x + t` of the grid, for a term at the pair of a
gauge field and its current, and for the sum of the terms of a base point over the domains in a set
`Λ`.  The proof of Core `lem:cell-energy` uses it for the permutations about the centre of a cell
(Perm) and for the translations of the grid (P).

## Main statements

* `RegularFamily.IsInvariant.apply_ofCurrent_act`: the covariance of a term.
* `RegularFamily.IsInvariant.sumIn_act`: the covariance of the sum of a base point over the domains
  in `Λ`.

## References

* Core `def:regular-terms`(v), (vi), `def:grid-maps`(iii), `eq:regular-sum`, `lem:cell-energy`.
-/

@[expose] public section

open scoped Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {n : ℕ} [NeZero n]

namespace LatticeSymm

/-- A symmetry which reflects no coordinate is a permutation of the coordinates followed by a
translation. -/
theorem eq_translation_mul_coordPerm {k : LatticeSymm n} (hk : ∀ μ, k.sign μ = true) :
    k = translation k.shift * coordPerm k.perm := by
  ext μ
  · rfl
  · simp [sign_mul, translation, signedPerm, hk]
  · simp [shift_mul]

end LatticeSymm

/-- The image of a set in less than half the torus under a permutation of the coordinates lies in
less than half the torus. -/
theorem FitsHalfTorus.image_coordPerm {S : Finset (Site n)} (h : FitsHalfTorus S)
    (σ : Equiv.Perm (Fin 4)) : FitsHalfTorus (S.image (LatticeSymm.coordPerm σ).site) := by
  obtain ⟨x, d, hd, hS⟩ := h
  refine ⟨(LatticeSymm.coordPerm σ).site x, d, hd, fun y hy μ ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
  simpa [LatticeSymm.site, LatticeSymm.signedPerm, LatticeSymm.eps] using hS w hw (σ.symm μ)

/-- **The symmetries of the lattice of the cubes map the domains onto the domains.** -/
theorem Cubes.image_site_mem_domains (h : LatticeSymm n) {X : Finset (Site n)}
    (hX : X ∈ Cubes.domains n) : X.image h.site ∈ Cubes.domains n := by
  rw [Cubes.mem_domains] at hX ⊢
  let f : (wallGraph (ZMod n)).induce (X : Set (Site n)) →g
      (wallGraph (ZMod n)).induce ((X.image h.site : Finset (Site n)) : Set (Site n)) :=
    ⟨fun x ↦ ⟨h.site x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)⟩, h.wallGraph_adj_site⟩
  refine SimpleGraph.Connected.map f (fun ⟨y, hy⟩ ↦ ?_) hX
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact ⟨⟨x, hx⟩, rfl⟩

variable [NeZero N] {G : GaugeGroup N}

namespace RegularFamily

variable {π c : CubeGrid n} {E : RegularFamily N π c} {𝔘 : PairSets N π}

/-- **The covariance of a term under the symmetries of the grid which reflect no coordinate** (Core
`def:regular-terms`(v), (vi)): for a symmetry `k` of the lattice of the cubes, `ρ` its lift
`x ↦ P x + t` to the torus, a domain `X` in less than half the torus, a base point `z ∈ X` and
`z' = ρ z`, and a gauge field `U`, `𝐄(kX, (ρ⁻¹U, J(ρ⁻¹U)), z') = 𝐄(X, (U, J(U)), z)`, if the pairs
of `U`, of its image under the permutation `P` alone and of `ρ⁻¹U` lie in the sets `𝔘`. -/
theorem IsInvariant.apply_ofCurrent_act (hE : E.IsInvariant G 𝔘) (hd : c.side ∣ π.side) {a : ℂ}
    (ha : a.im = 0) (hG : G.LieInput) {k : LatticeSymm π.num} (hk : ∀ μ, k.sign μ = true)
    {U : Config N n} (hU : LatticeKappa.IsGField G U) {X : Finset π.Idx}
    (hX : X ∈ Cubes.domains π.num) (hfit : FitsHalfTorus (π.unionSites X)) {z z' : c.Idx}
    (hz : z ∈ c.pointsIn (π.unionSites X))
    (hz' : c.centre z' = (π.liftSymm k).site (c.centre z))
    (h₁ : PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (h₂ : PairOn.ofCurrent a hG (π.unionSites (X.image (LatticeSymm.coordPerm k.perm).site))
      (AverageHolo.act (π.liftSymm (.coordPerm k.perm))⁻¹.bond U) ∈ 𝔘 _)
    (h₃ : PairOn.ofCurrent a hG (π.unionSites (X.image k.site))
      (AverageHolo.act (π.liftSymm k)⁻¹.bond U) ∈ 𝔘 _) :
    E (X.image k.site) (PairOn.ofCurrent a hG _ (AverageHolo.act (π.liftSymm k)⁻¹.bond U)) z' =
      E X (PairOn.ofCurrent a hG _ U) z := by
  set P := LatticeSymm.coordPerm (n := π.num) k.perm with hP
  have hkP : k = LatticeSymm.translation k.shift * P := LatticeSymm.eq_translation_mul_coordPerm hk
  -- the permutation
  set z₁ : c.Idx := (CubeGrid.refineSymm c π P).site z
  have hz₁ : c.centre z₁ = (π.liftSymm P).site (c.centre z) := by
    rw [CubeGrid.centre_site, CubeGrid.liftSymm_refineSymm _ hd]
  have key₁ := hE.permutationCovariant k.perm X hX z hz z₁
    (by rw [hz₁, hP, CubeGrid.liftSymm_signedPerm]) _ h₁ (PairOn.isReal_ofCurrent hG ha hU)
    (by rw [PairOn.transport_ofCurrent _ _ _ _ hU]; exact h₂)
  rw [PairOn.transport_ofCurrent _ _ _ _ hU] at key₁
  -- the translation
  have hX₁ := π.unionSites_image_site P X
  have hmem : ∀ {Y : Finset π.Idx} (hY : Y = k.shift +ᵥ X.image P.site)
      (_ : PairOn.ofCurrent a hG (π.unionSites Y) (AverageHolo.act (π.liftSymm k)⁻¹.bond U) ∈ 𝔘 Y),
      E Y (PairOn.ofCurrent a hG _ (AverageHolo.act (π.liftSymm k)⁻¹.bond U)) z' =
        E (X.image P.site) (PairOn.ofCurrent a hG _ (AverageHolo.act (π.liftSymm P)⁻¹.bond U))
          z₁ := by
    rintro Y rfl hY
    have hact : AverageHolo.act (π.liftSymm k)⁻¹.bond U = AverageHolo.act
        (LatticeSymm.translation (π.centre k.shift))⁻¹.bond
          (AverageHolo.act (π.liftSymm P)⁻¹.bond U) := by
      rw [← LatticeSymm.act_mul, ← mul_inv_rev, ← CubeGrid.liftSymm_translation,
        ← CubeGrid.liftSymm_mul, ← hkP]
    have ht : (PairOn.ofCurrent a hG (π.unionSites (X.image P.site))
        (AverageHolo.act (π.liftSymm P)⁻¹.bond U)).translate (π.centre k.shift)
          (π.unionSites_vadd k.shift _) =
        PairOn.ofCurrent a hG _ (AverageHolo.act (π.liftSymm k)⁻¹.bond U) := by
      rw [← PairOn.transport_translation, PairOn.transport_ofCurrent _ _ _ _
        (AverageHolo.act_isGField hU _), hact]
    rw [← ht]
    refine hE.translationCovariant _ (Cubes.image_site_mem_domains P hX) ?_ k.shift z₁ ?_ z' ?_ _
      h₂ (by rw [ht]; exact hY)
    · rw [hX₁, hP, CubeGrid.liftSymm_signedPerm]
      exact hfit.image_coordPerm k.perm
    · rw [CubeGrid.mem_pointsIn, hX₁, hz₁]
      exact Finset.mem_image_of_mem _ (CubeGrid.mem_pointsIn.1 hz)
    · rw [hz', hz₁, add_comm, ← LatticeSymm.translation_site, ← CubeGrid.liftSymm_translation,
        ← LatticeSymm.mul_site, ← CubeGrid.liftSymm_mul, ← hkP]
  refine (hmem ?_ h₃).trans key₁
  rw [← LatticeSymm.image_translation_site, Finset.image_image]
  have hs : k.site = (LatticeSymm.translation k.shift).site ∘ P.site :=
    (congrArg LatticeSymm.site hkP).trans (funext (LatticeSymm.mul_site _ _))
  exact congrArg X.image hs

/-- **The covariance of the sum of a base point** (Core `eq:regular-sum`, `def:regular-terms`(v),
(vi)): for a set `Λ` in less than half the torus,
`𝐄(ρΛ, ρ⁻¹U, ρz) = 𝐄(Λ, U, z)`, `𝐄(Λ, U, z) = ∑_{z ∈ X ⊂ Λ} 𝐄(X, (U, J(U)), z)`. -/
theorem IsInvariant.sumIn_act (hE : E.IsInvariant G 𝔘) (hd : c.side ∣ π.side) {a : ℂ}
    (ha : a.im = 0) (hG : G.LieInput) {k : LatticeSymm π.num} (hk : ∀ μ, k.sign μ = true)
    {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (h₁ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (h₂ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X)
      (AverageHolo.act (π.liftSymm (.coordPerm k.perm))⁻¹.bond U) ∈ 𝔘 X)
    (h₃ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X)
      (AverageHolo.act (π.liftSymm k)⁻¹.bond U) ∈ 𝔘 X)
    {Λ : Finset (Site n)} (hΛ : FitsHalfTorus Λ) {z z' : c.Idx}
    (hz' : c.centre z' = (π.liftSymm k).site (c.centre z)) :
    E.sumIn a hG (Λ.image (π.liftSymm k).site) (AverageHolo.act (π.liftSymm k)⁻¹.bond U) z' =
      E.sumIn a hG Λ U z := by
  symm
  refine Finset.sum_bij (fun X _ ↦ X.image k.site) (fun X hX ↦ ?_)
    (fun X _ Y _ h ↦ Finset.image_injective k.site_injective h) (fun Y hY ↦ ?_) fun X hX ↦ ?_
  · obtain ⟨hX, hz, hXΛ⟩ := Finset.mem_filter.1 hX
    refine Finset.mem_filter.2 ⟨Cubes.image_site_mem_domains k hX, ?_, ?_⟩
    · rw [CubeGrid.mem_pointsIn, π.unionSites_image_site, hz']
      exact Finset.mem_image_of_mem _ (CubeGrid.mem_pointsIn.1 hz)
    · rw [π.unionSites_image_site]
      exact Finset.image_subset_image hXΛ
  · obtain ⟨hY, hz, hYΛ⟩ := Finset.mem_filter.1 hY
    have hYk : (Y.image k⁻¹.site).image k.site = Y := by
      ext y
      simp [Finset.mem_image, LatticeSymm.site_inv]
    refine ⟨Y.image k⁻¹.site, Finset.mem_filter.2 ⟨Cubes.image_site_mem_domains _ hY, ?_, ?_⟩, hYk⟩
    · rw [CubeGrid.mem_pointsIn, hz', ← hYk, π.unionSites_image_site,
        LatticeSymm.site_mem_image_site] at hz
      exact CubeGrid.mem_pointsIn.2 hz
    · rw [← hYk, π.unionSites_image_site] at hYΛ
      exact (Finset.image_subset_image_iff (LatticeSymm.site_injective _)).1 hYΛ
  · obtain ⟨hX, hz, hXΛ⟩ := Finset.mem_filter.1 hX
    exact (hE.apply_ofCurrent_act hd ha hG hk hU hX (hΛ.mono hXΛ) hz hz' (h₁ _) (h₂ _) (h₃ _)).symm

variable {E₀ κ : ℝ}

/-- Special case of `RegularFamily.IsInvariant.apply_ofCurrent_act`. -/
theorem IsRegular.apply_ofCurrent_act (hE : E.IsRegular G 𝔘 E₀ κ) (hd : c.side ∣ π.side) {a : ℂ}
    (ha : a.im = 0) (hG : G.LieInput) {k : LatticeSymm π.num} (hk : ∀ μ, k.sign μ = true)
    {U : Config N n} (hU : LatticeKappa.IsGField G U) {X : Finset π.Idx}
    (hX : X ∈ Cubes.domains π.num) (hfit : FitsHalfTorus (π.unionSites X)) {z z' : c.Idx}
    (hz : z ∈ c.pointsIn (π.unionSites X))
    (hz' : c.centre z' = (π.liftSymm k).site (c.centre z))
    (h₁ : PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (h₂ : PairOn.ofCurrent a hG (π.unionSites (X.image (LatticeSymm.coordPerm k.perm).site))
      (AverageHolo.act (π.liftSymm (.coordPerm k.perm))⁻¹.bond U) ∈ 𝔘 _)
    (h₃ : PairOn.ofCurrent a hG (π.unionSites (X.image k.site))
      (AverageHolo.act (π.liftSymm k)⁻¹.bond U) ∈ 𝔘 _) :
    E (X.image k.site) (PairOn.ofCurrent a hG _ (AverageHolo.act (π.liftSymm k)⁻¹.bond U)) z' =
      E X (PairOn.ofCurrent a hG _ U) z :=
  hE.isInvariant.apply_ofCurrent_act hd ha hG hk hU hX hfit hz hz' h₁ h₂ h₃

/-- Special case of `RegularFamily.IsInvariant.sumIn_act`. -/
theorem IsRegular.sumIn_act (hE : E.IsRegular G 𝔘 E₀ κ) (hd : c.side ∣ π.side) {a : ℂ}
    (ha : a.im = 0) (hG : G.LieInput) {k : LatticeSymm π.num} (hk : ∀ μ, k.sign μ = true)
    {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (h₁ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X) U ∈ 𝔘 X)
    (h₂ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X)
      (AverageHolo.act (π.liftSymm (.coordPerm k.perm))⁻¹.bond U) ∈ 𝔘 X)
    (h₃ : ∀ X, PairOn.ofCurrent a hG (π.unionSites X)
      (AverageHolo.act (π.liftSymm k)⁻¹.bond U) ∈ 𝔘 X)
    {Λ : Finset (Site n)} (hΛ : FitsHalfTorus Λ) {z z' : c.Idx}
    (hz' : c.centre z' = (π.liftSymm k).site (c.centre z)) :
    E.sumIn a hG (Λ.image (π.liftSymm k).site) (AverageHolo.act (π.liftSymm k)⁻¹.bond U) z' =
      E.sumIn a hG Λ U z :=
  hE.isInvariant.sumIn_act hd ha hG hk hU h₁ h₂ h₃ hΛ hz'

end RegularFamily

end WilsonLoop

end CoreLean
