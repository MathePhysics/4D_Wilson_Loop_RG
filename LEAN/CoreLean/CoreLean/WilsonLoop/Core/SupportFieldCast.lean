module

public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# Fields on a support along an equality of sizes

A field on a support `W` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:support`;
`CoreLean.WilsonLoop.SupportField G W`, a function on the bonds of `W`) lives on the lattice
`Site n` of the fine sites.  Two readings of the same lattice in two units (the scales of the torus
of the step `n + 1` and of the step `j + 1`, `Scales.torusChain`) give it two sizes `n = n'` which
are equal only propositionally.  This file transports the sets of sites, the bonds and plaquettes
in them, and the fields on a support along such an equality, and shows that the continuation, the
plaquettes and the action are transported with them.

## Main definitions

* `CoreLean.WilsonLoop.SupportField.cast e hW`: a field on `W ⊆ Site n` as a field on the
  transported support `W' = W.map (Site.castEquiv e)` of `Site n'`, for `e : n = n'`;
  `SupportField.castEquiv e hW`: the transport as an equivalence.

## Main statements

* `CoreLean.Site.mem_map_castEquiv`, `CoreLean.Site.cast_mem_map_castEquiv`: the transported sets
  of sites.
* `CoreLean.WilsonLoop.cast_mem_bondsIn_map_iff`, `cast_mem_innerBondsIn_map_iff`,
  `cast_mem_plaquettesIn_map_iff`: the bonds, the inner bonds and the plaquettes of the
  transported support are the transported ones.
* `CoreLean.WilsonLoop.SupportField.extend_cast`: the continuation of the transported field by the
  transported background is the transported continuation.
* `CoreLean.WilsonLoop.SupportField.action_cast`: the action `A_W` is invariant.
* `CoreLean.WilsonLoop.plaqDev_cast_apply_cast`: `|V(∂p) - 1|` at the transported plaquette.

## Implementation notes

The transported support is given as a hypothesis `hW : W' = W.map (Site.castEquiv e).toEmbedding`
rather than as a term, so that a statement can be applied to a support which is the transport of
another only propositionally (such as `univ`, `Site.map_castEquiv_univ`), without a dependent
rewrite of the type `SupportField G W'`.

## References

* Core, `def:support`(i), (iii), `eq:action`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

namespace Site

variable (e : n = n') {W : Finset (Site n)}

/-- A site lies in the transport of a set of sites iff the site transported back lies in the
set. -/
@[simp]
theorem mem_map_castEquiv {y : Site n'} :
    y ∈ W.map (castEquiv e).toEmbedding ↔ y.cast e.symm ∈ W := by
  rw [mem_map_equiv, castEquiv_symm, castEquiv_apply]

/-- A transported site lies in the transport of a set of sites iff the site lies in the set. -/
theorem cast_mem_map_castEquiv {x : Site n} :
    x.cast e ∈ W.map (castEquiv e).toEmbedding ↔ x ∈ W := by
  rw [mem_map_castEquiv, cast_symm_cast]

/-- The transport of all the sites is all the sites. -/
theorem map_castEquiv_univ [NeZero n] [NeZero n'] :
    (univ : Finset (Site n)).map (castEquiv e).toEmbedding = univ :=
  map_univ_equiv _

/-- Transporting a set of sites twice is transporting it along the composite equality. -/
theorem map_castEquiv_map {n'' : ℕ} (e' : n' = n'') (W : Finset (Site n)) :
    (W.map (castEquiv e).toEmbedding).map (castEquiv e').toEmbedding =
      W.map (castEquiv (e.trans e')).toEmbedding := by
  ext x
  simp [cast_cast]

/-- Transporting a transported set of sites back gives the set. -/
theorem map_castEquiv_symm_map (W : Finset (Site n)) :
    (W.map (castEquiv e).toEmbedding).map (castEquiv e.symm).toEmbedding = W := by
  ext x
  simp [cast_cast]

end Site

namespace WilsonLoop

section Sets

variable [NeZero n] [NeZero n'] (e : n = n') {W : Finset (Site n)}

omit [NeZero n] [NeZero n'] in
/-- The corners of the transported plaquette are the transported corners. -/
theorem plaqCorners_cast (x : Site n) (μ ν : Fin 4) :
    plaqCorners (x.cast e) μ ν = (plaqCorners x μ ν).map (Site.castEquiv e).toEmbedding := by
  simp [plaqCorners]

omit [NeZero n] [NeZero n'] in
/-- The transported plaquette has its corners in the transported set iff the plaquette has its
corners in the set. -/
@[simp]
theorem plaqCorners_cast_subset_map_iff {x : Site n} {μ ν : Fin 4} :
    plaqCorners (x.cast e) μ ν ⊆ W.map (Site.castEquiv e).toEmbedding ↔ plaqCorners x μ ν ⊆ W := by
  rw [plaqCorners_cast, map_subset_map]

/-- **The bonds of the transported set are the transported bonds.** -/
@[simp]
theorem cast_mem_bondsIn_map_iff {μ : Fin 4} {x : Site n} :
    (μ, x.cast e) ∈ bondsIn (W.map (Site.castEquiv e).toEmbedding) ↔ (μ, x) ∈ bondsIn W := by
  simp only [mem_bondsIn, ← Site.cast_add_unit, Site.cast_mem_map_castEquiv]

/-- A bond lies in the bonds of the transported set iff the bond transported back lies in the
bonds of the set. -/
theorem mem_bondsIn_map_iff {b : Fin 4 × Site n'} :
    b ∈ bondsIn (W.map (Site.castEquiv e).toEmbedding) ↔ (b.1, b.2.cast e.symm) ∈ bondsIn W := by
  obtain ⟨μ, y⟩ := b
  conv_lhs => rw [← Site.cast_cast_symm e y]
  exact cast_mem_bondsIn_map_iff e

/-- **The inner bonds of the transported set are the transported inner bonds.** -/
@[simp]
theorem cast_mem_innerBondsIn_map_iff {μ : Fin 4} {x : Site n} :
    (μ, x.cast e) ∈ innerBondsIn (W.map (Site.castEquiv e).toEmbedding) ↔
      (μ, x) ∈ innerBondsIn W := by
  simp only [mem_innerBondsIn, ← Site.cast_unit e, ← Site.cast_sub,
    plaqCorners_cast_subset_map_iff]

/-- **The plaquettes of the transported set are the transported plaquettes.** -/
@[simp]
theorem cast_mem_plaquettesIn_map_iff {x : Site n} {μ ν : Fin 4} :
    (x.cast e, μ, ν) ∈ plaquettesIn (W.map (Site.castEquiv e).toEmbedding) ↔
      (x, μ, ν) ∈ plaquettesIn W := by
  simp only [mem_plaquettesIn, plaqCorners_cast_subset_map_iff]

/-- A plaquette lies in the plaquettes of the transported set iff the plaquette transported back
lies in the plaquettes of the set. -/
theorem mem_plaquettesIn_map_iff {p : Site n' × Fin 4 × Fin 4} :
    p ∈ plaquettesIn (W.map (Site.castEquiv e).toEmbedding) ↔
      (p.1.cast e.symm, p.2) ∈ plaquettesIn W := by
  obtain ⟨y, μ, ν⟩ := p
  conv_lhs => rw [← Site.cast_cast_symm e y]
  exact cast_mem_plaquettesIn_map_iff e

variable {G : GaugeGroup N}

omit [NeZero n] in
/-- `|V(∂p) - 1|` of the transported field at the transported plaquette is `|V(∂p) - 1|`. -/
@[simp]
theorem plaqDev_cast_apply_cast (V : GField G n) (x : Site n) (μ ν : Fin 4) :
    plaqDev (V.cast e) (x.cast e, μ, ν) = plaqDev V (x, μ, ν) := by
  subst e
  rfl

end Sets

/-! ### The transport of a field on a support -/

namespace SupportField

variable {G : GaugeGroup N} [NeZero n] [NeZero n'] (e : n = n') {W : Finset (Site n)}
  {W' : Finset (Site n')}

/-- **A field on a support along an equality of sizes**: the field on the transported support
`W' = W.map (Site.castEquiv e)` whose value at a bond is the value of the field at the bond
transported back. -/
def cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W) :
    SupportField G W' :=
  fun b ↦ U ⟨(b.1.1, b.1.2.cast e.symm), (mem_bondsIn_map_iff e).1 (hW ▸ b.2)⟩

variable {e}

/-- The transported field at the transported bond is the field at the bond. -/
@[simp]
theorem cast_apply_cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W)
    (b : bondsIn W) (hb : (b.1.1, b.1.2.cast e) ∈ bondsIn W') :
    U.cast e hW ⟨(b.1.1, b.1.2.cast e), hb⟩ = U b := by
  simp only [cast, Site.cast_symm_cast]

/-- The transport of the trivial field is trivial. -/
@[simp]
theorem cast_one (hW : W' = W.map (Site.castEquiv e).toEmbedding) :
    (1 : SupportField G W).cast e hW = 1 :=
  rfl

omit [NeZero n] [NeZero n'] in
/-- The transported support transported back is the support. -/
theorem map_castEquiv_symm (hW : W' = W.map (Site.castEquiv e).toEmbedding) :
    W = W'.map (Site.castEquiv e.symm).toEmbedding := by
  rw [hW, Site.map_castEquiv_symm_map]

/-- Transporting a field there and back gives the field. -/
@[simp]
theorem cast_cast_symm (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W) :
    (U.cast e hW).cast e.symm (map_castEquiv_symm hW) = U := by
  funext b
  simp only [cast, Site.cast_symm_cast]

/-- Transporting a field back and there gives the field. -/
@[simp]
theorem cast_symm_cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W') :
    (U.cast e.symm (map_castEquiv_symm hW)).cast e hW = U := by
  funext b
  simp only [cast, Site.cast_cast_symm]

variable (e) in
/-- **The transport of the fields on a support along an equality of sizes, as an equivalence.** -/
def castEquiv (hW : W' = W.map (Site.castEquiv e).toEmbedding) :
    SupportField G W ≃ SupportField G W' where
  toFun := cast e hW
  invFun := cast e.symm (map_castEquiv_symm hW)
  left_inv := cast_cast_symm hW
  right_inv := cast_symm_cast hW

@[simp]
theorem castEquiv_apply (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W) :
    castEquiv e hW U = U.cast e hW :=
  rfl

/-- The transport of fields on a support is onto. -/
theorem cast_surjective (hW : W' = W.map (Site.castEquiv e).toEmbedding) :
    Function.Surjective (cast (G := G) e hW) :=
  (castEquiv e hW).surjective

/-- **The continuation of the transported field by the transported background is the transported
continuation.** -/
theorem extend_cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (B : GField G n)
    (U : SupportField G W) : (U.cast e hW).extend (B.cast e) = (U.extend B).cast e := by
  subst hW
  funext μ y
  obtain ⟨x, rfl⟩ := Site.cast_surjective e y
  rw [GField.cast_apply_cast]
  by_cases h : (μ, x) ∈ bondsIn W
  · rw [extend_of_mem _ _ ((cast_mem_bondsIn_map_iff e).2 h), extend_of_mem _ _ h]
    exact cast_apply_cast rfl U ⟨_, h⟩ _
  · rw [extend_of_notMem _ _ (mt (cast_mem_bondsIn_map_iff e).1 h), extend_of_notMem _ _ h,
      GField.cast_apply_cast]

/-- The continuation of the transported field by `1` is the transported continuation by `1`. -/
theorem extend_one_cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W) :
    (U.cast e hW).extend 1 = (U.extend 1).cast e := by
  rw [← extend_cast hW, GField.cast_one]

/-- **The action `A_W` is invariant under the transport** (Core, `def:support`(iii)). -/
@[simp]
theorem action_cast (hW : W' = W.map (Site.castEquiv e).toEmbedding) (U : SupportField G W) :
    (U.cast e hW).action = U.action := by
  subst hW
  unfold action
  refine (Finset.sum_nbij' (fun p ↦ (p.1.cast e.symm, p.2)) (fun p ↦ (p.1.cast e, p.2))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun p _ ↦ ?_) (fun p _ ↦ ?_))
  · exact (mem_plaquettesIn_map_iff e).1 hp
  · obtain ⟨x, μ, ν⟩ := p
    exact (cast_mem_plaquettesIn_map_iff e).2 hp
  · simp
  · simp
  · obtain ⟨x, μ, ν⟩ := p
    simp only [extend_one_cast, GField.toConfig_cast]
    rw [← actionTerm_cast e]
    simp

end SupportField

end WilsonLoop

end CoreLean
