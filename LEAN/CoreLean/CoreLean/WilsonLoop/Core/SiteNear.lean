module

public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The transformation of the third configuration against the radius of a site

The estimates of the links bound the deviation of the transformation of the third configuration from that of the argument by a small multiple of the radius `2^{-(n-l)}ρ_{0,l}` of the layer `l` of the site. At the anchors of a relic region the rotations of the old terms are
restricted to a smaller radius (Core, `eq:anchor-rotation`). The estimates do not reach it, and the transformation is changed near the anchors afterwards (`forSmall_anchoredFamily`).

## Main definitions

* `OperationFamily.layerRoom`: the radius of the rotations of the layer of a site.
* `OperationFamily.IsNearSite`: the condition `OperationFamily.IsNearArgument` with the radius of the site in place of the radius of the anchors.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- **The radius of the rotations of the layer** of the site `x` (Core, `eq:rotation-bound`): `θ_i2^{-(n-i)}` for the layer `i`. -/
def layerRoom (x : Site C.size) : ℝ :=
  S.Φ.c.rotationRadius (max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)) * 2⁻¹ ^ (S.n - max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x))

/-- **The transformation `t` of the third configuration at a site is close to that of the argument, in the radius of the site** (Core, `lem:argument-gauge`(ii), `lem:component-rotation`): outside the treated components `t u_𝐔` is close to `G` in the radius `2^{-(n-l)}ρ_{0,l}`, in the components
`t` is close to `G` in the radius of the rotations of the layer, and at the anchors of the relic regions `t` is close to `1` in the radius `2^{-(n-l)}ρ_{0,l}`. -/
structure IsNearSite (κ : ℝ) (z : ℂ) (x : Site C.size) (t : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  outer : x ∉ S.ξ.region → G.NearGroup (t * S.argGauge z x) (κ * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)))
  inner : x ∈ S.ξ.region → G.NearGroup t (κ * S.layerRoom x)
  anchor : ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound t (κ * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)))

end OperationFamily

end CoreLean.WilsonLoop

end
