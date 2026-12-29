module

public import CoreLean.WilsonLoop.Core.TopGaugeVertices
public import CoreLean.WilsonLoop.Core.TopFibreBounds

/-!
# The two coarse determinants of the top level

## Main statements

* `HasUniformBounds.comp` gives the product bound.
* `compressedProjection_first` and `compressedProjection_s₂` compute the two orders.
* `hasTopVertexBoundsAt_compressedProjection` gives the estimate of the projection.

## Implementation notes

The ghost is a product of two regular families. In the projection, the fixed transverse
projections annihilate the constant parts of the two outer factors. Thus the only second
vertices left are the two paths through the shifted propagator in
`S-eq:coarse-projection-term` (Supplement `S-prop:top-level` (d)).
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator Real LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

local notation "op" T:max => LinearMap.toContinuousLinearMap T
local notation "Mom" => EuclideanSpace ℝ (Fin 4)

namespace VertexSymbols

variable {E D D' V W : Type*} [NormedAddCommGroup E] [Fintype D] [Fintype D']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The product estimate used for the ghost in `S-prop:top-level` (d). -/
theorem HasUniformBounds.comp {D'' U : Type*} [Fintype D''] [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] {s : VertexSymbols E D V D' W}
    {t : VertexSymbols E D' W D'' U} {C B : ℝ}
    (ht : t.HasUniformBounds B) (hs : s.HasUniformBounds C) :
    (t.comp s).HasUniformBounds (4 * B * C) := by
  have hB := (norm_nonneg _).trans (ht.zero 0)
  have hC := (norm_nonneg _).trans (hs.zero 0)
  constructor
  · intro q
    exact (LinearMap.norm_toCLM_comp_le (ht.zero q) (hs.zero q)).trans (by nlinarith)
  · intro q p hp ν X
    simp only [comp_s₁, map_add]
    refine (norm_add_le_of_le
      (LinearMap.norm_toCLM_comp_le (ht.vertex q p hp ν X) (hs.zero q))
      (LinearMap.norm_toCLM_comp_le (ht.zero _) (hs.vertex q p hp ν X))).trans ?_
    linarith only [show 0 ≤ B * C * ‖X‖ by positivity]
  · intro q p hp μ X
    simp only [comp_s₁', map_add]
    refine (norm_add_le_of_le
      (LinearMap.norm_toCLM_comp_le (ht.vertex' q p hp μ X) (hs.zero q))
      (LinearMap.norm_toCLM_comp_le (ht.zero _) (hs.vertex' q p hp μ X))).trans ?_
    linarith only [show 0 ≤ B * C * ‖X‖ by positivity]
  · intro q p hp μ ν X
    simp only [comp_s₂, map_add]
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (LinearMap.norm_toCLM_comp_le (ht.vertex₂ q p hp μ ν X) (hs.zero q))
      (LinearMap.norm_toCLM_comp_le (ht.vertex' _ p hp μ X) (hs.vertex q p hp ν X)))
      (LinearMap.norm_toCLM_comp_le (ht.vertex _ p hp ν X) (hs.vertex' q p hp μ X)))
      (LinearMap.norm_toCLM_comp_le (ht.zero q) (hs.vertex₂ q p hp μ ν X))).trans_eq ?_
    ring

/-- Regular vertices give the top estimates since the weight is at least one. -/
theorem HasUniformBounds.hasTopVertexBoundsAt {s : VertexSymbols E D V D V} {C : ℝ}
    (h : s.HasUniformBounds C) (q : Mom) {p : Mom} (hp : 0 < momentumDist p) :
    s.HasTopVertexBoundsAt C q p where
  vertex := h.vertex q p hp
  vertex' := h.vertex' _ p hp
  vertex₂ μ ν X := (h.vertex₂ q p hp μ ν X).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right ((norm_nonneg _).trans (h.zero q)) (one_le_topVertexWeight q p))
    (sq_nonneg _))

variable (d : VertexSymbols E D V D' W) (t : VertexSymbols E D' W D V)
  (g : VertexSymbols E D V D V) (P : Mom → Module.End ℂ (D' → W))

/-- The transverse compression of `1 - D Γ⁻¹ Dᵀ`, completed by the identity on the
longitudinal fields, with the symbol at zero replaced by the identity. -/
def compressedProjection : VertexSymbols E D' W D' W :=
  (((const P).comp ((const 1 - d.comp (g.comp t)).comp (const P))) +
    const (1 - P)).withSymbolZero (fun _ ↦ 1)

variable {d t g P} {q p : Mom}

omit [Fintype D] [Fintype D'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem comp_left_zero {S : Module.End ℂ (D' → W)} {T : (D → V) →ₗ[ℂ] (D' → W)}
    (h : S ∘ₗ T = 0) (U : (D' → W) →ₗ[ℂ] (D → V)) : S ∘ₗ T ∘ₗ U = 0 := by
  rw [← LinearMap.comp_assoc, h, LinearMap.zero_comp]

omit [NormedAddCommGroup E] [Fintype D] [Fintype D']
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Both first vertices in the trace vanish by transversality
(`S-eq:coarse-projection-term`). -/
theorem compressedProjection_first (hl : P q ∘ₗ d.f₀ q = 0) (hr : t.f₀ q ∘ₗ P q = 0)
    (hl' : P (q + p) ∘ₗ d.f₀ (q + p) = 0) (hr' : t.f₀ (q + p) ∘ₗ P (q + p) = 0)
    (ν : Fin 4) (X : E) :
    (compressedProjection d t g P).s₁ q p ν X = 0 ∧
    (compressedProjection d t g P).s₁' (q + p) p ν X = 0 := by
  simp [compressedProjection, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc,
    hr, hr', comp_left_zero hl, comp_left_zero hl', LinearMap.comp_neg, LinearMap.neg_comp]

omit [NormedAddCommGroup E] [Fintype D] [Fintype D']
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Only first variations on both outer factors survive the transverse compression. -/
theorem compressedProjection_s₂ (hl : P q ∘ₗ d.f₀ q = 0) (hr : t.f₀ q ∘ₗ P q = 0)
    (μ ν : Fin 4) (X : E) :
    (compressedProjection d t g P).s₂ q p μ ν X =
      -(P q ∘ₗ d.s₁' (q + p) p μ X ∘ₗ g.f₀ (q + p) ∘ₗ t.s₁ q p ν X ∘ₗ P q +
        P q ∘ₗ d.s₁ (q - p) p ν X ∘ₗ g.f₀ (q - p) ∘ₗ t.s₁' q p μ X ∘ₗ P q) := by
  simp [compressedProjection, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc,
    hr, comp_left_zero hl, LinearMap.comp_neg, LinearMap.neg_comp]

/-- The first vertices vanish and the mixed second vertex has just one propagator
at either shifted momentum (`S-eq:coarse-projection-term`). -/
theorem hasTopVertexBoundsAt_compressedProjection {C B A H : ℝ}
    (hd : d.HasUniformBounds C) (ht : t.HasUniformBounds B)
    (hg : ∀ r, 0 < momentumDist r →
      ‖LinearMap.toContinuousLinearMap (g.f₀ r)‖ ≤ A * momentumDist r ^ (-2 : ℝ))
    (hP : ∀ r, 0 < momentumDist r → ‖LinearMap.toContinuousLinearMap (P r)‖ ≤ H)
    (hl : ∀ r, 0 < momentumDist r → P r ∘ₗ d.f₀ r = 0)
    (hr : ∀ r, 0 < momentumDist r → t.f₀ r ∘ₗ P r = 0)
    (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    (compressedProjection d t g P).HasTopVertexBoundsAt (H * C * A * B * H) q p := by
  have hq : 0 < momentumDist q := by simpa using hx.2 0 (by simp)
  have ha : 0 < momentumDist (q + p) := by simpa using hx.2 1 (by simp)
  have hb : 0 < momentumDist (q - p) := by
    simpa [sub_eq_add_neg] using hx.2 (-1) (by simp)
  have hn : 0 ≤ H * C * A * B * H := by
    have hH := (norm_nonneg _).trans (hP q hq)
    have hC := (norm_nonneg _).trans (hd.zero q)
    have hB := (norm_nonneg _).trans (ht.zero q)
    have hA := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg q hq))
      (Real.rpow_pos_of_pos hq _)
    positivity
  have first := compressedProjection_first (g := g) (hl q hq) (hr q hq) (hl _ ha) (hr _ ha)
  constructor
  · intro ν X
    rw [(first ν X).1, map_zero, norm_zero]
    exact mul_nonneg hn (norm_nonneg X)
  · intro μ X
    rw [(first μ X).2, map_zero, norm_zero]
    exact mul_nonneg hn (norm_nonneg X)
  · intro μ ν X
    rw [compressedProjection_s₂ (hl q hq) (hr q hq), map_neg, norm_neg, map_add]
    refine (norm_add_le_of_le
      (LinearMap.norm_toCLM_comp_le (hP q hq)
        (LinearMap.norm_toCLM_comp_le (hd.vertex' _ p hx.1 μ X)
          (LinearMap.norm_toCLM_comp_le (hg _ ha)
            (LinearMap.norm_toCLM_comp_le (ht.vertex q p hx.1 ν X) (hP q hq)))))
      (LinearMap.norm_toCLM_comp_le (hP q hq)
        (LinearMap.norm_toCLM_comp_le (hd.vertex _ p hx.1 ν X)
          (LinearMap.norm_toCLM_comp_le (hg _ hb)
            (LinearMap.norm_toCLM_comp_le (ht.vertex' q p hx.1 μ X) (hP q hq)))))).trans ?_
    unfold topVertexWeight
    linarith only [mul_nonneg hn (sq_nonneg ‖X‖)]

end VertexSymbols

end CoreLean.WilsonLoop
