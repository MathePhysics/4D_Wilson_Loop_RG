module

public import CoreLean.WilsonLoop.Core.TopVertexBounds
public import CoreLean.WilsonLoop.Core.TorusSymbolBounds
public import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# From finite-volume vertex bounds to the top-level symbol

## Main definitions

* `HasTopFibreProductBoundAlong` bounds the product of the propagator and vertex constants.
* `HasTopFibreVertexBoundsAlong` gives the bounds `S-eq:top-vertices` in finite volume.
* `HasTopFibrePropagatorBoundAlong` bounds the inverse on an internal line.
* `HasTopFibreBoundsAlong` gives the finite-volume estimates in `S-prop:top-level`
  (b)–(d) for the four blocks of a determinant. It only tests labels with `2q ≠ 0`.

## Main statements

* `IsVertexFamilyAlong.hasTopVertexBoundsAt` gives `S-eq:top-vertices` on the regular set.
* `IsVertexFamilyAlong.norm_oneLoopSymbol_le` gives `S-eq:top-integral` there.

## Implementation notes

We use the same fundamental chart and real form as `HasVertexSymbolsAlong`. The return
vertex is read on the shifted fibre. The constants survive taking limits, including at
momenta of order two. No common threshold in the amplitude or in the level is needed.

## References

Supplement `S-lem:top-taylor` (iii), `S-prop:top-level` (b)–(e), `S-eq:top-vertices`,
`S-eq:top-integral`.
-/

@[expose] public section

open Filter Function Representation
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop

section Weights

variable {ι α : Type*} [Fintype ι] (l : Filter α) (K : α → ℕ)

/-- The weight of the second vertex in `S-eq:top-vertices` is a symbol of its grid values. -/
theorem isTorusSymbolAlong_topVertexWeight :
    IsTorusSymbolAlong (ι := ι) l K {-1, 0, 1}
      (fun _ q' q ↦ topVertexWeight (torusMomentum q') (torusMomentum q)) topVertexWeight := by
  have h (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)) :=
    isTorusSymbolAlong_rpow_momentumDist_add_zsmul (ι := ι) l K hk (-2)
  have h₁ := IsTorusSymbolAlong.const (ι := ι) (l := l) (K := K) {-1, 0, 1} (1 : ℝ)
  unfold topVertexWeight
  simpa only [one_smul, neg_smul, sub_eq_add_neg] using
    (h₁.add (h 1 (by simp))).add (h (-1) (by simp))

end Weights

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)]

variable (l : Filter α) in
/-- **The bounds `S-eq:top-vertices` on the fibres of the vertices of a family** (Supplement
`S-prop:top-level` (c)), on the labels with `2q ≠ 0` and the fibres off `ℤq`, with a constant which
does not depend on the label.  The vertices are complex linear in the wave, so the two modes `±q` of
a real wave are separate from the start; the restriction `2q ≠ 0` is that of
`S-lem:top-taylor` (iii) and `S-prop:top-level`. -/
structure HasTopFibreVertexBoundsAlong
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (C : ℝ) : Prop where
  /-- The first vertex at the positive frequency. -/
  vertex (ν : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex (e a) (e a) (A a q) X (planeWaveField q (Pi.single ν 1))))‖ ≤ C * ‖X‖
  /-- The first vertex at the negative frequency. -/
  vertex' (μ : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex (e a) (e a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))))‖ ≤
        C * ‖X‖
  /-- The mixed second vertex, with the weight of `S-eq:top-vertices`. -/
  vertex₂ (μ ν : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex₂ (e a) (e a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))
          (planeWaveField q (Pi.single ν 1))))‖ ≤
        C * topVertexWeight (torusMomentum q') (torusMomentum q) * ‖X‖ ^ 2

variable (l : Filter α) in
/-- **The bound of the propagator** (Supplement `S-prop:top-level` (c), (d)): on the labels with
`2q ≠ 0` and the fibres off `ℤq`, the inverse at the zero field is at most `B d(q')⁻²`. -/
def HasTopFibrePropagatorBoundAlong
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (B : ℝ) : Prop :=
  ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
    ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
      ((e a).extend (Ring.inverse (A a q 0) : V a →L[ℝ] V a)))‖ ≤
      B * momentumDist (torusMomentum q') ^ (-2 : ℝ)

variable (l : Filter α) in
/-- The finite-volume estimates of `S-prop:top-level` (b)–(d) before passing to symbols: those of
the vertices (`HasTopFibreVertexBoundsAlong`) and that of the propagator
(`HasTopFibrePropagatorBoundAlong`). All norms are per cell.
The propagator constant `B` and the vertex constant `C` transform inversely under a change of
units. -/
structure HasTopFibreBoundsAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (B C : ℝ) : Prop
    extends HasTopFibreVertexBoundsAlong l c e A C where
  /-- The inverse on an internal line. -/
  propagator : HasTopFibrePropagatorBoundAlong l c e A B

variable (l : Filter α) in
/-- The product of the two constants controls a determinant in `S-eq:top-integral`.
In fine-lattice units the transverse form and the ghost both scale as `L^(-2j)` and their
inverses as `L^(2j)` (`Core/LevelOperators.lean`). The completion by the identity on the
longitudinal fields has no vertices. Its inverse has norm at most one, covered by
`B d(q')⁻²` since the momentum distance is bounded. Only the product of the propagator
and vertex constants must be uniform in the level. -/
def HasTopFibreProductBoundAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (R : ℝ) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ B * C ≤ R ∧ HasTopFibreBoundsAlong l c e A B C

private theorem momentumDist_pos_of_mem_torusSymbolRegularSet
    {q p : EuclideanSpace ℝ (Fin 4)}
    (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    0 < momentumDist q ∧ 0 < momentumDist (q + p) :=
  ⟨by simpa using hx.2 0 (by simp), by simpa using hx.2 1 (by simp)⟩

namespace IsVertexFamilyAlong

variable [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {l : Filter α} [l.NeBot] {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {σ : VertexSymbols E D V' D V'} {B C R : ℝ}

/-- The bounds `S-eq:top-vertices` for the symbols, with the same constant as for finite
volume. The first vertices require only the two lines `q` and `q + p` to be regular. -/
theorem hasTopVertexBoundsAt (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasTopFibreBoundsAlong l c e A B C)
    {q p : EuclideanSpace ℝ (Fin 4)} (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    σ.HasTopVertexBoundsAt C q p := by
  have hc : Continuous (fun T : Module.End ℂ (D → V') ↦ LinearMap.toContinuousLinearMap T) :=
    continuous_id.toContinuousLinearMap
  have hk : (2 : ℤ) ≠ 0 := by norm_num
  obtain ⟨hq, hp⟩ := momentumDist_pos_of_mem_torusSymbolRegularSet hx
  constructor
  · intro ν X
    exact ((h.hasVertexSymbols.vertex ν X).map hc).norm_le_of_eventually_zsmul_ne_zero
      (IsTorusSymbolAlong.const _ (C * ‖X‖)) hK hk (hb.vertex ν X) (q := q) (p := p)
      (torusSymbolRegularSet_anti (by simp) hx)
  · intro μ X
    exact ((h.hasVertexSymbols.vertex' μ X).map hc).norm_le_of_eventually_zsmul_ne_zero
      (IsTorusSymbolAlong.const _ (C * ‖X‖)) hK hk (hb.vertex' μ X) (q := q + p) (p := p)
      ⟨hx.1, by simp [hq, hp]⟩
  · intro μ ν X
    have hw := (isTorusSymbolAlong_topVertexWeight (ι := Fin 4) l K).map
      (φ := fun w ↦ C * w * ‖X‖ ^ 2) (by fun_prop)
    exact ((h.hasVertexSymbols.vertex₂ μ ν X).map hc).norm_le_of_eventually_zsmul_ne_zero
      hw hK hk (hb.vertex₂ μ ν X) hx

variable [∀ a, FiniteDimensional ℝ (V a)]

/-- At nonzero internal momentum the inverse symbol has a pole of degree at most two
by the corresponding estimate on the tori (`S-prop:top-level` (b)–(d)). -/
theorem norm_ringInverse_f₀_le (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasTopFibreBoundsAlong l c e A B C)
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ q, 0 < momentumDist q → IsUnit (σ.f₀ q))
    {q : EuclideanSpace ℝ (Fin 4)} (hq : 0 < momentumDist q) :
    ‖LinearMap.toContinuousLinearMap (Ring.inverse (σ.f₀ q))‖ ≤ B * momentumDist q ^ (-2 : ℝ) := by
  have hc : Continuous (fun T : Module.End ℂ (D → V') ↦ LinearMap.toContinuousLinearMap T) :=
    continuous_id.toContinuousLinearMap
  have hw := (isTorusSymbolAlong_rpow_momentumDist_add_zsmul (ι := Fin 4) l K
    (S := {0}) (k := 0) (by simp) (-2)).map (φ := fun w ↦ B * w) (by fun_prop)
  simp only [zero_smul, add_zero] at hw
  have hi := (h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hU hs).map hc
  exact hi.norm_le_of_eventually_zsmul_ne_zero hw hK (by norm_num : (2 : ℤ) ≠ 0)
    hb.propagator (q := q) (p := q) ⟨hq, by simpa using hq⟩

/-- The bound `S-eq:top-integral` for the symbol of a determinant, uniformly in the
volume and at all regular pairs. Only the dimension of the cell enters the prefactor. -/
theorem norm_oneLoopSymbol_le [FiniteDimensional ℝ E] (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasTopFibreProductBoundAlong l c e A R)
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ q, 0 < momentumDist q → IsUnit (σ.f₀ q))
    {q p : EuclideanSpace ℝ (Fin 4)} (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    ‖oneLoopSymbol (fun r ↦ Ring.inverse (σ.f₀ r)) σ.s₁ σ.s₁' σ.s₂ q p‖ ≤
      4 * Module.finrank ℂ (D → V') * (R + R ^ 2) * topIntegralWeight q p := by
  obtain ⟨B, C, hB, hC, hBC, hb⟩ := hb
  obtain ⟨hq, hp⟩ := momentumDist_pos_of_mem_torusSymbolRegularSet hx
  have h₀ := h.norm_ringInverse_f₀_le hK hb hU hs hq
  have h₀' := h.norm_ringInverse_f₀_le hK hb hU hs hp
  refine ((h.hasTopVertexBoundsAt hK hb hx).norm_oneLoopSymbol_le
    (s₀ := fun r ↦ Ring.inverse (σ.f₀ r)) hC h₀ h₀').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add hBC (pow_le_pow_left₀ (mul_nonneg hB hC) hBC 2)) (by positivity))
    (topIntegralWeight_nonneg q p)

end IsVertexFamilyAlong

end CoreLean.WilsonLoop
