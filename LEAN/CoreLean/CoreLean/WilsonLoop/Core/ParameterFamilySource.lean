module

public import CoreLean.LAZGeom
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields

/-!
# The operator `G̃(s)` reads a source only through its current

The operator `G̃(s)` of the parameters acts on the sources `𝔰 = (K, ψ, p)` in divergence form.  By
Core `prop:parameter-field`(i) its terms depend on `𝔰` through the current `f_𝔰 = D^*K + Dψ + p`
only.  This file makes this a property of the families of a sequence of domains.  With it the source
term `G̃(s)𝔧` of a `1`-form `𝔧` can be computed from any forms of `𝔧`, and it has the decay of
`prop:parameter-field`(viii) in the block norms of these forms.

## Main definitions

* `ParameterFamilies.ReadsCurrent`: the terms of `G̃` read the current of a source only.

## Main statements

* `ParameterFamilies.ReadsCurrent.force_eq`: `G̃(s)𝔧 = G̃(s)𝔰` if `𝔧 = f_𝔰` at the interior bonds of
  `Y(σ)`.
* `ParameterFamilies.ReadsCurrent.yNorm_force_le`: the first bound of
  `eq:parameter-source-operators` for `G̃(s)𝔧`.

## Implementation notes

* **The property is not a field of `ParameterFamilies`**, as `ParameterFamilies.IsPairFunction` is
  not one, and it is not contained in the latter: `IsPairFunction` compares two *quadruples* at
  which the terms are formed, and says nothing about the *argument* of the terms of `G̃`.  The
  families which are constructed from the walks have both
  (`exists_localisationWalkConstants_suppliesFamiliesWith_readsCurrent`).

## References

* Core `prop:parameter-field`(i), (viii), `eq:parameter-source-operators`, `lem:local-units`(iii),
  `lem:second-operator-walks`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge
  WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- **The terms of `G̃` read a source in divergence form through its current only** (Core
`prop:parameter-field`(i): "these terms depend on `𝔰` through `f_𝔰` only"): they are the terms of a
family on the `1`-forms, applied to `f_𝔰 = D^*K + Dψ + p`, which read a `1`-form on the bonds at the
last cube of the walk only. -/
structure ReadsCurrent (E : ParameterFamilies T hG m n κ) : Prop where
  /-- The block size of the walks is at least `L³`, so that the bonds at the last cube of a walk are
  interior bonds of `Y(σ)`. -/
  three_le : 3 ≤ T.mM
  /-- The last cube of every walk has the radius `0`. -/
  last_radius : ∀ i, (E.ωT i).last.2 = 0
  /-- The terms factor through the current, and read it at the last cube only. -/
  factor : ∃ K' : E.IT → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ]
      Form1 N (SequenceAverages.N0 T),
    (∀ i Φ, E.KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
    ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 T))),
      (∀ μ x, x ∈ enl (E.ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
        (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)}
  {𝔰 : Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
    Form1 N (SequenceAverages.N0 T)}

/-- **The source term `G̃(s)𝔧` is `G̃(s)𝔰` for all forms `𝔰` of `𝔧`** (Core
`prop:parameter-field`(i)): if `𝔧 = D^*K + Dψ + p` at the interior bonds of `Y(σ)`, for the
configuration of the quadruple. -/
theorem ReadsCurrent.force_eq (hE : E.ReadsCurrent) (h : E.IsDefinedAt Yc σ s Φ)
    (hj : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x → 𝔧 μ x = fSource Φ.U 𝔰 μ x) :
    (E.force Yc σ s Φ 𝔧).val = opParam m n Yc E.ωT E.KT (extendParam σ fun c ↦ s c) Φ 𝔰 := by
  obtain ⟨K', hfac, habs⟩ := hE.factor
  rw [force, h.green_apply, ← opParam_compress hG hE.three_le hfac habs hE.last_radius
    h.walk_subset Φ 𝔰]
  refine congrArg (fun g ↦ opParam m n Yc E.ωT E.KT _ Φ (0, 0, g)) ?_
  funext μ x
  change (bondsOf _ μ).indicator (fun y ↦ piProj hG (𝔧 μ y)) x =
    (bondsOf _ μ).indicator (fun y ↦ piProj hG (fSource Φ.U 𝔰 μ y)) x
  by_cases hx : x ∈ bondsOf (T.ef ⁻¹' ZSigma E.hD m n Yc σ) μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      hj μ x (Z_bond_interior hE.three_le subset_rfl hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **The source term of a source which is supported on a set** (Core `prop:parameter-field`(viii),
the first bound of `eq:parameter-source-operators`): if `𝔧` has the forms `𝔰` at the interior bonds
of `Y(σ)`, which vanish outside `S`, and whose block norms are at most `γ'` in the units of the
blocks, then `‖G̃(s)𝔧‖_{y,β} ≤ C₁₉ e^{16κ} γ' e^{-δ₅d}` at a point `y` at a distance of at least `d`
from `S`, with `δ₅ = θ/2`. -/
theorem ReadsCurrent.yNorm_force_le (hE : E.ReadsCurrent) (h : E.IsDefinedAt Yc σ s Φ)
    (hj : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x → 𝔧 μ x = fSource Φ.U 𝔰 μ x)
    {S : Set (Site (SequenceAverages.N0 T))} {γ' : ℝ} (hγ' : 0 ≤ γ')
    (hS : ∀ x ∉ S, (∀ μ ν, 𝔰.1 μ ν x = 0) ∧ 𝔰.2.1 x = 0 ∧ ∀ μ, 𝔰.2.2 μ x = 0)
    (h𝔰 : ∀ y, (a0 T * aB T y) ^ 3 * (divKind (N := N) (S := T) E.β).blk Φ.U 𝔰 y ≤ γ')
    (y : Bp T) {d : ℝ} (hd₀ : 0 ≤ d) (hd : ∀ x ∈ S, d ≤ T.dF y.1 x) :
    yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y ≤
      E.C₁₉ * Real.exp (16 * κ) * γ' * Real.exp (-(E.θ / 2 * d)) := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  rw [hE.force_eq h hj]
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.2.1.1 𝔰 S γ' hγ' hS h𝔰 y d hd₀ hd

end CoreLean.WilsonLoop.ParameterFamilies
