module

public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# Differences of actions of two fields with the same data of layer zero — `def:label`

A minimal configuration on a support `W` is continued off `W` by its prescribed data of layer zero
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the convention after `def:successive-sequences`:
"in the action we retain the prescribed data of layer zero off this support").  A plaquette which
leaves `W` has no corner in `Ω₁`, by the collar of the support, so that all its bonds are bonds of
the layer `0`.  Where the data of two such fields agree on the layer `0`, the plaquettes off `W`
cancel in the difference of their actions.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.HasCollar.notMem_Ω_one_of_mem_plaqCorners`: a plaquette with a
  corner outside a set with the collar has no corner in `Ω₁`.
* `CoreLean.WilsonLoop.plaquetteAction_sub_eq_of_eq_off`: plaquettes on which two fields agree
  cancel in the difference of the actions.
* `CoreLean.WilsonLoop.DomainSeq.HasCollar.plaquetteAction_sub_eq`: two fields which agree at the
  bonds of `X` with no end in `Ω₁` have the difference of the actions of the plaquettes in `W`.

## References

* Core, `def:label`, `def:support`(ii), `def:successive-sequences` and the convention after it.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A plaquette which leaves a set with the collar has no corner in `Ω₁`** (Core,
`def:support`(ii)): its corners are within the distance `1`, and the set contains the sites within
`2L` of `Ω₁`. -/
theorem DomainSeq.HasCollar.notMem_Ω_one_of_mem_plaqCorners {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} (hW : D.HasCollar W)
    {x z y : Site S.size} {μ ν : Fin 4} (hμν : μ ≠ ν) (hz : z ∈ plaqCorners x μ ν) (hzW : z ∉ W)
    (hy : y ∈ plaqCorners x μ ν) : y ∉ D.Ω 1 := fun h ↦
  hzW (hW z y h ((dinf_le_one_of_mem_plaqCorners hμν hz hy).trans (Nat.mul_pos two_pos S.L_pos)))

/-- **Plaquettes on which two fields agree cancel in the difference of their actions**: if the
fields agree on the bonds of every plaquette with `ζ ≠ 0` which does not have the property `q`, the
difference of the actions is that of the plaquettes with `q`. -/
theorem plaquetteAction_sub_eq_of_eq_off {N m : ℕ} [NeZero m]
    {ζ : Site m × Fin 4 × Fin 4 → ℝ} {q : Site m × Fin 4 × Fin 4 → Prop} [DecidablePred q]
    {U U' : Config N m}
    (h : ∀ p, p.2.1 < p.2.2 → ζ p ≠ 0 → ¬q p → EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) U U') :
    plaquetteAction ζ U - plaquetteAction ζ U' =
      plaquetteAction (fun p ↦ if q p then ζ p else 0) U -
        plaquetteAction (fun p ↦ if q p then ζ p else 0) U' := by
  simp only [plaquetteAction, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hμν : μ < ν
  swap
  · rw [ite_eq_right hμν, ite_eq_right hμν, ite_eq_right hμν, ite_eq_right hμν]
  rw [ite_eq_left hμν, ite_eq_left hμν, ite_eq_left hμν, ite_eq_left hμν]
  by_cases hq : q (x, μ, ν)
  · rw [ite_eq_left hq]
  rw [ite_eq_right hq, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero]
  by_cases hζ : ζ (x, μ, ν) = 0
  · rw [hζ, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero]
  · rw [actionTerm, actionTerm, plaq_congr_of_bondsIn (h _ hμν hζ hq) subset_rfl, sub_self]

/-- **The plaquettes off the support cancel** (Core, the convention after
`def:successive-sequences`): let `W` have the collar of `Ω₁`, let the plaquettes with `ζ ≠ 0` lie in
`X`, and let two fields agree at the bonds of `X` with no end in `Ω₁`.  Then the difference of their
actions is that of the plaquettes in `W`. -/
theorem DomainSeq.HasCollar.plaquetteAction_sub_eq {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} {D : DomainSeq S e he R} {W X : Finset (Site S.size)} (hW : D.HasCollar W)
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p, p.2.1 < p.2.2 → ζ p ≠ 0 → plaqCorners p.1 p.2.1 p.2.2 ⊆ X) {U U' : Config N S.size}
    (h : ∀ b ∈ bondsIn X, b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 → U b.1 b.2 = U' b.1 b.2) :
    plaquetteAction ζ U - plaquetteAction ζ U' =
      plaquetteAction (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ W then ζ p else 0) U -
        plaquetteAction (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ W then ζ p else 0) U' := by
  refine plaquetteAction_sub_eq_of_eq_off fun p hlt hp hpW ↦ ?_
  obtain ⟨z, hz, hzW⟩ := not_subset.1 hpW
  intro b hb
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
  exact h b (bondsIn_mono (hζ p hlt hp) hb) (hW.notMem_Ω_one_of_mem_plaqCorners hlt.ne hz hzW h₀)
    (hW.notMem_Ω_one_of_mem_plaqCorners hlt.ne hz hzW h₁)

/-- The action of the plaquettes in `X` is that of the plaquettes in a part `Y`, if the weight
vanishes at the others. -/
theorem plaquetteActionOn_eq_of_subset {N m : ℕ} [NeZero m] {X Y : Finset (Site m)} (hYX : Y ⊆ X)
    {ζ : Site m × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p ∈ plaquettesIn X, p ∉ plaquettesIn Y → ζ p = 0) (U : Config N m) :
    plaquetteActionOn X ζ U = plaquetteActionOn Y ζ U :=
  (sum_subset (plaquettesIn_mono hYX) fun p hp hpY ↦ by
    rw [hζ p hp hpY, Complex.ofReal_zero, zero_mul]).symm

/-- **The plaquettes off the support cancel**, for the action of the plaquettes in `X` (Core, the
convention after `def:successive-sequences`): let `W` have the collar of `Ω₁`, and let two
configurations agree at the bonds of `X` with no end in `Ω₁`.  Then the difference of their actions
is that of the plaquettes in `X ∩ W`. -/
theorem DomainSeq.HasCollar.plaquetteActionOn_sub_eq {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} {D : DomainSeq S e he R} {W X : Finset (Site S.size)} (hW : D.HasCollar W)
    (ζ : Site S.size × Fin 4 × Fin 4 → ℝ) {U U' : Config N S.size}
    (h : ∀ b ∈ bondsIn X, b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 → U b.1 b.2 = U' b.1 b.2) :
    plaquetteActionOn X ζ U - plaquetteActionOn X ζ U' =
      plaquetteActionOn (X ∩ W) ζ U - plaquetteActionOn (X ∩ W) ζ U' := by
  simp only [plaquetteActionOn, ← sum_sub_distrib]
  refine (sum_subset (plaquettesIn_mono inter_subset_left) fun p hp hpW ↦ ?_).symm
  obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
  obtain ⟨z, hz, hzW⟩ := not_subset.1 fun hpW' ↦
    hpW (mem_plaquettesIn.2 ⟨hlt, subset_inter hpX hpW'⟩)
  rw [actionTerm, actionTerm, plaq_congr_of_bondsIn (fun b hb ↦ ?_) subset_rfl, sub_self]
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
  exact h b (bondsIn_mono hpX hb) (hW.notMem_Ω_one_of_mem_plaqCorners hlt.ne hz hzW h₀)
    (hW.notMem_Ω_one_of_mem_plaqCorners hlt.ne hz hzW h₁)

end CoreLean.WilsonLoop

end

end
