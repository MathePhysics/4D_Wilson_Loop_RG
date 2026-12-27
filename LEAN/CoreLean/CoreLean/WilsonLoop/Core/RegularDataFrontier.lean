module

public import CoreLean.WilsonLoop.Core.RegularDataClosed

/-!
# The frontier of the set of parameters with regular data

The regularity of data on `W` with a constant `ε₁` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:regular-data`, `def:support`(ii); `CoreLean.WilsonLoop.IsRegularData`) is a finite conjunction
of bounds `|V(∂p') - 1| ≤ ε₁` on the plaquettes `p'` of the layers.  Along a family of data `d x`
whose data on the plaquettes of some layers are continuous in `x` and on the others do not depend on
`x`, the membership in the set of the parameters with regular data can change only where one of the
continuous deviations equals `ε₁`: off these level sets each bound is strict or fails strictly, and
does so near the parameter.  So the frontier of the set lies in the union of the level sets
`|V(∂p') - 1| = ε₁` of the moving layers.  The closed counterpart is
`isClosed_setOf_isRegularData`.

## Main statements

* `CoreLean.WilsonLoop.eventually_isRegularData_iff`: off the level sets, the regularity is the same
  near a parameter.
* `CoreLean.WilsonLoop.frontier_setOf_isRegularData_subset`: the frontier lies in the level sets.

## References

* Core, `def:regular-data`, `def:support`(ii), the proof of `thm:step-identity` (the set `𝒲`).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The parameters at which the regularity of data changes** (Core, `def:regular-data`), along a
family of data `d x` and for a set `J` of the layers: those at which the deviation of a plaquette of
the data of a layer of `J`, with its corners in `W`, equals the constant `ε₁`. -/
def regularDataLevelSet (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) {X : Type*} (d : X → Data G S) (J : Set ℕ) (ε₁ : ℝ) : Set X :=
  {x | ∃ j ∈ J, ∃ hj : j ≤ S.k, ∃ p ∈ D.layerPlaquettes j hj,
    DomainSeq.plaqCornerSites j hj p ⊆ W ∧ (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) = ε₁}

variable {X : Type*} [TopologicalSpace X] {d : X → Data G S} {J : Set ℕ}

/-- **Off the level sets the regularity of data is the same near a parameter** (Core,
`def:regular-data`): along a family of data whose data on the plaquettes of the layers of `J` are
continuous at `x₀`, and on the plaquettes of the other layers do not depend on the parameter, the
data `d x` near `x₀` are regular with the constant `ε₁` exactly when `d x₀` are, if no deviation of
a plaquette of a layer of `J` equals `ε₁` at `x₀` (`regularDataLevelSet`).  Each such deviation is
then below `ε₁` or above it near `x₀`. -/
theorem eventually_isRegularData_iff {x₀ : X}
    (hc : ∀ j ∈ J, ∀ hj : j ≤ S.k, (D.layerPlaquettes j hj).Nonempty →
      ContinuousAt (fun x ↦ dataPlaqField hr D (d x) j hj) x₀)
    (hconst : ∀ j ∉ J, ∀ hj : j ≤ S.k, (D.layerPlaquettes j hj).Nonempty →
      ∀ x, dataPlaqField hr D (d x) j hj = dataPlaqField hr D (d x₀) j hj)
    {ε₁ : ℝ} (h₀ : x₀ ∉ regularDataLevelSet hr D W d J ε₁) :
    ∀ᶠ x in 𝓝 x₀, (IsRegularData hr D W (d x) ε₁ ↔ IsRegularData hr D W (d x₀) ε₁) := by
  have h : ∀ j ∈ Finset.range (S.k + 1), ∀ᶠ x in 𝓝 x₀, ∀ hj : j ≤ S.k,
      ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
        ((plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε₁ ↔
          (plaqDev (dataPlaqField hr D (d x₀) j hj) p : ℝ) ≤ ε₁) := by
    intro j hj'
    have hj : j ≤ S.k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
    rcases (D.layerPlaquettes j hj).eq_empty_or_nonempty with he | hne
    · exact .of_forall fun _ _ p hp ↦ absurd hp (he ▸ Finset.notMem_empty p)
    by_cases hJ : j ∈ J
    · have hp : ∀ p ∈ D.layerPlaquettes j hj, ∀ᶠ x in 𝓝 x₀,
          DomainSeq.plaqCornerSites j hj p ⊆ W →
            ((plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε₁ ↔
              (plaqDev (dataPlaqField hr D (d x₀) j hj) p : ℝ) ≤ ε₁) := by
        intro p hp
        by_cases hW : DomainSeq.plaqCornerSites j hj p ⊆ W
        · have hf : ContinuousAt (fun x ↦ (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ)) x₀ :=
            NNReal.continuous_coe.continuousAt.comp
              ((continuous_plaqDev p).continuousAt.comp (hc j hJ hj hne))
          have hne' : (plaqDev (dataPlaqField hr D (d x₀) j hj) p : ℝ) ≠ ε₁ :=
            fun heq ↦ h₀ ⟨j, hJ, hj, p, hp, hW, heq⟩
          rcases hne'.lt_or_gt with hlt | hgt
          · exact (hf.eventually (gt_mem_nhds hlt)).mono fun _ hx _ ↦ iff_of_true hx.le hlt.le
          · exact (hf.eventually (lt_mem_nhds hgt)).mono fun _ hx _ ↦
              iff_of_false hx.not_ge hgt.not_ge
        · exact .of_forall fun _ hW' ↦ absurd hW' hW
      exact ((Filter.eventually_all_finset _).2 hp).mono fun _ hx hj' p hp hW ↦ hx p hp hW
    · exact .of_forall fun x hj' p _ _ ↦ by rw [hconst j hJ hj' hne x]
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  exact forall₂_congr fun j hj ↦ forall₂_congr fun p hp ↦ forall_congr' fun hW ↦
    hx j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hj p hp hW

/-- **The frontier of the set of the parameters with regular data lies in the level sets** (Core,
`def:regular-data`; the proof of `thm:step-identity`, the set `𝒲`): along a family of data whose
data on the plaquettes of the layers of `J` are continuous, and on the plaquettes of the other
layers do not depend on the parameter, a parameter on the frontier of the set at which the data are
regular with the constant `ε₁` has a plaquette of a layer of `J`, with its corners in `W`, whose
deviation equals `ε₁` (`eventually_isRegularData_iff`). -/
theorem frontier_setOf_isRegularData_subset
    (hc : ∀ j ∈ J, ∀ hj : j ≤ S.k, (D.layerPlaquettes j hj).Nonempty →
      Continuous fun x ↦ dataPlaqField hr D (d x) j hj)
    (hconst : ∀ j ∉ J, ∀ hj : j ≤ S.k, (D.layerPlaquettes j hj).Nonempty →
      ∀ x y, dataPlaqField hr D (d x) j hj = dataPlaqField hr D (d y) j hj) (ε₁ : ℝ) :
    frontier {x | IsRegularData hr D W (d x) ε₁} ⊆ regularDataLevelSet hr D W d J ε₁ := by
  intro x₀ hx₀
  by_contra h₀
  have h := eventually_isRegularData_iff (fun j hJ hj hne ↦ (hc j hJ hj hne).continuousAt)
    (fun j hJ hj hne x ↦ hconst j hJ hj hne x x₀) h₀
  by_cases hreg : IsRegularData hr D W (d x₀) ε₁
  · exact hx₀.2 (mem_interior_iff_mem_nhds.2 (h.mono fun _ hx ↦ hx.2 hreg))
  · exact (mem_closure_iff_frequently.1 hx₀.1).and_eventually h |>.exists.elim
      fun _ hx ↦ hreg (hx.2.1 hx.1)

end WilsonLoop

end CoreLean
