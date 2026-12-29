module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Covariance of the infinite-volume integrals from the tori

A symmetry of the lattice `ℤ^d` acts on the momenta by a linear isometry `L` which maps the
momenta `(2π/N) ℤ^d` of each torus to themselves, and the second-order coefficients of a
symmetric functional on the tori, the sums `Π^N(p) = N^{-d} Σ_{p' ∉ ℤp} 𝓜(p', p)`, are covariant
under it: `Π'^N(L p) = Φ_p(Π^N(p))`.  The one-loop integrand itself need not be covariant
pointwise in the internal momentum `p'`: the covariance of the sums may come from a cancellation
between `p'` and its translates by `p`, which survives the sum over the momenta off `ℤp` only.
This file passes such a covariance to the limits `∫_{[-π, π]^d} 𝓜(p', p) dp' / (2π)^d`
(Supplement `S-lem:infinite-volume`): they are the limits of the sums at the momenta of the tori,
continuous in `p ≢ 0`, and these momenta are dense.

## Main statements

* `infiniteVolumeIntegral_comp_eq_of_eventually_finiteVolumeSum`: if `Π'^N(L p) = Φ(p, Π^N(p))`
  on the tori of large side at every momentum `p ≢ 0` of a torus, with `L` continuous, mapping
  the momenta of each torus to themselves and the momenta `≢ 0` to momenta `≢ 0`, and `Φ`
  continuous, then `∫ 𝓜'(·, L p) = Φ(p, ∫ 𝓜(·, p))` for every `p ≢ 0`.
* `SignedPerm.linearIsometryEquiv_mem_cubicLattice_iff`, `momentumDist_signedPerm`: the signed
  permutations of the axes preserve the lattices `2a ℤ^ι`, among them the momenta of the tori,
  and the distance `d`.
* `finiteVolumeSum_add_of_mem_cubicLattice`: the sums on the tori are periodic modulo `2π ℤ^ι`
  for an integrand periodic in the external momentum.

## Implementation notes

The map `L` acts on the momenta and need not be linear; `Φ(p, ·)` acts on the values, as the
conjugation `A ↦ ρ(R, p) A ρ(R, p)^*` by the representation of a signed permutation `R` at `p` in
the base phases (`basePhaseSignedPerm`, the user of this file).  The hypothesis on the tori is
asked along `torusSides {p}` only, the filter of the limit `tendsto_finiteVolumeSum`.

## References

* Supplement `S-lem:infinite-volume` (the limit, the continuity, and the consequence for the
  identities which hold at the momenta of all the tori); the proof of
  `S-lem:second-order-vanishing` and the remark after `S-lem:angular-coefficient` (the covariance
  of the symbols under the signed permutations `R`).
-/

@[expose] public section

open Set Filter Topology Metric EuclideanSpace Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-! ### The lattices and the distance `d` under the symmetries -/

section Lattice

/-- **The signed permutations preserve the lattices `2a ℤ^ι`**: `R x ∈ 2a ℤ^ι ↔ x ∈ 2a ℤ^ι`.
With `a = π / N` these are the momenta of the torus of side `N` (`torusMomenta`). -/
@[simp]
theorem _root_.SignedPerm.linearIsometryEquiv_mem_cubicLattice_iff (R : SignedPerm ι) {a : ℝ}
    {x : EuclideanSpace ℝ ι} :
    R.linearIsometryEquiv 2 ℝ ℝ x ∈ cubicLattice ι a ↔ x ∈ cubicLattice ι a := by
  change (∀ j, _ ∈ AddSubgroup.zmultiples (2 * a)) ↔ ∀ i, _ ∈ AddSubgroup.zmultiples (2 * a)
  rw [← R.perm.forall_congr_right]
  refine forall_congr' fun i ↦ ?_
  rcases Int.units_eq_one_or (R.sign i) with h | h <;>
    simp [SignedPerm.linearIsometryEquiv_apply_perm, h]

/-- **The signed permutations preserve the distance `d` to `2π ℤ^ι`**: `d(R x) = d(x)`. -/
@[simp]
theorem momentumDist_signedPerm (R : SignedPerm ι) (x : EuclideanSpace ℝ ι) :
    momentumDist (R.linearIsometryEquiv 2 ℝ ℝ x) = momentumDist x :=
  momentumDist_map_of_mem_cubicLattice_iff (R.linearIsometryEquiv 2 ℝ ℝ).toIsometryEquiv
    (fun _ ↦ R.linearIsometryEquiv_mem_cubicLattice_iff) x

end Lattice

/-! ### The periodicity of the sums on the tori -/

section Periodic

omit [Fintype ι] in
/-- **The multiples `ℤp + 2π ℤ^ι` depend on `p` modulo `2π ℤ^ι` only.** -/
theorem momentumMultiples_add_of_mem_cubicLattice (p : EuclideanSpace ℝ ι)
    {ℓ : EuclideanSpace ℝ ι} (hℓ : ℓ ∈ cubicLattice ι π) :
    momentumMultiples (p + ℓ) = momentumMultiples p := by
  have key (p ℓ : EuclideanSpace ℝ ι) (hℓ : ℓ ∈ cubicLattice ι π) :
      momentumMultiples (p + ℓ) ≤ momentumMultiples p :=
    sup_le (AddSubgroup.zmultiples_le.2 (add_mem (mem_momentumMultiples_self p)
      (cubicLattice_le_momentumMultiples p hℓ))) (cubicLattice_le_momentumMultiples p)
  refine le_antisymm (key p ℓ hℓ) ?_
  simpa using key (p + ℓ) (-ℓ) (neg_mem hℓ)

/-- **The sums `Π^N(p)` are periodic modulo `2π ℤ^ι`** for an integrand periodic in the external
momentum `p`: `Π^N(p + ℓ) = Π^N(p)` for `ℓ ∈ 2π ℤ^ι`, the omitted momenta `ℤp + 2π ℤ^ι` being
the same (`momentumMultiples_add_of_mem_cubicLattice`). -/
theorem finiteVolumeSum_add_of_mem_cubicLattice [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ ℓ ∈ cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p) (N : ℕ) [NeZero N]
    (p : EuclideanSpace ℝ ι) {ℓ : EuclideanSpace ℝ ι} (hℓ : ℓ ∈ cubicLattice ι π) :
    finiteVolumeSum M N (p + ℓ) = finiteVolumeSum M N p := by
  simp only [finiteVolumeSum, momentumMultiples_add_of_mem_cubicLattice p hℓ, hM ℓ hℓ]

end Periodic

/-! ### The covariance of the limits -/

section Covariance

variable [DecidableEq ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The covariance of the infinite-volume integrals from that of the sums on the tori**
(Supplement `S-lem:infinite-volume`, the limit, the continuity and the density of the momenta of
the tori): let `𝓜`, `𝓜'` be integrands with singularities of degree at most `s, s' < #ι`
(`IsInfiniteVolumeIntegrand`), `L` a continuous map of the momenta which maps the momenta of
each torus to themselves and the momenta `≢ 0` to momenta `≢ 0`, and `Φ(p, ·)` a family of maps
of the values, jointly continuous for `p ≢ 0`.  If at every momentum `p ≢ 0` of a torus the sums
on the tori of large side satisfy `Π'^N(L p) = Φ(p, Π^N(p))` (`finiteVolumeSum`), then
`∫ 𝓜'(·, L p) = Φ(p, ∫ 𝓜(·, p))` for every `p ≢ 0`.

Both sides are continuous in `p ≢ 0` (`continuousOn_infiniteVolumeIntegral`), at the momenta of
the tori they are the limits of the two sides of the identity on the tori
(`tendsto_finiteVolumeSum`, the tori which have `p` among their momenta having `L p`), and these
momenta are dense (`eqOn_of_eqOn_iUnion_torusMomenta`).  No covariance of the integrands
pointwise in the internal momentum is asked. -/
theorem infiniteVolumeIntegral_comp_eq_of_eventually_finiteVolumeSum
    {K K' : Finset ℤ} {s s' : ℝ} {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F} (hM : IsInfiniteVolumeIntegrand K s M)
    (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι) (hM' : IsInfiniteVolumeIntegrand K' s' M')
    (hs₀' : 0 ≤ s') (hs' : s' < Fintype.card ι) {L : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hL : Continuous L) (hL₀ : ∀ p, 0 < momentumDist p → 0 < momentumDist (L p))
    (hLN : ∀ (N : ℕ+) p, p ∈ torusMomenta ι N → L p ∈ torusMomenta ι N)
    {Φ : EuclideanSpace ℝ ι → E → F}
    (hΦ : ContinuousOn (uncurry Φ) ({p | 0 < momentumDist p} ×ˢ univ))
    (h : ∀ p, 0 < momentumDist p → p ∈ ⋃ N : ℕ+, (torusMomenta ι N : Set _) →
      ∀ᶠ N : ℕ+ in torusSides {p}, finiteVolumeSum M' N (L p) = Φ p (finiteVolumeSum M N p))
    {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) :
    infiniteVolumeIntegral M' (L p) = Φ p (infiniteVolumeIntegral M p) := by
  set U := {p : EuclideanSpace ℝ ι | 0 < momentumDist p}
  have hΦp {p} (hp : p ∈ U) : Continuous (Φ p) :=
    continuousOn_univ.1 <| hΦ.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ _ ↦ ⟨hp, mem_univ _⟩
  have hf : ContinuousOn (fun p ↦ infiniteVolumeIntegral M' (L p)) U :=
    (continuousOn_infiniteVolumeIntegral hM' hs').comp hL.continuousOn hL₀
  have hg : ContinuousOn (fun p ↦ Φ p (infiniteVolumeIntegral M p)) U :=
    hΦ.comp (continuousOn_id.prodMk (continuousOn_infiniteVolumeIntegral hM hs))
      fun _ hp ↦ ⟨hp, mem_univ _⟩
  refine eqOn_of_eqOn_iUnion_torusMomenta hf hg (fun p ⟨hp, hpN⟩ ↦ ?_) hp
  have := torusSides_singleton_neBot hpN
  -- the tori which have `p` among their momenta have `L p`
  have hside : torusSides {p} ≤ torusSides {L p} :=
    inf_le_inf_left _ <| principal_mono.2 fun N hN ↦
      singleton_subset_iff.2 (hLN N p (singleton_subset_iff.1 hN))
  refine tendsto_nhds_unique (((tendsto_finiteVolumeSum hM' hs₀' hs' (hL₀ p hp)).mono_left
    hside).congr' (h p hp hpN)) ?_
  exact ((hΦp hp).tendsto _).comp (tendsto_finiteVolumeSum hM hs₀ hs hp)

end Covariance

end CoreLean.WilsonLoop
