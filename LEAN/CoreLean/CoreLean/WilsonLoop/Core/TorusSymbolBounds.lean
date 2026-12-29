module

public import CoreLean.WilsonLoop.Core.TorusSymbolUnique
public import CoreLean.WilsonLoop.Core.TorusCharacters

/-!
# Bounds on torus symbols away from exceptional external momenta

## Main statements

* `IsTorusSymbolAlong.mapsTo_torusSymbolRegularSet_of_zsmul_ne_zero` transfers closed
  conditions from tori even if the readings with `k • q = 0` are excluded.
* `IsTorusSymbolAlong.norm_le_of_eventually_zsmul_ne_zero` applies this to an estimate
  by a scalar symbol.

## Implementation notes

In the proof of Supplement `S-prop:top-level` (c), the two components of the external wave
are separated on tori where `2 • q ≠ 0`. We first extend the disjunction of the closed
condition and the exceptional equality by the usual density of torus readings. The
nonexceptional momenta are dense in the open regular set, so continuity removes the
exception there too. This needs no assumption on the parity of the sides.

## References

Supplement `S-lem:top-taylor` (iii), `S-prop:top-level` (c)–(e), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Function Set
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {k : ℤ}

omit [Nontrivial ι] in
/-- The external momenta away from `kp ≡ 0` are dense for every nonzero integer `k`
(`S-lem:top-taylor` (iii) uses `k = 2`). -/
theorem dense_momentumDist_zsmul_pos [Nonempty ι] (hk : k ≠ 0) :
    Dense {p : EuclideanSpace ℝ ι | 0 < momentumDist (k • p)} := by
  have hd : Dense {p : EuclideanSpace ℝ ι | 0 < momentumDist p} :=
    MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume) (by
      simpa using ae_momentumDist_add_pos (0 : EuclideanSpace ℝ ι))
  have ho : IsOpenMap fun p : EuclideanSpace ℝ ι ↦ k • p := by
    simpa only [Int.cast_smul_eq_zsmul] using
      (isOpenMap_smul₀ (α := EuclideanSpace ℝ ι) (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0))
  exact hd.preimage ho

namespace IsTorusSymbolAlong

variable {α : Type*} {l : Filter α} [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)]
  {S : Finset ℤ}

/-- A closed condition on the values of a symbol follows from its eventual validity on
the tori at labels with `k • q ≠ 0` (`S-prop:top-level` (e)). The condition holds throughout
the regular set, including external momenta with `kp ≡ 0`. -/
theorem mapsTo_torusSymbolRegularSet_of_zsmul_ne_zero {E : Type*} [TopologicalSpace E]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : IsTorusSymbolAlong l K S g M) (hK : Tendsto K l atTop) (hk : k ≠ 0)
    {C : Set E} (hC : IsClosed C)
    (hg : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), k • q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
      g a q' q ∈ C) :
    MapsTo (uncurry M) (torusSymbolRegularSet S) C := by
  have hd : IsTorusSymbolAlong l K S (fun _ _ q ↦ momentumDist (k • torusMomentum q))
      (fun _ p ↦ momentumDist (k • p)) := {
    periodic_left _ _ _ _ := rfl
    periodic_right ℓ hℓ _ p := by
      rw [smul_add, add_comm, momentumDist_add_of_mem ((EuclideanSpace.cubicLattice ι π).zsmul_mem
        hℓ k)]
    continuousOn := (continuous_momentumDist.comp (continuous_snd.const_smul k)).continuousOn
    eventually_apply_torusMomentum := .of_forall fun _ _ _ _ ↦ rfl }
  have hpair := (h.map₂ hd (φ := Prod.mk) continuous_id).mapsTo_torusSymbolRegularSet hK
    ((hC.preimage continuous_fst).union
      (isClosed_le continuous_snd (continuous_const (y := (0 : ℝ))))) (by
        filter_upwards [hg] with a ha q _ q' hq'
        by_cases hq : k • q = 0
        · right
          change momentumDist (k • torusMomentum q) ≤ 0
          rw [← not_lt, momentumDist_pos_iff, not_not]
          have hlat := (torusMomentum_sub_zsmul_mem_cubicLattice_iff
            (q' := 0) (q := q) (k := k)).2 hq.symm
          simpa using hlat
        · exact Or.inl (ha q hq q' hq'))
  have hD := (dense_momentumDist_zsmul_pos (ι := ι) hk).preimage
    (isOpenMap_snd (X := EuclideanSpace ℝ ι))
  intro x hx
  rw [← hC.closure_eq]
  refine ((h.continuousOn x hx).mono inter_subset_left).mem_closure
    (hD.open_subset_closure_inter (isOpen_torusSymbolRegularSet S) hx) ?_
  intro y hy
  refine (hpair hy.1).resolve_right ?_
  change ¬momentumDist (k • y.2) ≤ 0
  exact not_le.mpr hy.2

variable {E : Type*} [NormedAddCommGroup E]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {b : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → ℝ}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {B : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}

/-- Transfer a norm estimate by a scalar symbol from nonexceptional torus readings to all
regular pairs, without any loss in the constant (`S-prop:top-level` (e)). -/
theorem norm_le_of_eventually_zsmul_ne_zero (h : IsTorusSymbolAlong l K S g M)
    (hb : IsTorusSymbolAlong l K S b B) (hK : Tendsto K l atTop) (hk : k ≠ 0)
    (hg : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), k • q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖g a q' q‖ ≤ b a q' q)
    {q p : EuclideanSpace ℝ ι} (hx : (q, p) ∈ torusSymbolRegularSet S) :
    ‖M q p‖ ≤ B q p :=
  (h.map₂ hb (φ := Prod.mk) continuous_id).mapsTo_torusSymbolRegularSet_of_zsmul_ne_zero
    hK hk (isClosed_le continuous_fst.norm continuous_snd) hg hx

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
