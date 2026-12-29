module

public import CoreLean.WilsonLoop.Core.Pairs

/-!
# The gauge action on the pairs

The complex gauge transformations `u : Site n → GL(N, ℂ)` act on the pairs `(𝐔, 𝐉)` on the bonds of
a set `X` of sites by `PairOn.gauge`, `(𝐔, 𝐉)^u = (𝐔^u, Ad_u 𝐉)` (Core, `def:current`(ii)).  This
file makes it the action `u • q` of the group `GaugeTransform GL(N, ℂ) n`
(`CoreLean.WilsonLoop.PairOn.instMulAction`), as the gauge action on fields
(`CoreLean.WilsonLoop.GaugeTransform.instMulActionField`); a gauge transformation `v` with values in
`G` acts through `GaugeTransform.map G.carrier.subtype v`, as on the configurations of gauge
fields (`CoreLean.WilsonLoop.GField.toConfig_smul`).

The pair of a configuration and its current transforms as the pair under the gauge
transformations with values in `G` (`PairOn.ofCurrent_gauge_of_mem_carrier`,
`PairOn.ofCurrent_smul`, `PairOn.ofCurrent_toConfig_smul`; Core, `eq:current-covariance`), and a
set of pairs is *gauge invariant* (`PairOn.IsGaugeInvariant`) if these transformations preserve it:
[WL]'s spaces of the steps are (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`prop:one-carried`, "(ii), the gauge", l. 2491: "the conditions `eq:space-of-step` are invariant
under the `G`-valued gauge transformations"), and so are the sets `𝒟_W` of
`eq:production-space` on which the insertions are defined.

## Main definitions

* `CoreLean.WilsonLoop.PairOn.instMulAction`: the action of the complex gauge transformations on
  the pairs, `u • q = q.gauge u`.
* `CoreLean.WilsonLoop.PairOn.IsGaugeInvariant`: a set of pairs preserved by the gauge
  transformations with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.PairOn.ofCurrent_gauge_of_mem_carrier`,
  `CoreLean.WilsonLoop.PairOn.ofCurrent_smul`, `CoreLean.WilsonLoop.PairOn.ofCurrent_toConfig_smul`:
  the pair of a gauge transform of a configuration, by a gauge transformation with values in `G`,
  is the transform of its pair.
* `CoreLean.WilsonLoop.PairOn.IsGaugeInvariant.smul_mem_iff`, `PairOn.isGaugeInvariant_univ`,
  `PairOn.IsGaugeInvariant.inter`, `PairOn.IsGaugeInvariant.preimage_restrict`,
  `PairOn.isGaugeInvariant_setOf_isReal`: gauge invariant sets.

## Implementation notes

* `Core/Pairs.lean` is imported by modules with many dependents; the action is set up here, in a
  light file of its own.

## References

* The Core (`BALABAN_CORE.tex`), `def:current`(ii), `eq:current-covariance`.
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`(iii), `eq:production-space`,
  `eq:covariance-law`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairOn

variable {X Y : Finset (Site n)}

/-! ### The action -/

/-- **The gauge action on the pairs** (Core, `def:current`(ii)): `u • q = q.gauge u`,
`(𝐔, 𝐉)^u = (𝐔^u, Ad_u 𝐉)`. -/
instance instMulAction : MulAction (GaugeTransform GLN n) (PairOn N X) where
  smul u q := q.gauge u
  one_smul q := gauge_one q
  mul_smul u v q := (gauge_gauge (⇑v) (⇑u) q).symm

theorem smul_def (u : GaugeTransform GLN n) (q : PairOn N X) : u • q = q.gauge u :=
  rfl

/-- The configuration of the transform is the transform of the configuration, by the gauge action
on the values on the bonds (`GaugeTransform.instMulActionBonds`). -/
@[simp]
theorem smul_U (u : GaugeTransform GLN n) (q : PairOn N X) : (u • q).U = u • q.U :=
  rfl

@[simp]
theorem smul_J (u : GaugeTransform GLN n) (q : PairOn N X) (b : bondsIn X) :
    (u • q).J b = Ad (u b.1.2) (q.J b) :=
  rfl

/-- The gauge action commutes with the restrictions. -/
@[simp]
theorem restrict_smul (h : Y ⊆ X) (u : GaugeTransform GLN n) (q : PairOn N X) :
    (u • q).restrict h = u • q.restrict h :=
  rfl

/-! ### The pairs of the gauge transforms of a configuration -/

/-- **The pair of a gauge transform of a configuration is the transform of its pair**, for a
gauge transformation with values in `G` (Core, `eq:current-covariance`, through
`CoreLean.current_gauge_of_mem_carrier`). -/
theorem ofCurrent_gauge_of_mem_carrier (a : ℂ) (hG : G.LieInput) (U : Config N n)
    {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    ofCurrent a hG X (U.gauge u) = (ofCurrent a hG X U).gauge u := by
  rw [ofCurrent, current_gauge_of_mem_carrier a hG U hu, ofConfig_gauge, ofCurrent]

/-- **The pair of a gauge transform of a configuration is the transform of its pair**, for a
gauge transformation with values in `G`, in the form of the actions. -/
theorem ofCurrent_smul (a : ℂ) (hG : G.LieInput) (u : GaugeTransform GLN n) (U : Config N n)
    (hu : ∀ x, u x ∈ G.carrier) : ofCurrent a hG X (u • U) = u • ofCurrent a hG X U :=
  ofCurrent_gauge_of_mem_carrier a hG U hu

/-- **The pair of a gauge transform `v • V` of a gauge field is the transform of the pair of
`V`.** -/
theorem ofCurrent_toConfig_smul (a : ℂ) (hG : G.LieInput) (v : GaugeTransform G.carrier n)
    (V : GField G n) :
    ofCurrent a hG X (v • V).toConfig =
      GaugeTransform.map G.carrier.subtype v • ofCurrent a hG X V.toConfig :=
  ofCurrent_smul a hG _ _ fun x ↦ (v x).2

/-! ### Gauge invariant sets of pairs -/

variable (G) in
/-- **A gauge invariant set of pairs**: a set of pairs on the bonds of `X` which contains the
transforms of its pairs by the gauge transformations with values in `G`.  [WL]'s spaces of the
steps on `X^+_W`, and the sets `𝒟_W` of `eq:production-space` on which the insertions are
defined, are gauge invariant ([WL], the proof of `prop:one-carried`, "(ii), the gauge"). -/
def IsGaugeInvariant (D : Set (PairOn N X)) : Prop :=
  ∀ v : GaugeTransform G.carrier n, ∀ q ∈ D, GaugeTransform.map G.carrier.subtype v • q ∈ D

/-- **A pair lies in a gauge invariant set iff its transforms do.** -/
theorem IsGaugeInvariant.smul_mem_iff {D : Set (PairOn N X)} (hD : IsGaugeInvariant G D)
    (v : GaugeTransform G.carrier n) {q : PairOn N X} :
    GaugeTransform.map G.carrier.subtype v • q ∈ D ↔ q ∈ D := by
  refine ⟨fun h ↦ ?_, hD v q⟩
  have := hD v⁻¹ _ h
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this

/-- The set of all the pairs is gauge invariant. -/
theorem isGaugeInvariant_univ : IsGaugeInvariant G (Set.univ : Set (PairOn N X)) :=
  fun _ _ _ ↦ Set.mem_univ _

/-- The intersection of two gauge invariant sets is gauge invariant. -/
theorem IsGaugeInvariant.inter {D D' : Set (PairOn N X)} (hD : IsGaugeInvariant G D)
    (hD' : IsGaugeInvariant G D') : IsGaugeInvariant G (D ∩ D') :=
  fun v _ hq ↦ ⟨hD v _ hq.1, hD' v _ hq.2⟩

/-- **The pairs whose restriction lies in a gauge invariant set form a gauge invariant set.** -/
theorem IsGaugeInvariant.preimage_restrict {D : Set (PairOn N Y)} (hD : IsGaugeInvariant G D)
    (h : Y ⊆ X) : IsGaugeInvariant G (restrict h ⁻¹' D) :=
  fun v q hq ↦ by
    rw [Set.mem_preimage, restrict_smul]
    exact hD v _ hq

/-- The real pairs form a gauge invariant set. -/
theorem isGaugeInvariant_setOf_isReal :
    IsGaugeInvariant G {q : PairOn N X | q.IsReal G} :=
  fun v _ hq ↦ IsReal.gauge hq fun x ↦ (v x).2

end PairOn

end CoreLean.WilsonLoop
