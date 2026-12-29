module

public import CoreLean.WilsonLoop.Core.GaussianNormalisation

/-!
# The gauge invariance of the Gaussian normalisation `Z^{(k)}(U)`

The normalisation `Z = ∫ δ(L Q̃ B) exp[-½ ⟨B, Δ B⟩] dB` of the fluctuation integral of a step
([WL] `eq:gaussian-normalisation`, `unitGaussianNormalisation`) is invariant under the gauge
transformations `u` of `T^{(0)}` with values in `G`, at the pairs at which the transports read by
the form are means (`UnitFormData.HasMeanTransports`).  Under `u` the pair `(U, J)` becomes
`(U^u, Ad_u J)`, and the variable `B` becomes `Ad_v B`, `v` the values of `u` at the sites of
`T^{(n)}`:

* the form is invariant, `Δ'(Ad_v B, Ad_v B) = Δ(B, B)` (Core `thm:unit-lattice`(iv),
  `unitForm_gauge`);
* the constraint is covariant, `L Q̃' Ad_v B = Ad_{v'} L Q̃ B`, `v'` the values of `u` at the sites
  of `T^{(n+1)}` (`lem:average`(iii), `unitQ_gauge`; the relative variables of `def:unit-form`);
* `B ↦ Ad_v B` and `μ ↦ Ad_{v'} μ` preserve the Lebesgue measures, `Ad` being an isometry of `𝔤`
  (`measurePreserving_lieAd`).

So `Z` is invariant (`LinearMap.constrainedGaussianIntegral_eq_of_equiv`).  On the torus,
`Z^{(n)}(U^u) = Z^{(n)}(U)` (`gaussianNormalisation_gauge`), the current being covariant,
`J(U^u) = Ad_u J(U)` (`eq:current-covariance`).

## Main statements

* `CoreLean.WilsonLoop.unitConstraint_gauge`: `L Q̃' Ad_v B = Ad_{v'} L Q̃ B`.
* `CoreLean.WilsonLoop.unitFineForm_gauge`: `⟨Ad_v B, Δ' Ad_v B⟩ = ⟨B, Δ B⟩`.
* `CoreLean.WilsonLoop.unitGaussianNormalisation_gauge`: `Z' = Z`.
* `CoreLean.WilsonLoop.torusUnitData_gauge`, `siteGauge_torusUnitData`: the data of a step on the
  torus at `U^u` are the data at `U` transformed by `u`, whose values at the sites of `T^{(n)}` are
  those of `u` at the centres of the cells.
* `CoreLean.WilsonLoop.gaussianNormalisation_gauge`: `Z^{(n)}(U^u) = Z^{(n)}(U)` on the torus.

## Implementation notes

* **The hypotheses** are those of `unitForm_gauge`: the transports read by the form at the pair
  `(U, J)` are means, and nothing is asked at the transformed pair.
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  On the torus the current is covariant under every gauge transformation
  with values in `G` (`current_gauge_of_mem_carrier`), so `gaussianNormalisation_gauge` holds for
  every gauge group, compact or not.

## References

* [WL] `eq:gaussian-normalisation`; Core `thm:unit-lattice`(iv), `def:unit-form`,
  `lem:average`(iii), `eq:current-covariance`, `lem:norms`(iii), `def:polarisation` (the remark
  after it: "the terms and the minimiser are covariant under constant gauge transformations").
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

section Normalisation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m} {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- **The constraint is covariant** (Core, `lem:average`(iii) through `unitQ_gauge`): under a gauge
transformation `u` with values in `G`, `L Q̃' (Ad_v B) = Ad_{v'} (L Q̃ B)` for the functions `B` on
`𝖻'` with values in `𝔤`, `Q̃'` the map at the transformed pair, `v` the values of `u` at the sites
of `T^{(n)}` (`UnitFormData.siteGauge`) and `v'` those at the sites of `T^{(n+1)}`. -/
theorem unitConstraint_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    (B : d.sets.fine → LieSpace hG) :
    unitConstraint hG (d.gauge u) (lieAd hG d.sets.fine (UnitFormData.siteGauge_mem hu) B) =
      lieAd hG d.sets.coarse (v := d.siteGauge u ∘ scaleSite L)
        (fun _ ↦ UnitFormData.siteGauge_mem hu _) (unitConstraint hG d B) := by
  funext (c : d.sets.coarse)
  change LieSpace.proj hG (((L : ℂ) • unitQ (d.gauge u).r L (d.gauge u).config)
      (lieForm hG d.sets.fine (lieAd hG d.sets.fine (UnitFormData.siteGauge_mem hu) B))
      c.1.1 c.1.2) =
    LieSpace.adIsometry hG (UnitFormData.siteGauge_mem hu _) (unitConstraint hG d B c)
  rw [lieForm_lieAd, UnitFormData.config_gauge hu hn, ← RelativeAverage.AdF_eq_AdF1,
    UnitFormData.gauge_r, unitConstraint_apply]
  simp only [smul_apply, Pi.smul_apply, unitQ_gauge _ _ _ _ _ (UnitFormData.siteGauge_mem hu _)]
  rw [← Ad_smul, LieSpace.proj_Ad]

/-- **The form is invariant** (Core, `thm:unit-lattice`(iv), `unitForm_gauge`):
`⟨Ad_v B, Δ' Ad_v B⟩ = ⟨B, Δ B⟩` at a pair at which the transports read by the form are means. -/
theorem unitFineForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (B : d.sets.fine → LieSpace hG) :
    unitFineForm hG (d.gauge u) (lieAd hG d.sets.fine (UnitFormData.siteGauge_mem hu) B) =
      unitFineForm hG d B := by
  have h := unitForm_gauge hG hd hu hn (lieForm hG d.sets.fine B) (lieForm hG d.sets.fine B)
  rw [← lieForm_lieAd (hv := UnitFormData.siteGauge_mem hu)] at h
  exact congrArg Complex.re h

/-- **The Gaussian normalisation is gauge invariant** ([WL] `eq:gaussian-normalisation`; Core,
`thm:unit-lattice`(iv)): at a pair at which the transports read by the form are means, under a
gauge transformation `u` of `T^{(0)}` with values in `G`, the normalisation at the transformed
pair `(U^u, Ad_u J)` is that at `(U, J)`.  The change of variables `B ↦ Ad_v B` carries the form
and the constraint at one pair to those at the other, and it preserves the measures
(`LinearMap.constrainedGaussianIntegral_eq_of_equiv`). -/
theorem unitGaussianNormalisation_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) :
    unitGaussianNormalisation hG (d.gauge u) = unitGaussianNormalisation hG d :=
  LinearMap.constrainedGaussianIntegral_eq_of_equiv volume volume volume volume
    (lieAd hG d.sets.fine (UnitFormData.siteGauge_mem hu)).toContinuousLinearEquiv
    (measurePreserving_lieAd hG _ (UnitFormData.siteGauge_mem hu))
    (lieAd hG d.sets.coarse (v := d.siteGauge u ∘ scaleSite L)
      (fun _ ↦ UnitFormData.siteGauge_mem hu _)).toContinuousLinearEquiv
    (measurePreserving_lieAd hG _ fun _ ↦ UnitFormData.siteGauge_mem hu _)
    (unitConstraint_gauge hG hu hn)
    (unitFineForm_gauge hG hd hu hn)

end Normalisation

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

omit [NeZero N] in
/-- **The data of a step on the torus at `U^u` are the transformed data** (Core
`lem:average`(iii), `eq:current-covariance`), for every gauge transformation `u` of `T^{(0)}` with
values in `G`, `u` read on upstream's fine lattice of the old sequence
(`DomainSeq.stepData_gauge`, `current_gauge_of_mem_carrier`). -/
theorem torusUnitData_gauge {U : Config N S.size} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) :
    torusUnitData hG S e he R r n hn (U.gauge u) =
      (torusUnitData hG S e he R r n hn U).gauge fun y ↦
        u (y.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) := by
  change (DomainSeq.torus S e he R (n + 1) hn).stepData r n hn (U.gauge u)
    (current (S.spacing 0 : ℂ) hG (U.gauge u)) = _
  rw [current_gauge_of_mem_carrier _ hG U hu]
  exact DomainSeq.stepData_gauge _ r n hn U _ u

omit [NeZero N] in
/-- **The values of a gauge transformation at the sites of `T^{(n)}` of the data of a step on the
torus are its values at the centres of the cells of the order `n`** (`Scales.unitGauge`,
`DomainSeq.siteGauge_stepData`). -/
theorem siteGauge_torusUnitData (U : Config N S.size)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (torusUnitData hG S e he R r n hn U).siteGauge
        (fun y ↦ u (y.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm)) =
      S.unitGauge n hn u :=
  DomainSeq.siteGauge_stepData _ r n hn U _ u

/-- **`Z^{(n)}` is gauge invariant** ([WL] `eq:gaussian-normalisation`; Core `thm:unit-lattice`(iv),
`eq:current-covariance`): at a configuration `U` of the torus at which the transports read by the
form of the step are means, `Z^{(n)}(U^u) = Z^{(n)}(U)` for every gauge transformation `u` of
`T^{(0)}` with values in `G`.  The data of the step at `U^u` are the transformed data
(`torusUnitData_gauge`). -/
theorem gaussianNormalisation_gauge
    {U : Config N S.size} (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) :
    gaussianNormalisation hG S e he R r n hn (U.gauge u) =
      gaussianNormalisation hG S e he R r n hn U := by
  have hk : (torusUnitData hG S e he R r n hn U).n ≤ (torusUnitData hG S e he R r n hn U).S.k := by
    change n ≤ S.k
    omega
  rw [gaussianNormalisation, gaussianNormalisation, torusUnitData_gauge hG hu]
  exact unitGaussianNormalisation_gauge hG hd (fun _ ↦ hu _) hk

end Torus

end WilsonLoop

end CoreLean
