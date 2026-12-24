module

public import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
public import CoreLean.WilsonLoop.Core.MeanTransportsGauge
public import CoreLean.WilsonLoop.Core.UnitAverageCovariance
public import CoreLean.WilsonLoop.Core.UnitFormCovariance
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# The real regime of the data of a step is gauge invariant

The closed form of the normalisation `Z^{(n)}` of a step ([WL] `eq:gaussian-normalisation`,
`lem:zero-coupling-family`) and its covariance under the symmetries of the lattice (Core
`lem:permuted-grid-maps`, `thm:unit-lattice`(iv)) hold at the data of the form of the unit lattice
at which four conditions hold: the loops of every bond of the average `V^{(n)}` lie strictly inside
the ball (`Config.AvgLoopsLtIn`), the transports read by the form are means
(`UnitFormData.HasMeanTransports`), the average is real and invertible (`IsRealUnitAverage`), and
the form `Γ = C^* Δ^{(n)} C` on the star bonds is positive definite.  This file names the four
together (`UnitFormData.IsRealRegime`) and proves that they hold at the data of a pair iff they
hold at the data of its transform by a gauge transformation with values in `G` (Core
`lem:average`(iii), `thm:unit-lattice`(iv)).

This is how the conditions, known near the moved minimiser `U_{j+1}(e^{iB})`, reach the
configuration `U(B)` in the Landau gauge, of which the minimiser is a gauge transform (Supplement
`S-prop:one-loop-window`, Step 1).

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.IsRealRegime hG d`: the four conditions at the data `d`.

## Main statements

* `CoreLean.LatticeKappa.IsGField.gauge_of_mem`: a gauge transform by values in `G` of a gauge field
  with values in `G` has its values in `G`.
* `CoreLean.Config.avgLoopsLtAt_gauge`, `CoreLean.Config.avgLoopsLtIn_gauge`: the strict
  condition on the loops of the average is gauge invariant.
* `CoreLean.WilsonLoop.isRealUnitAverage_gauge_iff`: so is the realness of the average.
* `CoreLean.WilsonLoop.UnitFormData.posDef_unitRealForm_gauge_iff`: so is the positivity of `Γ`,
  where the transports are means.
* `CoreLean.WilsonLoop.UnitFormData.isRealRegime_gauge_iff`,
  `CoreLean.WilsonLoop.isRealRegime_torusUnitData_gauge_iff`: so are the four conditions together,
  for the data of the form and for the data of a step on the torus at `U^u` and at `U`.

## References

* Core `def:average`, `lem:average`(iii), `lem:unit-average-bond`(i), (iv), `thm:unit-lattice`(i),
  (iv), `def:unit-form`, `lem:group-mean`.
* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`.
* Supplement `S-prop:one-loop-window` (Step 1).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A gauge transform of a gauge field with values in `G`, by a gauge transformation with values
in `G`, has its values in `G`**: `U^u(b) = u(b₋) U(b) u(b₊)⁻¹`. -/
theorem LatticeKappa.IsGField.gauge_of_mem {G : GaugeGroup N} {n : ℕ} {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) : LatticeKappa.IsGField G (U.gauge u) :=
  fun μ x ↦ G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU μ x)) (G.carrier.inv_mem (hu _))

/-! ### The loops of the average -/

namespace Config

variable {G : GaugeGroup N} {n : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * n)]
  {u : Site (L * n) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The strict condition on the loops of one bond is gauge invariant** (Core `lem:average`(iii)):
the loops of the bond are conjugated by the value of the gauge transformation at its first end
(`Config.hol_lpathZ_gauge`), which is unitary. -/
theorem avgLoopsLtAt_gauge {U : Config N (L * n)} (hu : ∀ z, u z ∈ G.carrier) (μ : Fin 4)
    (y : Site n) : (U.gauge u).AvgLoopsLtAt r L μ y ↔ U.AvgLoopsLtAt r L μ y := by
  unfold Config.AvgLoopsLtAt
  refine forall_congr' fun x ↦ forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ ?_
  rw [hol_lpathZ_gauge, LatticePaths.norm_conj_sub_one' (G.unitary _ (hu _))]

/-- **The strict condition on the loops of every bond is gauge invariant** (Core
`lem:average`(iii)). -/
theorem avgLoopsLtIn_gauge {U : Config N (L * n)} (hu : ∀ z, u z ∈ G.carrier) :
    (U.gauge u).AvgLoopsLtIn r L ↔ U.AvgLoopsLtIn r L :=
  forall_congr' fun μ ↦ forall_congr' fun y ↦ avgLoopsLtAt_gauge hu μ y

end Config

namespace WilsonLoop

open GaugeGroup

/-! ### The realness of the average -/

section RealUnitAverage

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {cs : Finset (Fin 4 × Site m)} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **A real invertible average stays real and invertible under a gauge transformation with values
in `G`** (Core `lem:average`(iii), `lem:unit-average-bond`(i), (iv)): `L q_c(V^u)` is
`Ad_{u(c₋)} ∘ L q_c(V) ∘ Ad_{u(z_c)}⁻¹` (`unitQc_gauge`), invertible with `L q_c(V)`, and
`Q̃(V^u) Ad_u B = Ad_{u(c₋)} Q̃(V) B` (`unitQ_gauge`), where `Ad` by the values of `u` preserves the
forms with values in `𝔤` (`GaugeGroup.Ad_mem_lie`). -/
theorem IsRealUnitAverage.gauge (hV : IsRealUnitAverage G r L V cs) (hu : ∀ x, u x ∈ G.carrier) :
    IsRealUnitAverage G r L (V.gauge u) cs where
  isUnit c hc := by
    set A := AdCLE (u (scaleSite L c.2))
    set A' := AdCLE (u (unitCentralBond L c).2)
    have e : (L : ℂ) • unitQc r L (V.gauge u) c =
        (A : Mat →L[ℂ] Mat) * ((L : ℂ) • unitQc r L V c) * (A'.symm : Mat →L[ℂ] Mat) := by
      refine ContinuousLinearMap.ext fun X ↦ ?_
      have h := unitQc_gauge (r := r) V u c (Ad (u (unitCentralBond L c).2)⁻¹ X) (hu _)
      rw [← Ad_mul, mul_inv_cancel, Ad_one] at h
      change (L : ℂ) • unitQc r L (V.gauge u) c X = A ((L : ℂ) • unitQc r L V c (A'.symm X))
      rw [h, AdCLE_apply, AdCLE_symm_apply, Ad_smul]
    rw [e]
    exact (IsUnit.mul ⟨A.toUnit, rfl⟩ (hV.isUnit c hc)).mul ⟨A'.symm.toUnit, rfl⟩
  mem_lie c hc B hB := by
    rw [← RelativeAverage.AdF_inv u B, unitQ_gauge V u _ c.1 c.2 (hu _)]
    exact Ad_mem_lie (hu _) (hV.mem_lie c hc _ fun σ w ↦
      Ad_mem_lie (G.carrier.inv_mem (hu w)) (hB σ w))

/-- **The average is real and invertible at `V^u` iff it is at `V`**, for a gauge transformation
with values in `G` (`IsRealUnitAverage.gauge`, and `V = (V^u)^{u⁻¹}`). -/
theorem isRealUnitAverage_gauge_iff (hu : ∀ x, u x ∈ G.carrier) :
    IsRealUnitAverage G r L (V.gauge u) cs ↔ IsRealUnitAverage G r L V cs := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.gauge hu⟩
  have h' := h.gauge (u := fun x ↦ (u x)⁻¹) fun x ↦ G.carrier.inv_mem (hu x)
  rwa [RelativeAverage.gauge_gauge_inv] at h'

end RealUnitAverage

/-! ### The data of the form -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]

/-- **The real regime of the data of the form**: the union of the conditions under which the
closed form of the normalisation holds ([WL] `eq:gaussian-normalisation`,
`lem:zero-coupling-family`; `unitGaussianNormalisation_eq`, which asks the realness of the
average) and of those under which it is covariant under the symmetries of the lattice (Core
`lem:permuted-grid-maps`, `thm:unit-lattice`(iv); `gaussianNormalisation_latticeSymm`, which asks
the loops and the transports), with the positivity of `Γ` which the Bloch decomposition uses
(`UnitFormData.log_unitGaussianNormalisation_eq_add_sum`):
the loops of every bond of the average `V^{(n)}` lie strictly inside the ball, the transports read
by the form are means, the average is real and invertible at the bonds of `𝖼'`
(`lem:unit-average-bond`(i), (iv)), and the form `Γ = C^* Δ^{(n)} C` on the functions on the star
bonds is positive definite (`thm:unit-lattice`(i)).  It is gauge invariant
(`isRealRegime_gauge_iff`). -/
structure IsRealRegime (d : UnitFormData N L m) : Prop where
  /-- The loops of every bond of the average lie strictly inside the ball. -/
  avgLoopsLtIn : d.config.AvgLoopsLtIn d.r L
  /-- The transports read by the form are means. -/
  hasMeanTransports : d.HasMeanTransports
  /-- The average is real and invertible at the bonds of `𝖼'`. -/
  isRealUnitAverage : IsRealUnitAverage G d.r L d.config d.sets.coarse
  /-- The form `Γ = C^* Δ^{(n)} C` on the functions on the star bonds is positive definite. -/
  posDef : (unitRealForm hG d d.sets.starBonds).PosDef

variable {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The form `Γ` is positive definite at the transformed pair iff it is at the pair**, where the
transports read by the form are means (Core `thm:unit-lattice`(iv)): the forms at the two pairs
correspond under the adjoint action `Ad_v` on the functions on `T` (`unitRealForm_gauge`). -/
theorem posDef_unitRealForm_gauge_iff (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) :
    (unitRealForm hG (d.gauge u) T).PosDef ↔ (unitRealForm hG d T).PosDef := by
  set e := lieAd hG T (siteGauge_mem hu)
  have h : unitRealForm hG d T = (unitRealForm hG (d.gauge u) T).comp e.toLinearMap :=
    QuadraticMap.ext fun B ↦ (unitRealForm_gauge hG hd hu hn T B).symm
  have h' : unitRealForm hG (d.gauge u) T = (unitRealForm hG d T).comp e.symm.toLinearMap :=
    QuadraticMap.ext fun B ↦ by simp [h]
  exact ⟨fun hQ ↦ h ▸ hQ.comp_of_injective e.injective,
    fun hQ ↦ h' ▸ hQ.comp_of_injective e.symm.injective⟩

/-- **The real regime is gauge invariant** (Core `lem:average`(iii), `thm:unit-lattice`(iv)): the
data at the transformed pair `(U^u, Ad_u J)` are in the real regime iff the data at `(U, J)` are,
for a gauge transformation `u` with values in `G`.  The average is transformed by the values `v` of
`u` at the sites of `T^{(n)}` (`config_gauge`), which conjugate its loops and preserve its
realness; the transports are means at both pairs or at neither
(`hasMeanTransports_gauge_iff`), and where they are, the forms `Γ` correspond under `Ad_v`. -/
theorem isRealRegime_gauge_iff (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k) :
    (d.gauge u).IsRealRegime hG ↔ d.IsRealRegime hG := by
  have hv : ∀ x, d.siteGauge u x ∈ G.carrier := siteGauge_mem hu
  have hl : (d.gauge u).config.AvgLoopsLtIn (d.gauge u).r L ↔ d.config.AvgLoopsLtIn d.r L := by
    rw [config_gauge hu hn, gauge_r]
    exact Config.avgLoopsLtIn_gauge hv
  have hd := hasMeanTransports_gauge_iff hu hn
  have hV : IsRealUnitAverage G (d.gauge u).r L (d.gauge u).config (d.gauge u).sets.coarse ↔
      IsRealUnitAverage G d.r L d.config d.sets.coarse := by
    rw [config_gauge hu hn, gauge_r, gauge_sets]
    exact isRealUnitAverage_gauge_iff hv
  have hΓ (hd : d.HasMeanTransports) :
      (unitRealForm hG (d.gauge u) (d.gauge u).sets.starBonds).PosDef ↔
        (unitRealForm hG d d.sets.starBonds).PosDef := by
    rw [gauge_sets]
    exact posDef_unitRealForm_gauge_iff hG hd hu hn _
  exact ⟨fun h ↦ ⟨hl.1 h.1, hd.1 h.2, hV.1 h.3, (hΓ (hd.1 h.2)).1 h.4⟩,
    fun h ↦ ⟨hl.2 h.1, hd.2 h.2, hV.2 h.3, (hΓ h.2).2 h.4⟩⟩

end UnitFormData

/-! ### The torus -/

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The data of a step on the torus are in the real regime at `U^u` iff they are at `U`** (Core
`lem:average`(iii), `thm:unit-lattice`(iv), `eq:current-covariance`), for every gauge
transformation `u` of `T^{(0)}` with values in `G`: the data at `U^u` are the transformed data
(`DomainSeq.stepData_gauge`, `current_gauge_of_mem_carrier`), and
`UnitFormData.isRealRegime_gauge_iff`. -/
theorem isRealRegime_torusUnitData_gauge_iff {U : Config N S.size}
    {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) :
    (torusUnitData hG S e he R r n hn (U.gauge u)).IsRealRegime hG ↔
      (torusUnitData hG S e he R r n hn U).IsRealRegime hG := by
  have hk : (torusUnitData hG S e he R r n hn U).n ≤ (torusUnitData hG S e he R r n hn U).S.k := by
    change n ≤ S.k
    omega
  rw [torusUnitData, torusUnitData, current_gauge_of_mem_carrier _ hG U hu,
    DomainSeq.stepData_gauge]
  exact UnitFormData.isRealRegime_gauge_iff hG (fun _ ↦ hu _) hk

end WilsonLoop

end CoreLean
