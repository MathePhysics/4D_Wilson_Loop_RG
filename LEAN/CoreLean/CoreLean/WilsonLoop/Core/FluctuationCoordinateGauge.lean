module

public import CoreLean.WilsonLoop.Core.BlochNormalisationGauge
public import CoreLean.WilsonLoop.Core.FluctuationJacobian

/-!
# Covariance of the coordinates of the fluctuation — `thm:fluctuation-coordinates`

The coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W` of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:fluctuation-coordinates`) are built from the maps
`C`, `h`, `D̃` of `def:unit-average` and `prop:unit-linearising` at the reference field.  This file
proves that a gauge transformation `u` of the unit lattice acts on them by `V^ref ↦ (V^ref)^u`,
`B̃ ↦ Ad_u B̃`, and that the Jacobian `𝒥(W, B̃)` (`eq:jacobian`) and its factor of the central bonds
are invariant.  Since `B̃ ↦ Ad_u B̃` preserves the Lebesgue measure (`measurePreserving_lieAd`), the
integral over the fluctuation of a step is then covariant in the reference field.

## Main statements

* `CoreLean.WilsonLoop.unitD_gauge`: `D̃(V^u; Ad_u B)(c) = Ad_{u(c_-)} D̃(V; B)(c)`.
* `CoreLean.WilsonLoop.unitLinearising_gauge`, `linearisedForm_gauge`, `linearisedField_gauge`: the
  linearising transformation and `B'_W(B̃)` are covariant.
* `CoreLean.WilsonLoop.fluctCoord_gauge`: `Ψ` at `((V^ref)^u, Ad_u B̃)` is the transform of `Ψ` at
  `(V^ref, B̃)`.
* `CoreLean.WilsonLoop.centralFactor_gauge`, `linearisingDet_gauge`, `fluctJacobian_gauge`: the
  factor of the central bonds, the determinant of the linearising transformation and the Jacobian
  are invariant.

## Implementation notes

* The gauge transformations have values in `G`.  The statements hold at every configuration, with
  no hypothesis on `V^ref` or on the size of `B̃`: where the fixed point problem which defines `D̃`
  has not exactly one solution at `(V, B)`, it has not at `(V^u, Ad_u B)` either, and both values
  are `0`.

* **Not in the Core.**  The Core states the covariance of `Q̃`, `C̃`, `h` and `C`
  (`lem:unit-maps`(iv), the proof of `thm:unit-lattice`(iv)), but not that of `D̃`, `Ψ` and `𝒥`,
  which it uses: the proof of `lem:stage-invariance`(ii) has the fluctuation weights and the
  Jacobians invariant "by conjugation".  In the proof of `lem:step-term` it reads the invariance of
  the density of a term off the closed formula of the integrand.  Here it is carried along the
  construction, through the integral over the fluctuation.

## References

* Core, `def:unit-average`, `lem:unit-maps`(iv), `lem:unit-average-bond`(iii),
  `prop:unit-linearising`, `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`,
  `eq:jacobian`, the proof of `lem:stage-invariance`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo RelativeAverage GaugeGroup GaugeGroup.LieSpace

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-! ### The fixed point `D̃` and the linearising transformation -/

/-- **Covariance of the map `Φ_c`** whose fixed point is `D̃(B)(c)`:
`Φ_c(V^u; Ad_u B)(Ad_{u(c_-)} z) = Ad_{u(c_-)} Φ_c(V; B)(z)`. -/
theorem unitFixedMap_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN) (c : Fin 4 × Site m)
    (B : Form1 N (L * m)) (z : Mat) (hu : u (scaleSite L c.2) ∈ G.carrier) :
    unitFixedMap r L (V.gauge u) c (AdF u B) (Ad (u (scaleSite L c.2)) z) =
      Ad (u (scaleSite L c.2)) (unitFixedMap r L V c B z) := by
  have e : AdF u B - Form1.single (unitCentralBond L c)
      (Ring.inverse ((L : ℂ) • unitQc r L (V.gauge u) c) (Ad (u (scaleSite L c.2)) z)) =
      AdF u (B - Form1.single (unitCentralBond L c)
        (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) := by
    rw [ringInverse_unitQc_gauge V u c z hu, ← AdF_single]
    funext σ x
    simp only [AdF, Pi.sub_apply, Ad_sub]
  rw [unitFixedMap, e, unitC_gauge V u _ c.1 c.2 hu, unitFixedMap]

/-- **Covariance of `D̃`** (Core, `lem:unit-average-bond`(iii), `prop:unit-linearising`):
`D̃(V^u; Ad_u B)(c) = Ad_{u(c_-)} D̃(V; B)(c)`, for a gauge transformation `u` whose value at `c_-`
lies in `G`: `Ad_{u(c_-)}` preserves the ball in which the fixed point is sought. -/
theorem unitD_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN) (B : Form1 N (L * m))
    (μ : Fin 4) (y : Site m) (hu : u (scaleSite L y) ∈ G.carrier) :
    unitD r L (V.gauge u) (AdF u B) μ y = Ad (u (scaleSite L y)) (unitD r L V B μ y) := by
  have hiff (z : Mat) : (‖Ad (u (scaleSite L y)) z‖ ≤ unitFixedRadius r L ∧
      Ad (u (scaleSite L y)) z =
        unitFixedMap r L (V.gauge u) (μ, y) (AdF u B) (Ad (u (scaleSite L y)) z)) ↔
      ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V (μ, y) B z := by
    rw [opNorm_Ad hu, unitFixedMap_gauge V u (μ, y) B z hu]
    exact and_congr_right fun _ ↦ (AdCLE (u (scaleSite L y))).injective.eq_iff
  have hex := (AdCLE (u (scaleSite L y))).bijective.existsUnique_iff
    (p := fun z ↦ ‖z‖ ≤ unitFixedRadius r L ∧
      z = unitFixedMap r L (V.gauge u) (μ, y) (AdF u B) z)
  simp only [AdCLE_apply, hiff] at hex
  by_cases h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V (μ, y) B z
  · have h' := (hiff _).2 (unitD_apply_spec h)
    exact unitD_apply_eq (hex.2 h) h'.1 h'.2
  · have h' := mt hex.1 h
    simp only [unitD, h, h', ↓reduceDIte]
    simp [Ad]

section Gauge

variable {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
include hu

/-- **Covariance of `h D̃`**: `h D̃` at `(V^u, Ad_u B)` is `Ad_u` of `h D̃` at `(V, B)`. -/
theorem unitH_unitD_gauge (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m))
    (B : Form1 N (L * m)) :
    unitH r L (V.gauge u) cs (unitD r L (V.gauge u) (AdF u B)) =
      AdF u (unitH r L V cs (unitD r L V B)) := by
  rw [← unitH_gauge V u cs fun c _ ↦ hu _]
  exact congrArg _ (funext₂ fun μ y ↦ unitD_gauge V u B μ y (hu _))

/-- **Covariance of the linearising transformation** `B ↦ B - h D̃(B)` (Core,
`prop:unit-linearising`(iii)). -/
theorem unitLinearising_gauge (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m))
    (B : Form1 N (L * m)) :
    unitLinearising r L (V.gauge u) cs (AdF u B) = AdF u (unitLinearising r L V cs B) := by
  rw [unitLinearising_apply, unitH_unitD_gauge hu, unitLinearising_apply]
  funext σ x
  simp only [AdF, Pi.sub_apply, Ad_sub]

/-! ### The coordinates `Ψ(W, B̃)` -/

variable {hG : G.LieInput} {S : CoordinateSets L m}

/-- **Covariance of the form `B'_W(B̃)`** (Core, `eq:fluctuation-coordinates`): at the transformed
reference configuration and `Ad_u B̃` it is `Ad_u B'_W(B̃)`. -/
theorem linearisedForm_gauge (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedForm hG r L S (V.gauge u) (lieAd hG S.starBonds hu B) =
      AdF u (linearisedForm hG r L S V B) := by
  rw [linearisedForm, lieForm_lieAd, ← AdF_eq_AdF1, unitProj_gauge V u _ fun _ ↦ hu _,
    unitLinearising_gauge hu, linearisedForm]

/-- **Covariance of `B'_W(B̃)`** as a function on `𝖻'` with values in `𝔤`. -/
theorem linearisedField_gauge (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedField hG r L S (V.gauge u) (lieAd hG S.starBonds hu B) =
      lieAd hG S.fine hu (linearisedField hG r L S V B) := by
  funext b
  rw [linearisedField, linearisedForm_gauge hu, lieAd_apply, linearisedField,
    ← LieSpace.proj_Ad (hu _)]
  rfl

end Gauge

/-- **Covariance of the coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`** (Core,
`eq:fluctuation-coordinates`): at `((V^ref)^u, Ad_u B̃)` they are the
gauge transform by `u` of `Ψ` at `(V^ref, B̃)`. -/
theorem fluctCoord_gauge {hG : G.LieInput} {S : CoordinateSets L m} (V : GField G (L * m))
    (u : Site (L * m) → G.carrier) (B : S.starBonds → LieSpace hG) (b : S.fine) :
    fluctCoord hG r L S (V.gauge u)
        (lieAd hG S.starBonds (v := fun x ↦ (u x : GLN)) (fun x ↦ (u x).2) B) b =
      u b.1.2 * fluctCoord hG r L S V B b * (u (b.1.2 + unit _ b.1.1))⁻¹ := by
  rw [fluctCoord_apply, GField.toConfig_gauge, linearisedField_gauge fun x ↦ (u x).2,
    lieAd_apply, expChart_adIsometry, fluctCoord_apply, GField.gauge]
  group

/-! ### The Jacobian -/

section Jacobian

variable {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
  {hG : G.LieInput} {S : CoordinateSets L m}
include hu

/-- **The factor of the central bonds is invariant** (Core, `eq:step-constant`):
`|det(L q_c(V^u))| = |det(L q_c(V))|` for the real linear maps `L q_c` of `𝔤`, which are
conjugated by isometries of `𝔤` (`unitQcLie_gauge`). -/
theorem abs_det_unitQcLie_gauge (V : Config N (L * m)) (c : Fin 4 × Site m) :
    |LinearMap.det (unitQcLie hG r L (V.gauge u) c)| = |LinearMap.det (unitQcLie hG r L V c)| := by
  have h : unitQcLie hG r L (V.gauge u) c ∘ₗ
      ((adIsometry hG (hu (unitCentralBond L c).2)).toLinearEquiv :
        LieSpace hG →ₗ[ℝ] LieSpace hG) =
      ((adIsometry hG (hu (scaleSite L c.2))).toLinearEquiv : LieSpace hG →ₗ[ℝ] LieSpace hG) ∘ₗ
        unitQcLie hG r L V c := by
    refine LinearMap.ext fun X ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact unitQcLie_gauge hG V hu c X
  have h' := congrArg (fun f ↦ |LinearMap.det f|) h
  simpa only [LinearMap.det_comp, abs_mul, LinearIsometryEquiv.abs_det_eq_one, one_mul,
    mul_one] using h'

/-- **The product `∏_c |det(L q_c)|⁻¹` is invariant** (Core, `eq:step-constant`). -/
theorem centralFactor_gauge (V : Config N (L * m)) (s : Finset (Fin 4 × Site m)) :
    centralFactor hG r L (V.gauge u) s = centralFactor hG r L V s :=
  Finset.prod_congr rfl fun c _ ↦ by rw [abs_det_unitQcLie_gauge hu]

/-- **The determinant of the linearising transformation is invariant** (Core, `eq:jacobian`):
`h ∂D̃/∂B` at `(V^u, Ad_u B)` is conjugated by `Ad_u`. -/
theorem linearisingDet_gauge (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisingDet hG r L S (V.gauge u) (lieAd hG S.starBonds hu B) =
      linearisingDet hG r L S V B := by
  set f := fun B ↦ unitH r L V S.coarse (unitD r L V B)
  set B₀ := unitProj r L V S.coarse (lieForm hG S.starBonds B)
  have hf : (fun B ↦ unitH r L (V.gauge u) S.coarse (unitD r L (V.gauge u) B)) =
      AdFCLE u ∘ f ∘ (AdFCLE u).symm := by
    funext B'
    have e := unitH_unitD_gauge (r := r) hu V S.coarse (AdF (fun z ↦ (u z)⁻¹) B')
    rw [AdF_inv] at e
    exact e
  have hconj : compressForms hG S.fine S.fine ((fderiv ℂ (AdFCLE u ∘ f ∘ (AdFCLE u).symm)
      (AdF u B₀)).toLinearMap.restrictScalars ℝ) =
      (lieAd hG S.fine hu : (S.fine → LieSpace hG) →ₗ[ℝ] _) ∘ₗ compressForms hG S.fine S.fine
        ((fderiv ℂ f B₀).toLinearMap.restrictScalars ℝ) ∘ₗ
          ((lieAd hG S.fine hu).symm : (S.fine → LieSpace hG) →ₗ[ℝ] _) := by
    refine LinearMap.ext fun X ↦ ?_
    obtain ⟨X, rfl⟩ := (lieAd hG S.fine hu).surjective X
    funext b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      lieAd_apply, compressForms_apply, LinearMap.restrictScalars_apply,
      ContinuousLinearMap.coe_coe, ← LieSpace.proj_Ad (hu _)]
    rw [ContinuousLinearEquiv.fderiv_comp_comp_symm_apply, lieForm_lieAd, ← AdF_eq_AdF1,
      AdFCLE_symm_apply, AdFCLE_symm_apply, AdF_inv', AdF_inv']
    rfl
  rw [linearisingDet, hf, lieForm_lieAd, ← AdF_eq_AdF1, unitProj_gauge V u _ fun _ ↦ hu _, hconj]
  refine (congrArg LinearMap.det (LinearMap.ext fun X ↦ ?_)).trans
    (LinearMap.det_conj (LinearMap.id - compressForms hG S.fine S.fine
      ((fderiv ℂ f B₀).toLinearMap.restrictScalars ℝ)) (lieAd hG S.fine hu))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    map_sub, LinearEquiv.apply_symm_apply]

/-- **The Jacobian `𝒥(W, B̃)` is invariant** (Core, `eq:jacobian`):
`𝒥` at `(V^u, Ad_u B̃)` is `𝒥` at `(V, B̃)`. -/
theorem fluctJacobian_gauge [CompactSpace G.carrier] (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) :
    fluctJacobian hG r L S (V.gauge u) (lieAd hG S.starBonds hu B) =
      fluctJacobian hG r L S V B := by
  simp only [fluctJacobian, centralFactor_gauge hu, linearisingDet_gauge hu,
    linearisedField_gauge hu, lieAd_apply, haarDensity_adIsometry]

end Jacobian

end WilsonLoop

end CoreLean
