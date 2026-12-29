module

public import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Covariance and locality of the average on the unit lattice: `eq:unit-average-gauge`

The left side `F(V; B)(c) = (1/i) log(M(e^{iB}V)(c) M(V)(c)⁻¹)` of `eq:unit-average` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-average`), its linear part `L Q̃` and the
map `q_c` are local and covariant in the configuration `V` (the proof of
`lem:unit-average-bond`, "Covariance"):

* they read `V` on the bonds of the two blocks `B^1(c)` of `c` only (`lem:average`(ii));
* under a gauge transformation `u` whose value at `c_-` lies in `G`, with `B^u = Ad_u B`,
  `F(V^u; B^u)(c) = Ad_{u(c_-)} F(V; B)(c)` (`lem:average`(iii)), and the same for `Q̃`; with
  `u(c_-) = 1` this is `eq:unit-average-gauge`.

Under the hypothesis of `lem:unit-average-bond` (`IsNearTrivialWith`: `V^u = e^{iA}` on the bonds
of `B^1(c)`, `u(c_-) = 1`), these two facts move `F`, `Q̃` and `q_c` at `V` to the small field
`e^{iA}`: `F(V; B)(c) = F(e^{iA}; B^u)(c)` and `q_c(V) = q_c(e^{iA}) Ad_{u(z_c)}`.

## Main statements

* `CoreLean.WilsonLoop.unitAvgLog_congr_config`, `unitQ_congr_config`, `unitQc_congr_config`,
  `unitC_congr_config`, `unitH_congr_config`, `unitProj_congr_config`: locality in the
  configuration.
* `CoreLean.RelativeAverage.AdF_single`: `Ad_u δ_b Z = δ_b Ad_{u(b_-)} Z`.
* `CoreLean.RelativeAverage.AdFCLE`: `Ad_u` on the `1`-forms as a continuous linear equivalence,
  next to upstream's `CoreLean.AdCLE` (`Psi.lean`) on the matrices, with its `simp` lemmas
  `CoreLean.AdCLE_apply`, `AdCLE_symm_apply`, `coe_AdCLE`.
* `CoreLean.RelativeAverage.AdF_eq_AdF1`: upstream's two adjoint actions on the `1`-forms agree.
* `CoreLean.WilsonLoop.unitAvgLog_gauge`, `unitQ_gauge`, `unitQc_gauge`: covariance.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_eq`,
  `IsNearTrivialWith.unitQ_apply_eq`, `IsNearTrivialWith.unitQc_apply_eq`: under the hypothesis
  of `lem:unit-average-bond`, `F`, `Q̃` and `q_c` at `c` are those of `e^{iA}` (`moveC 1 A`),
  composed with `Ad_u`; `IsNearTrivialWith.apply_eq_gauge_moveC_one`: on the bonds of `B^1(c)`,
  `V` is `(e^{iA})^{u⁻¹}`.

## Implementation notes

* The covariance asks only `u(c_-) ∈ G`, as `Config.blockAverage_gauge` does: the values of `u`
  elsewhere are any invertible matrices.  The Core uses it with `u(c_-) = 1`.
* The logarithm commutes with every conjugation (upstream's `LogM_Ad`, the logarithm series), so
  that no bound on the matrix under the logarithm is needed for the covariance.
* The covariance of `Q̃` is that of the derivative at `0`, through the continuous linear
  equivalences `Ad_u` of the forms and `Ad_{u(c_-)}` of the matrices; it needs no
  differentiability.

## References

* Core, `lem:average`(ii), (iii), `def:unit-average`, `lem:unit-average-bond` (its proof,
  `eq:unit-average-gauge`).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `Ad_u δ_b Z = δ_b Ad_{u(b_-)} Z`: the gauge transform of a form carried by one positive bond
is carried by that bond. -/
theorem RelativeAverage.AdF_single {n : ℕ} (u : Site n → GLN) (b : Fin 4 × Site n) (Z : Mat) :
    RelativeAverage.AdF u (Form1.single b Z) = Form1.single b (Ad (u b.2) Z) := by
  funext σ w
  simp only [RelativeAverage.AdF, Form1.single_apply]
  split_ifs with hb
  · rw [← hb]
  · simp [Ad]

/-! ### `Ad` as continuous linear equivalences -/

@[simp]
theorem AdCLE_apply (w : GLN) (X : Mat) : AdCLE w X = Ad w X :=
  rfl

@[simp]
theorem AdCLE_symm_apply (w : GLN) (X : Mat) : (AdCLE w).symm X = Ad w⁻¹ X :=
  rfl

@[simp]
theorem coe_AdCLE (w : GLN) : (AdCLE w : Mat →L[ℂ] Mat) = RelativeAverage.AdL w :=
  rfl

/-- Upstream's two adjoint actions of a gauge transformation on the `1`-forms agree. -/
@[simp]
theorem RelativeAverage.AdF_eq_AdF1 {n : ℕ} (u : Site n → GLN) (B : Form1 N n) :
    RelativeAverage.AdF u B = AdF1 u B :=
  rfl

namespace RelativeAverage

/-- **`B ↦ Ad_u B` as a continuous linear equivalence** of the `1`-forms, with the inverse
`Ad_{u⁻¹}`. -/
def AdFCLE {n : ℕ} [NeZero n] (u : Site n → GLN) : Form1 N n ≃L[ℂ] Form1 N n :=
  ContinuousLinearEquiv.equivOfInverse (AdFL u) (AdFL fun z ↦ (u z)⁻¹) (AdF_inv' u) (AdF_inv u)

@[simp]
theorem AdFCLE_apply {n : ℕ} [NeZero n] (u : Site n → GLN) (B : Form1 N n) :
    AdFCLE u B = AdF u B :=
  rfl

@[simp]
theorem AdFCLE_symm_apply {n : ℕ} [NeZero n] (u : Site n → GLN) (B : Form1 N n) :
    (AdFCLE u).symm B = AdF (fun z ↦ (u z)⁻¹) B :=
  rfl

end RelativeAverage

namespace WilsonLoop

open AverageHolo RelativeAverage

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-! ### Locality in the configuration -/

/-- **Locality of `F` in the configuration** (Core, the proof of `lem:unit-average-bond`, from
`lem:average`(ii)): two configurations which agree on the positive bonds with both ends in
`B^1(c_-) ∪ B^1(c_+)` have the same left side of `eq:unit-average` at `c`, for an odd `L` and a
block lattice with two points per side. -/
theorem unitAvgLog_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)} {μ : Fin 4}
    {y : Site m}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → V σ w = V' σ w)
    (B : Form1 N (L * m)) :
    unitAvgLog r L V B μ y = unitAvgLog r L V' B μ y := by
  unfold unitAvgLog
  rw [Config.blockAverage_congr hL hm (U := moveC V B) (U' := moveC V' B)
    fun σ w hw hw' ↦ by simp only [moveC, h σ w hw hw'], Config.blockAverage_congr hL hm h]

/-- **Locality of `Q̃` in the configuration**: two configurations which agree on the bonds of
`B^1(c)` have the same `(Q̃ B)(c)`. -/
theorem unitQ_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)} {μ : Fin 4}
    {y : Site m}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → V σ w = V' σ w)
    (B : Form1 N (L * m)) :
    unitQ r L V B μ y = unitQ r L V' B μ y := by
  simp only [unitQ_apply]
  rw [show (fun B' ↦ unitAvgLog r L V B' μ y) = fun B' ↦ unitAvgLog r L V' B' μ y from
    funext fun B' ↦ unitAvgLog_congr_config hL hm h B']

/-- **Locality of `q_c` in the configuration**: two configurations which agree on the bonds of
`B^1(c)` have the same `q_c`. -/
theorem unitQc_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {c : Fin 4 × Site m}
    (h : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w = V' σ w) :
    unitQc r L V c = unitQc r L V' c := by
  ext1 Z
  exact unitQ_congr_config hL hm h _

/-- **Locality of `C̃` in the configuration**: two configurations which agree on the bonds of
`B^1(c)` have the same `C̃(B)(c)` (`unitAvgLog_congr_config`, `unitQ_congr_config`). -/
theorem unitC_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)} {μ : Fin 4}
    {y : Site m}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → V σ w = V' σ w)
    (B : Form1 N (L * m)) :
    unitC r L V B μ y = unitC r L V' B μ y := by
  simp only [unitC, Pi.sub_apply, Pi.smul_apply, unitAvgLog_congr_config hL hm h,
    unitQ_congr_config hL hm h]

/-- **Locality of `h`** (Core, `def:unit-average`(ii)): two configurations which agree on the
bonds of the blocks `B^1(c)`, `c ∈ cs`, have the same map `h` (`unitQc_congr_config`). -/
theorem unitH_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {cs : Finset (Fin 4 × Site m)}
    (h : ∀ c ∈ cs, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w) :
    unitH r L V cs = unitH r L V' cs := by
  refine ContinuousLinearMap.ext fun μ ↦ ?_
  rw [unitH_apply, unitH_apply]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [unitQc_congr_config hL hm (h c hc)]

/-- **Locality of `C`** (Core, `def:unit-average`(iii)): two configurations which agree on the
bonds of the blocks `B^1(c)`, `c ∈ cs`, have the same map `C = 1 - h L Q̃`, since `h` reads only
the values of `L Q̃ B` at the bonds of `cs` (`unitH_congr`, `unitH_congr_config`,
`unitQ_congr_config`). -/
theorem unitProj_congr_config (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {cs : Finset (Fin 4 × Site m)}
    (h : ∀ c ∈ cs, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w) :
    unitProj r L V cs = unitProj r L V' cs := by
  refine ContinuousLinearMap.ext fun B ↦ ?_
  rw [unitProj_apply, unitProj_apply, unitH_congr_config hL hm h]
  refine congrArg (B - ·) (unitH_congr fun c hc ↦ ?_)
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    unitQ_congr_config hL hm (h c hc)]

/-! ### Covariance -/

/-- **Covariance of `F`** (Core, the proof of `lem:unit-average-bond`, `eq:unit-average-gauge`,
from `lem:average`(iii)): for a gauge transformation `u` whose value at `c_-` lies in `G`,
`F(V^u; Ad_u B)(c) = Ad_{u(c_-)} F(V; B)(c)`.  The matrix under the logarithm is conjugated by
`u(c_-)`, and the logarithm series commutes with conjugations (`CoreLean.LogM_Ad`). -/
theorem unitAvgLog_gauge {G : GaugeGroup N} (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) (hu : u (scaleSite L y) ∈ G.carrier) :
    unitAvgLog r L (V.gauge u) (AdF u B) μ y = Ad (u (scaleSite L y)) (unitAvgLog r L V B μ y) := by
  have : NeZero m := ⟨right_ne_zero_of_mul (NeZero.ne (L * m))⟩
  unfold unitAvgLog
  rw [moveC_gauge, Config.blockAverage_gauge r L _ u μ y hu,
    Config.blockAverage_gauge r L V u μ y hu]
  set w := u (scaleSite L y)
  set w' := u (scaleSite L (y + unit m μ))
  have e : w * (moveC V B).blockAverage r L μ y * w'⁻¹ * (w * V.blockAverage r L μ y * w'⁻¹)⁻¹ =
      w * ((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹) * w⁻¹ := by
    group
  rw [e, show ∀ X : GLN, ((w * X * w⁻¹ : GLN) : Mat) = Ad w (X : Mat) from fun X ↦ by
    simp [Ad], CoreLean.LogM_Ad, Ad_smul]

/-- **Covariance of `Q̃`**: for a gauge transformation `u` whose value at `c_-` lies in `G`,
`(Q̃(V^u) Ad_u B)(c) = Ad_{u(c_-)} (Q̃(V) B)(c)`: the derivative at `0` of the covariance of `F`
(`unitAvgLog_gauge`), through the continuous linear equivalences `Ad_u` and `Ad_{u(c_-)}`. -/
theorem unitQ_gauge {G : GaugeGroup N} (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) (hu : u (scaleSite L y) ∈ G.carrier) :
    unitQ r L (V.gauge u) (AdF u B) μ y = Ad (u (scaleSite L y)) (unitQ r L V B μ y) := by
  have hf : (fun B' ↦ unitAvgLog r L (V.gauge u) B' μ y) =
      AdCLE (u (scaleSite L y)) ∘ (fun B' ↦ unitAvgLog r L V B' μ y) ∘ (AdFCLE u).symm := by
    funext B'
    have e := unitAvgLog_gauge (r := r) V u (AdF (fun z ↦ (u z)⁻¹) B') μ y hu
    rw [AdF_inv] at e
    exact e
  rw [unitQ_apply, unitQ_apply, hf, ContinuousLinearEquiv.fderiv_comp_comp_symm_apply, map_zero]
  simp only [AdFCLE_symm_apply, AdF_inv', Ad_smul]
  rfl

/-- **Covariance of `q_c`**: for a gauge transformation `u` whose value at `c_-` lies in `G`,
`q_c(V^u) Ad_{u(z_c)} = Ad_{u(c_-)} q_c(V)`, with the first end `z_c` of the central bond. -/
theorem unitQc_gauge {G : GaugeGroup N} (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (c : Fin 4 × Site m) (Z : Mat) (hu : u (scaleSite L c.2) ∈ G.carrier) :
    unitQc r L (V.gauge u) c (Ad (u (unitCentralBond L c).2) Z) =
      Ad (u (scaleSite L c.2)) (unitQc r L V c Z) := by
  rw [unitQc_apply, unitQc_apply, ← AdF_single, unitQ_gauge V u _ c.1 c.2 hu]

/-! ### Under the hypothesis of `lem:unit-average-bond` -/

variable {G : GaugeGroup N} {V : Config N (L * m)} {c : Fin 4 × Site m} {ρ : ℝ}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-- Under the hypothesis of `lem:unit-average-bond`, `V^u` is `e^{iA} = moveC 1 A` on the bonds of
`B^1(c)`. -/
theorem IsNearTrivialWith.gauge_apply_eq_moveC (h : IsNearTrivialWith L G V c ρ u A) {σ : Fin 4}
    {w : Site (L * m)} (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    V.gauge u σ w = moveC 1 A σ w := by
  rw [h.gauge_eq σ w hw hw']
  simp [moveC]

/-- Under the hypothesis of `lem:unit-average-bond`, `V` is `(e^{iA})^{u⁻¹}` on the bonds of
`B^1(c)`: the configuration of `isNearTrivialWith_gauge_moveC_one`, determined by `u` and `A`. -/
theorem IsNearTrivialWith.apply_eq_gauge_moveC_one (h : IsNearTrivialWith L G V c ρ u A)
    {σ : Fin 4} {w : Site (L * m)} (hw : blockPair L c.1 c.2 w)
    (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    V σ w = (moveC 1 A).gauge (fun w ↦ (u w)⁻¹) σ w := by
  have e : V σ w = (u w)⁻¹ * V.gauge u σ w * u (w + unit _ σ) := by
    simp [Config.gauge, mul_assoc]
  rw [e, h.gauge_eq σ w hw hw']
  simp [Config.gauge, moveC]

/-- **`eq:unit-average-gauge` under the hypothesis of `lem:unit-average-bond`**:
`F(V; B)(c) = F(e^{iA}; B^u)(c)`, `B^u = Ad_u B`, for an odd `L` and a block lattice with two
points per side (`unitAvgLog_gauge` with `u(c_-) = 1`, and the locality in the configuration). -/
theorem IsNearTrivialWith.unitAvgLog_apply_eq (h : IsNearTrivialWith L G V c ρ u A) (hL : Odd L)
    (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    unitAvgLog r L V B c.1 c.2 = unitAvgLog r L (moveC 1 A) (AdF u B) c.1 c.2 := by
  have hG : u (scaleSite L c.2) ∈ G.carrier := h.apply_minus ▸ G.carrier.one_mem
  rw [← unitAvgLog_congr_config hL hm (fun σ w hw hw' ↦ h.gauge_apply_eq_moveC hw hw'),
    unitAvgLog_gauge V u B c.1 c.2 hG, h.apply_minus, Ad_one]

/-- **`Q̃` under the hypothesis of `lem:unit-average-bond`**:
`(Q̃(V) B)(c) = (Q̃(e^{iA}) B^u)(c)`. -/
theorem IsNearTrivialWith.unitQ_apply_eq (h : IsNearTrivialWith L G V c ρ u A) (hL : Odd L)
    (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    unitQ r L V B c.1 c.2 = unitQ r L (moveC 1 A) (AdF u B) c.1 c.2 := by
  have hG : u (scaleSite L c.2) ∈ G.carrier := h.apply_minus ▸ G.carrier.one_mem
  rw [← unitQ_congr_config hL hm (fun σ w hw hw' ↦ h.gauge_apply_eq_moveC hw hw'),
    unitQ_gauge V u B c.1 c.2 hG, h.apply_minus, Ad_one]

/-- **`q_c` under the hypothesis of `lem:unit-average-bond`** (Core, the proof of
`lem:unit-average-bond`(i)): `q_c(V) Z = q_c(e^{iA}) Ad_{u(z_c)} Z`, with the first end `z_c` of
the central bond. -/
theorem IsNearTrivialWith.unitQc_apply_eq (h : IsNearTrivialWith L G V c ρ u A) (hL : Odd L)
    (hm : 2 ≤ m) (Z : Mat) :
    unitQc r L V c Z = unitQc r L (moveC 1 A) c (Ad (u (unitCentralBond L c).2) Z) := by
  rw [unitQc_apply, unitQc_apply, ← AdF_single, h.unitQ_apply_eq hL hm]

end WilsonLoop

end CoreLean
