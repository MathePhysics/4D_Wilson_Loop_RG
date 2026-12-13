import CoreLean.WilsonLoop.Core.JacobianFactor
import CoreLean.WilsonLoop.Core.UnitAverageCovariance
import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.TraceLog

/-!
# The logarithm `𝗓_c` of the first factor of the Jacobian — `lem:jacobian-factor`

At a complex configuration `𝐕` near the identity, the map `q_c` of `def:unit-average`(ii) of the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` on `𝔤^c`, for
a gauge transformation `u` with values in `G` and `‖E_c‖ ≤ 1/4`.  The Core defines

`𝗓_c(𝐕) = -tr log (I + E_c)`, `E_c = L⁴ q_c Ad_{u(z_c)}⁻¹ - I`, (`eq:jacobian-term`)

with the logarithm given by its series, and shows that it does not depend on `u`
(`lem:jacobian-factor`(i)).  This file defines `E_c` and `𝗓_c` at every configuration and proves
the parts of `lem:jacobian-factor` which follow from the series alone.

## Main definitions

* `CoreLean.WilsonLoop.jacobianDefect L q w`: `E_c = L⁴ q Ad_w⁻¹ - I`, a complex linear map of
  the matrices, for a complex linear map `q` of the matrices (`q_c`) and an invertible matrix `w`
  in place of `u(z_c)`.
* `CoreLean.WilsonLoop.IsJacobianGauge G L q w`: `w ∈ G`, and `E_c` maps `𝔤^c` to itself with a
  norm of at most `1/4` there (the condition on `u` of `lem:jacobian-factor`(i)).
* `CoreLean.WilsonLoop.jacobianMap hG L q w`: `E_c` as a linear map of `𝔤^c` (`0` where it does
  not map `𝔤^c` to itself).
* `CoreLean.WilsonLoop.jacobianTermWith hG L q w`: `-tr log (I + E_c)` (`eq:jacobian-term`).
* `CoreLean.WilsonLoop.jacobianTerm hG r L V c`: the Core's `𝗓_c(𝐕)`, `jacobianTermWith` at
  `q = q_c(V)` (`unitQc`) and a chosen `w` with `IsJacobianGauge`, and `0` where there is none.

## Main statements

* `CoreLean.WilsonLoop.IsNearTrivialWith.isJacobianGauge`: under the hypothesis of
  `lem:unit-average-bond` with a form with values in `𝔤^c`, `u(z_c)` satisfies `IsJacobianGauge`,
  and `jacobianDefect` at `u(z_c)` is the map `E_c` of `exists_unitQc_eq_of_lieC`.
* `CoreLean.WilsonLoop.norm_jacobianTerm_le`: `|𝗓_c| ≤ d/3` (`lem:jacobian-factor`(ii)), at every
  configuration.
* `CoreLean.WilsonLoop.IsJacobianGauge.exp_neg_jacobianTermWith`:
  `e^{-𝗓_c} = det (I + E_c)` on `𝔤^c` (the proof of `lem:jacobian-factor`(ii)).
* `CoreLean.WilsonLoop.jacobianTerm_congr_config`: `𝗓_c` reads the configuration on the bonds of
  the two blocks `B^1(c)` only.
* `CoreLean.WilsonLoop.jacobianDefect_eq_of_eq`: `E_c` is the map `E` of any factorisation
  `q = L⁻⁴ (I + E) Ad_w`.
* `CoreLean.WilsonLoop.IsJacobianGauge.jacobianTermWith_eq` (`sorry`): the independence of the
  gauge, `lem:jacobian-factor`(i); then `IsJacobianGauge.jacobianTerm_eq`.
* `CoreLean.WilsonLoop.exists_differentiableOn_jacobianTerm_moveC` (`sorry`): the holomorphy of
  `X ↦ 𝗓_c(e^{iX}V)` (`lem:jacobian-factor`(iii)).
* `CoreLean.WilsonLoop.jacobianTerm_gauge` (`sorry`): the gauge invariance
  (`lem:jacobian-factor`(v)).
* `CoreLean.WilsonLoop.IsRealNearTrivial.exists_isJacobianGauge`: a gauge of (i) at a real
  configuration.
* `CoreLean.WilsonLoop.IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm` (`sorry`): at a real
  configuration `𝗓_c` is the real number `realJacobianTerm` (`lem:jacobian-factor`(iv)).

## Implementation notes

* **The map `q` as the argument.**  `E_c`, the condition on the gauge and `-tr log (I + E_c)`
  depend on the configuration through `q_c` only; they are defined for any complex linear map `q`
  of the matrices, and `jacobianTerm` evaluates them at `q_c(V)`.  The locality of `𝗓_c` is then
  that of `q_c` (`unitQc_congr_config`).

* **Only `u(z_c)` enters.**  The Core quantifies over gauge transformations `u` of the sites of
  `Δ'_c` with values in `G` and `u(c_-) = 1`; `E_c` depends on `u(z_c)` only.  `IsJacobianGauge`
  asks for `w ∈ G` in place of `u(z_c)`, which allows at least the Core's values, so the
  independence (`IsJacobianGauge.jacobianTermWith_eq`) is at least as strong as (i); its proof in
  the Core uses only `u(z_c), u'(z_c) ∈ G`.
* **The norm.**  The norm of `E_c` is its operator norm on `𝔤^c` for the operator norm of the
  matrices (`Matrix.Norms.L2Operator`), as in the Core, written as `‖E_c Z‖ ≤ ‖Z‖/4` for `Z ∈ 𝔤^c`.
* **The dimension.**  The trace is taken on `𝔤^c`, whose complex dimension is the Core's
  `d = dim_ℝ 𝔤` (`GaugeGroup.finrank_lieCSubmodule`); the bound of (ii) is stated with `dim_ℝ 𝔤`.
* **The domain of (iii).**  As in the Core, `‖X‖_c + ρ < c_um` for a constant `c_um > 0` which
  is asserted to exist, with the hypothesis of `lem:unit-average-bond` with a real form and the
  radius `ρ` in place of the Core's plaquette bound `α`.
* **Not yet here.**  The form `(det(L q_c))⁻¹ = L^{3d} e^{𝗓_c}` of (ii), which needs
  `det Ad_w = 1` on `𝔤^c`.

## References

* Core, `lem:jacobian-factor`, `eq:jacobian-term`, `def:unit-average`(ii),
  `lem:unit-average-bond`(i).
-/

open Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open GaugeGroup RelativeAverage

section Definitions

variable {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)
  (q : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)

/-- **The map `E_c = L⁴ q Ad_w⁻¹ - I`** of `lem:jacobian-factor`(i) (Core), for a complex linear
map `q` of the matrices, the map `q_c` of `def:unit-average`(ii), and an invertible matrix `w` in
place of `u(z_c)`. -/
def jacobianDefect (w : GLN) : Mat →L[ℂ] Mat :=
  ((L : ℂ) ^ 4) • (q ∘L AdL w⁻¹) - 1

variable (G) in
/-- **The condition on the gauge in `lem:jacobian-factor`(i)** (Core): `w ∈ G`, in place of
`u(z_c)`, and `E_c = L⁴ q Ad_w⁻¹ - I` (`jacobianDefect`) maps `𝔤^c` to itself with a norm of at
most `1/4` there, for the operator norm of the matrices. -/
structure IsJacobianGauge (w : GLN) : Prop where
  mem : w ∈ G.carrier
  mapsTo : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC
  norm_apply_le : ∀ Z ∈ G.lieC, ‖jacobianDefect L q w Z‖ ≤ 1 / 4 * ‖Z‖

open scoped Classical in
/-- **`E_c` as a linear map of `𝔤^c`** (Core, `lem:jacobian-factor`(i)): the restriction of
`jacobianDefect` to `𝔤^c` where it maps `𝔤^c` to itself, and `0` otherwise. -/
def jacobianMap (w : GLN) : Module.End ℂ (G.lieCSubmodule hG) :=
  if h : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC then
    (jacobianDefect L q w : Mat →ₗ[ℂ] Mat).restrict (p := G.lieCSubmodule hG)
      (q := G.lieCSubmodule hG) h
  else 0

/-- **`-tr log (I + E_c)`** (Core, `eq:jacobian-term`) for the gauge value `w`, with the logarithm
given by its series (`LinearMap.traceLogOneAdd`) and the trace on `𝔤^c`. -/
def jacobianTermWith (w : GLN) : ℂ :=
  -(jacobianMap hG L q w).traceLogOneAdd

end Definitions

open scoped Classical in
/-- **The logarithm `𝗓_c(𝐕)` of the first factor of the Jacobian** (Core, `eq:jacobian-term`,
`lem:jacobian-factor`): `-tr log (I + E_c)`, `E_c = L⁴ q_c Ad_w⁻¹ - I` with the map `q_c` of
`def:unit-average`(ii) at `V` (`unitQc`), at a gauge value `w` with `IsJacobianGauge`, chosen; by
`lem:jacobian-factor`(i) (`IsJacobianGauge.jacobianTerm_eq`) every such `w` gives the same number.
Where there is none the value is the junk value `0`. -/
def jacobianTerm {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)]
    (V : Config N (L * m)) (c : Fin 4 × Site m) : ℂ :=
  if h : ∃ w, IsJacobianGauge G L (unitQc r L V c) w then
    jacobianTermWith hG L (unitQc r L V c) h.choose
  else 0

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {V : Config N (L * m)} {c : Fin 4 × Site m}
  {q : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ} {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### The map `E_c` -/

theorem jacobianDefect_apply (Z : Mat) :
    jacobianDefect L q w Z = ((L : ℂ) ^ 4) • q (Ad w⁻¹ Z) - Z :=
  rfl

/-- `E_c` is determined by `q`: if `q Z = L⁻⁴ (Ad_w Z + E (Ad_w Z))` for every matrix `Z`, then
`E = L⁴ q Ad_w⁻¹ - I`. -/
theorem jacobianDefect_eq_of_eq (hL : L ≠ 0) {E : Mat →L[ℂ] Mat}
    (hq : ∀ Z, q Z = ((L : ℂ) ^ 4)⁻¹ • (Ad w Z + E (Ad w Z))) :
    jacobianDefect L q w = E := by
  ext1 Y
  have hL4 : ((L : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL)
  have hAd : Ad w (Ad w⁻¹ Y) = Y := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [jacobianDefect_apply, hq, hAd, smul_inv_smul₀ hL4, add_sub_cancel_left]

theorem jacobianMap_apply (hw : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC)
    (Z : G.lieCSubmodule hG) :
    (jacobianMap hG L q w Z : Mat) = jacobianDefect L q w Z := by
  simp only [jacobianMap, hw, ↓reduceDIte]
  rfl

/-! ### The gauge of `lem:jacobian-factor`(i) -/

/-- **Under the hypothesis of `lem:unit-average-bond`, `u(z_c)` is a gauge of
`lem:jacobian-factor`(i)** (Core, the first two steps of its proof): if the form `A` has values in
`𝔤^c` on the bonds of `B^1(c)`, then `w = u(z_c) ∈ G` and `E_c = L⁴ q_c Ad_w⁻¹ - I` is the map of
`q_c = L⁻⁴ (I + E_c) Ad_w` (`exists_unitQc_eq_of_lieC`), which maps `𝔤^c` to itself with a norm of
at most `1/4`.  For a radius `ρ ≤ r_0²/(16 L³)`, as in `exists_unitQc_eq_of_lieC`. -/
theorem IsNearTrivialWith.isJacobianGauge (hG : G.LieInput) {ρ : ℝ} {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)}
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → A σ x ∈ G.lieC) :
    IsJacobianGauge G L (unitQc r L V c) (u (unitCentralBond L c).2) := by
  obtain ⟨E, hE, hE𝔤, hq⟩ := exists_unitQc_eq_of_lieC hG hr hL hm h hρ hA
  have hD := jacobianDefect_eq_of_eq hL.pos.ne' hq
  refine ⟨h.apply_unitCentralBond_mem hL hm, hD ▸ hE𝔤, fun Z _ ↦ hD ▸ ?_⟩
  exact (E.le_opNorm Z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg Z))

/-- Under the hypothesis of `lem:unit-average-bond` with a form with values in `𝔤^c`, a gauge of
`lem:jacobian-factor`(i) exists (`IsNearTrivialWith.isJacobianGauge`). -/
theorem IsNearTrivialWith.exists_isJacobianGauge (hG : G.LieInput) {ρ : ℝ} {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)} (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → A σ x ∈ G.lieC) :
    ∃ w, IsJacobianGauge G L (unitQc r L V c) w :=
  ⟨_, h.isJacobianGauge hG hr hL hm hρ hA⟩

/-! ### `|𝗓_c| ≤ d/3` and `e^{-𝗓_c} = det (I + E_c)` -/

namespace IsJacobianGauge

/-- On `𝔤^c`, `‖E_c Z‖ ≤ ‖Z‖/4` for the linear map `jacobianMap` of `𝔤^c`. -/
theorem norm_jacobianMap_apply_le (hw : IsJacobianGauge G L q w) (Z : G.lieCSubmodule hG) :
    ‖((jacobianMap hG L q w Z : G.lieCSubmodule hG) : Mat)‖ ≤ 1 / 4 * ‖(Z : Mat)‖ := by
  rw [jacobianMap_apply hG hw.mapsTo]
  exact hw.norm_apply_le Z Z.2

/-- **`|-tr log (I + E_c)| ≤ d/3`** (Core, `lem:jacobian-factor`(ii)), `d = dim_ℝ 𝔤 = dim_ℂ 𝔤^c`
(`GaugeGroup.finrank_lieCSubmodule`): the eigenvalues of `E_c^k` have a modulus of at most
`4^{-k}`, and `(1/4)/(1 - 1/4) = 1/3` (`LinearMap.norm_traceLogOneAdd_le`). -/
theorem norm_jacobianTermWith_le (hw : IsJacobianGauge G L q w) :
    ‖jacobianTermWith hG L q w‖ ≤ finrank ℝ (LieSpace hG) / 3 := by
  rw [jacobianTermWith, norm_neg, ← finrank_lieCSubmodule hG]
  refine (LinearMap.norm_traceLogOneAdd_le (ι := (G.lieCSubmodule hG).subtype) _
    Subtype.val_injective (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    (hw.norm_jacobianMap_apply_le hG)).trans_eq ?_
  ring

/-- **`e^{-𝗓_c} = det (I + E_c)`** (Core, the proof of `lem:jacobian-factor`(ii)), with the
determinant of the complex linear map of `𝔤^c`: `exp tr log (I + T) = det (I + T)` for `‖T‖ < 1`
(`LinearMap.exp_traceLogOneAdd_of_norm_comp_le`). -/
theorem exp_neg_jacobianTermWith (hw : IsJacobianGauge G L q w) :
    NormedSpace.exp (-jacobianTermWith hG L q w) =
      LinearMap.det (1 + jacobianMap hG L q w) := by
  rw [jacobianTermWith, neg_neg]
  exact LinearMap.exp_traceLogOneAdd_of_norm_comp_le (ι := (G.lieCSubmodule hG).subtype)
    Subtype.val_injective _ (by norm_num : (1 / 4 : ℝ) < 1) (hw.norm_jacobianMap_apply_le hG)

/-- **The independence of the gauge** (Core, `lem:jacobian-factor`(i)): two gauge values `w`,
`w'` with `IsJacobianGauge` give the same number `-tr log (I + E_c)`.

This needs only `w, w' ∈ G`, hence unitary, for every map `q`: no connectedness of `G` and no
normalisation `u(c_-) = 1` of the Core's gauge transformations, which is why it is stated for all
`w ∈ G` in place of the values `u(z_c)`.

The Core's proof: `I + E'_c = (I + E_c) O` with `O = Ad_h`, `h = w w'⁻¹ ∈ G`, an isometry of `𝔤^c`
with `‖O - I‖ ≤ 2/3`; `tr log O = 0`, `O` being the complexification of an orthogonal map of `𝔤`
near `I`; and `t ↦ tr log ((I + t E_c) O) - tr log (I + t E_c)` is continuous on `[0, 1]`, with
values in `2πiℤ` (its exponential is `det O = 1`), and `0` at `t = 0`. -/
theorem jacobianTermWith_eq {w' : GLN} (hw : IsJacobianGauge G L q w)
    (hw' : IsJacobianGauge G L q w') :
    jacobianTermWith hG L q w = jacobianTermWith hG L q w' := by
  sorry

/-- **`𝗓_c(𝐕) = -tr log (I + E_c)` at every gauge of `lem:jacobian-factor`(i)** (Core,
`eq:jacobian-term`): by the independence of the gauge
(`IsJacobianGauge.jacobianTermWith_eq`). -/
theorem jacobianTerm_eq (hw : IsJacobianGauge G L (unitQc r L V c) w) :
    jacobianTerm hG r L V c = jacobianTermWith hG L (unitQc r L V c) w := by
  have h : ∃ w, IsJacobianGauge G L (unitQc r L V c) w := ⟨w, hw⟩
  simp only [jacobianTerm, h, ↓reduceDIte]
  exact h.choose_spec.jacobianTermWith_eq hG hw

end IsJacobianGauge

/-- **`|𝗓_c(𝐕)| ≤ d/3`** (Core, `lem:jacobian-factor`(ii)), `d = dim_ℝ 𝔤`, at every
configuration: at a gauge of (i) by `IsJacobianGauge.norm_jacobianTermWith_le`, and the junk value
`0` otherwise. -/
theorem norm_jacobianTerm_le :
    ‖jacobianTerm hG r L V c‖ ≤ finrank ℝ (LieSpace hG) / 3 := by
  rw [jacobianTerm]
  split_ifs with h
  · exact h.choose_spec.norm_jacobianTermWith_le hG
  · rw [norm_zero]
    positivity

/-- **`e^{-𝗓_c} = det (I + E_c)`** (Core, the proof of `lem:jacobian-factor`(ii)) at every gauge
`w` of `lem:jacobian-factor`(i), with the determinant of the complex linear map of `𝔤^c`. -/
theorem IsJacobianGauge.exp_neg_jacobianTerm (hw : IsJacobianGauge G L (unitQc r L V c) w) :
    NormedSpace.exp (-jacobianTerm hG r L V c) =
      LinearMap.det (1 + jacobianMap hG L (unitQc r L V c) w) := by
  rw [hw.jacobianTerm_eq hG, hw.exp_neg_jacobianTermWith hG]

/-- **Locality of `𝗓_c`**: two configurations which agree on the bonds of the two blocks `B^1(c)`
have the same `𝗓_c` (`unitQc_congr_config`). -/
theorem jacobianTerm_congr_config (hL : Odd L) (hm : 2 ≤ m) {V' : Config N (L * m)}
    (h : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → V σ x = V' σ x) :
    jacobianTerm hG r L V c = jacobianTerm hG r L V' c := by
  unfold jacobianTerm
  rw [unitQc_congr_config hL hm h]

/-- **Gauge invariance of `𝗓_c`** (Core, `lem:jacobian-factor`(v)): for a gauge transformation
`u` whose values at `c_-` and at the first end `z_c` of the central bond lie in `G`,
`𝗓_c(V^u) = 𝗓_c(V)`.  Stated at every configuration: the Core states it under the hypothesis of
`lem:jacobian-factor` and for `u` with values in `G` on the sites of `Δ'_c`.

The Core's proof: with `g = u(c_-)`, `q_c(V^u) Ad_{u(z_c)} = Ad_g q_c(V)` (`unitQc_gauge`), so that
`w'' = g w u(z_c)⁻¹ ∈ G` is a gauge for `V^u` whenever `w` is one for `V`, with
`E''_c = Ad_g E_c Ad_g⁻¹` (of the same norm, `Ad_g` being an isometry), and
`tr log (I + E''_c) = tr log (I + E_c)` (`LinearMap.traceLogOneAdd_conj`); and conversely with
`u⁻¹`. -/
theorem jacobianTerm_gauge (u : Site (L * m) → GLN) (hu₀ : u (scaleSite L c.2) ∈ G.carrier)
    (hu₁ : u (unitCentralBond L c).2 ∈ G.carrier) :
    jacobianTerm hG r L (V.gauge u) c = jacobianTerm hG r L V c := by
  sorry

/-! ### The real case -/

/-- **A gauge of `lem:jacobian-factor`(i) at a real configuration**: under the hypothesis of
`lem:unit-average-bond` at `c` with a form with values in `𝔤 ⊆ 𝔤^c` and a radius
`ρ ≤ r_0²/(16 L³)` (`IsNearTrivialWith.exists_isJacobianGauge`). -/
theorem IsRealNearTrivial.exists_isJacobianGauge (hG : G.LieInput) {ρ : ℝ} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ w, IsJacobianGauge G L (unitQc r L V c) w := by
  obtain ⟨u, A, h, hA⟩ := h
  exact h.exists_isJacobianGauge hG hr hL hm hρ fun σ x hx hx' ↦ G.lie_subset_lieC (hA σ x hx hx')

/-- **`𝗓_c(e^{iX}V)` is holomorphic in `X`** (Core, `lem:jacobian-factor`(iii)): there is a
constant `c_um > 0` (depending on `r`, `L`, `m` and `G`) such that, whenever `V` satisfies the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and the radius `ρ`, the
function `X ↦ 𝗓_c(e^{iX}V)` (`AverageHolo.moveC`) of the forms `X` with values in `𝔤^c` is
holomorphic on the open set of the `X` with `‖X‖_c + ρ < c_um`.  This is the Core's shape, with
the domain `α + ‖X‖_∞ ≤ c_um` of `lem:unit-maps`, `ρ` in place of `α`.

The expected value is `c_um = min (1/6) ((4/3) r_0²/(32 L³))`, for which `e^{iX}V` satisfies the
hypothesis of `lem:unit-average-bond` with the radius `(3/2)(‖X‖_c + ρ) ≤ r_0²/(16 L³)` of
`exists_unitQc_eq_of_lieC` (`IsNearTrivialWith.move`), subject to the smallness that upstream's
`psi_mem` needs for the moved form `Ψ(X^u, A)` to have values in `𝔤^c`.

The Core's proof: with the gauge transformation `u` of `V` alone, `E_c = F(Ψ(X^u, A))` is
holomorphic in `X`, and so is the trace of the series of `log (I + E_c)`, which converges
uniformly for `‖E_c‖ ≤ 1/4`. -/
theorem exists_differentiableOn_jacobianTerm_moveC (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) :
    ∃ c_um > 0, ∀ (V : Config N (L * m)) (ρ : ℝ), IsRealNearTrivial L G V c ρ →
      DifferentiableOn ℂ
        (fun X : Fin 4 → Site (L * m) → G.lieCSubmodule hG ↦
          jacobianTerm hG r L (AverageHolo.moveC V fun σ x ↦ (X σ x : Mat)) c)
        {X | blockNorm L c (fun σ x ↦ (X σ x : Mat)) + ρ < c_um} := by
  sorry

/-- **At a real configuration `𝗓_c` is real** (Core, `lem:jacobian-factor`(iv)): under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤`, `𝗓_c(V)` is the real
number `realJacobianTerm hG r L V c = -log (L^{3d} |det(L q_c)|)`, with the determinant of the
real linear map `L q_c` of `𝔤`.  For a radius `ρ ≤ r_0²/(16 L³)`, as in
`IsRealNearTrivial.exists_unitQcLie_eq`.

The Core's proof: `E_c` is the complex linear extension of a real linear map `E'_c` of `𝔤`, so
that `tr_ℂ E_c^k = tr_ℝ E'^k_c` and `tr log (I + E_c) = log det (I + E'_c)`, with
`det (I + E'_c) = L^{3d} |det(L q_c)|` (`IsRealNearTrivial.exists_mul_abs_det_unitQcLie_eq`). -/
theorem IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm {ρ : ℝ} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    jacobianTerm hG r L V c = realJacobianTerm hG r L V c := by
  sorry

end WilsonLoop

end CoreLean
