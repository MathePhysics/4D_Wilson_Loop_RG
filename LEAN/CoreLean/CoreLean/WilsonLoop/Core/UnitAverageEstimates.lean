module

public import CoreLean.WilsonLoop.Core.UnitAverageLieC
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.GaugeGroup.Adjoint
public import CoreLean.UnitAverageQ
public import CoreLean.UnitRemainder

/-!
# The average on the unit lattice at one bond: `lem:unit-average-bond`(i), (ii), (iv)

The estimates of the average on the unit lattice at one bond `c` of the block lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`), for a configuration `V`
which is, after a gauge transformation `u` with values in `G` and `u(c_-) = 1`, the small field
`e^{iA}` on the bonds of the two blocks `B^1(c)` of `c` (`IsNearTrivialWith`,
`Core/UnitAverageNearTrivial.lean`): the holomorphy and the bounds of the left side `F` of
`eq:unit-average`, the form `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` and its inverse, the bounds
`eq:unit-remainder` of the remainder `C̃`, and the reality of `q_c` and `C̃`.  The objects
themselves are in `Core/UnitAverage.lean`; the fixed point `D̃` of part (iii) is in
`Core/UnitAverageFixedPoint.lean`.

## Main statements

* `lem:unit-average-bond`(iv): `unitQc_mapsTo_lie`, `unitC_apply_mem_lie`, from
  `Core/UnitAverageReal.lean`.
* `lem:unit-average-bond` on `𝔤^c`: `unitQc_mapsTo_lieC`, `unitC_apply_mem_lieC`, from
  `Core/UnitAverageLieC.lean`.
* Proved from the bound `1/4` of the matrix under the logarithm
  (`norm_blockAverage_mul_inv_sub_one_le`, `Core/UnitAverageNearTrivial.lean`), the form of `q_c`
  near the trivial field (`IsNearTrivialWith.exists_unitQc_eq_of_lt`,
  `Core/UnitAverageLinearPart.lean`), the statements above and upstream's lemmas: (i)
  `exists_unitQc_eq` (with `UnitAverageQ.E_small`, at any radius up to twice the Core's),
  `norm_unitAvgLog_apply_le_half`,
  `norm_unitAvgLog_apply_le_one` (`RegularAverages.norm_LogM_le`),
  `differentiableOn_unitAvgLog_apply`, `differentiableOn_unitAvgLog_apply_gauge` (upstream's
  holomorphy of `avgM`, through `Core/UnitAverageBridge.lean`), `norm_unitQ_apply_le`
  (`CauchyBanach.norm_fderiv_le`), `exists_inverse_unitQc`,
  `isUnit_unitQc`, `norm_inverse_unitQc_le` (`UnitAverageQ.q_inverse_bound`),
  `exists_unitQc_eq_of_lieC` (`E_c` is a map of `𝔤^c`); (ii) `norm_unitC_apply_le_of_lt`,
  `norm_unitC_apply_le` (`UnitRemainder.remainder_square`), `norm_unitC_apply_sub_le`
  (`UnitRemainder.remainder_lipschitz`), `norm_unitC2_apply_le_two_mul`, `norm_unitC2_apply_le`
  (a Cauchy estimate, `IsNearTrivialWith.norm_unitC2_apply_le_of_forall`, from the analyticity
  `IsNearTrivialWith.analyticOnNhd_unitC_apply`).

## Implementation notes

* **Upstream.**  The analytic content of (i) and (ii) is proved upstream in abstract form, for
  holomorphic maps of normed spaces: `CoreLean.UnitAverageQ` (the inverse of `q_c`),
  `CoreLean.UnitRemainder` (`eq:unit-remainder`).  They are applied on the normed space of the
  forms of the unit lattice with its supremum norm, which is at least `‖·‖_c`
  (`blockNorm_le_norm`), to `C̃(·)(c)` and to the restriction `1_{B^1(c)} B` of `B`, whose norm is
  `‖B‖_c` (`blockNorm_eq_norm_restrictOn`): `C̃(·)(c)` reads `B` on the bonds of `B^1(c)` only
  (`unitC_restrictOn`).
* **Holomorphy.**  Upstream's `UnitRemainder` asked for an analytic remainder; its two bounds of
  `eq:unit-remainder` now ask for a complex differentiable one, which is what (i) gives
  (`differentiableOn_unitAvgLog_apply`), Mathlib lacking the analyticity of holomorphic maps of
  several variables.  The bound of `C̃^{(2)}`, an iterated derivative, needs the analyticity,
  which `Core/BlockAverageAnalytic.lean` proves from upstream's analyticity of `avgM`.
* **What rests on a leaf.**  Nothing in this file: (i), (ii), and the statements on `𝔤` of (iv)
  and on `𝔤^c` rest on no leaf.
* **`𝔤^c`.**  The Core states the lemma for forms `A`, `B` with values in `𝔤^c`.  The hypothesis
  `IsNearTrivialWith` asks nothing of the values of `A`, and the statements hold for all forms
  `B`; the statements on `𝔤^c` and `𝔤` ask for these values where they are needed.  As in
  upstream's `Algebra`, the closure of `𝔤` under the bracket (`lem:lie-algebra`) is the hypothesis
  `G.LieInput`.

## References

* Core, `lem:average-domain`, `lem:unit-average-bond`, `def:coordinate-setting`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageEstimates

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-! ### `lem:unit-average-bond` -/

section Estimates

variable {G : GaugeGroup N} {c : Fin 4 × Site m}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)} {ρ : ℝ}

/-- **`lem:unit-average-bond`(i), a bound stronger than the source's `1`**: for `‖B‖_c < r_0`
the left side of `eq:unit-average` has a norm of at most `1/2`, by the bound `1/4` of the matrix
under the logarithm and `‖log W‖ ≤ 2‖W - 1‖` (upstream's `RegularAverages.norm_LogM_le`).  The
constant `1/2` is that of this proof; the Core's proof gives `-log(3/4)`.  This specialises
`IsNearTrivialWith.norm_unitAvgLog_apply_le_half` (any `ρ ≤ r_0/4`) to `ρ = r_0²/(32 L³)`. -/
theorem norm_unitAvgLog_apply_le_half (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 / 2 :=
  h.norm_unitAvgLog_apply_le_half hr hL hm
    (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos) hB

/-- **`lem:unit-average-bond`(i), the bound**: for `‖B‖_c < r_0` the left side of
`eq:unit-average` has a norm of at most `1` (`norm_unitAvgLog_apply_le_half`). -/
theorem norm_unitAvgLog_apply_le_one (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 :=
  (norm_unitAvgLog_apply_le_half hr hL hm h hB).trans (by norm_num)

/-- **`lem:unit-average-bond`(i), holomorphy in `B`**: the left side of `eq:unit-average` at `c`
is holomorphic on `‖B‖_c < r_0`.  There the loops of `e^{iB}V` lie strictly inside the ball of
radius `r_G` (`IsNearTrivialWith.avgLoopsLtAt_moveC`), where the block average is upstream's
analytic `avgM` (`Core/BlockAverageAnalytic.lean`), and the matrix under the logarithm lies within
`1/4` of `1`.  This specialises `IsNearTrivialWith.differentiableOn_unitAvgLog_apply` (any
`ρ ≤ r_0/4`) to `ρ = r_0²/(32 L³)`. -/
theorem differentiableOn_unitAvgLog_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      {B | blockNorm L c B < unitRadius r L} :=
  h.differentiableOn_unitAvgLog_apply hr hL hm
    (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos)

/-- **`lem:unit-average-bond`(i), holomorphy in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, the left side of `eq:unit-average` at `c` is holomorphic in `A` on
`‖A‖_c < r_0²/(32 L³)` (`unitNearRadius`), for `‖B‖_c < r_0`: at each such `A` the hypothesis of
the lemma holds (`isNearTrivialWith_gauge_moveC_one`), and the values of `(e^{iA})^{u⁻¹}` are
holomorphic in `A` (`differentiableAt_unitAvgLog_apply_comp`). -/
theorem differentiableOn_unitAvgLog_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitAvgLog r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} := by
  intro A₀ hA₀
  have hρ := unitNearRadius_le_unitRadius hr.pos hL.pos
  have h := isNearTrivialWith_gauge_moveC_one (G := G) hu hu₁ (le_of_lt hA₀)
  have hV : ∀ σ w, DifferentiableAt ℂ (fun A ↦
      ((((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) σ w : GLN) : Mat)) A₀ :=
    fun σ w ↦ Config.differentiableAt_gauge_apply
      (AverageHolo.differentiableAt_moveC_apply (fun _ _ ↦ differentiableAt_const _)
        differentiableAt_id) _ σ w
  exact (differentiableAt_unitAvgLog_apply_comp (B := fun _ ↦ B) hL hr.lt_one.le hV
    (differentiableAt_const _) (h.avgLoopsLtAt hr hL hm hρ) (h.avgLoopsLtAt_moveC hr hL hm hρ hB)
    ((norm_blockAverage_mul_inv_sub_one_le hr hL hm h hB).trans_lt
      (by norm_num))).differentiableWithinAt

/-- **`lem:unit-average-bond`(i), the form of `q_c`**: under the hypothesis of
`lem:unit-average-bond` with a radius `ρ ≤ r_0²/(16 L³)`, `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`, with
the first end `z_c` of the central bond and a linear map `E_c` of norm at most `1/4`.  As in the
Core's proof: the covariance `eq:unit-average-gauge`, the value `L⁻³` of the linear part at the
trivial field, `lem:holomorphic-estimates`(i) for `G(A', B) - G(0, B)` (upstream's
`RelativeAverage.holomorphic_estimates`), which give `‖E_c‖ ≤ 4 L³ ‖A‖_c / r_0²`
(`IsNearTrivialWith.exists_unitQc_eq_of_lt`), and the arithmetic of upstream's
`CoreLean.UnitAverageQ.E_small`.  The Core takes the radius `r_0²/(32 L³)`
(`unitNearRadius_le_two_mul`); up to twice that leaves room for the configurations `e^{iB'}V^ref`
(`IsNearTrivialWith.move`).  On `𝔤^c`, `exists_unitQc_eq_of_lieC`. -/
theorem exists_unitQc_eq (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  have h0 := unitRadius_pos hr.pos hL.pos
  obtain ⟨E, hE, hq⟩ := h.exists_unitQc_eq_of_lt hr hL hm (hρ.trans_lt
    (by linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos]))
  refine ⟨E, hE.trans ?_, hq⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  have hA : blockNorm L c A / 2 ≤ unitRadius r L ^ 2 / (32 * L ^ 3) := by
    have := h.blockNorm_le.trans hρ
    unfold unitNearRadius at this
    linarith
  calc 4 * (L : ℝ) ^ 3 * blockNorm L c A / unitRadius r L ^ 2
      = 8 * L ^ 3 * (blockNorm L c A / 2) / unitRadius r L ^ 2 := by ring
    _ ≤ 1 / 4 := UnitAverageQ.E_small hL0 h0 hA

/-- **`lem:unit-average-bond`(i): `L q_c` has an inverse of norm at most `2 L³`**, for a radius
`ρ ≤ r_0²/(16 L³)`: from `L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` (`exists_unitQc_eq`) by the series
of Neumann and `‖Ad_{u(z_c)}⁻¹‖ ≤ 1`, upstream's `CoreLean.UnitAverageQ.q_inverse_bound`. -/
theorem exists_inverse_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ W : Mat →L[ℂ] Mat, (L : ℂ) • unitQc r L V c * W = 1 ∧
      W * ((L : ℂ) • unitQc r L V c) = 1 ∧ ‖W‖ ≤ 2 * L ^ 3 := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm h hρ
  set w := u (unitCentralBond L c).2
  have hw : w ∈ G.carrier := h.apply_unitCentralBond_mem hL hm
  rcases subsingleton_or_nontrivial Mat with hN | hN
  · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, by rw [norm_zero]; positivity⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  have e : (L : ℂ) • unitQc r L V c = ((L : ℝ) ^ 3)⁻¹ • ((1 + E) * RelativeAverage.AdL w) := by
    ext1 Z
    have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
    simp only [smul_apply, hq, smul_smul, mul_apply_eq_comp,
      add_apply, one_apply_eq_self, RelativeAverage.AdL_apply]
    rw [← Complex.coe_smul]
    congr 1
    push_cast
    field_simp
  obtain ⟨W, h1, h2, hn⟩ := UnitAverageQ.q_inverse_bound hL0 hE (Ad := RelativeAverage.AdL w)
    (Adinv := RelativeAverage.AdL w⁻¹) (by ext1 Z; simp [← Ad_mul]) (by ext1 Z; simp [← Ad_mul])
    (RelativeAverage.norm_AdL_le_one_of_mem G (G.carrier.inv_mem hw))
  exact ⟨W, e ▸ h1, e ▸ h2, hn⟩

/-- **`lem:unit-average-bond`(i): `q_c` is invertible**, for a radius `ρ ≤ r_0²/(16 L³)` (by
`exists_unitQc_eq` and the series of Neumann, `exists_inverse_unitQc`). -/
theorem isUnit_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L) :
    IsUnit ((L : ℂ) • unitQc r L V c) :=
  have ⟨W, h1, h2, _⟩ := exists_inverse_unitQc hr hL hm h hρ
  ⟨⟨_, W, h1, h2⟩, rfl⟩

/-- **`lem:unit-average-bond`(i): `‖(L q_c)⁻¹‖ ≤ 2 L³`**, for a radius `ρ ≤ r_0²/(16 L³)`: the
norm of `(L q_c)⁻¹` as an operator on `M_N(ℂ)` with its operator norm
(`exists_inverse_unitQc`). -/
theorem norm_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ‖Ring.inverse ((L : ℂ) • unitQc r L V c)‖ ≤ 2 * L ^ 3 := by
  obtain ⟨W, h1, h2, hn⟩ := exists_inverse_unitQc hr hL hm h hρ
  rwa [show (L : ℂ) • unitQc r L V c = ((⟨_, W, h1, h2⟩ : (Mat →L[ℂ] Mat)ˣ) : Mat →L[ℂ] Mat)
    from rfl, Ring.inverse_unit]

/-- **`δ_c (L q_c)⁻¹ z` has a norm of at most `2 L³ ‖z‖`** (Core, the proof of
`lem:unit-average-bond`(iii)). -/
theorem norm_single_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (z : Mat) :
    ‖Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)‖ ≤
      2 * L ^ 3 * ‖z‖ := by
  rw [Form1.norm_single]
  exact (ContinuousLinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right (norm_inverse_unitQc_le hr hL hm h unitNearRadius_le_two_mul)
      (norm_nonneg _))

/-- **`lem:unit-average-bond`(i): `‖L (Q̃ B)(c)‖ ≤ ‖B‖_c / r_0`**: Cauchy's estimate at `0` for
`F(·)(c)`, holomorphic and bounded by `1/2` on the ball of radius `r_0`
(upstream's `CauchyBanach.norm_fderiv_le`), applied to `1_{B^1(c)} B`, whose norm is `‖B‖_c`. -/
theorem norm_unitQ_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L V B c.1 c.2‖ ≤ blockNorm L c B / unitRadius r L := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have hD := CauchyBanach.norm_fderiv_le (M := 1 / 2) h0
    ((differentiableOn_unitAvgLog_apply hr hL hm h).mono fun _ ↦ blockNorm_lt_of_mem_ball)
    (fun _ hX ↦ norm_unitAvgLog_apply_le_half hr hL hm h (blockNorm_lt_of_mem_ball hX))
    (X := 0) (by rw [norm_zero]; positivity)
  rw [← unitQ_restrictOn hL hm B, unitQ_apply, smul_smul, mul_inv_cancel₀ hL', one_smul,
    blockNorm_eq_norm_restrictOn]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (hD.trans_eq ?_) (norm_nonneg _)
  field_simp

/-! #### `eq:unit-remainder`, from upstream's `CoreLean.UnitRemainder`

The function `g(B) = C̃(B)(c)` of the proof of `lem:unit-average-bond`(ii) is holomorphic on
`‖B‖_c < r_0`, bounded there by `2`, and vanishes at `0` with its derivative, by (i).  On the
normed space of the forms, whose norm is at least `‖·‖_c` (`blockNorm_le_norm`), upstream's
abstract bounds apply to it; by the locality of `C̃` (`unitC_restrictOn`) they apply to `B` through
the restriction `1_{B^1(c)} B`, whose norm is `‖B‖_c` (`blockNorm_eq_norm_restrictOn`). -/

/-- **`C̃(·)(c)` is analytic on `‖B‖_c < r_0`** under the hypothesis of `lem:unit-average-bond`
with `‖A‖_c ≤ ρ ≤ r_0/4`: `F(·)(c)` is, and `L Q̃(·)(c)` is linear. -/
theorem IsNearTrivialWith.analyticOnNhd_unitC_apply {ρ : ℝ}
    (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L / 4) :
    AnalyticOnNhd ℂ (fun B ↦ unitC r L V B c.1 c.2) {B | blockNorm L c B < unitRadius r L} :=
  fun B hB ↦ (h.analyticOnNhd_unitAvgLog_apply hr hL hm hρ B hB).sub
    ((Form1.eval c ∘L ((L : ℂ) • unitQ r L V)).analyticAt B)

/-- `C̃(·)(c)` is holomorphic on `‖B‖_c < r_0` (by `lem:unit-average-bond`(i)). -/
theorem differentiableOn_unitC_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitC r L V B c.1 c.2) {B | blockNorm L c B < unitRadius r L} :=
  (h.analyticOnNhd_unitC_apply hr hL hm
    (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos)).differentiableOn

/-- `‖C̃(B)(c)‖ ≤ 2` for `‖B‖_c < r_0` (Core, the proof of `lem:unit-average-bond`(ii), by (i)). -/
theorem norm_unitC_apply_le_two (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitC r L V B c.1 c.2‖ ≤ 2 := by
  have h1 := norm_unitAvgLog_apply_le_one hr hL hm h hB
  have h2 := (norm_unitQ_apply_le hr hL hm h B).trans
    ((div_le_one (unitRadius_pos hr.pos hL.pos)).2 hB.le)
  calc ‖unitC r L V B c.1 c.2‖ =
        ‖unitAvgLog r L V B c.1 c.2 - (L : ℂ) • unitQ r L V B c.1 c.2‖ := rfl
    _ ≤ 1 + 1 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 2 := by norm_num

/-- `C̃(·)(c)` vanishes to the second order at `0` (by `lem:unit-average-bond`(i)). -/
theorem hasFDerivAt_unitC_apply_zero (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    HasFDerivAt (fun B ↦ unitC r L V B c.1 c.2) (0 : Form1 N (L * m) →L[ℂ] Mat) 0 :=
  hasFDerivAt_unitC_apply hL.pos.ne' <|
    (differentiableOn_unitAvgLog_apply hr hL hm h).differentiableAt <|
      (isOpen_setOf_blockNorm_lt c _).mem_nhds (by simpa using unitRadius_pos hr.pos hL.pos)

/-- `C̃(·)(c)` is holomorphic on the ball of radius `r_0` of the forms. -/
theorem differentiableOn_unitC_apply_ball (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitC r L V B c.1 c.2) (Metric.ball 0 (unitRadius r L)) :=
  (differentiableOn_unitC_apply hr hL hm h).mono fun _ ↦ blockNorm_lt_of_mem_ball

/-- **`eq:unit-remainder`, the bound on the ball of radius `r_0`**: for `‖B‖_c < r_0`,
`‖C̃(B)(c)‖ ≤ 4 ‖B‖_c² / r_0²`; upstream's `CoreLean.UnitRemainder.remainder_square` applied to
`1_{B^1(c)} B`.  The Core states it for `‖B‖_c ≤ r_0/4` (`norm_unitC_apply_le`). -/
theorem norm_unitC_apply_le_of_lt (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitC r L V B c.1 c.2‖ ≤ 4 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  rw [blockNorm_eq_norm_restrictOn] at hB
  rw [← unitC_restrictOn hL hm, blockNorm_eq_norm_restrictOn]
  exact UnitRemainder.remainder_square (unitRadius_pos hr.pos hL.pos)
    (differentiableOn_unitC_apply_ball hr hL hm h)
    (fun _ hX ↦ norm_unitC_apply_le_two hr hL hm h (blockNorm_lt_of_mem_ball hX)) (by simp)
    (hasFDerivAt_unitC_apply_zero hr hL hm h) (mem_ball_zero_iff.2 hB)

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the bound**: for `‖B‖_c ≤ r_0/4`,
`‖C̃(B)(c)‖ ≤ 4 ‖B‖_c² / r_0²` (`norm_unitC_apply_le_of_lt`, from upstream's
`CoreLean.UnitRemainder.remainder_square`). -/
theorem norm_unitC_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2‖ ≤ 4 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 :=
  norm_unitC_apply_le_of_lt hr hL hm h
    (hB.trans_lt (by linarith [unitRadius_pos hr.pos hL.pos]))

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the Lipschitz bound**: for
`‖B‖_c, ‖B'‖_c ≤ r_0/4`,
`‖C̃(B)(c) - C̃(B')(c)‖ ≤ 16/r_0² · max{‖B‖_c, ‖B'‖_c} ‖B - B'‖_c`: upstream's
`CoreLean.UnitRemainder.remainder_lipschitz` applied to `1_{B^1(c)} B` and `1_{B^1(c)} B'`. -/
theorem norm_unitC_apply_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B B' : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4)
    (hB' : blockNorm L c B' ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2 - unitC r L V B' c.1 c.2‖ ≤
      16 / unitRadius r L ^ 2 * max (blockNorm L c B) (blockNorm L c B') *
        blockNorm L c (B - B') := by
  rw [blockNorm_eq_norm_restrictOn] at hB hB'
  rw [← unitC_restrictOn hL hm B, ← unitC_restrictOn hL hm B', blockNorm_eq_norm_restrictOn c B,
    blockNorm_eq_norm_restrictOn c B', blockNorm_eq_norm_restrictOn c (B - B'), map_sub]
  exact UnitRemainder.remainder_lipschitz (unitRadius_pos hr.pos hL.pos)
    (differentiableOn_unitC_apply_ball hr hL hm h)
    (fun _ hX ↦ norm_unitC_apply_le_two hr hL hm h (blockNorm_lt_of_mem_ball hX))
    (hasFDerivAt_unitC_apply_zero hr hL hm h).fderiv hB hB'

/-- **The Cauchy estimate of `C̃^{(2)}`** (Core, the proof of `lem:unit-average-bond`(ii)): under
the hypothesis of `lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, if `‖C̃(B)(c)‖ ≤ M` for
`‖B‖_c < r_0`, then `‖C̃^{(2)}(B)(c)‖ ≤ M ‖B‖_c² / r_0²` for every form `B`: the Cauchy estimate
of the second derivative along the line `t ↦ t B`, which stays in `‖·‖_c < r_0` for
`|t| ‖B‖_c < r_0` (`AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line`). -/
theorem IsNearTrivialWith.norm_unitC2_apply_le_of_forall {ρ : ℝ}
    (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L / 4) {M : ℝ}
    (hM : ∀ B, blockNorm L c B < unitRadius r L → ‖unitC r L V B c.1 c.2‖ ≤ M)
    (B : Form1 N (L * m)) :
    ‖unitC2 r L V B c.1 c.2‖ ≤ M * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  have hline : ∀ t : ℂ, ‖t‖ * blockNorm L c B < unitRadius r L →
      blockNorm L c (0 + t • B) < unitRadius r L := fun t ht ↦ by
    rwa [zero_add, blockNorm_smul]
  have hk := (h.analyticOnNhd_unitC_apply hr hL hm hρ).norm_iteratedFDeriv_apply_le_of_line
    (blockNorm_nonneg c B) (unitRadius_pos hr.pos hL.pos) hline (fun t ht ↦ hM _ (hline t ht)) 2
  rw [unitC2, norm_smul, norm_inv, Complex.norm_ofNat]
  calc 2⁻¹ * ‖iteratedFDeriv ℂ 2 (fun B ↦ unitC r L V B c.1 c.2) 0 fun _ ↦ B‖
      ≤ 2⁻¹ * ((Nat.factorial 2 : ℝ) * M * blockNorm L c B ^ 2 / unitRadius r L ^ 2) :=
        mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = M * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
        rw [Nat.factorial_two]; push_cast; ring

/-- **The part of the second order, with the constant of the Cauchy estimate**:
`‖C̃^{(2)}(B)(c)‖ ≤ 2 ‖B‖_c² / r_0²` for every form `B`, from the bound `2` of `C̃(·)(c)` on
`‖B‖_c < r_0` (`IsNearTrivialWith.norm_unitC2_apply_le_of_forall`). -/
theorem norm_unitC2_apply_le_two_mul (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖unitC2 r L V B c.1 c.2‖ ≤ 2 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 :=
  h.norm_unitC2_apply_le_of_forall hr hL hm (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos)
    (fun _ hB ↦ norm_unitC_apply_le_two hr hL hm h hB) B

/-- **`lem:unit-average-bond`(ii), the part of the second order**:
`‖C̃^{(2)}(B)(c)‖ ≤ 8 ‖B‖_c² / r_0²`.  The Core states it for `‖B‖_c ≤ r_0/4`; it holds for all
`B`, with the constant `2` (`norm_unitC2_apply_le_two_mul`). -/
theorem norm_unitC2_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖unitC2 r L V B c.1 c.2‖ ≤ 8 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 :=
  (norm_unitC2_apply_le_two_mul hr hL hm h B).trans <| by
    gcongr
    norm_num

/-- **`lem:unit-average-bond`(iv), `q_c` is real**: if `A` has values in `𝔤`, `q_c` maps `𝔤` to
itself; the case `ρ = r_0²/(32 L³)` of `IsNearTrivialWith.unitQc_mapsTo_lie`
(`Core/UnitAverageReal.lean`, with the repair of the Core's proof described there).  As for the
statements on `𝔤^c`, the hypothesis `G.LieInput` (`𝔤` closed under addition and the bracket,
`lem:lie-algebra`) stands for the Core's `G` compact connected, under which it holds
(`GaugeGroup.lieInput_of_isClosed`); it is true without the hypothesis (Yamabe's theorem), which
is out of scope here. -/
theorem unitQc_mapsTo_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    Set.MapsTo (unitQc r L V c) G.lie G.lie :=
  h.unitQc_mapsTo_lie hG hr hL hm (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos) hA

/-- **`lem:unit-average-bond`(iv), `C̃` is real**: if `A` and `B` have values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c < r_0`, then `C̃(B)(c) ∈ 𝔤`; the case `ρ = r_0²/(32 L³)` of
`IsNearTrivialWith.unitC_apply_mem_lie` (`Core/UnitAverageReal.lean`).  The hypothesis
`G.LieInput` is as in `unitQc_mapsTo_lie`. -/
theorem unitC_apply_mem_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lie :=
  h.unitC_apply_mem_lie hG hr hL hm (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos) hA hBg
    hB

/-! #### The statements on `𝔤^c`

The Core states `lem:unit-average-bond` for forms `A` and `B` with values in `𝔤^c`, and its
objects as maps of `𝔤^c`.  The objects here being defined on all of `M_N(ℂ)`, the following say
that they preserve `𝔤^c`.  The Core gives no argument for them; they are proved by continuing the
statements on `𝔤` along complex lines through `A` and `B` (`Core/UnitAverageLieC.lean`).  As in
upstream's `Algebra`, the closure of `𝔤` under the bracket (`lem:lie-algebra`) is the hypothesis
`G.LieInput`. -/

/-- **`lem:unit-average-bond`(i), `q_c` is a map of `𝔤^c`**: if `A` has values in `𝔤^c` on the
bonds of `B^1(c)`, `q_c` maps `𝔤^c` to itself; the case `ρ = r_0²/(32 L³)` of
`IsNearTrivialWith.unitQc_mapsTo_lieC` (any `ρ < r_0/4`, `Core/UnitAverageLieC.lean`). -/
theorem unitQc_mapsTo_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC) :
    Set.MapsTo (unitQc r L V c) G.lieC G.lieC :=
  h.unitQc_mapsTo_lieC hG hr hL hm (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos) hA

/-- **`lem:unit-average-bond`(i), `E_c` is a map of `𝔤^c`**: if `A` has values in `𝔤^c` on the
bonds of `B^1(c)`, the map `E_c` of `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` (`exists_unitQc_eq`) maps
`𝔤^c` to itself, as the Core's `E_c`, a linear map of `𝔤^c`: on `𝔤^c` it is
`E_c = L⁴ q_c Ad_{u(z_c)}⁻¹ - I`, and `q_c` (`unitQc_mapsTo_lieC`) and `Ad_{u(z_c)}⁻¹`, with
`u(z_c) ∈ G` (`IsNearTrivialWith.apply_unitCentralBond_mem`), preserve `𝔤^c`. -/
theorem exists_unitQc_eq_of_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ Set.MapsTo E G.lieC G.lieC ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm h hρ
  refine ⟨E, hE, fun W hW ↦ ?_, hq⟩
  set w := u (unitCentralBond L c).2
  have hw : w⁻¹ ∈ G.carrier := G.carrier.inv_mem (h.apply_unitCentralBond_mem hL hm)
  have hZ : Ad w⁻¹ W ∈ G.lieC := G.Ad_mem_lieC_of_mem_carrier hw hW
  have hAd : Ad w (Ad w⁻¹ W) = W := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hL4 : ((L : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL.pos.ne')
  have e : E W = ((L : ℂ) ^ 4) • unitQc r L V c (Ad w⁻¹ W) - W := by
    rw [hq, hAd, smul_smul, mul_inv_cancel₀ hL4, one_smul, add_sub_cancel_left]
  rw [e]
  exact (GaugeGroup.lieCSubmodule hG).sub_mem
    ((GaugeGroup.lieCSubmodule hG).smul_mem _ (h.unitQc_mapsTo_lieC hG hr hL hm (hρ.trans_lt
      (by linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos,
        unitRadius_pos hr.pos hL.pos])) hA hZ)) hW

/-- **`lem:unit-average-bond`(ii), `C̃` on `𝔤^c`**: if `A` and `B` have values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c < r_0`, then `C̃(B)(c) ∈ 𝔤^c`; the case `ρ = r_0²/(32 L³)` of
`IsNearTrivialWith.unitC_apply_mem_lieC` (any `ρ < r_0/4`, `Core/UnitAverageLieC.lean`). -/
theorem unitC_apply_mem_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lieC :=
  h.unitC_apply_mem_lieC hG hr hL hm (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos) hA hBg
    hB

end Estimates

end UnitAverageEstimates

end WilsonLoop

end CoreLean
