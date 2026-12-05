import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.UnitAverageBond

/-!
# The fixed point `D̃` of `lem:unit-average-bond`(iii)

The fixed point `D̃(B)(c)` of the map `Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)` in the ball of radius
`a_7` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`(iii)), under the
hypothesis of the lemma (`IsNearTrivialWith`, `Core/UnitAverageNearTrivial.lean`): its existence,
uniqueness and bound, its holomorphy in `B` and in `A` at a fixed `u`, its part of the second
order, and its reality (part (iv)).  The estimates of `q_c` and `C̃` it rests on are in
`Core/UnitAverageEstimates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.unitFixedMap`, `unitD`: the map `Φ_c` and its fixed point `D̃(B)(c)` in the
  ball of radius `a_7`.

## Main statements

* `existsUnique_unitFixedPoint`, `norm_le_of_unitFixedPoint`, `norm_unitD_apply_le`: exactly one
  fixed point with `‖z‖ ≤ a_7`, of norm at most `C_ul ‖B‖_c²` (upstream's
  `UnitAverageBond.unit_fixed_point`, `unit_fixed_bound`).
* `lem:unit-average-bond`(iii), (iv), sorried: `differentiableOn_unitD_apply`,
  `differentiableOn_unitD_apply_gauge`, `iteratedFDeriv_two_unitD_apply`,
  `mem_lie_of_unitFixedPoint`, `mem_lieC_of_unitFixedPoint`; from them `unitD_apply_mem_lie`,
  `unitD_apply_mem_lieC`.

## Implementation notes

* **Total definitions.**  `D̃(B)(c)` is the unique fixed point of `Φ_c` in the ball of radius
  `a_7` of `M_N(ℂ)`, and zero where there is not exactly one.  Being unique in that ball, it is
  unique in the ball of `𝔤^c`, where it lies (`unitD_apply_mem_lieC`).

## References

* Core, `lem:unit-average-bond`(iii), (iv), `prop:unit-linearising`.
-/

open Matrix Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageFixedPoint

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-! ### The fixed point `D̃` -/

variable (r L V)

/-- **The map `Φ_c`** (Core, the proof of `lem:unit-average-bond`(iii)):
`Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)`, where `δ_c Z` is the form with the value `Z` at the
central bond `b_0(c)` and `0` on the other bonds (`Form1.single`).  Its fixed point in the ball
of radius `a_7` is `D̃(B)(c)` (`unitD`). -/
def unitFixedMap (c : Fin 4 × Site m) (B : Form1 N (L * m)) (z : Mat) : Mat :=
  unitC r L V
    (B - Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) c.1 c.2

open Classical in
/-- **The fixed point `D̃`** (Core, `lem:unit-average-bond`(iii)): `D̃(B)(c)` is the unique
solution `z` of `z = C̃(B - δ_c (L q_c)⁻¹ z)(c)` (`unitFixedMap`) with `‖z‖ ≤ a_7`, and `0` at the
bonds where there is not exactly one such solution; under the hypothesis of the lemma there is
exactly one for `‖B‖_c ≤ a_7` (`existsUnique_unitFixedPoint`).  Proposition `unit-linearising`(ii)
of the Core assembles these values over the bonds of a setting into the solution of
`D̃(B) = C̃(B - h D̃(B))`. -/
def unitD (B : Form1 N (L * m)) : Form1 N m := fun μ y ↦
  if h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V (μ, y) B z then
    h.exists.choose else 0

variable {r L V}

/-- Where the fixed point problem at `c` has exactly one solution in the ball of radius `a_7`,
`D̃(B)(c)` is that solution. -/
theorem unitD_apply_spec {c : Fin 4 × Site m} {B : Form1 N (L * m)}
    (h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitFixedRadius r L ∧
      unitD r L V B c.1 c.2 = unitFixedMap r L V c B (unitD r L V B c.1 c.2) := by
  have e : unitD r L V B c.1 c.2 = h.exists.choose := by simp only [unitD, h, ↓reduceDIte]
  rw [e]
  exact h.exists.choose_spec

/-- Where the fixed point problem at `c` has exactly one solution in the ball of radius `a_7`,
every solution in that ball is `D̃(B)(c)`. -/
theorem unitD_apply_eq {c : Fin 4 × Site m} {B : Form1 N (L * m)}
    (h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) (hfix : z = unitFixedMap r L V c B z) :
    unitD r L V B c.1 c.2 = z :=
  h.unique (unitD_apply_spec h) ⟨hz, hfix⟩

section Estimates

variable {G : GaugeGroup N} {c : Fin 4 × Site m}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-! #### The fixed point, from upstream's `CoreLean.UnitAverageBond`

Upstream's abstract fixed point problem `z = 𝒞(B - ι z)` is taken on the normed space of the forms,
with `𝒞 = C̃(·)(c)`, `ι z = δ_c (L q_c)⁻¹ z` and `1_{B^1(c)} B` in the place of `B`; the bounds of
`eq:unit-remainder` it asks for hold on the ball of radius `r_0/4` of the forms, whose norm is at
least `‖·‖_c`. -/

/-- `eq:unit-remainder`, the bound, for the supremum norm of the forms. -/
theorem norm_unitC_apply_le_of_norm_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {X : Form1 N (L * m)} (hX : ‖X‖ ≤ unitRadius r L / 4) :
    ‖unitC r L V X c.1 c.2‖ ≤ 4 * ‖X‖ ^ 2 / unitRadius r L ^ 2 := by
  have hc := blockNorm_le_norm c X
  refine (norm_unitC_apply_le hr hL hm h (hc.trans hX)).trans ?_
  gcongr
  exact apply_nonneg _ _

/-- `eq:unit-remainder`, the Lipschitz bound, for the supremum norm of the forms. -/
theorem norm_unitC_apply_sub_le_of_norm_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {X X' : Form1 N (L * m)} (hX : ‖X‖ ≤ unitRadius r L / 4) (hX' : ‖X'‖ ≤ unitRadius r L / 4) :
    ‖unitC r L V X c.1 c.2 - unitC r L V X' c.1 c.2‖ ≤
      16 / unitRadius r L ^ 2 * max ‖X‖ ‖X'‖ * ‖X - X'‖ := by
  refine (norm_unitC_apply_sub_le hr hL hm h ((blockNorm_le_norm c X).trans hX)
    ((blockNorm_le_norm c X').trans hX')).trans ?_
  have hr0 := unitRadius_pos hr.pos hL.pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (max_le_max (blockNorm_le_norm c X) (blockNorm_le_norm c X')) (by positivity))
    (blockNorm_le_norm c _) (apply_nonneg _ _) (by positivity)

/-- The map `Φ_c` reads `B` on the bonds of `B^1(c)` only:
`Φ_c(z) = C̃(1_{B^1(c)} B - δ_c (L q_c)⁻¹ z)(c)`, upstream's `𝒞(B - ι z)`. -/
theorem unitFixedMap_eq_restrictOn (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) (z : Mat) :
    unitFixedMap r L V c B z = unitC r L V (Form1.restrictOn (blockPair L c.1 c.2) B -
      Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) c.1 c.2 :=
  unitC_apply_congr hL hm fun _ _ hw hw' ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      Form1.restrictOn_apply_of_mem B ⟨hw, hw'⟩]

/-- **`lem:unit-average-bond`(iii), the fixed point**: for `‖B‖_c ≤ a_7` the equation
`z = C̃(B - δ_c (L q_c)⁻¹ z)(c)` (`unitFixedMap`) has exactly one solution with `‖z‖ ≤ a_7`, the
value `D̃(B)(c)` of `unitD` (`unitD_apply_spec_of_le`, `unitD_apply_eq_of_le`): upstream's
`CoreLean.UnitAverageBond.unit_fixed_point`.  Its holomorphy and its part of the second order:
`differentiableOn_unitD_apply`, `differentiableOn_unitD_apply_gauge`,
`iteratedFDeriv_two_unitD_apply`. -/
theorem existsUnique_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z := by
  obtain ⟨z, ⟨hz, hfix⟩, huniq⟩ := UnitAverageBond.unit_fixed_point (Nat.one_le_cast.2 hL.pos)
    (unitRadius_pos hr.pos hL.pos) (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ ↦ norm_unitC_apply_le_of_norm_le hr hL hm h)
    (fun _ _ ↦ norm_unitC_apply_sub_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB
  exact ⟨z, ⟨hz, hfix.symm.trans (unitFixedMap_eq_restrictOn hL hm B z).symm⟩,
    fun z' hz' ↦ huniq z' ⟨hz'.1, (unitFixedMap_eq_restrictOn hL hm B z').symm.trans hz'.2.symm⟩⟩

/-- **`lem:unit-average-bond`(iii), the bound of the fixed point**:
`‖D̃(B)(c)‖ ≤ C_ul ‖B‖_c²`: upstream's `CoreLean.UnitAverageBond.unit_fixed_bound`. -/
theorem norm_le_of_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) :
    ‖z‖ ≤ unitConst r L * blockNorm L c B ^ 2 := by
  rw [unitFixedMap_eq_restrictOn hL hm] at hfix
  have hb := UnitAverageBond.unit_fixed_bound (Nat.one_le_cast.2 hL.pos)
    (unitRadius_pos hr.pos hL.pos) (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ ↦ norm_unitC_apply_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB hz hfix.symm
  rw [unitConst, blockNorm_eq_norm_restrictOn]
  exact hb.trans_eq (by ring)

/-- **`lem:unit-average-bond`(iii)**: for `‖B‖_c ≤ a_7`, `D̃(B)(c)` is a fixed point of `Φ_c` in
the ball of radius `a_7`. -/
theorem unitD_apply_spec_of_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitFixedRadius r L ∧
      unitD r L V B c.1 c.2 = unitFixedMap r L V c B (unitD r L V B c.1 c.2) :=
  unitD_apply_spec (existsUnique_unitFixedPoint hr hL hm h hB)

/-- **`lem:unit-average-bond`(iii)**: for `‖B‖_c ≤ a_7`, every fixed point of `Φ_c` in the ball
of radius `a_7` is `D̃(B)(c)`. -/
theorem unitD_apply_eq_of_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) (hfix : z = unitFixedMap r L V c B z) :
    unitD r L V B c.1 c.2 = z :=
  unitD_apply_eq (existsUnique_unitFixedPoint hr hL hm h hB) hz hfix

/-- **`lem:unit-average-bond`(iii), the bound of `D̃`**: `‖D̃(B)(c)‖ ≤ C_ul ‖B‖_c²` for
`‖B‖_c ≤ a_7`. -/
theorem norm_unitD_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitConst r L * blockNorm L c B ^ 2 :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  norm_le_of_unitFixedPoint hr hL hm h hB hD.1 hD.2

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `B`**: `D̃(·)(c)` is holomorphic on
`‖B‖_c < a_7`. -/
theorem differentiableOn_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitD r L V B c.1 c.2)
      {B | blockNorm L c B < unitFixedRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, `D̃(B)(c)` is holomorphic in `A` on `‖A‖_c < r_0²/(32 L³)`
(`unitNearRadius`), for `‖B‖_c ≤ a_7`. -/
theorem differentiableOn_unitD_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitD r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(iii), the part of the second order of `D̃`**: the quadratic term
`½ D²D̃(0)(B, B)` of the Taylor expansion of `D̃(·)(c)` at `0` is `C̃^{(2)}(B)(c)`. -/
theorem iteratedFDeriv_two_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (B : Form1 N (L * m)) :
    (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (fun B ↦ unitD r L V B c.1 c.2) 0 (fun _ ↦ B) =
      unitC2 r L V B c.1 c.2 := by
  sorry

/-- **`lem:unit-average-bond`(iv), the fixed point is real**: if `A` and `B` have values in `𝔤`
on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, the fixed point lies in `𝔤`. -/
theorem mem_lie_of_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) : z ∈ G.lie := by
  sorry

/-- **`lem:unit-average-bond`(iv), `D̃` is real**: if `A` and `B` have values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c ≤ a_7`, then `D̃(B)(c) ∈ 𝔤`. -/
theorem unitD_apply_mem_lie (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) : unitD r L V B c.1 c.2 ∈ G.lie :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  mem_lie_of_unitFixedPoint hr hL hm h hA hBg hB hD.1 hD.2

/-- **`lem:unit-average-bond`(iii), the fixed point in `𝔤^c`**: if `A` and `B` have values in
`𝔤^c` on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, the fixed point of `Φ_c` in the ball of radius
`a_7` lies in `𝔤^c`. -/
theorem mem_lieC_of_unitFixedPoint (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) : z ∈ G.lieC := by
  sorry

/-- **`lem:unit-average-bond`(iii), `D̃` on `𝔤^c`**: if `A` and `B` have values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, then `D̃(B)(c) ∈ 𝔤^c`. -/
theorem unitD_apply_mem_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) : unitD r L V B c.1 c.2 ∈ G.lieC :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  mem_lieC_of_unitFixedPoint hG hr hL hm h hA hBg hB hD.1 hD.2

end Estimates

end UnitAverageFixedPoint

end WilsonLoop

end CoreLean
