import CoreLean.WilsonLoop.Core.UnitAverageLoops
import CoreLean.WilsonLoop.GaugeGroup

/-!
# The hypothesis of `lem:unit-average-bond`: a field near a gauge transform of the trivial field

The numbers, the norm `‖·‖_c` and the hypothesis of the lemma on the average on the unit lattice
at one bond `c` of the block lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-average-bond`): a configuration `V` which is, after a gauge transformation `u` with
values in `G` and `u(c_-) = 1`, the small field `e^{iA}` on the bonds of the two blocks `B^1(c)`
of `c` (`IsNearTrivialWith`).  Under this hypothesis the loops of `c` of `V` and of `e^{iB}V` lie
strictly inside the ball of radius `r_G`, and `Q̃ = Q^{pl}(V)` at `c`.  The estimates of the lemma
are `Core/UnitAverageEstimates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.avgHoloRadius`, `unitRadius`, `unitFixedRadius`, `unitConst`,
  `unitNearRadius`: the numbers `r_M`, `r_0`, `a_7`, `C_ul` and `r_0²/(32 L³)`.
* `CoreLean.WilsonLoop.blockNorm`: the norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`, the seminorm
  `Form1.supNormOn` of the two blocks of `c`;
  `CoreLean.WilsonLoop.IsNearTrivialWith`: the hypothesis of `lem:unit-average-bond`.

## Main statements

* `CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius`: `12 L³ C_ul a_7 = L⁻³`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt_moveC`, `IsNearTrivialWith.avgLoopsLtAt`:
  under the hypothesis of the lemma, the loops of `c` of `V` and of `e^{iB}V` (`‖B‖_c < r_0`)
  lie strictly inside the ball of radius `r_G` (an open subset of `𝒪_c`,
  `Core/UnitAverageLoops.lean`); `isNearTrivialWith_gauge_moveC_one`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq_Qpl`,
  `IsNearTrivialWith.unitQc_apply_eq_Qpl`: under the hypothesis of the lemma, `Q̃ = Q^{pl}(V)`
  at `c` (`def:unit-average`(i)), with upstream's `RelativeAverage.Qpl`.

## Implementation notes

* **The loops.**  The Core bounds the loops of `e^{iB}V` through the product formula of
  `lem:product` and `‖Ψ(B, A)‖_c ≤ 3 r_0`; here the loops, closed at `c_-` where `u = 1`, are
  those of `e^{iB^u} e^{iA}`, and the product of the two exponentials on each bond gives the
  bound `e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r_G` directly
  (`exp_six_mul_sub_one_lt_of_lt_unitRadius`).  Upstream's `avgM` is holomorphic where the loops
  lie within `1` of `1`, so that `lem:average-domain`(ii) is not needed.
* `r_M = r_G/(16L)` is the number of `lem:average-domain` as its proof fixes it.
* `‖Y‖_c` is the largest norm, for the operator norm of `M_N(ℂ)`, of the values of `Y` on the
  positive bonds with both ends in `B^1(c_-) ∪ B^1(c_+)`.
* **`𝔤^c`.**  The Core states the lemma for forms `A` with values in `𝔤^c`.  The hypothesis
  `IsNearTrivialWith` asks nothing of the values of `A`.

## References

* Core, `lem:average-domain`, `lem:unit-average-bond`, `def:coordinate-setting`,
  `def:unit-average`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageNearTrivial

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-! ### The numbers and the hypothesis of `lem:unit-average-bond` -/

variable (r L)

/-- The number `r_M = r_G/(16L)` of `lem:average-domain`, as its proof fixes it: for a form `A`
with `‖A‖_∞ < r_M` on the bonds of `B^1(c)`, the average `M(e^{iA}U)(c)` of a gauge field `U` with
small plaquettes is holomorphic in `A`. -/
def avgHoloRadius : ℝ := r / (16 * L)

/-- **The number `r_0 = min{(256 L)⁻¹, r_M/4}`** of `lem:unit-average-bond`. -/
def unitRadius : ℝ := min (256 * L : ℝ)⁻¹ (avgHoloRadius r L / 4)

/-- **The number `a_7 = r_0²/(192 L⁶)`** of `lem:unit-average-bond`, the radius of the ball of
the fixed point `D̃`. -/
def unitFixedRadius : ℝ := unitRadius r L ^ 2 / (192 * L ^ 6)

/-- **The number `C_ul = 16/r_0²`** of `lem:unit-average-bond`. -/
def unitConst : ℝ := 16 / unitRadius r L ^ 2

/-- The radius `r_0²/(32 L³)` of the forms `A` of the hypothesis of `lem:unit-average-bond`
(`IsNearTrivialWith`). -/
def unitNearRadius : ℝ := unitRadius r L ^ 2 / (32 * L ^ 3)

variable {r L}

theorem unitRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < unitRadius r L := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  exact lt_min (by positivity) (by unfold avgHoloRadius; positivity)

/-- `r_0 ≤ (256 L)⁻¹ ≤ 1`. -/
theorem unitRadius_le_one (hL : 0 < L) : unitRadius r L ≤ 1 :=
  (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    linarith))

/-- `12 L³ C_ul a_7 = L⁻³` (`lem:unit-average-bond`), the contraction factor of the fixed point
problem. -/
theorem twelve_mul_unitConst_mul_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    12 * (L : ℝ) ^ 3 * unitConst r L * unitFixedRadius r L = ((L : ℝ) ^ 3)⁻¹ := by
  have h0 := (unitRadius_pos hr hL).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  unfold unitConst unitFixedRadius
  field_simp
  ring

variable (L)

/-- **The norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`** (Core, `lem:unit-average-bond`, `def:norms`(i)) of a
form of the unit lattice: the largest norm of its values on the positive bonds with both ends in
the two blocks `B^1(c_-) ∪ B^1(c_+)` of the bond `c` of the block lattice (`blockNorm_eq_iSup`),
the seminorm `Form1.supNormOn` of these blocks. -/
def blockNorm (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : ℝ :=
  Form1.supNormOn (blockPair L c.1 c.2) Y

variable {L}

/-- `‖Y‖_c` is the supremum norm of the restriction of `Y` to the bonds of `B^1(c)`, extended by
zero: the bridge through which the abstract estimates on normed spaces apply. -/
theorem blockNorm_eq_norm_restrictOn (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = ‖Form1.restrictOn (blockPair L c.1 c.2) Y‖ :=
  rfl

/-- `‖Y‖_c` is the largest norm of the values of `Y` on the bonds of `B^1(c)`. -/
theorem blockNorm_eq_iSup (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = ⨆ b : Form1.bondsIn (blockPair L c.1 c.2), ‖Y b.1.1 b.1.2‖ :=
  Form1.supNormOn_eq_iSup Y

/-- `‖Y‖_c` is the seminorm `‖Y‖_{∞,X}` of the two blocks `X = B^1(c_-) ∪ B^1(c_+)`. -/
@[simp]
theorem blockNorm_eq_supNormOn (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = Form1.supNormOn (blockPair L c.1 c.2) Y :=
  rfl

theorem blockNorm_zero (c : Fin 4 × Site m) : blockNorm L c (0 : Form1 N (L * m)) = 0 :=
  map_zero _

/-- The triangle inequality for `‖·‖_c`. -/
theorem blockNorm_add_le (c : Fin 4 × Site m) (Y Y' : Form1 N (L * m)) :
    blockNorm L c (Y + Y') ≤ blockNorm L c Y + blockNorm L c Y' :=
  map_add_le_add _ Y Y'

theorem blockNorm_smul (c : Fin 4 × Site m) (a : ℂ) (Y : Form1 N (L * m)) :
    blockNorm L c (a • Y) = ‖a‖ * blockNorm L c Y :=
  map_smul_eq_mul _ a Y

theorem blockNorm_neg (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c (-Y) = blockNorm L c Y :=
  map_neg_eq_map _ Y

theorem blockNorm_sub_comm (c : Fin 4 × Site m) (Y Y' : Form1 N (L * m)) :
    blockNorm L c (Y - Y') = blockNorm L c (Y' - Y) :=
  map_sub_rev _ Y Y'

theorem blockNorm_nonneg (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : 0 ≤ blockNorm L c Y :=
  apply_nonneg _ Y

/-- `‖Y‖_c` is at most the supremum norm of `Y` over all bonds. -/
theorem blockNorm_le_norm (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : blockNorm L c Y ≤ ‖Y‖ :=
  Form1.supNormOn_le_norm Y

/-- On the ball of radius `a` of the forms, `‖·‖_c < a`. -/
theorem blockNorm_lt_of_mem_ball {c : Fin 4 × Site m} {a : ℝ} {B : Form1 N (L * m)}
    (hB : B ∈ Metric.ball 0 a) : blockNorm L c B < a :=
  (blockNorm_le_norm c B).trans_lt (mem_ball_zero_iff.1 hB)

/-- The forms with `‖Y‖_c < a` are an open set of the forms. -/
theorem isOpen_setOf_blockNorm_lt (c : Fin 4 × Site m) (a : ℝ) :
    IsOpen {Y : Form1 N (L * m) | blockNorm L c Y < a} :=
  isOpen_lt Form1.continuous_supNormOn continuous_const

variable (L)

/-- **The hypothesis of `lem:unit-average-bond`** at the bond `c` of the block lattice, with the
gauge transformation `u` and the `1`-form `A`: `u` has values in `G` on the sites of `B^1(c)` and
`u(c_-) = 1`, `‖A‖_c ≤ ρ`, and `V^u = e^{iA}` on the bonds of `B^1(c)`.  The Core takes
`ρ = r_0²/(32 L³)`; a setting of the coordinates (`def:coordinate-setting`(iii)) asks it at every
bond of the setting. -/
structure IsNearTrivialWith (G : GaugeGroup N) (V : Config N (L * m)) (c : Fin 4 × Site m)
    (ρ : ℝ) (u : Site (L * m) → GLN) (A : Form1 N (L * m)) : Prop where
  /-- The transformation has values in `G` on the sites of the two blocks. -/
  mem : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier
  /-- The transformation is `1` at `c_-`. -/
  apply_minus : u (scaleSite L c.2) = 1
  /-- The form is small on the bonds of the two blocks. -/
  blockNorm_le : blockNorm L c A ≤ ρ
  /-- The transformed configuration is `e^{iA}` on the bonds of the two blocks. -/
  gauge_eq : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
    V.gauge u σ w = expU (Complex.I • A σ w)

variable {L}

/-- Under the hypothesis of `lem:unit-average-bond`, the gauge transformation has a value in `G` at
the first end `z_c` of the central bond, a site of the two blocks (`blockPair_unitCentralBond`). -/
theorem IsNearTrivialWith.apply_unitCentralBond_mem {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hL : Odd L) (hm : 2 ≤ m) : u (unitCentralBond L c).2 ∈ G.carrier :=
  h.mem _ (blockPair_unitCentralBond hL hm c)

/-! ### The loops of the bond, and `Q̃ = Q^{pl}` -/

/-- `r_0 ≤ r_M/4 = r_G/(64 L)`. -/
theorem unitRadius_le (hL : 0 < L) : unitRadius r L ≤ r / (64 * L) := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  refine (min_le_right _ _).trans_eq ?_
  unfold avgHoloRadius
  field_simp
  ring

/-- `r_0²/(32 L³) ≤ r_0`: the forms `A` of the hypothesis of `lem:unit-average-bond` are smaller
than `r_0`. -/
theorem unitNearRadius_le_unitRadius (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L ≤ unitRadius r L := by
  have h0 := unitRadius_pos hr hL
  have h1 := unitRadius_le_one (r := r) hL
  have hL3 : (1 : ℝ) ≤ 32 * L ^ 3 := by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    nlinarith [pow_le_pow_left₀ zero_le_one this 3]
  unfold unitNearRadius
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The constant of the loops is below `r_G`** (Core, the proof of `lem:unit-average-bond`): for
`b < r_0` and `a ≤ r_0`, `e^{6L(b + a)} - 1 < r_G`; indeed `6L(b + a) < 12 L r_0 ≤ 3 r_G/16`. -/
theorem exp_six_mul_sub_one_lt_of_lt_unitRadius (hr : 0 < r) (hr₁ : r < 1) (hL : 0 < L) {a b : ℝ}
    (ha : a ≤ unitRadius r L) (hb : b < unitRadius r L) : Real.exp (6 * L * (b + a)) - 1 < r := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hle := unitRadius_le (r := r) hL
  have hs : 6 * L * (b + a) < 3 * r / 16 := by
    have h12 : 6 * L * (b + a) < 12 * L * unitRadius r L := by nlinarith
    have : 12 * L * (r / (64 * L)) = 3 * r / 16 := by field_simp; ring
    nlinarith
  have ht0 : 0 < 3 * r / 16 := by positivity
  have ht1 : 3 * r / 16 < 1 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval' ht0 ht1
  have hfrac : 1 / (1 - 3 * r / 16) - 1 < r := by
    rw [div_sub_one (by linarith), div_lt_iff₀ (by linarith)]
    nlinarith
  linarith [Real.exp_lt_exp.2 hs]

/-- **Under the hypothesis of `lem:unit-average-bond`, the loops of `e^{iB}V` lie strictly inside
the ball of radius `r_G`** for `‖B‖_c < r_0` (an open subset of `𝒪_c`): they lie within
`e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r_G` of `1` (`norm_hol_lpathZ_moveC_sub_one_le`). -/
theorem IsNearTrivialWith.avgLoopsLtAt_moveC {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    (moveC V B).AvgLoopsLtAt r L c.1 c.2 :=
  avgLoopsLtAt_moveC_of_lt hL hm h.mem h.apply_minus h.gauge_eq
    (exp_six_mul_sub_one_lt_of_lt_unitRadius hr.pos hr.lt_one hL.pos (h.blockNorm_le.trans hρ) hB)

/-- Under the hypothesis of `lem:unit-average-bond`, the loops of `V` lie strictly inside the ball
of radius `r_G`. -/
theorem IsNearTrivialWith.avgLoopsLtAt {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L) :
    V.AvgLoopsLtAt r L c.1 c.2 := by
  have h0 := h.avgLoopsLtAt_moveC hr hL hm hρ (B := 0)
    (by simpa [blockNorm_zero] using unitRadius_pos hr.pos hL.pos)
  rwa [AverageHolo.moveC_zero] at h0

/-- **`Q̃ = Q^{pl}(V)` under the hypothesis of `lem:unit-average-bond`** (Core,
`def:unit-average`(i)): `(Q̃ B)(c)` is upstream's `Q^{pl}(V) B` at the image `L y` of the first
end of `c`, for odd `L`, `m ≥ 2` and every form `B` (`unitQ_apply_eq_Qpl`). -/
theorem IsNearTrivialWith.unitQ_apply_eq_Qpl {G : GaugeGroup N} {c : Fin 4 × Site m}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    unitQ r L V B c.1 c.2 = RelativeAverage.Qpl V (scaleSite L c.2) c.1 (L / 2) B :=
  WilsonLoop.unitQ_apply_eq_Qpl hL
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)) B

/-- **`q_c` through `Q^{pl}` under the hypothesis of `lem:unit-average-bond`**:
`q_c Z = Q^{pl}(V)(δ_{b_0(c)} Z)` at the image `L y` of the first end of `c`
(`unitQc_apply_eq_Qpl`). -/
theorem IsNearTrivialWith.unitQc_apply_eq_Qpl {G : GaugeGroup N} {c : Fin 4 × Site m}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (Z : Mat) :
    unitQc r L V c Z =
      RelativeAverage.Qpl V (scaleSite L c.2) c.1 (L / 2) (Form1.single (unitCentralBond L c) Z) :=
  WilsonLoop.unitQc_apply_eq_Qpl hL
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)) Z

/-- **`V = (e^{iA})^{u⁻¹}` satisfies the hypothesis of `lem:unit-average-bond`** with `u` and `A`,
for `u` with values in `G` on the two blocks of `c`, `u(c_-) = 1` and `‖A‖_c ≤ ρ`. -/
theorem isNearTrivialWith_gauge_moveC_one {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    (hA : blockNorm L c A ≤ ρ) :
    IsNearTrivialWith L G ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) c ρ u A where
  mem := hu
  apply_minus := hu₁
  blockNorm_le := hA
  gauge_eq σ w _ _ := by simp [Config.gauge, moveC, mul_assoc]

end UnitAverageNearTrivial

end WilsonLoop

end CoreLean
