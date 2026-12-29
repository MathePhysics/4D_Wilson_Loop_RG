module

public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The central bond of one coarse bond — the factor `det(I - (L q_c)⁻¹ K_c)`

In the proof of `thm:fluctuation-coordinates`(iii) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, "the central bond of one coarse bond"), the value at
the central bond `b₀(c)` of `c ∈ 𝖼'` is exchanged for the average on `c`.  The derivative of the
average there is `q + P`, with `q = L q_c` and `P` the derivative of `C̃` at `B'` in the value at
`b₀(c)`; differentiating `eq:unit-linearising` gives `(q + P)(I - q⁻¹K) = q`
(`eq:central-jacobian`), with `K = K_c` the derivative of `D̃(B)(c)` in the value at `b₀(c)`.  This
file defines `K_c` and the factor `det(I - q⁻¹K_c)` of `eq:central-change`, and proves these
identities and the positivity of the factor at a setting of the coordinates.

## Main definitions

* `CoreLean.WilsonLoop.unitCentralDeriv`: the map `K_c`.
* `CoreLean.WilsonLoop.centralLinearisingDet`: `det(I - (L q_c)⁻¹ K_c)` on `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.fderiv_unitD_apply_single_of_ne`: `D̃(·)(c)` does not read the central bonds
  of the other bonds.
* `CoreLean.WilsonLoop.IsCoordinateSetting.hasFDerivAt_unitH_unitD`: the derivative of `h D̃`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.differentiableAt_unitAvgLog_unitLinearising`: `F(·)(c)`
  is holomorphic at `B - h D̃(B)`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.fderiv_unitAvgLog_comp_id_sub`: `eq:central-jacobian`,
  `(q + P)(I - q⁻¹K) = q`, as an identity of complex linear maps of `M_N(ℂ)`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitCentralDeriv_apply_le`,
  `norm_inverse_unitQc_unitCentralDeriv_apply_le`: `‖K_c‖ ≤ 2 C_ul a_7` (Cauchy's estimate) and
  `‖q⁻¹K_c‖ ≤ 4 L³ C_ul a_7 ≤ 1/3`.
* `CoreLean.WilsonLoop.hasFDerivAt_proj_unitAvgLog_single_zero`,
  `hasFDerivAt_proj_comp_add_single`: the derivatives of the average at `c` in the two charts of the
  central bond, read on `𝔤`: `L q_c` at `0`, and `q + P` at `B'`.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.mapsTo_unitCentralDeriv_lie`,
  `mapsTo_inverse_unitQc_unitCentralDeriv_lie`: in a real setting, `K_c` and `q⁻¹K_c` map `𝔤`
  to itself.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.centralLinearisingDet_pos`:
  `det(I - q⁻¹K_c) > 0` on `𝔤`.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.det_compress_mul_centralLinearisingDet`:
  `det(q + P) det(I - q⁻¹K_c) = det q` on `𝔤`.

## Implementation notes

* `q + P` is written `D_B F(B')(c) ∘ δ_{b₀(c)}`, the derivative of the left side `F` of
  `eq:unit-average` at `B'` in the value at `b₀(c)`: `F = L Q̃ + C̃`, and the Core's `P` is its part
  from `C̃`.  The determinants on `𝔤` are those of the compressions (`LieSpace.compress`); `q + P`
  need not map `𝔤` to itself for the identity of determinants, only `I - q⁻¹K_c` does.

## References

* Core, `lem:unit-average-bond`, `prop:unit-linearising`, `eq:unit-linearising`,
  `thm:fluctuation-coordinates`(iii) and its proof, `eq:central-jacobian`, `eq:central-change`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

/-! ### The map `K_c` and the factor `det(I - (L q_c)⁻¹ K_c)` -/

section Central

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)]

/-- **The map `K_c`** (Core, `thm:fluctuation-coordinates`(iii) and the proof, "the central bond of
one coarse bond"): the derivative at `B` of `D̃(·)(c)` (`unitD`) in the value `B(b₀(c))` at the
central bond of `c`, a complex linear map of `M_N(ℂ)`.  It is defined through `fderiv`, which is
`0` where `D̃(·)(c)` is not differentiable; at a setting of the coordinates it is the genuine
derivative on the ball `‖B‖_∞ < a_7` (`IsCoordinateSetting.differentiableOn_unitD_apply`). -/
def unitCentralDeriv (V : Config N (L * m)) (B : Form1 N (L * m)) (c : Fin 4 × Site m) :
    Mat →L[ℂ] Mat :=
  fderiv ℂ (fun B ↦ unitD r L V B c.1 c.2) B ∘L Form1.single (unitCentralBond L c)

theorem unitCentralDeriv_apply (V : Config N (L * m)) (B : Form1 N (L * m))
    (c : Fin 4 × Site m) (Z : Mat) :
    unitCentralDeriv r L V B c Z =
      fderiv ℂ (fun B ↦ unitD r L V B c.1 c.2) B (Form1.single (unitCentralBond L c) Z) :=
  rfl

/-- **The factor `det(I - (L q_c)⁻¹ K_c)`** (Core, `thm:fluctuation-coordinates`(iii),
`eq:central-change`): the determinant of the real linear map `I - (L q_c)⁻¹ K_c` of `𝔤`
(compressed, `LieSpace.compress`), with `K_c` the derivative of `D̃(·)(c)` at `B` in the value at
the central bond (`unitCentralDeriv`).  `(L q_c)⁻¹` is `Ring.inverse`, which is `0` where `L q_c` is
not invertible; at a setting of the coordinates `L q_c` is invertible at `c ∈ 𝖼'`
(`IsCoordinateSetting.isUnit_unitQc`), and the factor is the Core's for `‖B‖_∞ < a_7`.  By
`thm:fluctuation-coordinates`(iii) the determinant of the linearising transformation is the product
of these factors over `c ∈ 𝖼'` (`IsCoordinateSetting.linearisingDet_eq_prod`). -/
def centralLinearisingDet (V : Config N (L * m)) (B : Form1 N (L * m)) (c : Fin 4 × Site m) :
    ℝ :=
  LinearMap.det (LinearMap.id - LieSpace.compress hG
    ((Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L
      unitCentralDeriv r L V B c).toLinearMap.restrictScalars ℝ))

end Central

/-! ### The derivatives of `D̃` and of `h D̃` -/

section Derivatives

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F V : Config N (L * m)}

/-- **`D̃(·)(c)` does not read the central bonds of the other bonds** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "the determinant of the linearising transformation"): for
`c' ≠ c` the derivative of `D̃(·)(c)` at any `B` vanishes in the direction of the value at the
central bond `b₀(c')`, which does not lie on the two blocks of `c` (`unitD_apply_congr`,
`not_blockPair_unitCentralBond`). -/
theorem fderiv_unitD_apply_single_of_ne [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {c c' : Fin 4 × Site m}
    (hne : c' ≠ c) (B : Form1 N (L * m)) (Z : Mat) :
    fderiv ℂ (fun B ↦ unitD r L V B c.1 c.2) B (Form1.single (unitCentralBond L c') Z) = 0 := by
  by_cases hd : DifferentiableAt ℂ (fun B ↦ unitD r L V B c.1 c.2) B
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    have e : (fun t : ℂ ↦ unitD r L V (B + t • Form1.single (unitCentralBond L c') Z) c.1 c.2) =
        fun _ ↦ unitD r L V B c.1 c.2 := by
      funext t
      refine unitD_apply_congr hL (by omega) fun σ w hw hw' ↦ ?_
      rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        Form1.single_apply_of_ne Z ?_, smul_zero, add_zero]
      rintro he
      have h1 : σ = c'.1 := congrArg Prod.fst he
      have h2 : w = (unitCentralBond L c').2 := congrArg Prod.snd he
      subst h1 h2
      exact not_blockPair_unitCentralBond hL hm hne ⟨hw, hw'⟩
    rw [e, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **The derivative of `h D̃`** (Core, `thm:fluctuation-coordinates`(iii)): on the ball
`‖B‖_∞ < a_7`, where `D̃(·)(c)` is holomorphic at every `c ∈ 𝖼'`, the derivative of
`B ↦ h D̃(B)` is `∑_{c ∈ 𝖼'} δ_{b₀(c)} (L q_c)⁻¹ ∂D̃/∂B(B)(c)`. -/
theorem IsCoordinateSetting.hasFDerivAt_unitH_unitD (hV : IsCoordinateSetting G r S F V)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ < unitFixedRadius r L) :
    HasFDerivAt (fun B ↦ unitH r L V S.coarse (unitD r L V B))
      (∑ c ∈ S.coarse, (Form1.single (unitCentralBond L c) ∘L
        Ring.inverse ((L : ℂ) • unitQc r L V c)) ∘L fderiv ℂ (fun B ↦ unitD r L V B c.1 c.2) B)
      B := by
  have e : (fun B ↦ unitH r L V S.coarse (unitD r L V B)) = fun B ↦ ∑ c ∈ S.coarse,
      (Form1.single (unitCentralBond L c) ∘L Ring.inverse ((L : ℂ) • unitQc r L V c))
        (unitD r L V B c.1 c.2) :=
    funext fun B ↦ by simp [unitH_apply]
  rw [e]
  refine HasFDerivAt.fun_sum fun c hc ↦ ?_
  exact (ContinuousLinearMap.hasFDerivAt _).comp B
    ((hV.differentiableOn_unitD_apply hr hL hm hc).differentiableAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB))).hasFDerivAt

/-- **`F(·)(c)` is holomorphic at `B' = B - h D̃(B)`** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): at a setting of the coordinates, for `‖B‖_∞ < a_7` and
`c ∈ 𝖼'`, `‖B'‖_∞ ≤ 7 a_7/6 < r_0` (`IsCoordinateSetting.norm_unitLinearising_sub_le_div_six`),
inside the ball on which `F(·)(c)` is holomorphic (`differentiableOn_unitAvgLog_apply`). -/
theorem IsCoordinateSetting.differentiableAt_unitAvgLog_unitLinearising
    (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ < unitFixedRadius r L) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) :
    DifferentiableAt ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      (unitLinearising r L V S.coarse B) := by
  have : NeZero m := ⟨by omega⟩
  have ha := unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos
  have hgB : ‖unitLinearising r L V S.coarse B‖ < unitRadius r L := by
    have h6 := hV.norm_unitLinearising_sub_le_div_six hr hL hm hB.le
    have := norm_add_le B (unitLinearising r L V S.coarse B - B)
    rw [add_sub_cancel] at this
    linarith [norm_nonneg B]
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact (differentiableOn_unitAvgLog_apply hr hL hm h).differentiableAt
    ((isOpen_setOf_blockNorm_lt c _).mem_nhds ((blockNorm_le_norm c _).trans_lt hgB))

/-- **`eq:central-jacobian`, `(q + P)(I - q⁻¹K) = q`** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "the central bond of one coarse bond"): at a setting of the
coordinates, for `‖B‖_∞ < a_7`, `B' = B - h D̃(B)` and `c ∈ 𝖼'`, the derivative `q + P` of the left
side `F` of `eq:unit-average` at `B'` in the value at `b₀(c)` satisfies `(q + P)(I - q⁻¹K_c) = q`,
with `q = L q_c` and `K_c` at `B`.  Differentiating `F(B - h D̃(B))(c) = L (Q̃ B)(c)`
(`IsCoordinateSetting.unitAvgLog_unitLinearising`) in the value at `b₀(c)`, where
`h ∂D̃/∂B(B) δ_{b₀(c)} = δ_{b₀(c)} q⁻¹ K_c` (`fderiv_unitD_apply_single_of_ne`). -/
theorem IsCoordinateSetting.fderiv_unitAvgLog_comp_id_sub [NeZero m]
    (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ < unitFixedRadius r L) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) :
    (fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) (unitLinearising r L V S.coarse B) ∘L
        Form1.single (unitCentralBond L c)) ∘L
      (ContinuousLinearMap.id ℂ Mat -
        Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c) =
      (L : ℂ) • unitQc r L V c := by
  set g := unitLinearising r L V S.coarse
  have hg := (hasFDerivAt_id B).sub (hV.hasFDerivAt_unitH_unitD hr hL (by omega) hB)
  -- `F(·)(c)` is holomorphic at `B' = g B`, with `‖B'‖_∞ ≤ 7 a_7 / 6 < r_0`
  have hF := (hV.differentiableAt_unitAvgLog_unitLinearising hr hL (by omega) hB hc).hasFDerivAt
  -- `F(g ·)(c) = L (Q̃ ·)(c)` near `B`
  have heq : (fun B ↦ unitAvgLog r L V B c.1 c.2) ∘ g =ᶠ[𝓝 B]
      ((L : ℂ) • (Form1.eval c ∘L unitQ r L V) : Form1 N (L * m) →L[ℂ] Mat) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
    rw [Function.comp_apply, unitAvgLog_apply_eq_add,
      hV.unitQ_unitLinearising_add_unitC hr hL hm (mem_ball_zero_iff.1 hB').le hc]
    rfl
  have hu := ((hF.comp B hg).congr_of_eventuallyEq heq.symm).unique
    (ContinuousLinearMap.hasFDerivAt _)
  refine ContinuousLinearMap.ext fun ζ ↦ ?_
  have e := congrArg (fun T : Form1 N (L * m) →L[ℂ] Mat ↦
    T (Form1.single (unitCentralBond L c) ζ)) hu
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    sum_apply] at e
  rw [Finset.sum_eq_single c (fun c' _ hne ↦ by
    rw [fderiv_unitD_apply_single_of_ne hL hm (Ne.symm hne), map_zero, map_zero])
    (fun h' ↦ absurd hc h')] at e
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    unitCentralDeriv_apply] at e ⊢
  exact e

/-- **Cauchy's estimate for `K_c`** (Core, the proof of `thm:fluctuation-coordinates`(iii)): at a
setting of the coordinates, for `‖B‖_∞ ≤ a_7/2` and `c ∈ 𝖼'`, `‖K_c Z‖ ≤ 2 C_ul a_7 ‖Z‖`.
`D̃(·)(c)` is holomorphic on the ball `‖·‖_∞ < a_7` and bounded there by `C_ul a_7²`
(`IsCoordinateSetting.norm_unitD_apply_le`), so that `‖∂D̃/∂B(B)(c)‖ ≤ 2 C_ul a_7² / a_7` at
distance `a_7/2` from the boundary (`CauchyBanach.norm_fderiv_le`). -/
theorem IsCoordinateSetting.norm_unitCentralDeriv_apply_le
    (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L / 2) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) (Z : Mat) :
    ‖unitCentralDeriv r L V B c Z‖ ≤ 2 * unitConst r L * unitFixedRadius r L * ‖Z‖ := by
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have hC := unitConst_pos hr.pos hL.pos
  have hD := CauchyBanach.norm_fderiv_le (M := unitConst r L * unitFixedRadius r L ^ 2) ha
    (hV.differentiableOn_unitD_apply hr hL hm hc) (fun B' hB' ↦
      (hV.norm_unitD_apply_le hr hL hm (mem_ball_zero_iff.1 hB').le hc).trans
        (by gcongr; exact (mem_ball_zero_iff.1 hB').le)) hB
  rw [unitCentralDeriv_apply]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans_eq
    (show 2 * (unitConst r L * unitFixedRadius r L ^ 2) / unitFixedRadius r L * ‖Z‖ = _ by
      field_simp)
  rw [Form1.norm_single]
  exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)

/-- **The bound `‖q⁻¹ K_c‖ ≤ 4 L³ C_ul a_7`** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): at a setting of the coordinates, for `‖B‖_∞ ≤ a_7/2` and
`c ∈ 𝖼'`, `‖(L q_c)⁻¹ K_c Z‖ ≤ 4 L³ C_ul a_7 ‖Z‖`, from `‖(L q_c)⁻¹‖ ≤ 2 L³`
(`norm_inverse_unitQc_le`) and Cauchy's estimate (`norm_unitCentralDeriv_apply_le`).  The constant
is `4 L³ C_ul a_7 = 1/(3 L³) ≤ 1/3` (`twelve_mul_unitConst_mul_unitFixedRadius`). -/
theorem IsCoordinateSetting.norm_inverse_unitQc_unitCentralDeriv_apply_le
    (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L / 2) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) (Z : Mat) :
    ‖Ring.inverse ((L : ℂ) • unitQc r L V c) (unitCentralDeriv r L V B c Z)‖ ≤
      4 * L ^ 3 * unitConst r L * unitFixedRadius r L * ‖Z‖ := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  have hq := norm_inverse_unitQc_le hr hL hm h unitNearRadius_le_two_mul
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hq
    (hV.norm_unitCentralDeriv_apply_le hr hL hm hB hc Z) (norm_nonneg _) (by positivity))).trans_eq
    ?_
  ring

end Derivatives

/-! ### Derivatives of the averages read on `𝔤` -/

section Charts

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **A holomorphic map of the forms, in the value at one bond, read on `𝔤`**: if `Φ` is complex
differentiable at `B'`, the map `η ↦ proj Φ(B' + δ_b(η - Y))` of `𝔤` has at `Y` the derivative
`compress (D Φ(B') ∘ δ_b)`.  In the proof of `thm:fluctuation-coordinates`(iii) `Φ = F(·)(c)` and
`b = b₀(c)`: this is the Core's chart `ζ ↦ e^{iζ} V^ref(b₀)` of the central bond. -/
theorem hasFDerivAt_proj_comp_add_single {n : ℕ} [NeZero n] {Φ : Form1 N n → Mat} {B' : Form1 N n}
    (hΦ : DifferentiableAt ℂ Φ B') (b : Fin 4 × Site n) (Y : LieSpace hG) :
    HasFDerivAt
      (fun η ↦ LieSpace.proj hG (Φ (B' + Form1.single b (LieSpace.val η - LieSpace.val Y))))
      (LieSpace.compress hG
        ((fderiv ℂ Φ B' ∘L Form1.single b).toLinearMap.restrictScalars ℝ)).toContinuousLinearMap
      Y := by
  have hF : HasFDerivAt Φ (fderiv ℂ Φ B')
      (B' + Form1.single b (LieSpace.val Y - LieSpace.val Y)) := by
    rw [sub_self, map_zero, add_zero]
    exact hΦ.hasFDerivAt
  have hl : HasFDerivAt (fun Z ↦ B' + Form1.single b (Z - LieSpace.val Y)) (Form1.single b)
      (LieSpace.val Y) := by
    have e : (fun Z ↦ B' + Form1.single b (Z - LieSpace.val Y)) =
        fun Z ↦ (B' - Form1.single b (LieSpace.val Y)) + Form1.single b Z := by
      funext Z
      rw [map_sub]
      abel
    rw [e]
    exact (Form1.single b).hasFDerivAt.const_add _
  exact LieSpace.hasFDerivAt_proj_comp ((hF.comp (LieSpace.val Y) hl).restrictScalars ℝ)

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-- **`L q_c` is the derivative of the average in the exponential chart** (Core,
`def:unit-average`(i), (ii)): where the loops of `c` lie strictly inside the ball of radius `r ≤ 1`,
for odd `L`, the map `ζ ↦ proj F(δ_{b₀(c)} ζ)(c)` of `𝔤` has at `0` the derivative `L q_c`
compressed to `𝔤` (`unitQcLie`, `fderiv_unitAvgLog_zero_comp_single`). -/
theorem hasFDerivAt_proj_unitAvgLog_single_zero (hL : Odd L) (hr : r ≤ 1) {c : Fin 4 × Site m}
    (hV : V.AvgLoopsLtAt r L c.1 c.2) :
    HasFDerivAt (fun ζ : LieSpace hG ↦ LieSpace.proj hG
        (unitAvgLog r L V (Form1.single (unitCentralBond L c) (LieSpace.val ζ)) c.1 c.2))
      (unitQcLie hG r L V c).toContinuousLinearMap 0 := by
  have hd : HasFDerivAt (fun B ↦ unitAvgLog r L V B c.1 c.2)
      (fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0)
      (Form1.single (unitCentralBond L c) (LieSpace.val (0 : LieSpace hG))) := by
    rw [map_zero, map_zero]
    exact (differentiableAt_unitAvgLog_apply_zero hL hr hV).hasFDerivAt
  have h := LieSpace.hasFDerivAt_proj_comp
    ((hd.comp _ (Form1.single (unitCentralBond L c)).hasFDerivAt).restrictScalars ℝ)
  rw [ContinuousLinearMap.coe_restrictScalars, fderiv_unitAvgLog_zero_comp_single] at h
  exact h

end Charts

/-! ### The factor `det(I - q⁻¹K_c)` in a real setting -/

section RealSetting

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {F V : Config N (L * m)}

namespace IsRealCoordinateSetting

variable (hV : IsRealCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L)
include hV hr hL

/-- **`K_c` preserves `𝔤`** (Core, `prop:unit-linearising`(ii): "`D̃(B)` is real for real `B`"): in
a real setting, for a form `B` with values in `𝔤` and `‖B‖_∞ < a_7`, `K_c` maps `𝔤` to itself at
every `c ∈ 𝖼'`: it is the derivative of `D̃(·)(c)` along the real line `t ↦ B + t δ_{b₀(c)} Z`,
whose points have values in `𝔤` near `t = 0` (`unitD_apply_mem_lie`,
`fderiv_apply_mem_of_eventually_ofReal_smul_mem`). -/
theorem mapsTo_unitCentralDeriv_lie (hG : G.LieInput) (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ < unitFixedRadius r L) (hBg : ∀ σ w, B σ w ∈ G.lie) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) : Set.MapsTo (unitCentralDeriv r L V B c) G.lie G.lie := fun Z hZ ↦ by
  obtain ⟨u, A, h⟩ := hV.near c hc
  refine fderiv_apply_mem_of_eventually_ofReal_smul_mem (S := lieSubmodule hG)
    hG.isClosed_lie _ ?_
  have hℓ : Continuous fun t : ℝ ↦ B + (t : ℂ) • Form1.single (unitCentralBond L c) Z :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ B + (t : ℂ) • Form1.single (unitCentralBond L c) Z) ⁻¹'
      Metric.ball 0 (unitFixedRadius r L) := by
    simpa only [Set.mem_preimage, Complex.ofReal_zero, zero_smul, add_zero,
      mem_ball_zero_iff] using hB
  filter_upwards [(Metric.isOpen_ball.preimage hℓ).mem_nhds h0] with t ht
  refine unitD_apply_mem_lie hG hr hL hm h (hV.valuedIn_lie hr hL hc h) (fun σ w _ _ ↦ ?_)
    ((blockNorm_le_norm c _).trans (mem_ball_zero_iff.1 ht).le)
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
  exact (lieSubmodule hG).add_mem (hBg σ w) ((lieSubmodule hG).smul_mem _
    (Form1.valuedIn_single (P := fun _ ↦ True) _ hZ σ w trivial trivial))

/-- **`q⁻¹K_c` preserves `𝔤`**: in a real setting, for a form `B` with values in `𝔤` and
`‖B‖_∞ < a_7`, `(L q_c)⁻¹ K_c` maps `𝔤` to itself at every `c ∈ 𝖼'` (`mapsTo_unitCentralDeriv_lie`,
`inverse_unitQc_mapsTo_lie`). -/
theorem mapsTo_inverse_unitQc_unitCentralDeriv_lie (hG : G.LieInput) (hm : 2 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ < unitFixedRadius r L) (hBg : ∀ σ w, B σ w ∈ G.lie)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    Set.MapsTo (Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c)
      G.lie G.lie := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact (inverse_unitQc_mapsTo_lie hG hr hL hm h (hV.valuedIn_lie hr hL hc h)).comp
    (hV.mapsTo_unitCentralDeriv_lie hr hL hG hm hB hBg hc)

/-- **`det(I - q⁻¹K_c) > 0`** (Core, the proof of `thm:fluctuation-coordinates`(iii), "`det(I -
q⁻¹K) > 0`"): in a real setting, for a form `B` with values in `𝔤` and `‖B‖_∞ ≤ a_7/2`, the factor
`det(I - (L q_c)⁻¹ K_c)` on `𝔤` is positive at every `c ∈ 𝖼'`.  `q⁻¹K_c` preserves `𝔤`, where it is
a contraction of ratio `4 L³ C_ul a_7 ≤ 1/3` for the operator norm
(`IsCoordinateSetting.norm_inverse_unitQc_unitCentralDeriv_apply_le`), so that `I - t q⁻¹K_c` is
invertible for `t ∈ [0, 1]` (`LinearMap.det_one_sub_pos_of_norm_comp_le`). -/
theorem centralLinearisingDet_pos (hG : G.LieInput) (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L / 2) (hBg : ∀ σ w, B σ w ∈ G.lie) {c : Fin 4 × Site m}
    (hc : c ∈ S.coarse) : 0 < centralLinearisingDet hG r L V B c := by
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have h12 := twelve_mul_unitConst_mul_unitFixedRadius hr.pos hL.pos
  have hL3 : ((L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hL.pos))
  have hK := hV.mapsTo_inverse_unitQc_unitCentralDeriv_lie hr hL hG hm
    (hB.trans_lt (half_lt_self ha)) hBg hc
  refine LinearMap.det_one_sub_pos_of_norm_comp_le _ LieSpace.val LieSpace.val_injective
    (c := 4 * L ^ 3 * unitConst r L * unitFixedRadius r L) (by nlinarith) fun X ↦ ?_
  rw [LieSpace.val_compress_of_mapsTo hK]
  exact hV.norm_inverse_unitQc_unitCentralDeriv_apply_le hr hL hm hB hc _

/-- **`det(q + P) det(I - q⁻¹K_c) = det q`** (Core, the proof of `thm:fluctuation-coordinates`(iii),
`eq:central-jacobian`): in a real setting, for a form `B` with values in `𝔤` and `‖B‖_∞ < a_7`,
`B' = B - h D̃(B)` and `c ∈ 𝖼'`, the determinants on `𝔤` of the derivative `q + P` of `F` at `B'` in
the value at `b₀(c)` (compressed), of `I - (L q_c)⁻¹ K_c` and of `L q_c` (`unitQcLie`) satisfy
`det(q + P) det(I - q⁻¹K_c) = det(L q_c)`: the compression of `eq:central-jacobian`
(`IsCoordinateSetting.fderiv_unitAvgLog_comp_id_sub`), `I - q⁻¹K_c` preserving `𝔤`. -/
theorem det_compress_mul_centralLinearisingDet [NeZero m] (hG : G.LieInput) (hm : 3 ≤ m)
    {B : Form1 N (L * m)} (hB : ‖B‖ < unitFixedRadius r L) (hBg : ∀ σ w, B σ w ∈ G.lie)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    LinearMap.det (LieSpace.compress hG
        ((fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) (unitLinearising r L V S.coarse B) ∘L
          Form1.single (unitCentralBond L c)).toLinearMap.restrictScalars ℝ)) *
      centralLinearisingDet hG r L V B c = LinearMap.det (unitQcLie hG r L V c) := by
  have hK := hV.mapsTo_inverse_unitQc_unitCentralDeriv_lie hr hL hG (by omega) hB hBg hc
  have hU : Set.MapsTo ((ContinuousLinearMap.id ℂ Mat - Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L
      unitCentralDeriv r L V B c).toLinearMap.restrictScalars ℝ) G.lie G.lie := fun Z hZ ↦
    (lieSubmodule hG).sub_mem hZ (hK hZ)
  have h1 : LieSpace.compress hG ((ContinuousLinearMap.id ℂ Mat - Ring.inverse
      ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c).toLinearMap.restrictScalars ℝ) =
        LinearMap.id - LieSpace.compress hG ((Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L
          unitCentralDeriv r L V B c).toLinearMap.restrictScalars ℝ) := by
    refine LinearMap.ext fun X ↦ ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, LieSpace.compress_apply, LieSpace.compress_apply]
    exact (map_sub (LieSpace.proj hG) _ _).trans (congrArg (· - _) (LieSpace.proj_val X))
  rw [centralLinearisingDet, ← h1, ← LinearMap.det_comp, ← LieSpace.compress_comp_of_mapsTo _ hU,
    ← LinearMap.restrictScalars_comp, ← ContinuousLinearMap.toLinearMap_comp,
    hV.fderiv_unitAvgLog_comp_id_sub hr hL hm hB hc, unitQcLie]

end IsRealCoordinateSetting

end RealSetting

end WilsonLoop

end CoreLean
