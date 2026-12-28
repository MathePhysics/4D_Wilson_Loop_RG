module

public import CoreLean.RemJac2
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.LinearisedFormBridge
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityDet

/-!
# The Jacobian terms of upstream's step are the logarithm of our Jacobian ratio

The exponent of the fluctuation integral of a step contains `log(𝒥(gA)/𝒥(0))` (Core,
`eq:fluctuation-weight`), `𝒥` the Jacobian of the coordinates `Ψ(W, ·)` (`eq:jacobian`).  Two
formalisations of this term meet in the step.

* Ours is the quotient `torusJacobianRatio g W A` of the real numbers `fluctJacobian`, a product of
  the factors of the central bonds, of the densities `σ(B'_W(B)(b))` and of the determinant of the
  linearising transformation.
* Upstream's exponent `StepGeometry.dExp` contains, at the complexified fields, the sum
  `∑_c J_c(C(gA)) + ∑_b log det φ(ad_{B'(gA)(b)})` over the coarse and the fine bonds of a setting
  `σ`, with `J_c(B) = log det(I - (L q_c)⁻¹ K_c(B))` (`RetainedUnit.Jc`) and `detC`.

At a real field they are equal: the factors of the central bonds and `σ₀` cancel in the ratio, the
determinant of the linearising transformation is the product over `c` of the
`det(I - (L q_c)⁻¹ K_c)` (`IsCoordinateSetting.linearisingDet_eq_prod`), which are `1` at the field
`0`, and all the determinants are positive, so that the complex logarithms are the real ones and
their sum is the logarithm of the product.

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.unitCentralDeriv_zero`, `centralLinearisingDet_zero`:
  `K_c = 0` and `det(I - (L q_c)⁻¹ K_c) = 1` at `B = 0`.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.fluctJacobian_div_zero`:
  `𝒥(V, B)/𝒥(V, 0) = ∏_b σ(B'(b))/σ₀ ∏_c det(I - (L q_c)⁻¹ K_c(C B))`.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.qinv_eq`, `Kc_eq_unitCentralDeriv`,
  `Jc_eq_log_centralLinearisingDet`, `Bprime_eq_val_linearisedField`: upstream's `(L q_c)⁻¹`,
  `K_c`, `J_c` and `B'` are ours.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.sum_Jc_add_sum_log_detC`,
  `CoreLean.WilsonLoop.sum_Jc_add_sum_log_detC_eq_log_torusJacobianRatio`: the sum of the Jacobian
  terms is `log(𝒥(B)/𝒥(0))`, and on the torus `log(torusJacobianRatio g W A)`.

## Implementation notes

As in `Core/LinearisedFormBridge.lean`, upstream's setting `σ` has any radius `r_0(r_M)`, `r_M > 0`,
and is compared with our sets and reference field by `CoordSetting.CastsTo`; the smallness of `C X`
is assumed against both numbers `a_7` (`norm_Cmap_ofReal_smul_le` supplies it at `X = gA`).  It is
strict against upstream's, since `K_c` is a derivative, and against ours it is `a_7/2`, under which
the determinants are positive.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`, `eq:central-change`,
  `eq:fluctuation-weight`, `lem:haar-density`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup

/-! ### The Jacobian ratio as a product -/

namespace WilsonLoop

section Ratio

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {F V : Config N (L * m)}

/-- **`K_c = 0` at `B = 0`** (Core, `prop:unit-linearising`(ii)): `D̃(B)(c)` is of the second order
in `B`. -/
theorem IsCoordinateSetting.unitCentralDeriv_zero (hV : IsCoordinateSetting G r S F V)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitCentralDeriv r L V 0 c = 0 := by
  have ho : (fun B : Form1 N (L * m) ↦ unitD r L V B c.1 c.2) =O[𝓝 0] fun B ↦ ‖B - 0‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (unitConst r L) ?_
    filter_upwards [Metric.ball_mem_nhds _ (unitFixedRadius_pos hr.pos hL.pos)] with B hB
    rw [sub_zero, norm_pow, norm_norm]
    exact hV.norm_unitD_apply_le hr hL hm (mem_ball_zero_iff.1 hB).le hc
  rw [unitCentralDeriv, (ho.hasFDerivAt one_lt_two).fderiv, ContinuousLinearMap.zero_comp]

/-- **`det(I - (L q_c)⁻¹ K_c) = 1` at `B = 0`** (`IsCoordinateSetting.unitCentralDeriv_zero`). -/
theorem IsCoordinateSetting.centralLinearisingDet_zero (hV : IsCoordinateSetting G r S F V)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    centralLinearisingDet hG r L V 0 c = 1 := by
  rw [centralLinearisingDet, hV.unitCentralDeriv_zero hr hL hm hc, ContinuousLinearMap.comp_zero]
  have h0 : LieSpace.compress hG
      ((0 : Mat →L[ℂ] Mat).toLinearMap.restrictScalars ℝ) = 0 :=
    LinearMap.ext fun _ ↦ map_zero (LieSpace.proj hG)
  rw [h0, sub_zero, LinearMap.det_id]

/-- **Upstream's determinant of `I - (L q_c)⁻¹ K_c` on `𝔤^c` is our factor of the central bond**
(Core, `eq:central-change`), where `(L q_c)⁻¹ K_c` preserves `𝔤`. -/
theorem detLie_id_sub_eq_ofReal_centralLinearisingDet {B : Form1 N (L * m)} {c : Fin 4 × Site m}
    (hT : Set.MapsTo (Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c)
      G.lie G.lie) :
    RetainedUnit.detLie hG (ContinuousLinearMap.id ℂ Mat -
      Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c) =
        (centralLinearisingDet hG r L V B c : ℂ) := by
  rw [detLie_eq_ofReal_det_compress fun Z hZ ↦ (lieSubmodule hG).sub_mem hZ (hT hZ),
    centralLinearisingDet, ← LieSpace.compress_id, ← LieSpace.compress_sub]
  rfl

/-- **The Jacobian ratio of the coordinates** (Core, `eq:jacobian`, `eq:fluctuation-weight`): in a
real setting, for `‖C B‖_∞ < a_7`,
`𝒥(V, B)/𝒥(V, 0) = ∏_b σ(B'(b))/σ₀ ∏_c det(I - (L q_c)⁻¹ K_c(C B))`: the factors of the central
bonds cancel, and at `B = 0` the form `B'` vanishes and the determinants are `1`. -/
theorem IsRealCoordinateSetting.fluctJacobian_div_zero [CompactSpace G.carrier]
    (hV : IsRealCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ < unitFixedRadius r L) :
    fluctJacobian hG r L S V B / fluctJacobian hG r L S V 0 =
      (∏ b, haarDensity hG (linearisedField hG r L S V B b) / haarDensityZero hG) *
        ∏ c : S.coarse, centralLinearisingDet hG r L V
          (unitProj r L V S.coarse (lieForm hG S.starBonds B)) c.1 := by
  have : NeZero m := ⟨by omega⟩
  have hS := hV.toIsCoordinateSetting
  have hC₀ : unitProj r L V S.coarse (lieForm hG S.starBonds 0) = 0 := by
    rw [map_zero, map_zero]
  have hdet₀ : linearisingDet hG r L S V 0 = 1 := by
    rw [hS.linearisingDet_eq_prod hr hL hm
      (by rw [hC₀, norm_zero]; exact unitFixedRadius_pos hr.pos hL.pos), hC₀]
    exact Finset.prod_eq_one fun c _ ↦ hS.centralLinearisingDet_zero hr hL (by omega) c.2
  have hσ₀ : ∀ b, haarDensity hG (linearisedField hG r L S V 0 b) = haarDensityZero hG :=
    fun b ↦ by
      rw [linearisedField, hS.linearisedForm_zero hr hL (by omega), haarDensityZero_def]
      exact congrArg _ (map_zero (LieSpace.proj hG))
  have hz := ((hV.isRealUnitAverage hG hr hL (by omega)).centralFactor_pos hG).ne'
  have hσ := (haarDensityZero_pos hG).ne'
  rw [fluctJacobian, fluctJacobian, hdet₀, hS.linearisingDet_eq_prod hr hL hm hB,
    Finset.prod_div_distrib, Finset.prod_congr rfl fun b _ ↦ hσ₀ b, Finset.prod_const]
  field_simp

end Ratio

end WilsonLoop

/-! ### Upstream's Jacobian terms -/

namespace RetainedUnit

open WilsonLoop



namespace CoordSetting.CastsTo

variable [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)] {rM r : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {V F : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
  (hn : n < S.k) (hr : G.IsLogRadius r)
include H hn hr

omit [NeZero N] in
/-- **`(L q_c)⁻¹` of the setting is ours** (Core, `def:unit-average`(ii)). -/
theorem qinv_eq (hV : IsCoordinateSetting G r sets F V)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    σ.qinv c = Ring.inverse ((S.L : ℂ) • unitQc r S.L V (c.1, c.2.cast em)) := by
  have hl := H.avgLoopsLtAt hr hV hc
  obtain ⟨-, -, rfl⟩ := H
  subst em
  change _ = Ring.inverse ((S.L : ℂ) • unitQc r S.L (σ.Vref.cast e) c)
  rw [natCast_smul_unitQc_eq_smul_qc S.L_odd hl, scaleSite_eq_cast_up hn e, ← hS_eq_div_two,
    qc_cast]
  rfl

/-- **`K_c` of the setting is ours** (Core, `eq:central-change`): for `‖B‖_∞` less than both
numbers `a_7`, upstream's derivative `Kc σ B c` of `D̃(·)(c)` in the value at the central bond is
`unitCentralDeriv`. -/
theorem Kc_eq_unitCentralDeriv (hV : IsCoordinateSetting G r sets F V) (hrM : 0 < rM)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < a7 (hS S) rM)
    (hB' : ‖B‖ < unitFixedRadius r S.L) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (hc : c ∈ σ.cset) :
    Kc σ B c = unitCentralDeriv r S.L V (Form1.cast e B) (c.1, c.2.cast em) := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  set ℓ := Form1.single (N := N) (unitCentralBond S.L (c.1, c.2.cast em))
  have hadd (Y : Mat) : Form1.cast e (B + deltaB (cb (hS S) S.mT S.k n c) Y) =
      Form1.cast e B + ℓ Y := by
    rw [← Form1.castₗ_apply, map_add, Form1.castₗ_apply, Form1.castₗ_apply, deltaB_eq_single,
      Form1.cast_single, ← Site.bondCastEquiv_apply, ← unitCentralBond_cast_eq_cb em e hn]
  have hcont : Tendsto (fun Y : Mat ↦ ‖B + deltaB (cb (hS S) S.mT S.k n c) Y‖) (𝓝 0) (𝓝 ‖B‖) :=
    (continuous_const.add (ContinuousLinearMap.continuous _)).norm.tendsto' _ _ (by simp)
  have hev : (fun Y : Mat ↦ Dset σ (a7 (hS S) rM) (B + deltaB (cb (hS S) S.mT S.k n c) Y) c)
      =ᶠ[𝓝 0] fun Y ↦ unitD r S.L V (Form1.cast e B + ℓ Y) c.1 (c.2.cast em) := by
    filter_upwards [hcont.eventually_lt_const hB, hcont.eventually_lt_const hB'] with Y h h'
    rw [← hadd, H.unitD_apply_eq_Dset hn hr hV hrM h.le h'.le hc]
  have hd := ((hV.differentiableOn_unitD_apply hr S.L_odd hm
    ((H.mem_cset_iff c).1 hc)).differentiableAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (by rwa [Form1.norm_cast] : ‖Form1.cast e B‖ < _)))).hasFDerivAt
  rw [Kc, hev.fderiv_eq]
  have hx : Form1.cast e B = Form1.cast e B + ℓ 0 := by rw [map_zero, add_zero]
  rw [hx] at hd
  exact (hd.comp 0 (ℓ.hasFDerivAt.const_add (Form1.cast e B))).fderiv.trans (by rw [← hx])

variable {hG : G.LieInput} (hV : IsRealCoordinateSetting G r sets F V) (hrM : 0 < rM)
include hV hrM

/-- **`J_c` of the setting is the logarithm of our factor `det(I - (L q_c)⁻¹ K_c)`** (Core,
`eq:central-change`): for a form `B` with values in `𝔤`, with `‖B‖_∞` less than upstream's `a_7` and
at most the half of ours, the determinant on `𝔤^c` in `Jc σ hG B c` is real and positive. -/
theorem Jc_eq_log_centralLinearisingDet {B : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ‖B‖ < a7 (hS S) rM) (hB' : ‖B‖ ≤ unitFixedRadius r S.L / 2)
    (hBg : ∀ μ x, B μ x ∈ G.lie) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (hc : c ∈ σ.cset) :
    Jc σ hG B c = ((Real.log (centralLinearisingDet hG r S.L V (Form1.cast e B)
      (c.1, c.2.cast em)) : ℝ) : ℂ) := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hc' := (H.mem_cset_iff c).1 hc
  have hlt := hB'.trans_lt (half_lt_self (unitFixedRadius_pos hr.pos S.L_odd.pos))
  have hBc : ‖Form1.cast e B‖ ≤ unitFixedRadius r S.L / 2 := (Form1.norm_cast e B).trans_le hB'
  have hBcg := Form1.cast_apply_mem e hBg
  have hT := hV.mapsTo_inverse_unitQc_unitCentralDeriv_lie hr S.L_odd hG hm
    ((Form1.norm_cast e B).trans_lt hlt) hBcg hc'
  rw [Jc, H.qinv_eq hn hr hV.toIsCoordinateSetting hc,
    H.Kc_eq_unitCentralDeriv hn hr hV.toIsCoordinateSetting hrM hB hlt hc,
    Complex.ofReal_log (hV.centralLinearisingDet_pos hr S.L_odd hG hm hBc hBcg hc').le]
  exact congrArg Complex.log (detLie_id_sub_eq_ofReal_centralLinearisingDet hT)

/-- **`B'` of the setting at a fine bond is the value of our `linearisedField`** (Core,
`eq:fluctuation-coordinates`; `cast_Bprime_eq_linearisedForm`). -/
theorem Bprime_eq_val_linearisedField {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → LieSpace hG} (hXB : Form1.cast e X = lieForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L)
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ σ.bset) :
    Bprime σ X b.1 b.2 = LieSpace.val
      (linearisedField hG r S.L sets V B ⟨(b.1, b.2.cast e), (H.mem_bset_iff b).1 hb⟩) := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hS := hV.toIsCoordinateSetting
  have hC : ‖unitProj r S.L V sets.coarse (lieForm hG sets.starBonds B)‖ ≤
      unitFixedRadius r S.L := by
    rwa [← H.cast_Cmap_eq_unitProj_lieForm hn hr hS hXB, Form1.norm_cast]
  rw [← Form1.cast_apply_cast e (Bprime σ X),
    H.cast_Bprime_eq_linearisedForm hn hr hS hrM hXB hX hX',
    ← hV.lieForm_linearisedField hr S.L_odd hm hC,
    lieForm_apply_of_mem _ ((H.mem_bset_iff b).1 hb)]

variable [CompactSpace G.carrier]

/-- **The Jacobian terms of upstream's exponent are `log(𝒥(V, B)/𝒥(V, 0))`** (Core,
`eq:jacobian`, `eq:fluctuation-weight`): for a function `B` on `𝖻'^*` with values in `𝔤`, `X` the
form of upstream's lattice equal to `B` on `𝖻'^*` and to zero elsewhere, and `‖C X‖_∞` less than
upstream's `a_7` and at most the half of ours, the sum over the coarse bonds of `J_c(C X)` and over
the fine bonds of `log det φ(ad_{B'(X)(b)})` is the real number `log(𝒥(V, B)/𝒥(V, 0))`. -/
theorem sum_Jc_add_sum_log_detC (hm : 3 ≤ m) {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → LieSpace hG} (hXB : Form1.cast e X = lieForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ < a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L / 2) :
    ∑ c ∈ σ.cset, Jc σ hG (σ.Cmap X) c +
        ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ X b.1 b.2)) =
      ((Real.log (fluctJacobian hG r S.L sets V B / fluctJacobian hG r S.L sets V 0) : ℝ) : ℂ) := by
  have hL := S.L_odd
  have hm₂ : 2 ≤ m := by omega
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have hS := hV.toIsCoordinateSetting
  have hC := H.cast_Cmap_eq_unitProj_lieForm hn hr hS hXB
  have hCn : ‖unitProj r S.L V sets.coarse (lieForm hG sets.starBonds B)‖ ≤
      unitFixedRadius r S.L / 2 := by rwa [← hC, Form1.norm_cast]
  have hCg := (hV.isRealUnitAverage hG hr hL hm₂).unitProj_apply_mem_lie hG (lieForm_apply_mem B)
  have hCg' : ∀ μ x, σ.Cmap X μ x ∈ G.lie := fun μ x ↦ by
    rw [← Form1.cast_apply_cast e (σ.Cmap X), hC]
    exact hCg _ _
  have hball : ∀ b, linearisedField hG r S.L sets V B b ∈ chartBall hG := fun b ↦ by
    refine (mem_chartBall hG).2 (((norm_val_le_norm_lieForm _ b).trans
      (hV.norm_lieForm_linearisedField_le hr hL hm₂ hCn)).trans_lt ?_)
    have := unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos
    have := unitRadius_le_one (r := r) hL.pos
    linarith [Real.log_two_gt_d9]
  have hpos₁ : ∀ b, WilsonLoop.haarDensity hG (linearisedField hG r S.L sets V B b) /
      haarDensityZero hG ≠ 0 := fun b ↦
    (div_pos (haarDensity_pos (hball b)) (haarDensityZero_pos hG)).ne'
  have hpos₂ : ∀ c : sets.coarse, centralLinearisingDet hG r S.L V
      (unitProj r S.L V sets.coarse (lieForm hG sets.starBonds B)) c.1 ≠ 0 :=
    fun c ↦ (hV.centralLinearisingDet_pos hr hL hG hm₂ hCn hCg c.2).ne'
  rw [hV.fluctJacobian_div_zero hr hL hm (hCn.trans_lt (half_lt_self ha)),
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ ↦ hpos₁ b)
      (Finset.prod_ne_zero_iff.2 fun c _ ↦ hpos₂ c),
    Real.log_prod fun b _ ↦ hpos₁ b, Real.log_prod fun c _ ↦ hpos₂ c, add_comm,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
  congr 1
  · refine Eq.trans (Finset.sum_equiv (Site.bondCastEquiv e) H.mem_bset_iff fun b hb ↦ ?_)
      (Finset.sum_coe_sort sets.fine fun b ↦ ((Real.log (WilsonLoop.haarDensity hG
        (LieSpace.proj hG (linearisedForm hG r S.L sets V B b.1 b.2)) / haarDensityZero hG) : ℝ) :
          ℂ)).symm
    rw [H.Bprime_eq_val_linearisedField hn hr hV hrM hXB hX.le (hX'.trans (half_le_self ha.le)) hb,
      log_detC_eq (hball _)]
    rfl
  · rw [Finset.sum_coe_sort sets.coarse fun c ↦ ((Real.log (centralLinearisingDet hG r S.L V
      (unitProj r S.L V sets.coarse (lieForm hG sets.starBonds B)) c) : ℝ) : ℂ)]
    refine Finset.sum_equiv (Site.bondCastEquiv em) H.mem_cset_iff fun c hc ↦ ?_
    rw [H.Jc_eq_log_centralLinearisingDet hn hr hV hrM hX hX' hCg' hc, hC]
    rfl

end CoordSetting.CastsTo

end RetainedUnit

/-! ### The step on the torus -/

namespace WilsonLoop

open RetainedUnit

/-- **The Jacobian terms of upstream's exponent at a fluctuation of the step on the torus are
`log(𝒥(gA)/𝒥(0))`** (Core, `eq:jacobian`, `eq:fluctuation-weight`): for a setting `σ` of upstream
with the sets of the step and the reference field `V^{(n)}` of the field `W`
(`exists_castsTo_torusReference`), for a fluctuation `A` and the form `X` of upstream's lattice
equal to `A` on `𝖻^*` and to zero elsewhere, and for `‖C (gX)‖_∞` less than upstream's `a_7` and at
most the half of ours, the sum of the `J_c` and of the `log det φ(ad_{B'(b)})` in
`StepGeometry.dExp` is the logarithm of `torusJacobianRatio g W A`. -/
theorem sum_Jc_add_sum_log_detC_eq_log_torusJacobianRatio [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {rM : ℝ}
    {σ : CoordSetting G (r0 (hS (torusStepSeqDom S e he R n hn)) rM)
      (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
      (torusStepSeqDom S e he R n hn).k n}
    {W : GField G (S.cellNum (n + 1))}
    (H : σ.CastsTo ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn hn).symm
      ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn)
      (torusStepSets S e he R n hn) (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
    {F : Config N (S.L * S.cellNum (n + 1))}
    (hV : IsCoordinateSetting G r (torusStepSets S e he R n hn) F
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
    (hrM : 0 < rM)
    {X : Form1 N (nn (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
      (torusStepSeqDom S e he R n hn).k n)} {A : TorusFluct hG S e he R n hn}
    (hXA : Form1.cast ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) X =
      lieForm hG (torusStepSets S e he R n hn).starBonds A) {g : ℝ}
    (hX : ‖σ.Cmap ((g : ℂ) • X)‖ < a7 (hS (torusStepSeqDom S e he R n hn)) rM)
    (hX' : ‖σ.Cmap ((g : ℂ) • X)‖ ≤ unitFixedRadius r S.L / 2) :
    ∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • X)) c +
        ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ ((g : ℂ) • X) b.1 b.2)) =
      ((Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) : ℝ) : ℂ) :=
  H.sum_Jc_add_sum_log_detC hn hr (.of_gField hV) hrM (S.three_le_cellNum_succ hn)
    (cast_ofReal_smul_eq_lieForm _ hXA g) hX hX'

end WilsonLoop

end CoreLean
