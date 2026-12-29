module

public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.CentralFactorAnalytic
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.LieFormAnalytic
public import CoreLean.WilsonLoop.Core.TorusMovedField
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityAnalytic

/-!
# The Jacobian of the coordinates of the fluctuation is analytic

The Jacobian of the coordinates of the fluctuation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:jacobian`),

`𝒥(W, B̃) = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`

(`fluctJacobian`), is built from objects holomorphic in the reference field and in the fluctuation:
the maps `L q_c` (`lem:unit-average-bond`(i)), invertible on a setting of the coordinates, the
density `σ` of the Haar measure on the ball of the chart (`lem:haar-density`), the coordinates
`B'_W(B̃)` (`thm:fluctuation-coordinates`) and the derivative of the holomorphic map `D̃_W`
(`prop:unit-linearising`(ii)).  So `𝒥` is jointly real analytic in the reference field, along real
analytic families of settings of the coordinates, and in the fluctuation on the ball
`‖B̃‖_∞ < a_8`, on which it is positive (`IsCoordinateSetting.fluctJacobian_pos`).  The
logarithm of the ratio `𝒥(gA)/𝒥(0)` in the remainder of the fluctuation (`eq:fluctuation-weight`)
is read through it (`ZeroCouplingSetting.eventually_analyticAt_log_stepJacobianRatio`).

## Main definitions

* `CoreLean.WilsonLoop.coordinateRadius`: a radius `a_8` of the coordinates
  (`eq:coordinates-constant`).

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticAt_linearisedForm`: the coordinates
  `B'_W(B̃)` are jointly real analytic in the reference field and the fluctuation.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord`: the moved field
  `e^{iB'} V(p)` is a jointly real analytic family.
* `CoreLean.WilsonLoop.analyticAt_centralFactor_comp`: the factor `z` of the central bonds is real
  analytic along real analytic families of configurations at which `det(L q_c) ≠ 0`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticAt_fluctJacobian`: **the Jacobian is jointly
  real analytic** in the reference field and the fluctuation.

## Implementation notes

* **The settings.**  The reference fields `V(p)` form a setting of the coordinates for every `p`
  near `p₀`: the maps `L q_c` are invertible there and `D̃_{V(p)}` is defined on the ball of the
  radius `a_7` (`unitFixedRadius`), as `eventually_isCoordinateSetting_chainStepReference` gives it
  for the reference field of a step.
* **The proof** of the analyticity of `𝒥` does not differentiate `D̃`: by
  `thm:fluctuation-coordinates`(iii) in the form `𝒥(V, B̃) = ∏_b σ(B̃(b)) z(Ψ(V, B̃) ∪ V)`
  (`IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor`), it is the product of the density `σ`,
  real analytic on the ball of the chart (`analyticAt_haarDensity`), and of the factor `z` of the
  central bonds at the moved field `e^{iB'} V` (`GField.glue_fluctCoord`), an analytic family by
  the analyticity of the coordinates, along which `z` is analytic where the determinants of the
  maps `L q_c` do not vanish (`analyticAt_centralFactor_comp`), as at the base, where `z > 0`
  (`IsCoordinateSetting.le_centralFactor_glue_fluctCoord`).

## References

* Core `eq:jacobian`, `thm:fluctuation-coordinates`(iii), `lem:jacobian-factor`,
  `lem:unit-average-bond`(i), `prop:unit-linearising`(ii), `lem:haar-density`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ}
  {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}

/-! ### The radius of the coordinates -/

variable (r L) in
/-- **A radius `a_8` of the coordinates of the fluctuation** (Core, the first condition of
`eq:coordinates-constant`, `(2 + 4L³C_ul) a_8 ≤ a_7`): `a_7 / (2 + 4L³C_ul)`, the largest such
number.  The Core's `a_8`, which satisfies the other conditions of `eq:coordinates-constant` as
well, is at most this.  The coordinates are analytic on the ball `‖B̃‖_∞ < a_8`
(`IsCoordinateSetting.analyticAt_linearisedForm`). -/
def coordinateRadius : ℝ :=
  unitFixedRadius r L / (2 + 4 * L ^ 3 * unitConst r L)

theorem coordinateRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < coordinateRadius r L := by
  have := unitConst_pos hr hL
  have := unitFixedRadius_pos hr hL
  unfold coordinateRadius
  positivity

/-- `(2 + 4L³C_ul) a_8 = a_7` at `a_8 = coordinateRadius r L`. -/
theorem mul_coordinateRadius (hr : 0 < r) (hL : 0 < L) :
    (2 + 4 * L ^ 3 * unitConst r L) * coordinateRadius r L = unitFixedRadius r L := by
  have := unitConst_pos hr hL
  rw [coordinateRadius, mul_div_cancel₀ _ (by positivity)]

/-- `(2 + 4L³C_ul) a_8 ≤ a_7` at `a_8 = coordinateRadius r L` (`mul_coordinateRadius`): the radius
satisfies the first condition of `eq:coordinates-constant`. -/
theorem mul_coordinateRadius_le (hr : 0 < r) (hL : 0 < L) :
    (2 + 4 * L ^ 3 * unitConst r L) * coordinateRadius r L ≤ unitFixedRadius r L :=
  (mul_coordinateRadius hr hL).le

/-! ### The analyticity of the coordinates and of the Jacobian -/

omit [CompactSpace G.carrier] in
/-- **The factor of the central bonds is real analytic along real analytic families** (derived; not
stated in the Core; from Core `eq:step-constant`, `lem:unit-average-bond`(i)): along a real
analytic family `W` of configurations, at whose value at `p₀` the loops of the bonds `c ∈ s` lie
strictly inside the ball of radius `r ≤ 1` and the real maps `L q_c` of `𝔤` (`unitQcLie`) are
invertible, `p ↦ z(W(p)) = ∏_{c ∈ s} |det(L q_c)|⁻¹` (`centralFactor`) is real analytic at `p₀`,
for odd `L`: the maps `L q_c` are holomorphic in the matrix coordinates of the configuration
(`analyticAt_smul_unitQc_comp`), and `unitQcLie` is their compression to `𝔤`
(`analyticAt_centralFactor`). -/
theorem analyticAt_centralFactor_comp (hL : Odd L) (hr : r ≤ 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → Config N (L * m)} {p₀ : E}
    (hW : Config.AnalyticFamilyAt W p₀) {s : Finset (Fin 4 × Site m)}
    (hloops : ∀ c ∈ s, (W p₀).AvgLoopsLtAt r L c.1 c.2)
    (hdet : ∀ c ∈ s, LinearMap.det (unitQcLie hG r L (W p₀) c) ≠ 0) :
    AnalyticAt ℝ (fun p ↦ centralFactor hG r L (W p) s) p₀ :=
  analyticAt_centralFactor (fun c hc ↦ LieSpace.analyticAt_compress_apply
    (Config.analyticAt_comp_of_analyticAt_ofForm (F := fun V ↦ (L : ℂ) • unitQc r L V c)
      (analyticAt_smul_unitQc_comp hL hr (Config.analyticAt_ofForm_apply_toForm _)
        (by rw [Config.ofForm_toForm]; exact hloops c hc)) hW)) hdet

omit [CompactSpace G.carrier] in
/-- **The coordinates `B'_W(B̃)` of the fluctuation are jointly real analytic** (derived; not
stated in the Core; from Core `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`,
`lem:unit-average-bond`(i), `prop:unit-linearising`(ii)): along a real analytic family `V` of gauge
fields which form a setting of the coordinates near `p₀`, for `a_8` with
`(2 + 4L³C_ul) a_8 ≤ a_7` and a fluctuation `B̃₀` with `‖B̃₀‖_∞ < a_8`,
`(p, B̃) ↦ B'_{V(p)}(B̃) = C B̃ - h D̃(C B̃)` (`linearisedForm`) is real analytic at `(p₀, B̃₀)`.

The proof is in the matrix coordinates `X` of the configurations (`Config.ofForm`) and the forms
`Z`, at the values `X₀` of `V(p₀)` and `Z₀ = B̃₀` extended by zero:
* `C` and `h` are holomorphic in `(X, Z)` at `(X₀, Z₀)` (`analyticAt_unitProj_comp`,
  `analyticAt_unitH_comp_of_apply`), with the hypotheses at the base point and at the bonds of `𝖼'`
  only, which a setting gives (`IsCoordinateSetting.avgLoopsLtAt`,
  `IsCoordinateSetting.isUnit_unitQc`);
* at each `c ∈ 𝖼'`, `D̃(C Z)(c)` has a holomorphic germ at `(X₀, Z₀)`, equal to `D̃` wherever the
  hypothesis of `lem:unit-average-bond` holds (`exists_analyticAt_unitD_apply_eq`: the analytic
  implicit function theorem for `Φ_c` at the single point, and the uniqueness of its fixed point);
  along the real family the hypothesis holds at every `V(p)` with `p` near `p₀` (`hS`);
* `B' = C B̃ - h D̃(C B̃)` reads `D̃` at the bonds of `𝖼'` only, so near `(p₀, B̃₀)` it is the
  holomorphic function of `(X, Z)` built from the germs, at the real point `(toForm V(p), B̃)`.

The analyticity of `D̃` on an open set of complex configurations (`analyticOnNhd_unitD_apply_comp`)
does not apply as it stands: near `V(p₀)` the hypothesis of `lem:unit-average-bond` holds only with
a radius larger than `r_0²/(32 L³)` (`IsNearTrivialWith.eventually_ofForm`), for which its
estimates would have to be redone. -/
theorem IsCoordinateSetting.analyticAt_linearisedForm (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → GField G (L * m)}
    {p₀ : E} (hV : GField.AnalyticFamilyAt V p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r S (V p).toConfig (V p).toConfig) {a₈ : ℝ}
    (ha₈ : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B₀ : S.starBonds → LieSpace hG} (hB₀ : ‖lieForm hG S.starBonds B₀‖ < a₈) :
    AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      linearisedForm hG r L S (V q.1).toConfig q.2) (p₀, B₀) := by
  have : NeZero m := ⟨by omega⟩
  have hS₀ := hS.self_of_nhds
  have ha₇ := unitFixedRadius_pos hr.pos hL.pos
  -- the complex coordinates `(X, Z)`, at `(X₀, Z₀)`: the values of `V(p₀)` and `B̃₀`
  set X₀ := Config.toForm (V p₀).toConfig
  set Z₀ := lieForm hG S.starBonds B₀
  have hofForm : Config.ofForm X₀ = (V p₀).toConfig := Config.ofForm_toForm _
  have hW : ∀ σ w, AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      ((Config.ofForm q.1 σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
      (X₀, Z₀) := fun σ w ↦
    (Config.analyticAt_ofForm_apply_toForm _ σ w).comp_of_eq analyticAt_fst rfl
  have hloops : ∀ c ∈ S.coarse, (Config.ofForm X₀).AvgLoopsLtAt r L c.1 c.2 := fun c hc ↦ by
    rw [hofForm]
    exact hS₀.avgLoopsLtAt hr hL (by omega) hc
  have hunit : ∀ c ∈ S.coarse, IsUnit ((L : ℂ) • unitQc r L (Config.ofForm X₀) c) :=
    fun c hc ↦ by
      rw [hofForm]
      exact hS₀.isUnit_unitQc hr hL (by omega) hc
  -- `C Z`, holomorphic in `(X, Z)`
  have hY : AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      unitProj r L (Config.ofForm q.1) S.coarse q.2) (X₀, Z₀) :=
    analyticAt_unitProj_comp hL hr.lt_one.le hW hloops hunit analyticAt_snd
  have hY₀ : ∀ c, blockNorm L c (unitProj r L (Config.ofForm X₀) S.coarse Z₀) <
      unitFixedRadius r L := fun c ↦ by
    rw [hofForm]
    exact (blockNorm_le_norm c _).trans_lt ((hS₀.norm_unitProj_le_unitFixedRadius_div_two hr hL
      (by omega) ha₈ hB₀.le).trans_lt (half_lt_self ha₇))
  -- the germs of `D̃(C Z)(c)`, `c ∈ 𝖼'`
  have hgerm : ∀ c ∈ S.coarse, ∃ g : Form1 N (L * m) × Form1 N (L * m) → Matrix (Fin N) (Fin N) ℂ,
      AnalyticAt ℂ g (X₀, Z₀) ∧ ∀ᶠ q in 𝓝 (X₀, Z₀),
        (∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
          IsNearTrivialWith L G (Config.ofForm q.1) c (unitNearRadius r L) u A) →
        unitD r L (Config.ofForm q.1) (unitProj r L (Config.ofForm q.1) S.coarse q.2) c.1 c.2 =
          g q := fun c hc ↦ by
    obtain ⟨u, A, h⟩ := hS₀.near c hc
    exact exists_analyticAt_unitD_apply_eq_of_lt hr hL (by omega) hW hY (by rwa [hofForm]) (hY₀ c)
  choose! g hg hgeq using hgerm
  -- `B' = C Z - h D̃(C Z)`, holomorphic in `(X, Z)` with the germs in the place of `D̃`
  have hF : AnalyticAt ℂ (fun q : Form1 N (L * m) × Form1 N (L * m) ↦
      unitProj r L (Config.ofForm q.1) S.coarse q.2 -
        unitH r L (Config.ofForm q.1) S.coarse (fun μ y ↦ g (μ, y) q)) (X₀, Z₀) :=
    hY.sub (analyticAt_unitH_comp_of_apply hL hr.lt_one.le hW hloops hunit hg)
  -- the real point `(toForm V(p), B̃)`
  have hι : AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      (Config.toForm (V q.1).toConfig, lieForm hG S.starBonds q.2)) (p₀, B₀) :=
    ((Config.analyticAt_toForm_comp hV).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd.lieForm
  refine ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq hι rfl).congr ?_
  have hS' := (continuousAt_fst (p := (p₀, B₀))).eventually hS
  have hg' : ∀ c ∈ S.coarse, ∀ᶠ q in 𝓝 (p₀, B₀), _ := fun c hc ↦ hι.continuousAt.eventually
    (hgeq c hc)
  filter_upwards [hS', (Finset.eventually_all S.coarse).2 hg'] with q hq hqg
  simp only [Function.comp_apply, Config.ofForm_toForm, linearisedForm, unitLinearising]
  congr 1
  refine unitH_congr fun c hc ↦ ?_
  have hc' := hqg c hc (by rw [Config.ofForm_toForm]; exact hq.near c hc)
  rw [Config.ofForm_toForm] at hc'
  exact hc'.symm

omit [CompactSpace G.carrier] in
/-- **The moved field `e^{iB'} V(p)` is a jointly real analytic family** (derived; not stated in
the Core; from Core `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`): along a real
analytic family `V` of gauge fields which form a setting of the coordinates near `p₀`, for `a_8`
with `(2 + 4L³C_ul) a_8 ≤ a_7` and a fluctuation `B̃₀` with `‖B̃₀‖_∞ < a_8`, the field
`Ψ(V(p), B̃) ∪ V(p)` of the fluctuation is a real analytic family of `(p, B̃)` at `(p₀, B̃₀)`.  It
is `e^{iB'} V(p)` (`GField.glue_fluctCoord`), with the coordinates `B'_{V(p)}(B̃)` analytic
(`IsCoordinateSetting.analyticAt_linearisedForm`), and so is the move
(`Config.AnalyticFamilyAt.moveC`). -/
theorem IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → GField G (L * m)}
    {p₀ : E} (hV : GField.AnalyticFamilyAt V p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r S (V p).toConfig (V p).toConfig) {a₈ : ℝ}
    (ha₈ : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B₀ : S.starBonds → LieSpace hG} (hB₀ : ‖lieForm hG S.starBonds B₀‖ < a₈) :
    GField.AnalyticFamilyAt (fun q : E × (S.starBonds → LieSpace hG) ↦
      GField.glue S.fine (fluctCoord hG r L S (V q.1) q.2) (V q.1)) (p₀, B₀) := by
  have hM := Config.AnalyticFamilyAt.moveC (hV.comp_fst B₀)
    (AnalyticAt.lieForm (hG := hG) (T := S.fine) (AnalyticAt.lieRestrict (T := S.fine)
      (analyticAt_linearisedForm hr hL hm hV hS ha₈ hB₀)))
  intro σ w
  refine (hM σ w).congr (.of_forall fun q ↦ ?_)
  simp only [GField.glue_fluctCoord, GField.toConfig_move]
  rfl

/-- **The Jacobian of the coordinates of the fluctuation is jointly real analytic** (derived; not
stated in the Core; from Core `eq:jacobian`, `thm:fluctuation-coordinates`(iii),
`lem:unit-average-bond`(i), `prop:unit-linearising`(ii), `lem:haar-density`): along a real
analytic family `V` of gauge fields which form a setting of the coordinates near `p₀`, for `a_8`
with `(2 + 4L³C_ul) a_8 ≤ a_7` (`eq:coordinates-constant`) and a fluctuation `B̃₀` with
`‖B̃₀‖_∞ < a_8`, the Jacobian `(p, B̃) ↦ 𝒥(V(p), B̃)` is real analytic at `(p₀, B̃₀)`.  It is
positive there (`IsCoordinateSetting.fluctJacobian_pos`).  Near `(p₀, B̃₀)`,
`𝒥 = ∏_b σ(B̃(b)) z(e^{iB'} V(p))` (`IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor`), with
`σ` analytic on the ball of the chart (`analyticAt_haarDensity`) and `z` analytic along the moved
field (`analyticAt_centralFactor_comp`), which is an analytic family by the analyticity of the
coordinates `B'_{V(p)}(B̃)` (`IsCoordinateSetting.analyticAt_linearisedForm`). -/
theorem IsCoordinateSetting.analyticAt_fluctJacobian (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → GField G (L * m)}
    {p₀ : E} (hV : GField.AnalyticFamilyAt V p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r S (V p).toConfig (V p).toConfig) {a₈ : ℝ}
    (ha₈ : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B₀ : S.starBonds → LieSpace hG} (hB₀ : ‖lieForm hG S.starBonds B₀‖ < a₈) :
    AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      fluctJacobian hG r L S (V q.1).toConfig q.2) (p₀, B₀) := by
  have : NeZero m := ⟨by omega⟩
  have hS₀ := hS.self_of_nhds
  -- near `(p₀, B̃₀)`: `𝒥(V(p), B̃) = ∏_b σ(B̃(b)) z(Ψ(V(p), B̃) ∪ V(p))`
  have hlie : AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      lieForm hG S.starBonds q.2) (p₀, B₀) := analyticAt_snd.lieForm
  have hB' := hlie.continuousAt.norm.eventually (gt_mem_nhds hB₀)
  -- `Ψ(V(p), B̃) ∪ V(p) = e^{iB'} V(p)`, an analytic family
  have hW := analyticFamilyAt_glue_fluctCoord hr hL hm hV hS ha₈ hB₀
  -- at the base, the loops lie inside the ball and `z > 0`, so `det(L q_c) ≠ 0`
  have hz := (pow_pos (mul_pos (pow_pos (Nat.cast_pos.2 hL.pos) _) (Real.exp_pos _)) _).trans_le
    (hS₀.le_centralFactor_glue_fluctCoord hr hL (by omega) ha₈ hB₀.le)
  have hdet : ∀ c ∈ S.coarse, LinearMap.det (unitQcLie hG r L
      (GField.glue S.fine (fluctCoord hG r L S (V p₀) B₀) (V p₀)).toConfig c) ≠ 0 :=
    fun c hc h ↦ (Finset.prod_ne_zero_iff.1 hz.ne' c hc) (by rw [h, abs_zero, inv_zero])
  have hz' := analyticAt_centralFactor_comp (hG := hG) hL hr.lt_one.le hW
    (fun c hc ↦ hS₀.avgLoopsLtAt_glue_fluctCoord hr hL (by omega) ha₈ hB₀.le hc) hdet
  -- `σ` is analytic on the ball of the chart, which contains the values of `B̃₀`
  have hσ : AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      ∏ s, haarDensity hG (q.2 s)) (p₀, B₀) :=
    Finset.analyticAt_fun_prod _ fun s _ ↦ (analyticAt_haarDensity ((mem_chartBall hG).2
      (((norm_val_le_norm_lieForm B₀ s).trans hB₀.le).trans_lt
        (lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha₈)))).comp_of_eq
      (analyticAt_pi_iff.1 analyticAt_snd s) rfl
  refine (hσ.mul hz').congr ?_
  filter_upwards [(continuousAt_fst (p := (p₀, B₀))).eventually hS, hB'] with q hq hqB
  exact (hq.fluctJacobian_eq_mul_centralFactor hr hL hm ha₈ hqB.le).symm

end CoreLean.WilsonLoop
