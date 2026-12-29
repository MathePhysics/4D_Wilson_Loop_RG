module

public import CoreLean.WilsonLoop.Core.AdEquivariant
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LineDeriv.Basic
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# The Ward identity of the functionals invariant under the gauge transformations

A function `F` of the gauge fields of a torus which is invariant under the gauge transformations
has a polarisation, in the exponential chart `b ↦ e^{ib}` at the trivial field, which vanishes on
the gradients, `Π(dλ, B) = 0`, as soon as its derivative vanishes at `0`: differentiating
`F(e^{ib}) = F(g_s e^{ib})` along the gauge transformations `g_s = e^{isλ}`, whose generator at
`e^{ib}` is `-dλ` to first order in `b`, gives `Π(dλ, B) + DF(0)(·) = 0` (Supplement
`S-prop:bare-polarisation`, Step 4: "differentiating `⟨∇F₀(U), D_U λ⟩ ≡ 0` at `U = 1`"; Core
`lem:ward`(ii)).

The same holds for the functions read on the fields of the cosets of a subgroup `S` of the
translations, `b ↦ F(e^{i A_S b})` with the average `A_S` over `S` (`translationAverage`), if `F`
is invariant under the gauge transformations which commute with the translations of `S`
(Supplement `S-sec:symbols`, "Cosets"): the average of a gradient is the gradient of the average.

## Main definitions

* `CoreLean.WilsonLoop.expGauge l X s`: the gauge transformation `x ↦ e^{i s l(x) X}`.
* `CoreLean.WilsonLoop.gaugeChart l X B`: `(s, t) ↦ (1/i) log((e^{itB})^{g_s})`, the field `tB`
  carried along the gauge transformations `g_s = expGauge l X s`, in the exponential chart.
* `CoreLean.WilsonLoop.IsLocallyGaugeInvariantOn hG S F`: `F` takes the same values at `A` and at
  the field of `(e^{iA})^g`, for `A` near `0` and `g` near `1` invariant under `S`.

## Main statements

* `polarisation_eq_zero_of_comp_eventuallyEq`: if `f ∘ g` does not depend on the first variable
  near `0`, `g(0) = 0` and `Df(0) = 0`, then `Π_f(∂₁g(0), ∂₂g(0)) = 0`.
* `fderiv_gaugeChart_fst`, `fderiv_gaugeChart_snd`: `∂_s` of the chart at `0` is `-dλ ⊗ X`, and
  `∂_t` is `B`.
* `polarisation_bondGradient_eq_zero_of_gaugeChart`: **the Ward identity**, `Π_f(dl, B) = 0` for
  a function `f` of the fields of class `C²` at `0` with `Df(0) = 0`, which sees the fields
  through their averages over `S` and is constant near `0` along the gauge charts of the fields
  invariant under `S`.
* `polarisation_bondGradient_eq_zero_of_gauge`: the case `f(b) = F(e^{i A_S b})`, for `F`
  invariant under the gauge transformations which commute with `S`.
* `IsLocallyGaugeInvariantOn`: the functions of the fields invariant under the gauge
  transformations near the identity which commute with `S`;
  `polarisation_bondGradient_eq_zero_of_isLocallyGaugeInvariantOn`: the Ward identity for them;
  `vanishesOnGradients_of_isLocallyGaugeInvariantOn`: for a simple group, with the invariance
  under the constant gauge transformations in place of `Df(0) = 0`, the vanishing on the
  gradients.

## References

* Supplement `S-prop:bare-polarisation` (Step 4), `S-sec:symbols` ("Cosets").
* Core `lem:ward`(ii), `prop:polarisation`(iii).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The polarisation vanishes along a symmetry -/

section Calculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The polarisation vanishes along a symmetry** (the second-order part of Supplement
`S-prop:bare-polarisation`, Step 4): if `f ∘ g` does not depend on the first variable near `0`,
with `g(0) = 0`, `f` and `g` of class `C²` at `0` and `Df(0) = 0`, then
`Π_f(∂₁g(0), ∂₂g(0)) = 0`.  With `g(s, t)` the field `tB` carried along a one-parameter group of
symmetries of `f`, this is `Π_f(X, B) = 0` for the generator `X` of the group at `0`. -/
theorem polarisation_eq_zero_of_comp_eventuallyEq {f : V → W} {g : ℝ × ℝ → V}
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : fderiv ℝ f 0 = 0) (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hfg : f ∘ g =ᶠ[𝓝 0] fun p ↦ f (g (0, p.2))) :
    polarisation f (fderiv ℝ g 0 (1, 0)) (fderiv ℝ g 0 (0, 1)) = 0 := by
  have hfg' : ContDiffAt ℝ 2 (f ∘ g) 0 := (hg0 ▸ hf).comp 0 hg
  -- the second variable alone: `p ↦ (0, p.2)` is linear
  set j : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hj : (fun p ↦ f (g (0, p.2))) = (f ∘ g) ∘ j := rfl
  have hj0 : j (1, 0) = 0 := by simp [j]
  rw [← polarisation_comp_of_fderiv_eq_zero hf hg hg0 hf0, polarisation_congr hfg, hj,
    polarisation_comp_continuousLinearMap hfg' j, hj0, map_zero, zero_apply]

end Calculus

/-! ### The gauge transformations along a function of the sites, in the exponential chart -/

section Chart

open _root_.CoreLean.GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `e^{iaX} e^{ibX} = e^{i(a + b)X}`: the exponential chart is a homomorphism on a line. -/
theorem expChart_smul_mul_expChart_smul (X : LieSpace hG) (a b : ℝ) :
    expChart (a • X) * expChart (b • X) = expChart ((a + b) • X) := by
  refine Subtype.ext (Units.ext ?_)
  have hc : Commute (Complex.I • val (a • X)) (Complex.I • val (b • X)) := by
    simp only [map_smul]
    exact (((Commute.refl (val X)).smul_left _).smul_right _).smul_left _ |>.smul_right _
  simp only [Subgroup.coe_mul, Units.val_mul, coe_expChart, expU_val, add_smul, map_add, smul_add,
    Matrix.exp_add_of_commute _ _ hc]

/-- **The gauge transformation `x ↦ e^{i s l(x) X}`** along a real function `l` of the sites and
a direction `X ∈ 𝔤`. -/
def expGauge (l : Site n → ℝ) (X : LieSpace hG) (s : ℝ) : Site n → G.carrier :=
  fun x ↦ expChart ((s * l x) • X)

@[simp]
theorem expGauge_apply (l : Site n → ℝ) (X : LieSpace hG) (s : ℝ) (x : Site n) :
    expGauge l X s x = expChart ((s * l x) • X) :=
  rfl

@[simp]
theorem expGauge_zero (l : Site n → ℝ) (X : LieSpace hG) : expGauge l X 0 = 1 := by
  funext x
  simp

variable (hG) in
/-- **The field `e^{itB}` carried along the gauge transformations `g_s = expGauge l X s`**:
`(e^{itB})^{g_s}`, at `p = (s, t)`. -/
def gaugeField (l : Site n → ℝ) (X : LieSpace hG) (B : Fin 4 × Site n → LieSpace hG)
    (p : ℝ × ℝ) : GField G n :=
  (expField hG 1 (p.2 • B)).gauge (expGauge l X p.1)

variable (hG) in
/-- **The gauge chart** `(s, t) ↦ (1/i) log((e^{itB})^{g_s})`: the field `tB` carried along the
gauge transformations `g_s = e^{islX}`, read in the exponential chart at the trivial field. -/
def gaugeChart (l : Site n → ℝ) (X : LieSpace hG) (B : Fin 4 × Site n → LieSpace hG)
    (p : ℝ × ℝ) : Fin 4 × Site n → LieSpace hG :=
  logField hG 1 (gaugeField hG l X B p)

variable (l : Site n → ℝ) (X : LieSpace hG) (B : Fin 4 × Site n → LieSpace hG)

/-- Without the gauge transformation the field is `e^{itB}`. -/
theorem gaugeField_zero_fst (t : ℝ) : gaugeField hG l X B (0, t) = expField hG 1 (t • B) := by
  funext μ x
  simp [gaugeField, GField.gauge]

@[simp]
theorem gaugeField_zero : gaugeField hG l X B 0 = 1 := by
  rw [← Prod.mk_zero_zero, gaugeField_zero_fst, zero_smul, expField_zero]

theorem gaugeChart_apply (p : ℝ × ℝ) (c : Fin 4 × Site n) :
    gaugeChart hG l X B p c = logChart hG (gaugeField hG l X B p c.1 c.2) := by
  simp [gaugeChart, logField_apply]

@[simp]
theorem gaugeChart_zero : gaugeChart hG l X B 0 = 0 := by
  rw [gaugeChart, gaugeField_zero, logField_self]

/-- The matrix of `(e^{itB})^{g_s}` on the bond `(μ, x)`:
`e^{i s l(x) X} e^{i t B(μ, x)} e^{-i s l(x + e_μ) X}`. -/
theorem coe_gaugeField (p : ℝ × ℝ) (μ : Fin 4) (x : Site n) :
    ((gaugeField hG l X B p μ x : GLN) : Mat) =
      NormedSpace.exp (Complex.I • val ((p.1 * l x) • X)) *
        NormedSpace.exp (Complex.I • val (p.2 • B (μ, x))) *
        NormedSpace.exp (Complex.I • val ((-(p.1 * l (x + unit n μ))) • X)) := by
  simp only [gaugeField, GField.gauge, expGauge_apply, expField_apply, Pi.one_apply, mul_one,
    Pi.smul_apply,
    ← expChart_neg, ← neg_smul, Subgroup.coe_mul, Units.val_mul, coe_expChart, expU_val]

/-- The matrices of `(e^{itB})^{g_s}` are analytic in `(s, t)`. -/
theorem analyticAt_coe_gaugeField (μ : Fin 4) (x : Site n) (p₀ : ℝ × ℝ) :
    AnalyticAt ℝ (fun p ↦ ((gaugeField hG l X B p μ x : GLN) : Mat)) p₀ := by
  have hexp (a : ℝ × ℝ →L[ℝ] ℝ) (Y : LieSpace hG) :
      AnalyticAt ℝ (fun p ↦ NormedSpace.exp (Complex.I • val (a p • Y))) p₀ := by
    have h : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Complex.I • val (a p • Y)) p₀ := by
      simp only [map_smul]
      exact ((a.smulRight (Complex.I • val Y)).analyticAt p₀).congr
        (Eventually.of_forall fun p ↦ by simp [smul_comm (a p) Complex.I])
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).restrictScalars).comp h
  simp only [coe_gaugeField]
  refine ((hexp ((l x) • ContinuousLinearMap.fst ℝ ℝ ℝ) X).congr ?_).mul
    ((hexp (ContinuousLinearMap.snd ℝ ℝ ℝ) (B (μ, x))).congr ?_) |>.mul
    ((hexp ((-l (x + unit n μ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) X).congr ?_) <;>
  exact Eventually.of_forall fun p ↦ by simp [mul_comm]

/-- **The gauge chart is analytic at `0`**, in particular of class `C²`. -/
theorem contDiffAt_gaugeChart [NeZero n] [CompactSpace G.carrier] {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (gaugeChart hG l X B) 0 := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  refine contDiffAt_pi.2 fun c ↦ ?_
  simp only [gaugeChart_apply]
  exact (analyticAt_logChart_comp_of_eq_one hG hr (analyticAt_coe_gaugeField l X B c.1 c.2 0)
    (by simp)).contDiffAt

/-- **Near `0` the chart is a chart**: `e^{i gaugeChart(s, t)} = (e^{itB})^{g_s}`. -/
theorem eventually_expField_gaugeChart [NeZero n] [CompactSpace G.carrier] :
    ∀ᶠ p in 𝓝 0, expField hG 1 (gaugeChart hG l X B p) = gaugeField hG l X B p := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  have h (c : Fin 4 × Site n) : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
      ‖((gaugeField hG l X B p c.1 c.2 : GLN) : Mat) - 1‖ ≤ r := by
    have hc := ((analyticAt_coe_gaugeField l X B c.1 c.2 0).continuousAt.sub
      (continuousAt_const (y := (1 : Mat)))).norm
    refine hc.eventually (Iic_mem_nhds ?_)
    simpa using hr.pos
  filter_upwards [eventually_all.2 h] with p hp
  exact expField_logField hG hr fun μ x ↦ by simpa using hp (μ, x)

/-- Without the field `B` the gauge transformations of the trivial field are exponentials:
`(1)^{g_s}(μ, x) = e^{i s (l(x) - l(x + e_μ)) X}`. -/
theorem gaugeField_zero_snd (s : ℝ) (μ : Fin 4) (x : Site n) :
    gaugeField hG l X B (s, 0) μ x = expChart ((s * l x - s * l (x + unit n μ)) • X) := by
  simp only [gaugeField, GField.gauge, expGauge_apply, expField_apply, zero_smul, Pi.zero_apply,
    expChart_zero, Pi.one_apply, mul_one, ← expChart_neg, ← neg_smul,
    expChart_smul_mul_expChart_smul, sub_eq_add_neg]

/-- **`∂_t` of the gauge chart at `0` is `B`**: without the gauge transformation the chart reads
the field `tB` back. -/
theorem fderiv_gaugeChart_snd [NeZero n] [CompactSpace G.carrier] :
    fderiv ℝ (gaugeChart hG l X B) 0 (0, 1) = B := by
  refine ((contDiffAt_gaugeChart (k := 1) l X B).differentiableAt
    one_ne_zero).fderiv_apply_eq_of_eventuallyEq_add_smul ?_
  have ht : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ B)
  filter_upwards [ht.eventually (eventually_logField_expField hG 1)] with t ht
  rw [zero_add, gaugeChart_zero, zero_add]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, gaugeChart, gaugeField_zero_fst, ht]

/-- **`∂_s` of the gauge chart at `0` is `-dl ⊗ X`**: the generator of the gauge transformations
`e^{islX}` at the trivial field, `(1/i) log(e^{isl(x)X} e^{-isl(x + e_μ)X}) = -s (dl)(μ, x) X`. -/
theorem fderiv_gaugeChart_fst [NeZero n] [CompactSpace G.carrier] :
    fderiv ℝ (gaugeChart hG l X B) 0 (1, 0) = -bondGradient (LieSpace hG) (fun x ↦ l x • X) := by
  refine ((contDiffAt_gaugeChart (k := 1) l X B).differentiableAt
    one_ne_zero).fderiv_apply_eq_of_eventuallyEq_add_smul ?_
  have h (c : Fin 4 × Site n) : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖val ((s * l c.2 - s * l (c.2 + unit n c.1)) • X)‖ < Real.pi := by
    have hc : Continuous fun s : ℝ ↦ ‖val ((s * l c.2 - s * l (c.2 + unit n c.1)) • X)‖ := by
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [eventually_all.2 h] with s hs
  funext c
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_add, gaugeChart_zero,
    gaugeChart_apply, gaugeField_zero_snd, Pi.smul_apply, Pi.neg_apply, bondGradient_apply]
  rw [logChart_expChart (hs c)]
  simp only [unit]
  module

/-- **The gauge chart of fields invariant under `S` is invariant under `S`**: if `l` and `B` are
invariant under the translations of `S`, so is `gaugeChart l X B p`. -/
theorem gaugeChart_add {S : AddSubgroup (Site n)} {l : Site n → ℝ}
    (hl : ∀ s ∈ S, ∀ x, l (x + s) = l x) (X : LieSpace hG)
    {B : Fin 4 × Site n → LieSpace hG} (hB : ∀ s ∈ S, ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c)
    (p : ℝ × ℝ) {s : Site n} (hs : s ∈ S) (c : Fin 4 × Site n) :
    gaugeChart hG l X B p (c.1, c.2 + s) = gaugeChart hG l X B p c := by
  simp only [gaugeChart_apply, gaugeField, GField.gauge, expGauge_apply, expField_apply,
    Pi.smul_apply, Pi.one_apply, hB s hs c, hl s hs, add_right_comm c.2 s]

end Chart

/-! ### Functions of the fields invariant under the gauge transformations near the identity -/

section Local

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {S : AddSubgroup (Site n)}

variable (hG S) in
/-- **A function of the fields invariant under the gauge transformations near the identity which
commute with `S`** (Supplement `S-prop:current-total`, "The lift": the invariance "under the gauge
transformations of the level which commute with `T_p`"): for a field `A` near `0` and a gauge
transformation `g` near the identity, both invariant under the translations of `S`, `F` takes the
same value at `A` and at the field `(1/i) log((e^{iA})^g)` of the transformed data. -/
def IsLocallyGaugeInvariantOn (F : (Fin 4 × Site n → LieSpace hG) → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site n → LieSpace hG), (1 : Site n → G.carrier)),
    (∀ s ∈ S, ∀ c : Fin 4 × Site n, x.1 (c.1, c.2 + s) = x.1 c) →
      (∀ s ∈ S, ∀ y, x.2 (y + s) = x.2 y) →
        F (logField hG 1 ((expField hG 1 x.1).gauge x.2)) = F x.1

/-- **The data of the gauge chart tend to `(0, 1)`**: `(tB, e^{isλX}) → (0, 1)` as `(s, t) → 0`. -/
theorem tendsto_smul_expGauge (l : Site n → ℝ) (X : LieSpace hG)
    (B : Fin 4 × Site n → LieSpace hG) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.2 • B, expGauge l X p.1)) (𝓝 0) (𝓝 (0, 1)) :=
  ((continuous_snd.smul continuous_const).prodMk (continuous_pi fun _ ↦
    LieSpace.continuous_expChart.comp ((continuous_fst.mul continuous_const).smul
      continuous_const))).tendsto' 0 _ (Prod.ext (zero_smul ℝ B) (expGauge_zero l X))

/-- **The average over `S` fixes the gauge chart of the data invariant under `S`**
(`gaugeChart_add`). -/
theorem fieldMatrixMap_translationAverage_gaugeChart [NeZero n] {l : Site n → ℝ}
    (hl : ∀ s ∈ S, ∀ x, l (x + s) = l x) (X : LieSpace hG) {B : Fin 4 × Site n → LieSpace hG}
    (hB : ∀ s ∈ S, ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c) (p : ℝ × ℝ) :
    fieldMatrixMap (LieSpace hG) (translationAverage S) (gaugeChart hG l X B p) =
      gaugeChart hG l X B p :=
  fieldMatrixMap_translationAverage_of_forall fun _ hs c ↦ gaugeChart_add hl X hB p hs c

/-- **A locally gauge invariant function is constant near `0` along the gauge charts of the data
invariant under `S`**: `F(gaugeChart λ X B (s, t)) = F(tB)` for `(s, t)` near `0`
(`tendsto_smul_expGauge`). -/
theorem IsLocallyGaugeInvariantOn.eventually_gaugeChart {F : (Fin 4 × Site n → LieSpace hG) → ℝ}
    (hF : IsLocallyGaugeInvariantOn hG S F) {l : Site n → ℝ} (hl : ∀ s ∈ S, ∀ x, l (x + s) = l x)
    (X : LieSpace hG) {B : Fin 4 × Site n → LieSpace hG}
    (hB : ∀ s ∈ S, ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), F (gaugeChart hG l X B p) = F (p.2 • B) := by
  filter_upwards [(tendsto_smul_expGauge l X B).eventually hF] with p hp
  exact hp (fun s hs c ↦ by rw [Pi.smul_apply, Pi.smul_apply, hB s hs c])
    fun s hs y ↦ by simp only [expGauge_apply, hl s hs y]

/-- **Finite sums of locally gauge invariant functions are locally gauge invariant.** -/
theorem IsLocallyGaugeInvariantOn.sum {ι : Type*} {t : Finset ι}
    {F : ι → (Fin 4 × Site n → LieSpace hG) → ℝ}
    (hF : ∀ i ∈ t, IsLocallyGaugeInvariantOn hG S (F i)) :
    IsLocallyGaugeInvariantOn hG S fun A ↦ ∑ i ∈ t, F i A := by
  filter_upwards [(Filter.eventually_all_finset t).2 hF] with x hx hA hg
  exact Finset.sum_congr rfl fun i hi ↦ hx i hi hA hg

end Local

/-! ### The Ward identity -/

section Ward

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {n : ℕ} [NeZero n]
  {S : AddSubgroup (Site n)}

variable (S) in
/-- **The Ward identity for the functions of the fields** (Supplement `S-prop:bare-polarisation`,
Step 4; Core `lem:ward`(ii)): let `f` be a function of the fields of the torus which sees the fields
only through their averages `A_S b` over a subgroup `S` of the translations (`translationAverage`),
and which is constant near `0` along the gauge charts of the fields invariant under `S`: for
`λ` and `B` invariant under `S`, `f(gaugeChart λ X B (s, t)) = f(tB)` for `(s, t)` near `0` (the
field `tB` carried along the gauge transformations `e^{isλX}`).  If `f` is of class `C²` at `0`
and `Df(0) = 0`, then its polarisation vanishes on the gradients, `Π_f(dl, B) = 0`.

The average of `dl` is the gradient of the average of `l` (`AddSubgroup.average`), invariant
under `S`, and `f` sees `B` only through its average; for `l = λX` and `B` invariant under `S`,
`polarisation_eq_zero_of_comp_eventuallyEq` along the gauge chart gives `Π_f(-dλX, B) = 0`
(`fderiv_gaugeChart_fst`, `fderiv_gaugeChart_snd`).  The invariance is only needed near the
trivial field and the identity: the case of the functions of the gauge fields invariant under all
the gauge transformations which commute with `S` is `polarisation_bondGradient_eq_zero_of_gauge`;
the configurations of the levels in the Landau gauge are covariant only near `0`. -/
theorem polarisation_bondGradient_eq_zero_of_gaugeChart {f : (Fin 4 × Site n → LieSpace hG) → ℝ}
    (hfS : ∀ b, f (fieldMatrixMap (LieSpace hG) (translationAverage S) b) = f b)
    (hinv : ∀ k : Site n → ℝ, (∀ s ∈ S, ∀ x, k (x + s) = k x) → ∀ (X : LieSpace hG)
      (B : Fin 4 × Site n → LieSpace hG), (∀ s ∈ S, ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c) →
        ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (gaugeChart hG k X B p) = f (p.2 • B))
    (hF : ContDiffAt ℝ 2 f 0) (hF0 : fderiv ℝ f 0 = 0)
    (l : Site n → LieSpace hG) (B : Fin 4 × Site n → LieSpace hG) :
    polarisation f (bondGradient (LieSpace hG) l) B = 0 := by
  classical
  set P := fieldMatrixMap (LieSpace hG) (translationAverage S)
  -- the gradients of the multiples `λX` of the functions invariant under `S`
  have core (k : Site n → ℝ) (hk : ∀ s ∈ S, ∀ x, k (x + s) = k x) (X : LieSpace hG)
      (B : Fin 4 × Site n → LieSpace hG)
      (hB : ∀ s ∈ S, ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c) :
      polarisation f (bondGradient (LieSpace hG) fun x ↦ k x • X) B = 0 := by
    have key := hinv k hk X B hB
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.2)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_snd).tendsto' 0 0 rfl
    have h := polarisation_eq_zero_of_comp_eventuallyEq hF hF0 (contDiffAt_gaugeChart k X B)
      (gaugeChart_zero k X B) (by
        filter_upwards [key, h0.eventually key] with p h₁ h₂
        exact h₁.trans h₂.symm)
    rwa [fderiv_gaugeChart_fst, fderiv_gaugeChart_snd, map_neg, neg_apply, neg_eq_zero] at h
  -- `f` sees the fields through their averages
  have hfP : f ∘ P = f := funext fun b ↦ hfS b
  have hA := polarisation_comp_continuousLinearMap hF P (bondGradient (LieSpace hG) l) B
  rw [hfP, fieldMatrixMap_translationAverage_bondGradient] at hA
  rw [hA]
  -- the average of `l` in an orthonormal basis of `𝔤`
  set e := stdOrthonormalBasis ℝ (LieSpace hG)
  have hl : S.average ℝ l = ∑ i, fun x ↦ inner ℝ (e i) (S.average ℝ l x) • e i := by
    funext x
    rw [Finset.sum_apply, e.sum_repr']
  rw [hl, map_sum, map_sum, _root_.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ core _
    (fun s hs x ↦ by rw [AddSubgroup.average_add_of_mem l hs]) (e i) _
    fun s hs c ↦ fieldMatrixMap_translationAverage_add_of_mem B hs c

variable (S) in
/-- **The Ward identity** (Supplement `S-prop:bare-polarisation`, Step 4; Core `lem:ward`(ii)): let
`F` be a function of the gauge fields of the torus which is invariant under the gauge
transformations commuting with the translations of a subgroup `S`, and read it on the fields of
the cosets of `S`, `f(b) = F(e^{i A_S b})` with the average `A_S` over `S`
(`translationAverage`).  If `f` is of class `C²` at `0` and `Df(0) = 0`, then its polarisation
vanishes on the gradients, `Π_f(dl, B) = 0`.

This is `polarisation_bondGradient_eq_zero_of_gaugeChart`: the average is idempotent, and for `λ`
and `B` invariant under `S` the gauge chart stays invariant under `S`
(`gaugeChart_add`), so that the average fixes it, and near `0` its exponential is
`(e^{itB})^{g_s}` (`eventually_expField_gaugeChart`), on which `F` takes the value at `e^{itB}`. -/
theorem polarisation_bondGradient_eq_zero_of_gauge {F : GField G n → ℝ}
    (hinv : ∀ (V : GField G n) (u : Site n → G.carrier), (∀ s ∈ S, ∀ x, u (x + s) = u x) →
      F (V.gauge u) = F V)
    (hF : ContDiffAt ℝ 2
      (fun b ↦ F (expField hG 1 (fieldMatrixMap (LieSpace hG) (translationAverage S) b))) 0)
    (hF0 : fderiv ℝ
      (fun b ↦ F (expField hG 1 (fieldMatrixMap (LieSpace hG) (translationAverage S) b))) 0 = 0)
    (l : Site n → LieSpace hG) (B : Fin 4 × Site n → LieSpace hG) :
    polarisation (fun b ↦ F (expField hG 1 (fieldMatrixMap (LieSpace hG) (translationAverage S) b)))
      (bondGradient (LieSpace hG) l) B = 0 := by
  refine polarisation_bondGradient_eq_zero_of_gaugeChart S
    (fun b ↦ by simp only [fieldMatrixMap_translationAverage_idem])
    (fun k hk X B hB ↦ ?_) hF hF0 l B
  filter_upwards [eventually_expField_gaugeChart k X B] with p hp
  rw [fieldMatrixMap_translationAverage_of_forall fun s hs c ↦ gaugeChart_add hk X hB p hs c,
    fieldMatrixMap_translationAverage_of_forall fun s hs c ↦ by
      simp only [Pi.smul_apply, hB s hs c],
    hp, gaugeField, hinv _ _ fun s hs x ↦ by simp [hk s hs]]

/-- **The Ward identity for the locally gauge invariant functions** (Supplement
`S-prop:bare-polarisation`, Step 4; Core `lem:ward`(ii)): for `F` locally gauge invariant on `S`
(`IsLocallyGaugeInvariantOn`), read on the fields of the cosets of `S`, `f = F ∘ A_S` with the
average `A_S` over `S`: if `f` is of class `C²` at `0` and `Df(0) = 0`, then
`Π_f(dl, B) = 0` (`polarisation_bondGradient_eq_zero_of_gaugeChart`; the average fixes the gauge
charts of the data invariant under `S`, `fieldMatrixMap_translationAverage_gaugeChart`). -/
theorem polarisation_bondGradient_eq_zero_of_isLocallyGaugeInvariantOn
    {F : (Fin 4 × Site n → LieSpace hG) → ℝ} (hF : IsLocallyGaugeInvariantOn hG S F)
    (hC : ContDiffAt ℝ 2 (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) 0)
    (hF0 : fderiv ℝ (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) 0 = 0)
    (l : Site n → LieSpace hG) (B : Fin 4 × Site n → LieSpace hG) :
    polarisation (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S))
      (bondGradient (LieSpace hG) l) B = 0 := by
  refine polarisation_bondGradient_eq_zero_of_gaugeChart S
    (fun b ↦ by simp only [Function.comp_apply, fieldMatrixMap_translationAverage_idem])
    (fun k hk X B hB ↦ ?_) hC hF0 l B
  filter_upwards [hF.eventually_gaugeChart hk X hB] with p hp
  rw [Function.comp_apply, Function.comp_apply,
    fieldMatrixMap_translationAverage_gaugeChart hk X hB,
    fieldMatrixMap_translationAverage_of_forall fun s hs c ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, hB s hs c], hp]

/-- **The polarisation of a locally gauge invariant function vanishes on the gradients** (Core
`prop:polarisation`(iii), from the Ward identity `lem:ward`(ii); Supplement
`S-prop:bare-polarisation`, Step 4: "a constant mode gives an invariant element of the simple Lie
algebra, which is zero"), for a simple group: for `F` locally gauge invariant on `S`, if
`f = F ∘ A_S` is of class `C²` at `0` and invariant near `0` under the constant gauge
transformations, then `Df(0) = 0` (`fderiv_eq_zero_of_comp_adField`) and `f` vanishes on the
gradients (`polarisation_bondGradient_eq_zero_of_isLocallyGaugeInvariantOn`). -/
theorem vanishesOnGradients_of_isLocallyGaugeInvariantOn (hsimple : G.IsSimple)
    {F : (Fin 4 × Site n → LieSpace hG) → ℝ} (hF : IsLocallyGaugeInvariantOn hG S F)
    (hC : ContDiffAt ℝ 2 (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) 0)
    (hw : ∀ w : G.carrier, (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) ∘
      adField hG _ w =ᶠ[𝓝 0] F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) :
    VanishesOnGradients (F ∘ fieldMatrixMap (LieSpace hG) (translationAverage S)) :=
  vanishesOnGradients_of_polarisation fun l B ↦
    polarisation_bondGradient_eq_zero_of_isLocallyGaugeInvariantOn hF hC
      (fderiv_eq_zero_of_comp_adField hsimple hw) l B

end Ward

end CoreLean.WilsonLoop
