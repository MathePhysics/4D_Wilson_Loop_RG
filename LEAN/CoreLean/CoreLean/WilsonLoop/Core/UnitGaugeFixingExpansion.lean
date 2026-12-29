module

public import CoreLean.RemGaugeCubic
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The gauge-fixing function of the unit lattice to the second order

The remark after `def:unit-form` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) expands the
gauge-fixing function to the second order: with `a(W) = 1 - re tr W` and
`Z = (1/i) log (e^{iB}V)(y, x) V(y, x)⁻¹ = B̃(y, x) + O(B²)`,
`a(e^{iZ}) = ½ tr Z² + O(Z³)`, so that `𝐆 = ½ 𝐆^{(2)}(B) + O(B³)`.  This file proves the expansion
for the holomorphic gauge-fixing function of the unit lattice relative to a configuration `V`
(`unitGaugeFixing`), at every `V` at which the transports of the blocks are holomorphic: its value
and its derivative at `B = 0` vanish, and its second derivative there is the form `𝐆^{(2)}`
(`unitGaugeForm`, `eq:unit-gauge-fixing`).

## Main definitions

* `CoreLean.Config.HasC2BlockTransports L V ys`: the transports `B ↦ (e^{iB}V)(y, x)` of the
  blocks of `ys` are of class `C²` at `B = 0`, the hypothesis of the expansion.
* `CoreLean.WilsonLoop.unitGaugeFixing L V ys`: `B ↦ Σ_{y ∈ ys} Σ_{x ∈ B¹(y) \ {y}}
  a((e^{iB}V)(y, x) V(y, x)⁻¹)`, upstream's `RelativeAverage.gaugeTerm` at the sites `L y`.

## Main statements

* `CoreLean.RelativeAverage.aTerm_comp_derivs`: for a family `W` of invertible matrices, of class
  `C²` at `0` with `W(0) = id`, the derivative of `p ↦ a(W(p))` at `0` vanishes (`a(id) = 0`,
  `RelativeAverage.aTerm_one`), and its second derivative is `(u, v) ↦ -tr(W'(0)u W'(0)v)`.
* `CoreLean.WilsonLoop.hasFDerivAt_unitTransport_quot_zero`: the derivative of the quotient
  `(e^{iB}V)(y, x) V(y, x)⁻¹` at `B = 0` is `i B̃(y, x)` (`def:unit-form`(i)).
* `CoreLean.WilsonLoop.unitGaugeFixing_zero`, `fderiv_unitGaugeFixing_zero`,
  `fderiv_fderiv_unitGaugeFixing_zero`: **`𝐆_V(B) = ½ 𝐆^{(2)}(B) + O(B³)`**: the value, the
  derivative and the second derivative of `unitGaugeFixing` at `0`.
* `CoreLean.RelativeAverage.MeanDomainAt.analyticAt_trans_comp`,
  `CoreLean.RelativeAverage.MeanDomainAt.analyticAt_trans_moveC`: the transports of a holomorphic
  family of configurations are holomorphic on the domain of the mean of a radius `< 2^{-10}`.
* `CoreLean.Config.HasC2BlockTransports.of_meanDomainAt`,
  `CoreLean.Config.HasBlockMeanTransports.hasC2BlockTransports`: the two sources of the transports
  of class `C²` in the move.

## Implementation notes

* **The function `a` at complex fields** is upstream's `RelativeAverage.aTerm`,
  `a(W) = 1 - tr ½(W + W⁻¹)`, holomorphic; at unitary `W` it is `1 - re tr W`
  (`RetainedSmallField.re_ntr_reW`).  The argument is upstream's for
  `RemainderLocal.gauge_pair_cubic` (`a(W) = -½ tr((W - id)(id - W⁻¹))`,
  `RemainderLocal.aTerm_eq_bilin`, and the derivatives of a bilinear expression in two maps
  vanishing at `0`, `RemainderLocal.bilin_derivs`), for any family `W` of class `C²`:
  `gauge_pair_cubic` asks upstream's `GoodAt` at `V`, whose bound `2^{-10}` on
  the relative exponents is the boundary case of the domain of the mean of radius `ϱ_m / 2` at
  which the background of a step is known (`IsStepSetting.meanDomain_evaluationField`).
* The transports are relative to those of `V`; at a field whose transports are `id`, such as the
  background of a step at the points of its blocks, the quotient is the transport itself.

## References

* Core, `eq:gauge-fixing-function`, `def:unit-form`(i), `eq:unit-gauge-fixing` and the remark
  after `def:unit-form`, `lem:remainder-local`(i).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open RemainderLocal

variable [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`a(id) = 0`**: the gauge-fixing term vanishes at the identity. -/
@[simp]
theorem aTerm_one : aTerm (1 : GLN) = 0 := by
  rw [aTerm_eq_bilin]
  simp [ntr]

/-- **`a(W) = 1 - tr re W` to the second order** (Core, the remark after `def:unit-form`:
`a(e^{iZ}) = ½ tr Z² + O(Z³)`): for a family `W` of invertible matrices, of class `C²` at `0` with
`W(0) = id`, the function `p ↦ a(W(p))` is of class `C²` at `0`, its derivative there vanishes
(as does its value, `aTerm_one`), and its second derivative is `(u, v) ↦ -tr(W'(0)u W'(0)v)`.  With
`a(W) = -½ tr((W - id)(id - W⁻¹))` (`RemainderLocal.aTerm_eq_bilin`) this is the second
derivative of a bilinear expression in two maps which vanish at `0` with the derivative `W'(0)`
(`RemainderLocal.bilin_derivs`). -/
theorem aTerm_comp_derivs {W : E → GLN} (hW : ContDiffAt ℂ 2 (fun p ↦ (W p : Mat)) 0)
    (hW0 : W 0 = 1) :
    ContDiffAt ℂ 2 (fun p ↦ aTerm (W p)) 0 ∧
      fderiv ℂ (fun p ↦ aTerm (W p)) 0 = 0 ∧
      ∀ u v, fderiv ℂ (fderiv ℂ fun p ↦ aTerm (W p)) 0 u v =
        -ntr (fderiv ℂ (fun p ↦ (W p : Mat)) 0 u * fderiv ℂ (fun p ↦ (W p : Mat)) 0 v) := by
  set T : E → Mat := fun p ↦ (W p : Mat)
  have hT0 : T 0 = 1 := by simp [T, hW0]
  set P : E → Mat := fun p ↦ T p - 1
  set Q : E → Mat := fun p ↦ 1 - Ring.inverse (T p)
  set β : Mat →L[ℂ] Mat →L[ℂ] ℂ := (-(1 / 2 : ℂ)) • trBil
  have ha : (fun p ↦ aTerm (W p)) = fun p ↦ β (P p) (Q p) := by
    funext p
    rw [aTerm_eq_bilin]
    simp only [β, P, Q, T, _root_.smul_apply, trBil_apply, Ring.inverse_unit,
      smul_eq_mul]
  have hP : ContDiffAt ℂ 2 P 0 := hW.sub contDiffAt_const
  have hI : ContDiffAt ℂ 2 (Ring.inverse : Mat → Mat) (T 0) := by
    rw [hT0]
    exact contDiffAt_ringInverse ℂ (1 : GLN)
  have hQ : ContDiffAt ℂ 2 Q 0 := contDiffAt_const.sub (hI.comp 0 hW)
  have hP0 : P 0 = 0 := by simp [P, hT0]
  have hQ0 : Q 0 = 0 := by simp [Q, hT0]
  have hTd : HasFDerivAt T (fderiv ℂ T 0) 0 := (hW.differentiableAt (by norm_num)).hasFDerivAt
  have hPd : fderiv ℂ P 0 = fderiv ℂ T 0 := (hTd.sub_const 1).fderiv
  have hQd : fderiv ℂ Q 0 = fderiv ℂ T 0 := by
    have hIn : HasFDerivAt (Ring.inverse : Mat → Mat)
        (-ContinuousLinearMap.mulLeftRight ℂ Mat ((1 : GLN)⁻¹ : GLN) ((1 : GLN)⁻¹ : GLN))
        (T 0) := by
      rw [hT0]
      exact hasFDerivAt_ringInverse (1 : GLN)
    refine ((hIn.comp 0 hTd).const_sub 1).fderiv.trans ?_
    ext w : 1
    simp
  obtain ⟨-, h1, h2⟩ := bilin_derivs β hP hQ hP0 hQ0
  refine ⟨?_, by rw [ha]; exact h1, fun u v ↦ ?_⟩
  · rw [ha]
    exact (β.contDiff.contDiffAt.comp 0 hP).clm_apply hQ
  · rw [ha, h2, hPd, hQd]
    simp only [β, FunLike.coe_smul, Pi.smul_apply, trBil_apply, smul_eq_mul,
      ntr_mul_comm (fderiv ℂ T 0 v)]
    ring

end RelativeAverage

/-! ### The holomorphic transports -/

namespace RelativeAverage.MeanDomainAt

open AverageHolo

variable {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {h : ℕ} {x : BlockPaths.Pts h} {ρ : ℝ}

/-- **On the domain of the mean of a radius `ρ < 2^{-10}` the transport is holomorphic** (Core,
`lem:group-mean`): for a family `p ↦ V(p)` of configurations holomorphic at `p₀`, with `V(p₀)` in
the domain of the mean of the radius `ρ` at `(y, x)`, `p ↦ V(p)(y, x)` is holomorphic at `p₀`
(`RelativeAverage.trans_analyticAt`: the relative exponents are at most `2ρ < 2^{-9}`). -/
theorem analyticAt_trans_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → Config N n} {p₀ : E} (hV : ∀ μ z, AnalyticAt ℂ (fun p ↦ ((V p μ z : GLN) : Mat)) p₀)
    (hD : MeanDomainAt (V p₀) y h x ρ) (hρ : ρ < 1 / 1024) :
    AnalyticAt ℂ (fun p ↦ ((trans (V p) y h x : GLN) : Mat)) p₀ :=
  trans_analyticAt V hV y h x (fun i ↦ (hD i).1)
    ((pi_norm_lt_iff (by norm_num)).2 fun i ↦ ((hD i).2).trans_lt (by linarith))

/-- **On the domain of the mean of a radius `ρ < 2^{-10}` the transport is holomorphic in the
move** (Core, `lem:group-mean`): `B ↦ (e^{iB}V)(y, x)` is holomorphic at `B = 0`. -/
theorem analyticAt_trans_moveC (hV : MeanDomainAt V y h x ρ) (hρ : ρ < 1 / 1024) :
    AnalyticAt ℂ (fun B : Fin 4 → Site n → Mat ↦ ((trans (moveC V B) y h x : GLN) : Mat)) 0 :=
  analyticAt_trans_comp (RelativeAverage.moveC_analyticAt V 0)
    (by rwa [AverageHolo.moveC_zero]) hρ

end RelativeAverage.MeanDomainAt

namespace WilsonLoop

open RelativeAverage AverageHolo

variable [NeZero N] {m L : ℕ} [NeZero (L * m)]

variable (L) in
/-- **The transports of the blocks of `ys` are of class `C²` in the move**: for `y ∈ ys` and
`x ∈ B¹(y) \ {y}`, `B ↦ (e^{iB}V)(y, x)` is of class `C²` at `B = 0`, the hypothesis under which
the gauge-fixing function of the unit lattice has its expansion to the second order
(`fderiv_fderiv_unitGaugeFixing_zero`).  It holds on the domain of the mean of a radius `< 2^{-10}`
(`HasC2BlockTransports.of_meanDomainAt`) and where the means are holomorphic
(`HasBlockMeanTransports.hasC2BlockTransports`). -/
def _root_.CoreLean.Config.HasC2BlockTransports (V : Config N (L * m)) (ys : Finset (Site m)) :
    Prop :=
  ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L,
    ContDiffAt ℂ 2 (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat)) 0

omit [NeZero N] in
/-- **On the domain of the mean of a radius `ρ < 2^{-10}` the transports are of class `C²` in the
move** (`RelativeAverage.MeanDomainAt.analyticAt_trans_moveC`). -/
theorem _root_.CoreLean.Config.HasC2BlockTransports.of_meanDomainAt {V : Config N (L * m)}
    {ys : Finset (Site m)} {ρ : ℝ} (hρ : ρ < 1 / 1024)
    (hV : ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L, MeanDomainAt V (scaleSite L y) (L / 2) x ρ) :
    V.HasC2BlockTransports L ys := fun y hy x hx ↦
  ((hV y hy x hx).analyticAt_trans_moveC hρ).contDiffAt

omit [NeZero N] in
/-- **Where the means are holomorphic the transports are of class `C²` in the move**
(`Config.HasBlockMeanTransports`, upstream's `RelativeAverage.trans_moveC_analyticAt`). -/
theorem _root_.CoreLean.Config.HasBlockMeanTransports.hasC2BlockTransports
    {V : Config N (L * m)} {ys : Finset (Site m)} (hV : V.HasBlockMeanTransports L ys) :
    V.HasC2BlockTransports L ys := fun y hy x _ ↦
  (trans_moveC_analyticAt (by rw [AverageHolo.moveC_zero]; exact hV y hy) x).contDiffAt

/-! ### The quotient of the transports and `B̃(y, x)` -/

variable {V : Config N (L * m)} {y : Site m} {x : blockPts L}

omit [NeZero N] in
/-- **The derivative of the quotient of the transports is `i B̃(y, x)`** (Core, `def:unit-form`(i)):
where `B ↦ (e^{iB}V)(y, x)` is differentiable at `0`, the quotient
`(e^{iB}V)(y, x) V(y, x)⁻¹`, which is `id` at `B = 0`, has the derivative `i B̃(y, x)` there, the
logarithm having the derivative `id` at `id` (`RelativeAverage.hasFDerivAt_LogM_one`). -/
theorem hasFDerivAt_unitTransport_quot_zero
    (hT : DifferentiableAt ℂ (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat))
      0) :
    HasFDerivAt (fun B : Form1 N (L * m) ↦
        ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat))
      (Complex.I • unitTransportLin L V y x) 0 := by
  set u := unitTransport L V y x
  set W : Form1 N (L * m) → Mat := fun B ↦ ((unitTransport L (moveC V B) y x * u⁻¹ : GLN) : Mat)
  set M' : Form1 N (L * m) →L[ℂ] Mat :=
    ((ContinuousLinearMap.mul ℂ Mat).flip ((u⁻¹ : GLN) : Mat)).comp
      (fderiv ℂ (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat)) 0)
  have hM : HasFDerivAt W M' 0 := by
    simp only [W, Units.val_mul]
    exact hT.hasFDerivAt.mul_const' ((u⁻¹ : GLN) : Mat)
  have h1 : W 0 = 1 := by
    simp only [W, AverageHolo.moveC_zero, u, mul_inv_cancel, Units.val_one]
  have hL : HasFDerivAt (LogM (N := N)) (ContinuousLinearMap.id ℂ Mat) (W 0) := by
    rw [h1]
    exact hasFDerivAt_LogM_one
  have hc : HasFDerivAt (fun B ↦ (1 / Complex.I : ℂ) • LogM (W B))
      ((1 / Complex.I : ℂ) • (ContinuousLinearMap.id ℂ Mat).comp M') 0 :=
    (hL.comp 0 hM).const_smul (1 / Complex.I : ℂ)
  have hB : unitTransportLin L V y x = (1 / Complex.I : ℂ) • M' := by
    rw [unitTransportLin, ← ContinuousLinearMap.id_comp M']
    exact hc.fderiv
  rw [hB, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
  exact hM

/-- **The term `a((e^{iB}V)(y, x) V(y, x)⁻¹)` to the second order** (Core, the remark after
`def:unit-form`): where `B ↦ (e^{iB}V)(y, x)` is of class `C²` at `0`, the term is of class `C²`
there, vanishes with its derivative, and its second derivative is
`(B, B') ↦ tr B̃(y, x) B̃'(y, x)` (`RelativeAverage.aTerm_comp_derivs`,
`hasFDerivAt_unitTransport_quot_zero`). -/
theorem aTerm_unitTransport_derivs
    (hT : ContDiffAt ℂ 2 (fun B : Form1 N (L * m) ↦ (unitTransport L (moveC V B) y x : Mat)) 0) :
    ContDiffAt ℂ 2 (fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹)) 0 ∧
      fderiv ℂ (fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹)) 0 = 0 ∧
      ∀ B B', fderiv ℂ (fderiv ℂ fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹)) 0 B B' =
          ntr (unitTransportLin L V y x B * unitTransportLin L V y x B') := by
  have hW : ContDiffAt ℂ 2 (fun B : Form1 N (L * m) ↦
      ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)) 0 := by
    simpa only [Units.val_mul] using hT.mul contDiffAt_const
  obtain ⟨hc, h1, h2⟩ := aTerm_comp_derivs hW (by rw [AverageHolo.moveC_zero, mul_inv_cancel])
  refine ⟨hc, h1, fun B B' ↦ ?_⟩
  rw [h2, (hasFDerivAt_unitTransport_quot_zero (hT.differentiableAt (by norm_num))).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_mul_smul_comm, Complex.I_mul_I,
    ntr_smul]
  ring

/-! ### The gauge-fixing function of the unit lattice -/

variable (L V) in
/-- **The gauge-fixing function of the unit lattice relative to `V`** (Core,
`eq:gauge-fixing-function` and the remark after `def:unit-form`; `G_y` of the proof of
`lem:remainder-local`): `B ↦ Σ_{y ∈ ys} Σ_{x ∈ B¹(y) \ {y}} a((e^{iB}V)(y, x) V(y, x)⁻¹)` with
`a(W) = 1 - tr ½(W + W⁻¹)` (`RelativeAverage.aTerm`), upstream's `RelativeAverage.gaugeTerm` at
the sites `L y` (`unitGaugeFixing_apply`).  At a configuration whose transports `V(y, x)` are `id`
and a real `B`, it is the real part of `𝐆(ys, e^{iB}V)`. -/
def unitGaugeFixing (ys : Finset (Site m)) (B : Form1 N (L * m)) : ℂ :=
  ∑ y ∈ ys, gaugeTerm V B (scaleSite L y) (L / 2)

variable {ys : Finset (Site m)}

omit [NeZero N] [NeZero (L * m)] in
/-- The gauge-fixing function as a sum over the pairs `(y, x)` of `eq:unit-gauge-fixing`. -/
theorem unitGaugeFixing_apply (B : Form1 N (L * m)) :
    unitGaugeFixing L V ys B = ∑ y ∈ ys, ∑ x ∈ blockPtsNonCentre L,
      aTerm (unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹) := by
  simp only [unitGaugeFixing, gaugeTerm, blockPtsNonCentre, Finset.sum_filter, unitTransport_def]

omit [NeZero N] [NeZero (L * m)] in
/-- The gauge-fixing function as a sum over the pairs `(y, x)`, as a function. -/
theorem unitGaugeFixing_eq_sum :
    unitGaugeFixing L V ys = fun B ↦ ∑ p ∈ ys ×ˢ blockPtsNonCentre L,
      aTerm (unitTransport L (moveC V B) p.1 p.2 * (unitTransport L V p.1 p.2)⁻¹) := by
  funext B
  rw [unitGaugeFixing_apply, Finset.sum_product]

omit [NeZero (L * m)] in
/-- **`𝐆_V(0) = 0`**: the quotients of the transports are `id`. -/
@[simp]
theorem unitGaugeFixing_zero : unitGaugeFixing L V ys 0 = 0 := by
  rw [unitGaugeFixing_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
  rw [AverageHolo.moveC_zero, mul_inv_cancel, aTerm_one]

/-- The terms of the gauge-fixing function at the pairs `(y, x)`, `y ∈ ys`, where the transports
are of class `C²` (`aTerm_unitTransport_derivs`). -/
private theorem aTerm_unitTransport_derivs_of_mem (hT : V.HasC2BlockTransports L ys)
    {p : Site m × blockPts L} (hp : p ∈ ys ×ˢ blockPtsNonCentre L) :
    ContDiffAt ℂ 2 (fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) p.1 p.2 * (unitTransport L V p.1 p.2)⁻¹)) 0 ∧
      fderiv ℂ (fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) p.1 p.2 * (unitTransport L V p.1 p.2)⁻¹)) 0 = 0 ∧
      ∀ B B', fderiv ℂ (fderiv ℂ fun B : Form1 N (L * m) ↦
        aTerm (unitTransport L (moveC V B) p.1 p.2 * (unitTransport L V p.1 p.2)⁻¹)) 0 B B' =
          ntr (unitTransportLin L V p.1 p.2 B * unitTransportLin L V p.1 p.2 B') :=
  aTerm_unitTransport_derivs
    (hT _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2)

/-- **The gauge-fixing function is of class `C²` at `0`** where the transports of the blocks are of
class `C²` in the move (`aTerm_unitTransport_derivs`). -/
theorem contDiffAt_unitGaugeFixing (hT : V.HasC2BlockTransports L ys) :
    ContDiffAt ℂ 2 (unitGaugeFixing L V ys) 0 := by
  rw [unitGaugeFixing_eq_sum]
  exact ContDiffAt.sum fun p hp ↦ (aTerm_unitTransport_derivs_of_mem hT hp).1

/-- **The derivative of the gauge-fixing function at `0` vanishes** (Core, the remark after
`def:unit-form`: "the term `-re tr iZ` of the first order vanishing"), where the transports of the
blocks are of class `C²` in the move. -/
theorem fderiv_unitGaugeFixing_zero (hT : V.HasC2BlockTransports L ys) :
    fderiv ℂ (unitGaugeFixing L V ys) 0 = 0 := by
  rw [unitGaugeFixing_eq_sum, fderiv_fun_sum fun p hp ↦
    (aTerm_unitTransport_derivs_of_mem hT hp).1.differentiableAt (by norm_num)]
  exact Finset.sum_eq_zero fun p hp ↦ (aTerm_unitTransport_derivs_of_mem hT hp).2.1

/-- **The second derivative of the gauge-fixing function at `0` is `𝐆^{(2)}`** (Core, the remark
after `def:unit-form`: `𝐆 = ½ 𝐆^{(2)}(B) + O(B³)`, `eq:unit-gauge-fixing`): where the transports
of the blocks of `ys` are of class `C²` in the move, `D²𝐆_V(0)(B, B') = 𝐆^{(2)}(B, B')`, the form
`unitGaugeForm`. -/
theorem fderiv_fderiv_unitGaugeFixing_zero (hT : V.HasC2BlockTransports L ys)
    (B B' : Form1 N (L * m)) :
    fderiv ℂ (fderiv ℂ (unitGaugeFixing L V ys)) 0 B B' = unitGaugeForm L V ys B B' := by
  rw [unitGaugeFixing_eq_sum, fderiv_fderiv_sum _ fun p hp ↦
      (aTerm_unitTransport_derivs_of_mem hT hp).1,
    unitGaugeForm_apply, ← Finset.sum_product', _root_.sum_apply,
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun p hp ↦ (aTerm_unitTransport_derivs_of_mem hT hp).2.2 B B'

end WilsonLoop

end CoreLean
