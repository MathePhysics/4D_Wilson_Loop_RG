module

public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.UnitAverageCovariance
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.HolomorphicEstimates
public import CoreLean.UnitAverageQ

/-!
# The linear part of `eq:unit-average` near the trivial field: `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`

The proof of `lem:unit-average-bond`(i) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
compares the map `q_c` of a configuration `V` near a gauge transform of the trivial field with the
value `L⁻⁴` of `q_c` at the trivial field.  The function

`G(A', B) = F(e^{iA'}; B)(c) = (1/i) log(M(e^{iB} e^{iA'})(c) M(e^{iA'})(c)⁻¹)`

is holomorphic in `(A', B)` and bounded by `1/2` for `‖A'‖_c < r_0/4`, `‖B‖_c < r_0`, and
`f(A', B) = G(A', B) - G(0, B)` vanishes for `A' = 0` and for `B = 0`; by
`lem:holomorphic-estimates`(i) (upstream's `RelativeAverage.holomorphic_estimates`),
`‖f(A', B)‖ ≤ 4 ‖A'‖ ‖B‖ / r_0²`, so that the linear parts in `B` at `0` differ by at most
`4 ‖A'‖ / r_0²`.  With the covariance and the locality of `q_c`
(`IsNearTrivialWith.unitQc_apply_eq`, `Core/UnitAverageCovariance.lean`) and the value `L⁻⁴` at the
trivial field (`unitQc_one`, `Core/UnitAverageTrivial.lean`) this gives
`q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` with `‖E_c‖ ≤ 4 L³ ‖A‖_c / r_0²`.

## Main statements

* `CoreLean.WilsonLoop.isNearTrivialWith_moveC_one`: `e^{iA}` satisfies the hypothesis of
  `lem:unit-average-bond` with `u = 1`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.norm_unitAvgLog_apply_le_half`,
  `IsNearTrivialWith.analyticOnNhd_unitAvgLog_apply`,
  `IsNearTrivialWith.differentiableOn_unitAvgLog_apply`: the bound `1/2` and the analyticity in
  `B` of the left side of `eq:unit-average` for `‖A‖_c ≤ ρ ≤ r_0/4`.
* `CoreLean.WilsonLoop.differentiableOn_unitAvgLog_moveC_one_apply`: the joint holomorphy of
  `G(A', B)`.
* `CoreLean.WilsonLoop.norm_unitAvgLog_moveC_one_sub_le`: `lem:holomorphic-estimates`(i) for `f`.
* `CoreLean.WilsonLoop.norm_smul_unitQ_moveC_one_sub_le` bounds the change in the linear part
  on every form `B` by `4 ‖A‖_c ‖B‖ / r_0²`.
* `CoreLean.WilsonLoop.norm_smul_unitQc_moveC_one_sub_le`:
  `‖L (q_c(e^{iA}) - q_c(1))‖ ≤ 4 ‖A‖_c / r_0²` for `‖A‖_c < r_0/4`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.exists_unitQc_eq_of_lt`: `lem:unit-average-bond`(i), the
  form of `q_c`, with `‖E_c‖ ≤ 4 L³ ‖A‖_c / r_0²`, for `‖A‖_c ≤ ρ < r_0/4`.

## Implementation notes

* **Constants.**  The Core bounds `G` by `1` on `‖A'‖_c, ‖B‖_c < r_0` and applies
  `lem:holomorphic-estimates`(i) on the half balls, which gives `‖E_c‖ ≤ 8 L³ ‖A‖_c / r_0²`.  Here
  `G` is bounded by `1/2` (the bound `1/4` of the matrix under the logarithm,
  `IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le`, holds for `‖A'‖_c ≤ r_0/4`), so that
  `‖f‖ ≤ 1`, and upstream's form of the lemma holds on the whole balls of radii `r_0/4` and `r_0`:
  `‖E_c‖ ≤ 4 L³ ‖A‖_c / r_0²`, which is at most `1/8` for `‖A‖_c ≤ r_0²/(32 L³)`.
* **Normed spaces.**  The estimates are applied on the forms of the unit lattice with their
  supremum norm, which is at least `‖·‖_c` (`blockNorm_le_norm`), to the restriction
  `1_{B^1(c)} A` of `A`, whose norm is `‖A‖_c`; `q_c(e^{iA})` reads `A` on the bonds of `B^1(c)`
  only (`unitQ_congr_config`).

## References

* Core, `lem:holomorphic-estimates`(i), `lem:unit-average-bond`(i) and its proof, the remark
  before `lem:unit-average-bond`.
-/

@[expose] public section

open Matrix Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ : ℝ} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

/-! ### The left side of `eq:unit-average` for `‖A‖_c ≤ ρ ≤ r_0/4` -/

/-- **`e^{iA}` satisfies the hypothesis of `lem:unit-average-bond`** at every bond `c`, with the
trivial gauge transformation and the radius `‖A‖_c`. -/
theorem isNearTrivialWith_moveC_one (c : Fin 4 × Site m) (A : Form1 N (L * m)) :
    IsNearTrivialWith L G (moveC 1 A) c (blockNorm L c A) 1 A where
  mem _ _ := G.carrier.one_mem
  apply_minus := rfl
  blockNorm_le := le_rfl
  gauge_eq σ w _ _ := by simp [Config.gauge, moveC]

/-- **The bound `1/2` of the left side of `eq:unit-average`** under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `‖B‖_c < r_0`: the matrix under the
logarithm lies within `1/4` of `1` (`IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le`),
and `‖log W‖ ≤ 2 ‖W - 1‖` there (upstream's `RegularAverages.norm_LogM_le`). -/
theorem IsNearTrivialWith.norm_unitAvgLog_apply_le_half (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L / 4)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 / 2 := by
  have h4 := h.norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm hρ hB
  have hI : ‖(1 / Complex.I : ℂ)‖ = 1 := by simp
  rw [unitAvgLog, norm_smul, hI, one_mul]
  exact (RegularAverages.norm_LogM_le (h4.trans (by norm_num))).trans (by linarith)

/-- **The analyticity in `B` of the left side of `eq:unit-average`** under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, on `‖B‖_c < r_0`: the loops of `V` and of
`e^{iB}V` lie strictly inside the ball of radius `r_G`, and the matrix under the logarithm within
`1/4` of `1` (`analyticOnNhd_unitAvgLog_apply_of_forall`). -/
theorem IsNearTrivialWith.analyticOnNhd_unitAvgLog_apply (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L / 4) :
    AnalyticOnNhd ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      {B | blockNorm L c B < unitRadius r L} := by
  have hρ' : ρ ≤ unitRadius r L := hρ.trans (by linarith [unitRadius_pos hr.pos hL.pos])
  exact analyticOnNhd_unitAvgLog_apply_of_forall hL hr.lt_one.le
    (h.avgLoopsLtAt hr hL hm hρ') fun B hB ↦ ⟨h.avgLoopsLtAt_moveC hr hL hm hρ' hB,
      (h.norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm hρ hB).trans_lt (by norm_num)⟩

/-- **The holomorphy in `B` of the left side of `eq:unit-average`** under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, on `‖B‖_c < r_0`
(`IsNearTrivialWith.analyticOnNhd_unitAvgLog_apply`). -/
theorem IsNearTrivialWith.differentiableOn_unitAvgLog_apply (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L / 4) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      {B | blockNorm L c B < unitRadius r L} :=
  (h.analyticOnNhd_unitAvgLog_apply hr hL hm hρ).differentiableOn

/-! ### The function `G(A', B) = F(e^{iA'}; B)(c)` -/

/-- **`G(A', B) = F(e^{iA'}; B)(c)` is jointly holomorphic** (Core, the proof of
`lem:unit-average-bond`, "A bounded holomorphic function") on `‖A'‖_c < r_0/4`, `‖B‖_c < r_0`:
the values of `e^{iA'}` are holomorphic in `A'` (`differentiableAt_moveC_apply`), and at each point
the loops lie strictly inside the ball of radius `r_G` and the matrix under the logarithm within
`1/4` of `1` (`differentiableAt_unitAvgLog_apply_comp`). -/
theorem differentiableOn_unitAvgLog_moveC_one_apply (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) :
    DifferentiableOn ℂ
      (fun p : Form1 N (L * m) × Form1 N (L * m) ↦ unitAvgLog r L (moveC 1 p.1) p.2 c.1 c.2)
      {p | blockNorm L c p.1 < unitRadius r L / 4 ∧ blockNorm L c p.2 < unitRadius r L} := by
  rintro ⟨A', B⟩ ⟨hA', hB⟩
  have h := isNearTrivialWith_moveC_one (G := G) c A'
  have hρ' : blockNorm L c A' ≤ unitRadius r L :=
    hA'.le.trans (by linarith [unitRadius_pos hr.pos hL.pos])
  have hV : ∀ σ w, DifferentiableAt ℂ
      (fun p : Form1 N (L * m) × Form1 N (L * m) ↦ ((moveC 1 p.1 σ w : GLN) : Mat)) (A', B) :=
    fun σ w ↦ differentiableAt_moveC_apply (U := fun _ ↦ 1) (B := Prod.fst)
      (fun _ _ ↦ differentiableAt_const _) differentiableAt_fst σ w
  have hlog := (h.norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm hA'.le hB).trans_lt
    (by norm_num : (1 / 4 : ℝ) < 1)
  exact (differentiableAt_unitAvgLog_apply_comp (E := Form1 N (L * m) × Form1 N (L * m))
    (V := fun p ↦ moveC 1 p.1) (B := Prod.snd) (p₀ := (A', B)) hL hr.lt_one.le hV
    differentiableAt_snd (h.avgLoopsLtAt hr hL hm hρ') (h.avgLoopsLtAt_moveC hr hL hm hρ' hB)
    hlog).differentiableWithinAt

/-- **`lem:holomorphic-estimates`(i) for `f(A', B) = G(A', B) - G(0, B)`** (Core, the proof of
`lem:unit-average-bond`(i)): for forms with `‖A'‖ < r_0/4` and `‖B‖ < r_0` in the supremum norm,
`‖G(A', B) - G(0, B)‖ ≤ 4 ‖A'‖ ‖B‖ / r_0²`.  The function `f` is holomorphic, bounded by `1`
(`IsNearTrivialWith.norm_unitAvgLog_apply_le_half`), and vanishes for `A' = 0` and for `B = 0`;
upstream's `RelativeAverage.holomorphic_estimates`(i) with the radii `r_0/4` and `r_0`. -/
theorem norm_unitAvgLog_moveC_one_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {A' B : Form1 N (L * m)} (hA' : ‖A'‖ < unitRadius r L / 4) (hB : ‖B‖ < unitRadius r L) :
    ‖unitAvgLog r L (moveC 1 A') B c.1 c.2 - unitAvgLog r L 1 B c.1 c.2‖ ≤
      4 * ‖A'‖ * ‖B‖ / unitRadius r L ^ 2 := by
  have h0 := unitRadius_pos hr.pos hL.pos
  set R := unitRadius r L
  set g := fun p : Form1 N (L * m) × Form1 N (L * m) ↦ unitAvgLog r L (moveC 1 p.1) p.2 c.1 c.2
  have hg := differentiableOn_unitAvgLog_moveC_one_apply (G := G) (c := c) hr hL hm
  have hsub : ball (0 : Form1 N (L * m)) (R / 4) ×ˢ ball (0 : Form1 N (L * m)) R ⊆
      {p | blockNorm L c p.1 < R / 4 ∧ blockNorm L c p.2 < R} :=
    fun p hp ↦ ⟨blockNorm_lt_of_mem_ball hp.1, blockNorm_lt_of_mem_ball hp.2⟩
  have hsnd : Set.MapsTo (fun p : Form1 N (L * m) × Form1 N (L * m) ↦ ((0 : Form1 N (L * m)), p.2))
      (ball 0 (R / 4) ×ˢ ball 0 R) (ball 0 (R / 4) ×ˢ ball 0 R) :=
    fun p hp ↦ ⟨mem_ball_self (by positivity), hp.2⟩
  have hf : DifferentiableOn ℂ (fun p ↦ g p - g (0, p.2)) (ball 0 (R / 4) ×ˢ ball 0 R) :=
    (hg.mono hsub).sub ((hg.mono hsub).comp ((differentiable_const _).prodMk
      differentiable_snd).differentiableOn hsnd)
  have hhalf : ∀ x ∈ ball (0 : Form1 N (L * m)) (R / 4), ∀ y ∈ ball (0 : Form1 N (L * m)) R,
      ‖g (x, y)‖ ≤ 1 / 2 := fun x hx y hy ↦
    (isNearTrivialWith_moveC_one (G := G) c x).norm_unitAvgLog_apply_le_half hr hL hm
      (blockNorm_lt_of_mem_ball hx).le (blockNorm_lt_of_mem_ball hy)
  have hM : ∀ x ∈ ball (0 : Form1 N (L * m)) (R / 4), ∀ y ∈ ball (0 : Form1 N (L * m)) R,
      ‖g (x, y) - g (0, y)‖ ≤ 1 := fun x hx y hy ↦ by
    have h₁ := hhalf x hx y hy
    have h₂ := hhalf 0 (mem_ball_self (by positivity)) y hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hest := (RelativeAverage.holomorphic_estimates (f := fun p ↦ g p - g (0, p.2))
    (by positivity) h0 hf hM).1 (fun x ↦ by simp [g]) (fun y ↦ sub_self _) A'
    (mem_ball_zero_iff.2 hA') B (mem_ball_zero_iff.2 hB)
  simp only [g, moveC_zero] at hest
  refine hest.trans_eq ?_
  field_simp

/-- **`L q_c` is the linear part at `0` of `F(·)(c)` on the central bond**:
`L q_c = D_B F(0)(c) ∘ δ_{b_0(c)}`, for every configuration. -/
theorem smul_unitQc_eq_fderiv_comp (hL : L ≠ 0) (V : Config N (L * m)) (c : Fin 4 × Site m) :
    (L : ℂ) • unitQc r L V c =
      fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 ∘L Form1.single (unitCentralBond L c) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL
  ext1 Z
  rw [smul_apply, ContinuousLinearMap.comp_apply, unitQc_apply, unitQ_apply, smul_smul,
    mul_inv_cancel₀ hL0, one_smul]

/-- **The component at `c` of `L Q̃` is the linear part at `0` of `F(·)(c)`**:
`ev_c ∘ L Q̃ = D_B F(0)(c)`, for every configuration. -/
theorem eval_comp_smul_unitQ (hL : L ≠ 0) (V : Config N (L * m)) (c : Fin 4 × Site m) :
    Form1.eval c ∘L ((L : ℂ) • unitQ r L V) = fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 := by
  ext1 B
  simp [Form1.eval_apply, unitQ_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL : (L : ℂ) ≠ 0)]

/-- `F(e^{iA'}; ·)(c)` is holomorphic at `0` for `‖A'‖_c ≤ r_0/4`. -/
theorem differentiableAt_unitAvgLog_moveC_one_apply_zero (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {A' : Form1 N (L * m)} (hA' : blockNorm L c A' ≤ unitRadius r L / 4) :
    DifferentiableAt ℂ (fun B ↦ unitAvgLog r L (moveC 1 A') B c.1 c.2) 0 :=
  ((isNearTrivialWith_moveC_one (G := G) c A').differentiableOn_unitAvgLog_apply hr hL hm
    hA').differentiableAt ((isOpen_setOf_blockNorm_lt c _).mem_nhds
      (by simpa [blockNorm_zero] using unitRadius_pos hr.pos hL.pos))

/-- **The linear part near the trivial field, on every form** (Core, the proof of
`lem:unit-average-bond`(i)): for `‖A‖_c < r_0/4`,
`‖L (Q̃(e^{iA}) B - Q̃(1) B)(c)‖ ≤ 4 ‖A‖_c ‖B‖ / r_0²`: the derivative at `t = 0` of the bound
`norm_unitAvgLog_moveC_one_sub_le` of `F(e^{iA}; t B)(c) - F(1; t B)(c)`.  At the central bond this
is `norm_smul_unitQc_moveC_one_sub_le`. -/
theorem norm_smul_unitQ_moveC_one_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {A : Form1 N (L * m)} (hA : blockNorm L c A < unitRadius r L / 4) (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L (moveC 1 A) B c.1 c.2 - (L : ℂ) • unitQ r L 1 B c.1 c.2‖ ≤
      4 * blockNorm L c A / unitRadius r L ^ 2 * ‖B‖ := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  set A' := Form1.restrictOn (blockPair L c.1 c.2) A
  have hA' : ‖A'‖ < unitRadius r L / 4 := by rwa [← blockNorm_eq_norm_restrictOn]
  have hq : unitQ r L (moveC 1 A) B c.1 c.2 = unitQ r L (moveC 1 A') B c.1 c.2 :=
    unitQ_congr_config hL hm (fun σ w hw hw' ↦ by
      simp only [moveC, A', Form1.restrictOn_apply_of_mem A ⟨hw, hw'⟩]) B
  have h₁ := differentiableAt_unitAvgLog_moveC_one_apply_zero (G := G) (c := c) hr hL hm
    ((blockNorm_le_norm c _).trans hA'.le)
  have h₂ := differentiableAt_unitAvgLog_moveC_one_apply_zero (G := G) (c := c) hr hL hm
    (A' := 0) (by rw [blockNorm_zero]; positivity)
  rw [moveC_zero] at h₂
  have hD := (h₁.hasFDerivAt.sub h₂.hasFDerivAt).le_of_lip'
    (C := 4 * ‖A'‖ / unitRadius r L ^ 2) (by positivity) (by
      filter_upwards [Metric.ball_mem_nhds (0 : Form1 N (L * m)) h0] with B hB
      simp only [Pi.sub_apply, unitAvgLog_zero, Pi.zero_apply, sub_zero]
      exact (norm_unitAvgLog_moveC_one_sub_le (G := G) (c := c) hr hL hm hA'
        (mem_ball_zero_iff.1 hB)).trans_eq (by ring))
  rw [hq, unitQ_apply, unitQ_apply, smul_smul, smul_smul, mul_inv_cancel₀ hL0, one_smul, one_smul,
    blockNorm_eq_norm_restrictOn]
  exact ContinuousLinearMap.le_of_opNorm_le _ hD B

/-- **The linear part near the trivial field on the central bond** (Core, the proof of
`lem:unit-average-bond`(i)). Apply the estimate for all forms to `δ_{b_0(c)} Z`, of norm `‖Z‖`. -/
theorem norm_smul_unitQc_moveC_one_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hA : blockNorm L c A < unitRadius r L / 4) :
    ‖(L : ℂ) • (unitQc r L (moveC 1 A) c - unitQc r L 1 c)‖ ≤
      4 * blockNorm L c A / unitRadius r L ^ 2 := by
  have := blockNorm_nonneg (L := L) c A
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  simpa only [smul_sub, smul_apply, sub_apply, unitQc_apply, Form1.norm_single] using
    norm_smul_unitQ_moveC_one_sub_le hr hL hm hA (Form1.single (unitCentralBond L c) Z)

/-! ### The form of `q_c` -/

/-- **`lem:unit-average-bond`(i), the form of `q_c`, for `‖A‖_c ≤ ρ < r_0/4`**: under the
hypothesis of `lem:unit-average-bond` with the radius `ρ < r_0/4`,
`q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` with a linear map `E_c` of norm at most `4 L³ ‖A‖_c / r_0²`.
By the covariance and the locality `q_c(V) = q_c(e^{iA}) Ad_{u(z_c)}`
(`IsNearTrivialWith.unitQc_apply_eq`), the value `q_c(1) = L⁻⁴` (`unitQc_one`), and
`‖L (q_c(e^{iA}) - q_c(1))‖ ≤ 4 ‖A‖_c / r_0²` (`norm_smul_unitQc_moveC_one_sub_le`):
`E_c = L⁴ (q_c(e^{iA}) - q_c(1))`.  The Core's proof gives `8 L³ ‖A‖_c / r_0²`. -/
theorem IsNearTrivialWith.exists_unitQc_eq_of_lt (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ < unitRadius r L / 4) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 4 * L ^ 3 * blockNorm L c A / unitRadius r L ^ 2 ∧
      ∀ Z, unitQc r L V c Z =
        ((L : ℂ) ^ 4)⁻¹ •
          (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have h1 := unitQc_one (N := N) hr.pos hL hm c
  refine ⟨(L : ℂ) ^ 3 • ((L : ℂ) • (unitQc r L (moveC 1 A) c - unitQc r L 1 c)), ?_, fun Z ↦ ?_⟩
  · calc ‖(L : ℂ) ^ 3 • ((L : ℂ) • (unitQc r L (moveC 1 A) c - unitQc r L 1 c))‖ =
          (L : ℝ) ^ 3 * ‖(L : ℂ) • (unitQc r L (moveC 1 A) c - unitQc r L 1 c)‖ := by
          rw [norm_smul, norm_pow, Complex.norm_natCast]
      _ ≤ (L : ℝ) ^ 3 * (4 * blockNorm L c A / unitRadius r L ^ 2) :=
          mul_le_mul_of_nonneg_left
            (norm_smul_unitQc_moveC_one_sub_le hr hL hm (h.blockNorm_le.trans_lt hρ))
            (by positivity)
      _ = 4 * L ^ 3 * blockNorm L c A / unitRadius r L ^ 2 := by ring
  · rw [h.unitQc_apply_eq hL hm, h1]
    set X := Ad (u (unitCentralBond L c).2) Z
    simp only [smul_apply, sub_apply, one_apply_eq_self, smul_sub, smul_add, smul_smul]
    rw [show ((L : ℂ) ^ 4)⁻¹ * ((L : ℂ) ^ 3 * ((L : ℂ) * ((L : ℂ) ^ 4)⁻¹)) = ((L : ℂ) ^ 4)⁻¹ by
      field_simp, show ((L : ℂ) ^ 4)⁻¹ * ((L : ℂ) ^ 3 * L) = 1 by field_simp, one_smul]
    abel

end WilsonLoop

end CoreLean
