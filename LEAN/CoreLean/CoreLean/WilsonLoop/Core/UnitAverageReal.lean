module

public import CoreLean.WilsonLoop.Core.UnitAverageLinearPart
public import CoreLean.WilsonLoop.Core.UnitAverageSubspace
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# The reality of the average on the unit lattice: `lem:unit-average-bond`(iv)

Under the hypothesis of `lem:unit-average-bond` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`; `IsNearTrivialWith`,
`Core/UnitAverageNearTrivial.lean`) with a form `A` with values in `𝔤`, the configuration `V` has
values in `G` on the bonds of the two blocks `B^1(c)` of the bond `c`, and so has `e^{itB} V` for
a form `B` with values in `𝔤` there and real `t`.  Then the left side `F(B)(c)` of
`eq:unit-average`, its linear part `L (Q̃ B)(c)`, the remainder `C̃(B)(c)` and the map `q_c` are
real: they take values in `𝔤`.

## Main statements

* `IsNearTrivialWith.valuedIn_lie`: in a real setting (`V` with values in `G`) the form `A` has
  values in `𝔤` (the remark after `def:coordinate-setting`).
* `IsNearTrivialWith.apply_mem_carrier`, `IsNearTrivialWith.moveC_apply_mem_carrier`,
  `IsNearTrivialWith.blockAverage_moveC_mul_inv_mem`: `V`, `e^{iB} V` and the matrix under the
  logarithm of `eq:unit-average` lie in `G`.
* `IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie`: `F(tB)(c) ∈ 𝔤` for small real `t`.
* `IsNearTrivialWith.unitAvgLog_apply_mem_lie`, `IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie`,
  `IsNearTrivialWith.unitQ_apply_mem_lie`, `IsNearTrivialWith.unitC_apply_mem_lie`,
  `IsNearTrivialWith.unitQc_mapsTo_lie`: `lem:unit-average-bond`(iv) for `‖A‖_c ≤ ρ ≤ r_0/4`, from
  which `unitQc_mapsTo_lie` and `unitC_apply_mem_lie` (`Core/UnitAverageEstimates.lean`) follow.

## Implementation notes

* **The repair of the Core's proof** (ledger #136, #187).  The Core argues that for real `t` with
  `|t| ‖B‖_c < r_0` the matrix `M(e^{itB}V)(c) M(V)(c)⁻¹` is an element of `G` within `1/4` of
  `1`, "whose logarithm lies in `i𝔤` (`lem:logarithm`(ii))".  That lemma reaches the elements of
  `G` within `r_G` of `1` only, and the Core guarantees `r_G ≤ 1/2`, not `r_G ≥ 1/4`; nor is the
  claim true for an element of `G` within `1/4` of `1`, even for compact connected `G`: in
  `G_n = {diag(zⁿ, zⁿ⁺¹) : |z| = 1} ⊂ U(2)`, with `𝔤 = ℝ · diag(n, n+1)`, the element
  `W = diag(1, e^{2πi/n})` has `‖W - 1‖ = 2 sin(π/n)`, small for large `n`, while
  `log W = i · diag(0, 2π/n) ∉ i𝔤`.  The proof here applies `lem:logarithm`(ii) for small `t` only,
  where the matrix, `exp (i F(tB)(c))`, is within `r_G` of `1` by continuity
  (`IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie`), and continues the reality of the
  real-analytic curve `t ↦ F(tB)(c)` to the interval `|t| ‖B‖_c < r_0`, which contains `t = 1`,
  by the identity theorem with values in the closed subspace `𝔤`
  (`AnalyticOnNhd.mapsTo_of_eventually_mem`).  The derivative at `t = 0`, `L (Q̃ B)(c)`, lies in
  `𝔤` as the limit of the slopes, and so do `(Q̃ B)(c)`, `C̃(B)(c)` and `q_c Z`: these steps hold
  for every closed real subspace (`Core/UnitAverageSubspace.lean`).  Both use
  that `𝔤` is a closed real subspace (`GaugeGroup.LieInput.isClosed_lie`), from the first
  sentence of `lem:lie-algebra` (`GaugeGroup.LieInput`), which also makes the block average of a
  configuration with values in `G` an element of `G` (`Config.blockAverage_mem_of_mem_blockPair`).
* **Radii.**  The statements are proved for `‖A‖_c ≤ ρ ≤ r_0/4`, the radius of the bound `1/4` of
  the matrix under the logarithm and of the analyticity in `B`; the Core's `ρ = r_0²/(32 L³)` is a
  special case.  The room between the two radii is what the continuation to `𝔤^c` needs (an open
  domain in the complex parameter).  The Core uses the same route, small and then the identity
  theorem, in `lem:product` (via `lem:real-points`(ii)).

## References

* Core, `lem:unit-average-bond`(iv) and its proof, `lem:logarithm`(ii), `lem:lie-algebra`,
  `lem:average`(i).
-/

open Matrix Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo GaugeGroup

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ : ℝ} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

/-! ### The configurations with values in `G` -/

/-- Under the hypothesis of `lem:unit-average-bond` with `A` with values in `𝔤` on the bonds of
`B^1(c)`, the configuration `V = (e^{iA})^{u⁻¹}` has values in `G` there (Core, the proof of
`lem:unit-average-bond`(iv): "`V` is a gauge field"). -/
theorem IsNearTrivialWith.apply_mem_carrier (h : IsNearTrivialWith L G V c ρ u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {σ : Fin 4} {w : Site (L * m)} (hw : blockPair L c.1 c.2 w)
    (hw' : blockPair L c.1 c.2 (w + unit _ σ)) : V σ w ∈ G.carrier := by
  rw [h.apply_eq_gauge_moveC_one hw hw']
  simp only [Config.gauge, moveC, Pi.one_apply, mul_one, inv_inv]
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (h.mem w hw))
    (expU_I_smul_mem (hA σ w hw hw'))) (h.mem _ hw')

/-- **In a real setting the form has values in `𝔤`** (Core, the remark after
`def:coordinate-setting`): under the hypothesis of `lem:unit-average-bond` with `2ρ ≤ r_G`, if `V`
has values in `G` on the bonds of `B^1(c)`, then so has `A`: each `e^{iA(b)} = V^u(b)` lies in `G`
within `r_G` of `1`, so that its logarithm is `iA'` with `A' ∈ 𝔤` (`lem:logarithm`(ii)), while it
is `iA(b)` since `‖A(b)‖ < log 2` (`lem:logarithm`(i)).  The converse is
`IsNearTrivialWith.apply_mem_carrier`. -/
theorem IsNearTrivialWith.valuedIn_lie (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hρ : 2 * ρ ≤ r)
    (hV : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w ∈ G.carrier) :
    Form1.ValuedIn (blockPair L c.1 c.2) G.lie A := by
  intro σ w hw hw'
  have hA : ‖A σ w‖ ≤ ρ :=
    (Form1.norm_apply_le_supNormOn A (b := (σ, w)) ⟨hw, hw'⟩).trans h.blockNorm_le
  have hIA : ‖Complex.I • A σ w‖ = ‖A σ w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hA1 : ‖A σ w‖ ≤ 1 / 2 := by linarith [hr.lt_one]
  have hW : V.gauge u σ w ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (h.mem w hw) (hV σ w hw hw'))
      (G.carrier.inv_mem (h.mem _ hw'))
  have he : ((V.gauge u σ w : GLN) : Mat) = NormedSpace.exp (Complex.I • A σ w) := by
    rw [h.gauge_eq σ w hw hw', expU_val]
  have hsmall : ‖((V.gauge u σ w : GLN) : Mat) - 1‖ ≤ r := by
    rw [he]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_
    rw [hIA]
    have h2 := Real.abs_exp_sub_one_le (x := ‖A σ w‖) (by rw [abs_norm]; linarith)
    rw [abs_norm] at h2
    linarith [le_abs_self (Real.exp ‖A σ w‖ - 1)]
  obtain ⟨A', hA', -, -, hlog, -⟩ := hr.chart _ hW hsmall
  rw [he, LogM_exp (by rw [hIA]; linarith [Real.log_two_gt_d9])] at hlog
  rwa [smul_right_injective Mat Complex.I_ne_zero hlog]

/-- Under the hypothesis of `lem:unit-average-bond` with `A` and `B` with values in `𝔤` on the
bonds of `B^1(c)`, the configuration `e^{iB} V` has values in `G` there. -/
theorem IsNearTrivialWith.moveC_apply_mem_carrier (h : IsNearTrivialWith L G V c ρ u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    {σ : Fin 4} {w : Site (L * m)} (hw : blockPair L c.1 c.2 w)
    (hw' : blockPair L c.1 c.2 (w + unit _ σ)) : moveC V B σ w ∈ G.carrier :=
  G.carrier.mul_mem (expU_I_smul_mem (hB σ w hw hw')) (h.apply_mem_carrier hA hw hw')

/-- **The matrix under the logarithm of `eq:unit-average` lies in `G`** under the hypothesis of
`lem:unit-average-bond`, for `A` and `B` with values in `𝔤` on the bonds of `B^1(c)`: the averages
of `e^{iB} V` and `V` at `c` lie in `G` (`Config.blockAverage_mem_of_mem_blockPair`). -/
theorem IsNearTrivialWith.blockAverage_moveC_mul_inv_mem (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie) :
    (moveC V B).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹ ∈ G.carrier :=
  G.carrier.mul_mem
    (Config.blockAverage_mem_of_mem_blockPair hG hr hL hm fun _ _ hw hw' ↦
      h.moveC_apply_mem_carrier hA hB hw hw')
    (G.carrier.inv_mem (Config.blockAverage_mem_of_mem_blockPair hG hr hL hm fun _ _ hw hw' ↦
      h.apply_mem_carrier hA hw hw'))

/-! ### `lem:unit-average-bond`(iv) for `‖A‖_c ≤ ρ ≤ r_0/4` -/

/-- **`F(tB)(c) ∈ 𝔤` for small real `t`** (Core, the proof of `lem:unit-average-bond`(iv), for
small `t`): under the hypothesis of `lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `A` and
`B` with values in `𝔤` on the bonds of `B^1(c)`.  The matrix `W(t)` under the logarithm lies in
`G` (`IsNearTrivialWith.blockAverage_moveC_mul_inv_mem`) and is `exp (i F(tB)(c))`, which tends
to `1` as `t → 0`; within `r_G` of `1`, `(1/i) log W(t) ∈ 𝔤` by `lem:logarithm`(ii)
(`GaugeGroup.IsLogRadius.smul_logM_mem_lie`). -/
theorem IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie) :
    ∀ᶠ t : ℝ in 𝓝 0, unitAvgLog r L V ((t : ℂ) • B) c.1 c.2 ∈ G.lie := by
  set F : Form1 N (L * m) → Mat := fun X ↦ unitAvgLog r L V X c.1 c.2
  have h0 := unitRadius_pos hr.pos hL.pos
  have hℓ : Continuous fun t : ℝ ↦ (t : ℂ) • B := Complex.continuous_ofReal.smul continuous_const
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, blockNorm L c ((t : ℂ) • B) < unitRadius r L :=
    ((isOpen_setOf_blockNorm_lt c _).preimage hℓ).mem_nhds (by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Complex.ofReal_zero, zero_smul, blockNorm_zero]
      exact h0)
  -- `t ↦ exp (i F(tB)(c))` is continuous at `0`, where it is `1`
  have hf : ContinuousAt (fun t : ℝ ↦ F ((t : ℂ) • B)) 0 := by
    refine ContinuousAt.comp (g := F) ?_ hℓ.continuousAt
    rw [Complex.ofReal_zero, zero_smul]
    exact (h.analyticOnNhd_unitAvgLog_apply hr hL hm hρ 0
      (by rw [Set.mem_ofPred_eq, blockNorm_zero]; exact h0)).continuousAt
  have hg : Tendsto (fun t : ℝ ↦ NormedSpace.exp (Complex.I • F ((t : ℂ) • B))) (𝓝 0)
      (𝓝 1) := by
    rw [show (1 : Mat) = NormedSpace.exp (Complex.I • F (((0 : ℝ) : ℂ) • B)) by simp [F]]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp
      ((continuousAt_const (y := Complex.I)).smul hf)).tendsto
  filter_upwards [hsmall, hg.eventually (Metric.ball_mem_nhds _ hr.pos)] with t ht hgt
  -- the matrix under the logarithm is an element of `G`, and it is `exp (i F(tB)(c))`
  set W := (moveC V ((t : ℂ) • B)).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹
  have hW : W ∈ G.carrier := h.blockAverage_moveC_mul_inv_mem hG hr hL hm hA
    fun σ w hw hw' ↦ G.smul_mem_lie (hB σ w hw hw') t
  have hexp : NormedSpace.exp (Complex.I • F ((t : ℂ) • B)) = (W : Mat) := by
    simp only [F, unitAvgLog, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
    exact exp_LogM ((h.norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm hρ ht).trans_lt
      (by norm_num))
  rw [dist_eq_norm, hexp] at hgt
  exact hr.smul_logM_mem_lie hW hgt.le

/-- **`F(B)(c) ∈ 𝔤`** (Core, the proof of `lem:unit-average-bond`(iv)): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `A` and `B` with values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c < r_0`.  The curve `t ↦ F(tB)(c)` is real-analytic on the interval
`|t| ‖B‖_c < r_0`, which contains `t = 1`, and lies in `𝔤` near `t = 0`
(`IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie`), hence on the interval
(`AnalyticOnNhd.mapsTo_of_eventually_mem`), `𝔤` being closed. -/
theorem IsNearTrivialWith.unitAvgLog_apply_mem_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B < unitRadius r L) : unitAvgLog r L V B c.1 c.2 ∈ G.lie := by
  set F : Form1 N (L * m) → Mat := fun X ↦ unitAvgLog r L V X c.1 c.2
  -- the interval `|t| ‖B‖_c < r_0` of the real line, which contains `0` and `1`
  set U : Set ℝ := {t | |t| * blockNorm L c B < unitRadius r L}
  have hmem : ∀ t ∈ U, blockNorm L c ((t : ℂ) • B) < unitRadius r L := fun t ht ↦ by
    rwa [blockNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hU : IsPreconnected U := by
    refine Set.OrdConnected.isPreconnected ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    have hb := blockNorm_nonneg c B
    calc |t| * blockNorm L c B ≤ max |t₁| |t₂| * blockNorm L c B :=
          mul_le_mul_of_nonneg_right (abs_le_max_abs_abs ht.1 ht.2) hb
      _ < unitRadius r L := by rw [max_mul_of_nonneg _ _ hb]; exact max_lt ht₁ ht₂
  have h0 : (0 : ℝ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, abs_zero, zero_mul]
    exact unitRadius_pos hr.pos hL.pos
  have h1 : (1 : ℝ) ∈ U := by simpa only [U, Set.mem_ofPred_eq, abs_one, one_mul] using hB
  -- the curve `t ↦ F(tB)(c)` is real-analytic on the interval
  have hf : AnalyticOnNhd ℝ (fun t : ℝ ↦ F ((t : ℂ) • B)) U := fun t ht ↦
    AnalyticAt.comp (g := F) (f := fun t : ℝ ↦ (t : ℂ) • B)
      (h.analyticOnNhd_unitAvgLog_apply hr hL hm hρ _ (hmem t ht)).restrictScalars
      ((Complex.ofRealCLM.smulRight B).analyticAt t)
  have e := hf.mapsTo_of_eventually_mem hU h0 (S := lieSubmodule hG) hG.isClosed_lie
    (h.eventually_unitAvgLog_smul_mem_lie hG hr hL hm hρ hA hBg) h1
  simpa [F] using e

/-- **`L (Q̃ B)(c) ∈ 𝔤`, as a derivative** (Core, the proof of `lem:unit-average-bond`(iv)): under
the hypothesis of `lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `A` and `B` with values in
`𝔤` on the bonds of `B^1(c)`, the derivative at `0` of `F(·)(c)` in the direction `B` lies in `𝔤`:
the case `S = 𝔤` of `fderiv_unitAvgLog_apply_mem`, with
`IsNearTrivialWith.unitAvgLog_apply_mem_lie`. -/
theorem IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie) :
    fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 B ∈ G.lie :=
  fderiv_unitAvgLog_apply_mem (S := lieSubmodule hG) hG.isClosed_lie (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lie hG hr hL hm hρ hA hB' hB'r) hB

/-- **`(Q̃ B)(c) ∈ 𝔤`** under the hypothesis of `lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`,
for `A` and `B` with values in `𝔤` on the bonds of `B^1(c)`: the case `S = 𝔤` of
`unitQ_apply_mem`, with `IsNearTrivialWith.unitAvgLog_apply_mem_lie`. -/
theorem IsNearTrivialWith.unitQ_apply_mem_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie) :
    unitQ r L V B c.1 c.2 ∈ G.lie :=
  unitQ_apply_mem (S := lieSubmodule hG) hG.isClosed_lie (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lie hG hr hL hm hρ hA hB' hB'r) hB

/-- **`C̃(B)(c) ∈ 𝔤`** (Core, `lem:unit-average-bond`(iv)): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `A` and `B` with values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c < r_0`: `C̃(B)(c) = F(B)(c) - L (Q̃ B)(c)`, a difference of two elements of
`𝔤`; the case `S = 𝔤` of `unitC_apply_mem`, with `IsNearTrivialWith.unitAvgLog_apply_mem_lie`. -/
theorem IsNearTrivialWith.unitC_apply_mem_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lie :=
  unitC_apply_mem (S := lieSubmodule hG) hG.isClosed_lie (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lie hG hr hL hm hρ hA hB' hB'r) hBg hB

/-- **`q_c` maps `𝔤` to itself** (Core, `lem:unit-average-bond`(iv)): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `A` with values in `𝔤` on the bonds of
`B^1(c)`: `q_c Z = (Q̃ δ_{b_0(c)} Z)(c)`, and `δ_{b_0(c)} Z` has values in `𝔤` for `Z ∈ 𝔤`; the
case `S = 𝔤` of `unitQc_mapsTo`, with `IsNearTrivialWith.unitAvgLog_apply_mem_lie`. -/
theorem IsNearTrivialWith.unitQc_mapsTo_lie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    Set.MapsTo (unitQc r L V c) G.lie G.lie :=
  unitQc_mapsTo (S := lieSubmodule hG) hG.isClosed_lie (unitRadius_pos hr.pos hL.pos)
    fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lie hG hr hL hm hρ hA hB' hB'r

end WilsonLoop

end CoreLean
