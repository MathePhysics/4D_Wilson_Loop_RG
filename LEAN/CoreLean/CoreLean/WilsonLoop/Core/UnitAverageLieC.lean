module

public import CoreLean.WilsonLoop.Core.UnitAverageReal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# The average on the unit lattice on `𝔤^c`: `lem:unit-average-bond` for complex forms

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `lem:unit-average-bond` for forms `A`
and `B` with values in `𝔤^c`, with `q_c` and `E_c` maps of `𝔤^c`.  Under the hypothesis of the
lemma (`IsNearTrivialWith`, `Core/UnitAverageNearTrivial.lean`) with `‖A‖_c ≤ ρ < r_0/4`, for `A`
and `B` with values in `𝔤^c` on the bonds of the two blocks `B^1(c)` of the bond `c`: the left side
`F(B)(c)` of `eq:unit-average` lies in `𝔤^c` for `‖B‖_c < r_0`, and so do its linear part, `Q̃` and
the remainder `C̃(B)(c)`, while `q_c` maps `𝔤^c` into itself.

## Main statements

* `CoreLean.Form1.ValuedIn.realPart_add_smul_imaginaryPart`: a form with values in `𝔤^c` lies on
  the complex line `s ↦ ℜY + s ℑY`, whose real points have values in `𝔤`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lieC`: `F(B)(c) ∈ 𝔤^c`, by
  holomorphic continuation from `𝔤`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC`,
  `IsNearTrivialWith.unitQ_apply_mem_lieC`, `IsNearTrivialWith.unitC_apply_mem_lieC`,
  `IsNearTrivialWith.unitQc_mapsTo_lieC`: `lem:unit-average-bond` on `𝔤^c`, for
  `‖A‖_c ≤ ρ < r_0/4`: the linear part of `F`, `Q̃` and `C̃` take values in `𝔤^c`, and `q_c` maps
  `𝔤^c` into itself.  The wrappers `unitQc_mapsTo_lieC`, `unitC_apply_mem_lieC` and
  `exists_unitQc_eq_of_lieC` of `Core/UnitAverageEstimates.lean` and the fixed point
  (`unitD_apply_mem_lieC`, `Core/UnitAverageFixedPoint.lean`) follow.

## Implementation notes

* **The continuation from `𝔤` to `𝔤^c`.**  The Core gives no argument for the statements on
  `𝔤^c`.  The proof here continues the statement on `F` for `𝔤`
  (`IsNearTrivialWith.unitAvgLog_apply_mem_lie`, `Core/UnitAverageReal.lean`) along the complex
  lines `s ↦ ℜA + s ℑA`, `s ↦ ℜB + s ℑB`, which pass through `A` and `B` at `s = i`, and whose
  points at real `s` have values in `𝔤` (`Form1.ValuedIn.realPart_add_smul_imaginaryPart`).
  With the configuration `V(s) = (e^{i(ℜA + s ℑA)})^{u⁻¹}`, which is `V` on the bonds of `B^1(c)`
  at `s = i` (`IsNearTrivialWith.apply_eq_gauge_moveC_one`), the hypothesis of the lemma holds at
  every `s` of the open convex set `‖ℜA + s ℑA‖_c < r_0/4`, `‖ℜB + s ℑB‖_c < r_0` of `ℂ`, which
  contains `0` and `i`.  There `s ↦ F(V(s); ℜB + s ℑB)(c)` is holomorphic
  (`analyticAt_unitAvgLog_apply_comp`), with values in `𝔤` at real `s`, hence in the closed complex
  subspace `𝔤^c` on the whole set (`AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem`); at `s = i` it
  is `F(V; B)(c)`, by the locality of `F` in the configuration (`unitAvgLog_congr_config`).
* **The other statements** are the case `S = 𝔤^c`, a closed real subspace, of
  `Core/UnitAverageSubspace.lean`, as those on `𝔤` are its case `S = 𝔤`.
* **Radii.**  The open set must contain `s = i`, where `‖A‖_c ≤ ρ`, and the statements on `𝔤`
  hold for `‖A‖_c ≤ r_0/4`: hence `ρ < r_0/4`, which holds for the Core's `ρ = r_0²/(32 L³)`
  (`unitNearRadius_lt_unitRadius_div_four`).
* **Norms.**  The real and imaginary parts `ℜZ = (Z + Z^*)/2`, `ℑZ = (Z - Z^*)/(2i)` of a matrix
  have operator norms at most `‖Z‖` (`blockNorm_realPart_le`, from Mathlib's `realPart.norm_le`), so
  that the line meets the set at `s = 0`.

## References

* Core, `lem:unit-average-bond`(i), (ii), (iv), `def:group`(i), `lem:lie-algebra`.
-/

open Filter Topology

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-- **The complex line through a form with values in `𝔤^c`**: if `Y` has values in `𝔤^c` on the
bonds of a set `X` of sites, the form `ℜY + t ℑY` has values in `𝔤` there for real `t`
(`GaugeGroup.realPart_add_smul_imaginaryPart_mem_lie`); the complex line `s ↦ ℜY + s ℑY` passes
through `Y` at `s = i`. -/
theorem Form1.ValuedIn.realPart_add_smul_imaginaryPart {G : GaugeGroup N} (hG : G.LieInput)
    {n : ℕ} {P : Site n → Prop} {Y : Form1 N n} (hY : Form1.ValuedIn P G.lieC Y) (t : ℝ) :
    Form1.ValuedIn P G.lie ((ℜ Y : Form1 N n) + (t : ℂ) • (ℑ Y : Form1 N n)) :=
  fun σ w hw hw' ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.realPart_apply, Pi.imaginaryPart_apply] using
      GaugeGroup.realPart_add_smul_imaginaryPart_mem_lie hG (hY σ w hw hw') t

namespace WilsonLoop

open AverageHolo GaugeGroup

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ : ℝ} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

/-- **`F(B)(c) ∈ 𝔤^c`** (Core, `lem:unit-average-bond`, on `𝔤^c`): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ < r_0/4`, for `A` and `B` with values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c < r_0`.  The holomorphic function `s ↦ F(V(s); ℜB + s ℑB)(c)`, with
`V(s) = (e^{i(ℜA + s ℑA)})^{u⁻¹}`, takes values in `𝔤` at real `s`
(`IsNearTrivialWith.unitAvgLog_apply_mem_lie`), hence in `𝔤^c` on the open convex set of the `s`
at which the hypothesis of the lemma holds, which contains `s = i`
(`AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem`). -/
theorem IsNearTrivialWith.unitAvgLog_apply_mem_lieC (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ < unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B < unitRadius r L) : unitAvgLog r L V B c.1 c.2 ∈ G.lieC := by
  have ha : unitRadius r L / 4 ≤ unitRadius r L := by linarith [unitRadius_pos hr.pos hL.pos]
  set a := unitRadius r L / 4
  -- the complex lines through `A` and `B`, at `s = i`, and the configurations along the first
  set X : Form1 N (L * m) := ↑(ℜ A)
  set Y : Form1 N (L * m) := ↑(ℑ A)
  set P : Form1 N (L * m) := ↑(ℜ B)
  set Q : Form1 N (L * m) := ↑(ℑ B)
  set W : ℂ → Config N (L * m) := fun s ↦ (moveC 1 (X + s • Y)).gauge fun w ↦ (u w)⁻¹
  have hAI : X + Complex.I • Y = A := realPart_add_I_smul_imaginaryPart A
  have hBI : P + Complex.I • Q = B := realPart_add_I_smul_imaginaryPart B
  -- the open convex set `D` of the `s` at which the hypothesis of the lemma holds
  set D := {s : ℂ | blockNorm L c (X + s • Y) < a} ∩
    {s | blockNorm L c (P + s • Q) < unitRadius r L}
  have hDo : IsOpen D := (isOpen_setOf_blockNorm_add_smul_lt c X Y a).inter
    (isOpen_setOf_blockNorm_add_smul_lt c P Q _)
  have hD : IsPreconnected D := ((convex_setOf_blockNorm_add_smul_lt c X Y a).inter
    (convex_setOf_blockNorm_add_smul_lt c P Q _)).isPreconnected
  have hD0 : ((0 : ℝ) : ℂ) ∈ D := by
    simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.ofReal_zero, zero_smul, add_zero]
    exact ⟨(blockNorm_realPart_le c A).trans_lt (h.blockNorm_le.trans_lt hρ),
      (blockNorm_realPart_le c B).trans_lt hB⟩
  have hDI : Complex.I ∈ D := by
    simpa only [D, Set.mem_inter_iff, Set.mem_ofPred_eq, hAI, hBI] using
      ⟨h.blockNorm_le.trans_lt hρ, hB⟩
  have hW : ∀ s ∈ D, IsNearTrivialWith L G (W s) c a u (X + s • Y) := fun s hs ↦
    isNearTrivialWith_gauge_moveC_one h.mem h.apply_minus hs.1.le
  -- `s ↦ F(V(s); P + s Q)(c)` is holomorphic on `D`, with values in `𝔤` at real `s`
  have hline : ∀ (X' Y' : Form1 N (L * m)) (s : ℂ), AnalyticAt ℂ (fun s : ℂ ↦ X' + s • Y') s :=
    fun _ _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hf : AnalyticOnNhd ℂ (fun s ↦ unitAvgLog r L (W s) (P + s • Q) c.1 c.2) D := fun s hs ↦
    analyticAt_unitAvgLog_apply_comp hL hr.lt_one.le
      (analyticAt_gauge_moveC_one_apply (hline X Y s) _) (hline P Q s)
      ((hW s hs).avgLoopsLtAt hr hL hm ha) ((hW s hs).avgLoopsLtAt_moveC hr hL hm ha hs.2)
      (((hW s hs).norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm le_rfl hs.2).trans_lt
        (by norm_num))
  have hreal : ∀ᶠ t : ℝ in 𝓝 0,
      unitAvgLog r L (W t) (P + (t : ℂ) • Q) c.1 c.2 ∈ lieCSubmodule hG := by
    filter_upwards [(hDo.preimage Complex.continuous_ofReal).mem_nhds hD0] with t ht
    exact lie_subset_lieC ((hW t ht).unitAvgLog_apply_mem_lie hG hr hL hm le_rfl
      (Form1.ValuedIn.realPart_add_smul_imaginaryPart hG hA t)
      (Form1.ValuedIn.realPart_add_smul_imaginaryPart hG hBg t) ht.2)
  -- at `s = i` it is `F(V; B)(c)`
  have e : unitAvgLog r L (W Complex.I) (P + Complex.I • Q) c.1 c.2 ∈ G.lieC :=
    hf.mapsTo_of_eventually_ofReal_mem hD hD0 hG.isClosed_lieC hreal hDI
  rwa [hBI, ← unitAvgLog_congr_config hL hm fun σ w hw hw' ↦ by
    simpa only [W, hAI] using h.apply_eq_gauge_moveC_one hw hw'] at e

/-- **`D F(0)(c) B ∈ 𝔤^c`** (Core, `lem:unit-average-bond`(i), on `𝔤^c`): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ < r_0/4`, for `A` and `B` with values in `𝔤^c` on the
bonds of `B^1(c)`: the case `S = 𝔤^c` of `fderiv_unitAvgLog_apply_mem`, with
`IsNearTrivialWith.unitAvgLog_apply_mem_lieC`. -/
theorem IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ < unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC) :
    fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 B ∈ G.lieC :=
  fderiv_unitAvgLog_apply_mem (S := (lieCSubmodule hG).restrictScalars ℝ) hG.isClosed_lieC
    (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lieC hG hr hL hm hρ hA hB' hB'r) hB

/-- **`(Q̃ B)(c) ∈ 𝔤^c`** (Core, `lem:unit-average-bond`(i), on `𝔤^c`): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ < r_0/4`, for `A` and `B` with values in `𝔤^c` on the
bonds of `B^1(c)`: the case `S = 𝔤^c` of `unitQ_apply_mem`, with
`IsNearTrivialWith.unitAvgLog_apply_mem_lieC`. -/
theorem IsNearTrivialWith.unitQ_apply_mem_lieC (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ < unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hB : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC) :
    unitQ r L V B c.1 c.2 ∈ G.lieC :=
  unitQ_apply_mem (S := (lieCSubmodule hG).restrictScalars ℝ) hG.isClosed_lieC
    (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lieC hG hr hL hm hρ hA hB' hB'r) hB

/-- **`C̃(B)(c) ∈ 𝔤^c`** (Core, `lem:unit-average-bond`(ii), on `𝔤^c`): under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ < r_0/4`, for `A` and `B` with values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c < r_0`: the case `S = 𝔤^c` of `unitC_apply_mem`, with
`IsNearTrivialWith.unitAvgLog_apply_mem_lieC`. -/
theorem IsNearTrivialWith.unitC_apply_mem_lieC (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ < unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lieC :=
  unitC_apply_mem (S := (lieCSubmodule hG).restrictScalars ℝ) hG.isClosed_lieC
    (unitRadius_pos hr.pos hL.pos)
    (fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lieC hG hr hL hm hρ hA hB' hB'r) hBg hB

/-- **`q_c` maps `𝔤^c` into itself** (Core, `lem:unit-average-bond`(i), on `𝔤^c`): under the
hypothesis of `lem:unit-average-bond` with `‖A‖_c ≤ ρ < r_0/4`, for `A` with values in `𝔤^c` on
the bonds of `B^1(c)`: the case `S = 𝔤^c` of `unitQc_mapsTo`, with
`IsNearTrivialWith.unitAvgLog_apply_mem_lieC`. -/
theorem IsNearTrivialWith.unitQc_mapsTo_lieC (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ < unitRadius r L / 4)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC) :
    Set.MapsTo (unitQc r L V c) G.lieC G.lieC :=
  unitQc_mapsTo (S := (lieCSubmodule hG).restrictScalars ℝ) hG.isClosed_lieC
    (unitRadius_pos hr.pos hL.pos)
    fun _ hB' hB'r ↦ h.unitAvgLog_apply_mem_lieC hG hr hL hm hρ hA hB' hB'r

end WilsonLoop

end CoreLean
