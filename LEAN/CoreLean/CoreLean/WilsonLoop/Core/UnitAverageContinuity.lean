module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.AverageHoloLogRel

/-!
# The maps of `def:unit-average` depend continuously on the configuration

The maps `Q̃`, `q_c`, `h` and `C` of `def:unit-average`, the map `Φ_c` and the fixed point `D̃` of
`lem:unit-average-bond`(iii), and the linearising transformation `B ↦ B - h D̃(B)` of
`prop:unit-linearising` are formed at a configuration `V` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  This file proves that they depend continuously on `V`
(and on the form), as the proof of `thm:fluctuation-coordinates`(iii) uses ("`Ψ` is continuous").

## Main statements

* `continuousAt_fderiv_unitAvgLog_apply`, `continuousAt_eval_comp_smul_unitQ`,
  `continuousAt_smul_unitQc`, `continuousAt_inverse_smul_unitQc`: `D_B F(0)(c)`, the component
  at `c` of `L Q̃`, `L q_c` and `(L q_c)⁻¹` are continuous in the configuration
  (`def:unit-average`).
* `continuousWithinAt_unitH_apply`, `continuousWithinAt_unitProj_apply`: `h D` and `C X` are
  continuous in the configuration and in `D`, `X`, along families of them.
* `continuousAt_unitFixedMap`: `Φ_c(z)` is continuous jointly in the configuration, the form and
  `z`.
* `continuousOn_unitD_apply`: `D̃(B)(c)` is continuous jointly in the configuration and the form,
  where the hypothesis of `lem:unit-average-bond` holds and `‖B‖_c ≤ a_7`.
* `continuousOn_unitLinearising`: the linearising transformation is continuous jointly in the
  configuration and the form, where the hypothesis of the lemma holds and `‖B‖_c ≤ a_7` at every
  bond `c` of the set.

## Implementation notes

* **Continuity from analyticity.**  The maps are analytic along the configurations `e^{ip} V₀`
  (`Core/BlockAverageAnalytic.lean`, `analyticAt_unitFixedMap_comp`), and near `V₀` every
  configuration is `e^{ip} V₀` with `p = (1/i) log(V V₀⁻¹)` continuous in `V`
  (`AverageHolo.continuousAt_comp_moveC_iff`, `AverageHoloLogRel.lean`); this gives continuity in
  the topology of the configurations with the hypotheses at `V₀` only.
* **The fixed point.**  `D̃(B)(c)` is the fixed point of `Φ_c`, which is a `1/2`-contraction of the
  ball of radius `a_7` at every configuration where the hypothesis of `lem:unit-average-bond`
  holds; it depends continuously on the parameters since `Φ_c(z)` does at the fixed point `z`
  (`continuousOn_of_isFixedPt_of_lipschitzOnWith`).  Joint continuity of `Φ_c` and compactness, as
  in upstream's `CoreLean.RetainedUnit.tendsto_fixed_of_unique`, are not needed.  The hypothesis of
  the lemma is asked at every configuration of the set, not only at the point.
* **Applied maps.**  `h` and `C` are stated applied (`continuousWithinAt_unitH_apply`,
  `continuousWithinAt_unitProj_apply`): `h D` reads `D` at the bonds of `cs` only, so that only
  these values of `D` need be continuous, which is the case of `D = D̃(B)`.
* Upstream proves the same continuities on the multiscale lattices
  (`CoreLean.RetainedUnit.continuousAt_unitLog`, `continuousAt_qinv`, `continuousWithinAt_Dt`,
  `RetainedFluctuationJacobian.lean`).

## References

* Core, `def:unit-average`, `lem:unit-average-bond`(i), (iii), `prop:unit-linearising`, the proof
  of `thm:fluctuation-coordinates`(iii).
-/

@[expose] public section

open Filter Topology Set Metric

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N}

/-! ### `Q̃`, `q_c`, `h` and `C` -/

/-- **`D_B F(0)(c)` is continuous in the configuration** (Core, `def:unit-average`(i)): where the
loops of `c` of `V₀` lie strictly inside the ball of radius `r ≤ 1`, `V ↦ D_B F_V(0)(c)` is
continuous at `V₀`, being analytic along `p ↦ e^{ip} V₀`
(`analyticAt_fderiv_unitAvgLog_apply_comp`). -/
theorem continuousAt_fderiv_unitAvgLog_apply (hL : Odd L) (hr : r ≤ 1) {V₀ : Config N (L * m)}
    {μ : Fin 4} {y : Site m} (hV₀ : V₀.AvgLoopsLtAt r L μ y) :
    ContinuousAt (fun V ↦ fderiv ℂ (fun B ↦ unitAvgLog r L V B μ y) 0) V₀ :=
  continuousAt_comp_moveC_iff.1
    (analyticAt_fderiv_unitAvgLog_apply_comp (V := fun p ↦ moveC V₀ p) (p₀ := 0) hL hr
      (fun σ w ↦ RelativeAverage.moveC_analyticAt V₀ 0 σ w)
      (by rwa [AverageHolo.moveC_zero])).continuousAt

/-- **The component at `c` of `L Q̃` is continuous in the configuration** (Core,
`def:unit-average`(i)), where the loops of `c` lie strictly inside the ball of radius `r ≤ 1`. -/
theorem continuousAt_eval_comp_smul_unitQ (hL : Odd L) (hr : r ≤ 1) {V₀ : Config N (L * m)}
    {c : Fin 4 × Site m} (hV₀ : V₀.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (fun V ↦ Form1.eval c ∘L ((L : ℂ) • unitQ r L V)) V₀ := by
  simp only [eval_comp_smul_unitQ hL.pos.ne']
  exact continuousAt_fderiv_unitAvgLog_apply hL hr hV₀

/-- **`L q_c` is continuous in the configuration** (Core, `def:unit-average`(ii)), where the loops
of `c` lie strictly inside the ball of radius `r ≤ 1`. -/
theorem continuousAt_smul_unitQc (hL : Odd L) (hr : r ≤ 1) {V₀ : Config N (L * m)}
    {c : Fin 4 × Site m} (hV₀ : V₀.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (fun V ↦ (L : ℂ) • unitQc r L V c) V₀ := by
  simp only [smul_unitQc_eq_fderiv_comp hL.pos.ne']
  exact (continuousAt_fderiv_unitAvgLog_apply hL hr hV₀).clm_comp continuousAt_const

/-- **`(L q_c)⁻¹` is continuous in the configuration** (Core, `lem:unit-average-bond`(i)): under
the hypothesis of `lem:unit-average-bond` at `V₀`, `L q_c` is invertible at `V₀`
(`isUnit_unitQc`), and inversion is continuous at the units. -/
theorem continuousAt_inverse_smul_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {V₀ : Config N (L * m)} {c : Fin 4 × Site m} {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V₀ c (unitNearRadius r L) u A) :
    ContinuousAt (fun V ↦ Ring.inverse ((L : ℂ) • unitQc r L V c)) V₀ := by
  obtain ⟨q, hq⟩ := isUnit_unitQc hr hL hm h unitNearRadius_le_two_mul
  have hi := NormedRing.inverse_continuousAt (R := Mat →L[ℂ] Mat) q
  rw [hq] at hi
  exact hi.comp_of_eq (continuousAt_smul_unitQc hL hr.lt_one.le
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos))) rfl

/-- **`h D` is continuous** in the configuration and `D`, where `D` is continuous at the bonds of
`cs` (Core, `def:unit-average`(ii)): `h` reads `D` at the bonds of `cs` only.  Stated within a set
`t` of parameters, for families `V(p)` and `D(p)`. -/
theorem continuousWithinAt_unitH_apply {P : Type*} [TopologicalSpace P] (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) {cs : Finset (Fin 4 × Site m)} {V : P → Config N (L * m)}
    {D : P → Form1 N m} {t : Set P} {p₀ : P} (hV : ContinuousWithinAt V t p₀)
    (hV₀ : ∀ c ∈ cs, ∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
      IsNearTrivialWith L G (V p₀) c (unitNearRadius r L) u A)
    (hD : ∀ c ∈ cs, ContinuousWithinAt (fun p ↦ D p c.1 c.2) t p₀) :
    ContinuousWithinAt (fun p ↦ unitH r L (V p) cs (D p)) t p₀ := by
  simp only [WilsonLoop.unitH_apply]
  refine tendsto_finsetSum _ fun c hc ↦ ?_
  obtain ⟨u, A, h⟩ := hV₀ c hc
  exact (Form1.single (unitCentralBond L c)).continuous.continuousAt.comp_continuousWithinAt
    (((continuousAt_inverse_smul_unitQc hr hL hm h).comp_continuousWithinAt hV).clm_apply (hD c hc))

/-- **`C X` is continuous** in the configuration and `X` (Core, `def:unit-average`(iii)): under the
hypothesis of `lem:unit-average-bond` at `V(p₀)` at every bond of `cs`.  `C X = X - h L Q̃ X`, and
`h` reads `L Q̃ X` at the bonds of `cs` only, where it is `D_B F(0)(c) X`.  Stated within a set `t`
of parameters, for families `V(p)` and `X(p)`. -/
theorem continuousWithinAt_unitProj_apply {P : Type*} [TopologicalSpace P]
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {V : P → Config N (L * m)} {X : P → Form1 N (L * m)} {t : Set P} {p₀ : P}
    (hV : ContinuousWithinAt V t p₀)
    (hV₀ : ∀ c ∈ cs, ∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
      IsNearTrivialWith L G (V p₀) c (unitNearRadius r L) u A)
    (hX : ContinuousWithinAt X t p₀) :
    ContinuousWithinAt (fun p ↦ unitProj r L (V p) cs (X p)) t p₀ := by
  simp only [unitProj_apply]
  refine hX.sub (continuousWithinAt_unitH_apply hr hL hm hV hV₀ fun c hc ↦ ?_)
  obtain ⟨u, A, h⟩ := hV₀ c hc
  have e : ∀ p, ((L : ℂ) • unitQ r L (V p) (X p)) c.1 c.2 =
      fderiv ℂ (fun B ↦ unitAvgLog r L (V p) B c.1 c.2) 0 (X p) := fun p ↦ by
    rw [← eval_comp_smul_unitQ hL.pos.ne']
    rfl
  simp only [e]
  exact ((continuousAt_fderiv_unitAvgLog_apply hL hr.lt_one.le
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos))).comp_continuousWithinAt
      hV).clm_apply hX

/-! ### `Φ_c` and `D̃` -/

/-- **`Φ_c` is continuous jointly in the configuration, the form and `z`** (Core, the proof of
`lem:unit-average-bond`(iii)): under the hypothesis of the lemma at `V₀`, for `‖B₀‖_c ≤ a_7` and
`‖z₀‖ ≤ a_7`, `(V, B, z) ↦ Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)`, formed with `V`, is continuous at
`(V₀, B₀, z₀)`: it is analytic along `(p, B, z) ↦ (e^{ip} V₀, B, z)`
(`analyticAt_unitFixedMap_comp`). -/
theorem continuousAt_unitFixedMap (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {V₀ : Config N (L * m)} {c : Fin 4 × Site m} {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V₀ c (unitNearRadius r L) u A) {B₀ : Form1 N (L * m)}
    (hB₀ : blockNorm L c B₀ ≤ unitFixedRadius r L) {z₀ : Mat} (hz₀ : ‖z₀‖ ≤ unitFixedRadius r L) :
    ContinuousAt (fun q : Config N (L * m) × Form1 N (L * m) × Mat ↦
      unitFixedMap r L q.1 c q.2.1 q.2.2) (V₀, B₀, z₀) := by
  refine continuousAt_comp_moveC_prod_iff.1 (AnalyticAt.continuousAt (𝕜 := ℂ) ?_)
  exact analyticAt_unitFixedMap_comp (V := fun q : Form1 N (L * m) × Form1 N (L * m) × Mat ↦
    moveC V₀ q.1) (B := fun q ↦ q.2.1) (z := fun q ↦ q.2.2) (p₀ := (0, B₀, z₀)) hr hL hm
    (fun σ w ↦ analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) analyticAt_fst σ w)
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
    (by rwa [moveC_zero]) hB₀ hz₀

/-- **`D̃` is continuous jointly in the configuration and the form** (Core,
`lem:unit-average-bond`(iii); the proof of `thm:fluctuation-coordinates`(iii)): `(V, B) ↦ D̃(B)(c)`,
formed with `V`, is continuous on the pairs where the hypothesis of the lemma holds at `V` and
`‖B‖_c ≤ a_7`.  There `D̃(B)(c)` is the fixed point of `Φ_c`, a `1/2`-contraction of the ball of
radius `a_7` (`lipschitzOnWith_unitFixedMap`), and `Φ_c(z)` is continuous in `(V, B)`
(`continuousAt_unitFixedMap`), so that the fixed point is
(`continuousOn_of_isFixedPt_of_lipschitzOnWith`). -/
theorem continuousOn_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (c : Fin 4 × Site m) :
    ContinuousOn (fun q : Config N (L * m) × Form1 N (L * m) ↦ unitD r L q.1 q.2 c.1 c.2)
      {q | (∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
        IsNearTrivialWith L G q.1 c (unitNearRadius r L) u A) ∧
          blockNorm L c q.2 ≤ unitFixedRadius r L} := by
  refine continuousOn_of_isFixedPt_of_lipschitzOnWith (K := 1 / 2)
    (Φ := fun q ↦ unitFixedMap r L q.1 c q.2) (s := closedBall 0 (unitFixedRadius r L))
    (by norm_num) ?_ ?_ ?_ ?_
  · rintro q ⟨⟨u, A, hq⟩, hB⟩
    have h := continuousAt_unitFixedMap hr hL hm hq hB (unitD_apply_spec_of_le hr hL hm hq hB).1
    exact (h.comp_of_eq (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const))
      rfl).continuousWithinAt
  · rintro q ⟨⟨u, A, hq⟩, hB⟩
    exact lipschitzOnWith_unitFixedMap hr hL hm hq hB
  · rintro q ⟨⟨u, A, hq⟩, hB⟩
    exact (unitD_apply_spec_of_le hr hL hm hq hB).2.symm
  · rintro q ⟨⟨u, A, hq⟩, hB⟩
    exact mem_closedBall_zero_iff.2 (unitD_apply_spec_of_le hr hL hm hq hB).1

/-! ### The linearising transformation -/

/-- **The linearising transformation is continuous jointly in the configuration and the form**
(Core, `prop:unit-linearising`; the proof of `thm:fluctuation-coordinates`(iii)):
`(V, B) ↦ B - h D̃(B)`, formed with `V`, is continuous on the pairs where the hypothesis of
`lem:unit-average-bond` holds at `V` and `‖B‖_c ≤ a_7` at every bond `c` of `cs`
(`continuousOn_unitD_apply`, `continuousWithinAt_unitH_apply`). -/
theorem continuousOn_unitLinearising (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (cs : Finset (Fin 4 × Site m)) :
    ContinuousOn (fun q : Config N (L * m) × Form1 N (L * m) ↦ unitLinearising r L q.1 cs q.2)
      {q | ∀ c ∈ cs, (∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
        IsNearTrivialWith L G q.1 c (unitNearRadius r L) u A) ∧
          blockNorm L c q.2 ≤ unitFixedRadius r L} := by
  intro q₀ hq₀
  refine continuousWithinAt_snd.sub (continuousWithinAt_unitH_apply hr hL hm continuousWithinAt_fst
    (fun c hc ↦ (hq₀ c hc).1) fun c hc ↦ ?_)
  exact (continuousOn_unitD_apply hr hL hm c q₀ (hq₀ c hc)).mono fun q hq ↦ hq c hc

end WilsonLoop

end CoreLean
