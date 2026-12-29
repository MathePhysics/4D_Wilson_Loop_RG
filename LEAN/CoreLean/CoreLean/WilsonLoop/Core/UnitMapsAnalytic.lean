module

public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The maps of the unit lattice and the gauge-fixing form are analytic in the configuration

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) builds the form of the unit lattice
(`def:unit-form`) from explicit maps of the average `V = V^{(n)} = M^n(𝐔)`: the linear part
`L Q̃` of `eq:unit-average`, the maps `h` and `C = 1 - h L Q̃` of `def:unit-average`(ii), (iii),
and the linear parts `B̃(y, x)` of the transports `V(y, x)` of `def:group-mean`, which make up the
gauge-fixing form `𝐆^{(2)}` (`eq:unit-gauge-fixing`).  It calls them holomorphic in the
configuration (`lem:unit-average-bond`(i), `lem:group-mean`), and the proof of
`thm:unit-lattice`(iii) and the Supplement (`S-prop:current-terms`(d): "the explicit one-step
objects `h_B`, `C̃^{(2)}`, `𝒫`, `𝐆^{(2)}`, which are fixed analytic functions of the `n(d, L)` bond
variables of `V^{(k)}`") use it.

This file proves it along analytic families of configurations, from the analyticity of the block
averages and of the transports (`Config.analyticAt_blockAverage_apply`,
`RelativeAverage.trans_analyticAt`), under conditions at the base point only, which hold at the
trivial configuration; and it reads it at the average `V^{(n)}` of a family of fine
configurations through `1`, real analytic along real families
(`Config.analyticAt_comp_of_forall_analyticAt`).

## Main statements

* `CoreLean.WilsonLoop.analyticAt_unitTransport_apply_comp`,
  `analyticAt_unitTransportLin_comp`: the transports `V(y, x)` and their linear parts `B̃(y, x)`
  are analytic where the transports are holomorphic means (`RelativeAverage.GoodAt`).
* `CoreLean.WilsonLoop.analyticAt_unitGaugeForm_comp`: so is `𝐆^{(2)}` at analytic arguments.
* `CoreLean.WilsonLoop.analyticAt_unitQ_comp`, `analyticAt_unitQ_apply_comp`,
  `analyticAt_unitH_comp`, `analyticAt_unitH_comp_of_apply`, `analyticAt_unitProj_comp`: `Q̃`, `h`
  and `C` at analytic arguments are analytic where the loops lie strictly inside the ball and the
  maps `L q_c` are invertible, at the bonds which they read.
* `CoreLean.WilsonLoop.analyticAt_unitC2Bilin_comp`: so is the polar form of `C̃^{(2)}`.
* `CoreLean.WilsonLoop.isUnit_smul_unitQc_one`: at the trivial configuration the maps `L q_c` are
  invertible.
* `CoreLean.WilsonLoop.analyticAt_unitConfig_apply_and_avgLoopsLtAt_and_isUnit_unitQc`: at the
  average `V^{(n)}` of a family through `1`, the hypotheses of the statements above hold.
* `CoreLean.WilsonLoop.analyticAt_unitProj_unitConfig`: there `C B` is real analytic in `𝐔`.
* `analyticAt_unitGaugeForm_unitProj_unitConfig` gives real analyticity of the gauge-fixing
  form on the projected inputs `C B`, `C B'`.
* `analyticAt_unitH_unitC2Bilin_unitConfig_complex` gives holomorphy of `h C̃^{(2)}(B, B')`
  for holomorphically varying inputs. Its real counterpart on arbitrary fixed inputs is
  `analyticAt_unitH_unitC2Bilin_unitConfig`.

## References

* Core, `def:unit-average`, `def:group-mean`, `lem:group-mean`, `def:unit-form`,
  `eq:unit-gauge-fixing`, `lem:unit-average-bond`(i).
* Supplement, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices MultiscaleAverages SequenceAverages AverageHolo RelativeAverage

section Complex

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {V : E → Config N (L * m)} {p₀ : E}

/-- **The transports `V(y, x)` are analytic in the configuration** (Core, `lem:group-mean`): along a
family of configurations with values analytic at `p₀`, at whose value at `p₀` the transports from
`L y` are holomorphic means (`RelativeAverage.GoodAt`), `p ↦ V(p)(y, x)` is analytic at `p₀`
(upstream's `RelativeAverage.trans_analyticAt`). -/
theorem analyticAt_unitTransport_apply_comp
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {y : Site m} (hg : GoodAt (V p₀) (scaleSite L y) (L / 2)) (x : blockPts L) :
    AnalyticAt ℂ (fun p ↦ ((unitTransport L (V p) y x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀ :=
  trans_analyticAt V hV _ _ x (hg.1 x) ((hg.2 x).trans (by norm_num))

/-- **The linear parts `B̃(y, x)` of the transports are analytic in the configuration** (Core,
`def:unit-form`(i), `lem:group-mean`): under the hypotheses of
`analyticAt_unitTransport_apply_comp`, `p ↦ B̃(y, x)` formed with `V(p)` is analytic at `p₀`.  It
is the partial derivative at `(p₀, 0)` of the analytic map
`(p, B) ↦ (1/i) log ((e^{iB} V(p))(y, x) V(p)(y, x)⁻¹)`
(`AnalyticAt.fderiv_curry_right_curry_left`). -/
theorem analyticAt_unitTransportLin_comp
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {y : Site m} (hg : GoodAt (V p₀) (scaleSite L y) (L / 2)) (x : blockPts L) :
    AnalyticAt ℂ (fun p ↦ unitTransportLin L (V p) y x) p₀ := by
  have hW : ∀ σ w, AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦
      ((moveC (V q.1) q.2 σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
        (p₀, 0) :=
    analyticAt_moveC_apply (fun σ w ↦ (hV σ w).comp_of_eq analyticAt_fst rfl) analyticAt_snd
  have h₁ : AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦
      ((unitTransport L (moveC (V q.1) q.2) y x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) (p₀, 0) :=
    analyticAt_unitTransport_apply_comp hW (by simpa only [moveC_zero] using hg) x
  have h₂ : AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦
      (((unitTransport L (V q.1) y x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) (p₀, 0) :=
    inv_analyticAt ((analyticAt_unitTransport_apply_comp hV hg x).comp_of_eq analyticAt_fst rfl)
  have hdom : ‖((unitTransport L (moveC (V p₀) 0) y x * (unitTransport L (V p₀) y x)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    simp [moveC_zero]
  have hF : AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦ (1 / Complex.I : ℂ) •
      LogM ((unitTransport L (moveC (V q.1) q.2) y x * (unitTransport L (V q.1) y x)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (p₀, 0) := by
    simp only [Units.val_mul] at hdom ⊢
    exact ((analyticOnNhd_LogM _ hdom).comp_of_eq (h₁.fun_mul h₂) rfl).fun_const_smul
  exact hF.fderiv_curry_right_curry_left

/-- **`𝐆^{(2)}` is analytic in the configuration** (Core, `eq:unit-gauge-fixing`): along a family
of configurations with values analytic at `p₀`, at whose value at `p₀` the transports from the
points `L y`, `y ∈ ys`, are holomorphic means, `p ↦ 𝐆^{(2)}(B(p), B'(p))` formed with `V(p)` is
analytic at `p₀` for analytic `B`, `B'` (`analyticAt_unitTransportLin_comp`). -/
theorem analyticAt_unitGaugeForm_comp
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {ys : Finset (Site m)} (hg : ∀ y ∈ ys, GoodAt (V p₀) (scaleSite L y) (L / 2))
    {B B' : E → Form1 N (L * m)} (hB : AnalyticAt ℂ B p₀) (hB' : AnalyticAt ℂ B' p₀) :
    AnalyticAt ℂ (fun p ↦ unitGaugeForm L (V p) ys (B p) (B' p)) p₀ := by
  simp only [unitGaugeForm_apply]
  refine Finset.analyticAt_fun_sum _ fun y hy ↦ Finset.analyticAt_fun_sum _ fun x _ ↦ ?_
  have hT := analyticAt_unitTransportLin_comp hV (hg y hy) x
  simp only [← ntrL_apply]
  exact (ntrL.analyticAt _).comp ((hT.clm_apply hB).fun_mul (hT.clm_apply hB'))

/-- **A value of `Q̃` is analytic in the configuration** (Core, `lem:unit-average-bond`(i)): along a
family of configurations with values analytic at `p₀`, at whose value at `p₀` the loops of the
bond `(μ, y)` lie strictly inside the ball of radius `r ≤ 1`, `p ↦ Q̃(B(p))(μ, y)` formed with
`V(p)` is analytic at `p₀` for analytic `B`, for odd `L`
(`analyticAt_fderiv_unitAvgLog_apply_comp`). -/
theorem analyticAt_unitQ_apply_comp [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {μ : Fin 4} {y : Site m} (hV₀ : (V p₀).AvgLoopsLtAt r L μ y) {B : E → Form1 N (L * m)}
    (hB : AnalyticAt ℂ B p₀) :
    AnalyticAt ℂ (fun p ↦ unitQ r L (V p) (B p) μ y) p₀ := by
  simp only [unitQ_apply]
  exact ((analyticAt_fderiv_unitAvgLog_apply_comp hL hr hV hV₀).clm_apply hB).fun_const_smul

/-- **`Q̃` is analytic in the configuration** (Core, `lem:unit-average-bond`(i)): along a family of
configurations with values analytic at `p₀`, at whose value at `p₀` the loops of every bond lie
strictly inside the ball of radius `r ≤ 1`, `p ↦ Q̃(B(p))` formed with `V(p)` is analytic at `p₀`
for analytic `B`, for odd `L` (`analyticAt_unitQ_apply_comp`). -/
theorem analyticAt_unitQ_comp [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    (hV₀ : ∀ μ y, (V p₀).AvgLoopsLtAt r L μ y) {B : E → Form1 N (L * m)}
    (hB : AnalyticAt ℂ B p₀) :
    AnalyticAt ℂ (fun p ↦ unitQ r L (V p) (B p)) p₀ :=
  analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun y ↦
    analyticAt_unitQ_apply_comp hL hr hV (hV₀ μ y) hB

/-- **`h` is analytic in the configuration**, from the values of its argument at the bonds of `cs`
(Core, `def:unit-average`(ii), `lem:unit-average-bond`(i)): along a family of configurations with
values analytic at `p₀`, at whose value at `p₀` the loops of the bonds `c ∈ cs` lie strictly inside
the ball of radius `r ≤ 1` and the maps `L q_c` are invertible, `p ↦ h(μ(p))` formed with `V(p)` is
analytic at `p₀` if the values `μ(p)(c)`, `c ∈ cs`, are, for odd `L`: `h` reads `μ` at the bonds of
`cs` only, and the inverses of an analytic family of invertible maps are analytic
(`analyticAt_inverse`, `analyticAt_smul_unitQc_comp`). -/
theorem analyticAt_unitH_comp_of_apply [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {cs : Finset (Fin 4 × Site m)} (hV₀ : ∀ c ∈ cs, (V p₀).AvgLoopsLtAt r L c.1 c.2)
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L (V p₀) c)) {μ : E → Form1 N m}
    (hμ : ∀ c ∈ cs, AnalyticAt ℂ (fun p ↦ μ p c.1 c.2) p₀) :
    AnalyticAt ℂ (fun p ↦ unitH r L (V p) cs (μ p)) p₀ := by
  simp only [unitH_apply]
  refine Finset.analyticAt_fun_sum _ fun c hc ↦ ?_
  obtain ⟨u, hu⟩ := hq c hc
  have hi := analyticAt_inverse (𝕜 := ℂ) u
  rw [hu] at hi
  have hinv := hi.comp_of_eq (analyticAt_smul_unitQc_comp hL hr hV (hV₀ c hc)) rfl
  exact ((Form1.single (unitCentralBond L c)).analyticAt _).comp (hinv.clm_apply (hμ c hc))

/-- **`h` is analytic in the configuration** (Core, `def:unit-average`(ii),
`lem:unit-average-bond`(i)): along a family of configurations with values analytic at `p₀`, at
whose value at `p₀` the loops of the bonds `c ∈ cs` lie strictly inside the ball of radius `r ≤ 1`
and the maps `L q_c` are invertible, `p ↦ h(μ(p))` formed with `V(p)` is analytic at `p₀` for
analytic `μ`, for odd `L` (`analyticAt_unitH_comp_of_apply`). -/
theorem analyticAt_unitH_comp [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {cs : Finset (Fin 4 × Site m)} (hV₀ : ∀ c ∈ cs, (V p₀).AvgLoopsLtAt r L c.1 c.2)
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L (V p₀) c)) {μ : E → Form1 N m}
    (hμ : AnalyticAt ℂ μ p₀) :
    AnalyticAt ℂ (fun p ↦ unitH r L (V p) cs (μ p)) p₀ :=
  analyticAt_unitH_comp_of_apply hL hr hV hV₀ hq fun c _ ↦ hμ.form1_apply c.1 c.2

/-- **`C = 1 - h L Q̃` is analytic in the configuration** (Core, `def:unit-average`(iii)): along a
family of configurations with values analytic at `p₀`, at whose value at `p₀` the loops of the
bonds `c ∈ cs` lie strictly inside the ball of radius `r ≤ 1` and the maps `L q_c` are invertible,
`p ↦ C(B(p))` formed with `V(p)` is analytic at `p₀` for analytic `B`, for odd `L`: `h` reads
`L Q̃ B` at the bonds of `cs` only (`analyticAt_unitH_comp_of_apply`,
`analyticAt_unitQ_apply_comp`). -/
theorem analyticAt_unitProj_comp [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    {cs : Finset (Fin 4 × Site m)} (hV₀ : ∀ c ∈ cs, (V p₀).AvgLoopsLtAt r L c.1 c.2)
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L (V p₀) c)) {B : E → Form1 N (L * m)}
    (hB : AnalyticAt ℂ B p₀) :
    AnalyticAt ℂ (fun p ↦ unitProj r L (V p) cs (B p)) p₀ := by
  simp only [unitProj_apply]
  exact hB.sub (analyticAt_unitH_comp_of_apply hL hr hV hV₀ hq fun c hc ↦
    (analyticAt_unitQ_apply_comp hL hr hV (hV₀ c hc) hB).fun_const_smul (c := (L : ℂ)))

/-- **`C̃^{(2)}` is analytic in the configuration** (Core, `lem:unit-average-bond`(i): the
holomorphy of `C̃`): along a family of configurations with values analytic at `p₀`, at whose value
at `p₀` the loops of every bond lie strictly inside the ball of radius `r ≤ 1`, the polar form
`p ↦ C̃^{(2)}(B(p), B'(p))` formed with `V(p)` is analytic at `p₀` for analytic `B`, `B'`, for odd
`L`.  It is a second partial derivative at `B = 0` of the jointly analytic map
`(p, B) ↦ C̃(B)` formed with `V(p)` (`analyticAt_unitC_apply_comp`,
`AnalyticAt.fderiv_curry_right`, `AnalyticAt.fderiv_curry_right_curry_left`). -/
theorem analyticAt_unitC2Bilin_comp [NeZero m] (hL : Odd L) (hr : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀)
    (hV₀ : ∀ μ y, (V p₀).AvgLoopsLtAt r L μ y) {B B' : E → Form1 N (L * m)}
    (hB : AnalyticAt ℂ B p₀) (hB' : AnalyticAt ℂ B' p₀) :
    AnalyticAt ℂ (fun p ↦ unitC2Bilin r L (V p) (B p) (B' p)) p₀ := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun y ↦ ?_
  have hf : AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦ unitC r L (V q.1) q.2 μ y) (p₀, 0) :=
    analyticAt_unitC_apply_comp hL hr (fun σ w ↦ (hV σ w).comp_of_eq analyticAt_fst rfl)
      analyticAt_snd (hV₀ μ y) (by rw [moveC_zero]; exact hV₀ μ y) (by simp [moveC_zero])
  have h₂ : AnalyticAt ℂ (fun p ↦ fderiv ℂ (fderiv ℂ fun B ↦ unitC r L (V p) B μ y) 0) p₀ :=
    hf.fderiv_curry_right.fderiv_curry_right_curry_left
  simp only [unitC2Bilin_apply]
  exact ((h₂.clm_apply hB).clm_apply hB').fun_const_smul

end Complex

/-! ### At the average of a family of fine configurations through `1` -/

section UnitConfig

variable {S : SeqDom} {r : ℝ} {n : ℕ} {L m : ℕ} [NeZero (L * m)]
  {e : nn (hS S) S.mT S.k n = L * m}

/-- **At the trivial configuration the maps `L q_c = L⁻³` are invertible** (`unitQc_one`), for odd
`L`, `2 ≤ m` and `r > 0`. -/
theorem isUnit_smul_unitQc_one (hL : Odd L) (hm : 2 ≤ m) (hr : 0 < r)
    (c : Fin 4 × Site m) : IsUnit ((L : ℂ) • unitQc r L (1 : Config N (L * m)) c) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  rw [unitQc_one hr hL hm c, smul_smul, ← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.2 (mul_ne_zero hL0 (inv_ne_zero (pow_ne_zero 4 hL0)))).map _

/-- **At the average `V^{(n)}` of a family through `1`, the hypotheses of the analyticity of the
maps of the unit lattice hold** (Core, `def:unit-average`(iii), `lem:unit-average-bond`(i)): along
a family of configurations `𝐔(p)` with values analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L`,
`2 ≤ m` and `0 < r ≤ 1`, the values of `V^{(n)}(𝐔(p))` are analytic at `p₀`
(`analyticAt_unitConfig_apply`), and at `p₀`, where the average is trivial (`unitConfig_one`), the
loops are trivial (`Config.avgLoopsLtAt_one`) and `L q_c = L⁻³` is invertible
(`isUnit_smul_unitQc_one`). -/
theorem analyticAt_unitConfig_apply_and_avgLoopsLtAt_and_isUnit_unitQc (hL : Odd L) (hm : 2 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) :
    (∀ σ w, AnalyticAt ℂ (fun p ↦ ((unitConfig S r (U p) n e σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) ∧
    (∀ μ y, (unitConfig S r (U p₀) n e).AvgLoopsLtAt r L μ y) ∧
    ∀ c, IsUnit ((L : ℂ) • unitQc r L (unitConfig S r (U p₀) n e) c) := by
  have h₀ : unitConfig S r (U p₀) n e = 1 := by rw [h1, unitConfig_one hn]
  refine ⟨analyticAt_unitConfig_apply (e := e) hr hr₁ hn hU h1, fun μ y ↦ ?_, fun c ↦ ?_⟩
  · rw [h₀]
    exact Config.avgLoopsLtAt_one hr
  · rw [h₀]
    exact isUnit_smul_unitQc_one hL hm hr c

/-- **At the average `V^{(n)}` of a family through `1`, `C B` is holomorphic** (Core,
`def:unit-average`(iii), `lem:unit-average-bond`(i)): along a family of configurations `𝐔(p)` with
values analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L`, `2 ≤ m` and `0 < r ≤ 1`
(`analyticAt_unitProj_comp`). -/
theorem analyticAt_unitProj_unitConfig_complex (hL : Odd L) (hm : 2 ≤ m) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (cs : Finset (Fin 4 × Site m))
    (B : Form1 N (L * m)) :
    AnalyticAt ℂ (fun p ↦ unitProj r L (unitConfig S r (U p) n e) cs B) p₀ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hV, hloops, hq⟩ := analyticAt_unitConfig_apply_and_avgLoopsLtAt_and_isUnit_unitQc
    (e := e) hL hm hr hr₁ hn hU h1
  exact analyticAt_unitProj_comp hL hr₁ hV (fun c _ ↦ hloops c.1 c.2) (fun c _ ↦ hq c)
    analyticAt_const

/-- **At the average `V^{(n)}` of a real family through `1`, `C B` is real analytic** (Core,
`def:unit-average`(iii); Supplement `S-prop:current-terms`(d)), for odd `L`, `2 ≤ m` and
`0 < r ≤ 1` (`analyticAt_unitProj_unitConfig_complex`,
`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_unitProj_unitConfig (hL : Odd L) (hm : 2 ≤ m) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (cs : Finset (Fin 4 × Site m))
    (B : Form1 N (L * m)) :
    AnalyticAt ℝ (fun p ↦ unitProj r L (unitConfig S r (U p) n e) cs B) p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (U := U)
    (F := fun V ↦ unitProj r L (unitConfig S r V n e) cs B)
    (fun _ _ hV hV₀ ↦ analyticAt_unitProj_unitConfig_complex hL hm hr hr₁ hn hV (hV₀.trans h1)
      cs B) hU

/-- **At the average `V^{(n)}` of a family through `1`, `𝐆^{(2)}` is holomorphic** (Core,
`eq:unit-gauge-fixing`, `lem:unit-average-bond`(i), `lem:group-mean`): along a family of
configurations `𝐔(p)` with values analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L`, `2 ≤ m` and
`0 < r ≤ 1`, the value `𝐆^{(2)}(B(p), B'(p))` of `𝐆^{(2)}` at `V^{(n)}(𝐔(p))` is analytic at `p₀`
for analytic families of forms `B`, `B'`.  At `p₀` the average is trivial (`unitConfig_one`), where
the transports are holomorphic means (`RelativeAverage.goodAt_oneC`,
`analyticAt_unitGaugeForm_comp`). -/
theorem analyticAt_unitGaugeForm_unitConfig_complex (hL : Odd L) (hm : 2 ≤ m) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (ys : Finset (Site m))
    {B B' : E → Form1 N (L * m)} (hB : AnalyticAt ℂ B p₀) (hB' : AnalyticAt ℂ B' p₀) :
    AnalyticAt ℂ (fun p ↦ unitGaugeForm L (unitConfig S r (U p) n e) ys (B p) (B' p)) p₀ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hV, -, -⟩ := analyticAt_unitConfig_apply_and_avgLoopsLtAt_and_isUnit_unitQc
    (e := e) hL hm hr hr₁ hn hU h1
  refine analyticAt_unitGaugeForm_comp hV (fun y _ ↦ ?_) hB hB'
  rw [h1, unitConfig_one hn]
  exact goodAt_oneC _ _

/-- **At the average `V^{(n)}` of a real family through `1`, `𝐆^{(2)}` is real analytic** (Core,
`eq:unit-gauge-fixing`, `lem:unit-average-bond`(i), `lem:group-mean`): along a family of fine
configurations over a real normed space, with values real analytic at `p₀` and `𝐔(p₀) = 1`, for
odd `L`, `2 ≤ m` and `0 < r ≤ 1`, the value of `𝐆^{(2)}` at `V^{(n)}(𝐔(p))` on fixed forms `B`,
`B'` is real analytic at `p₀` (`analyticAt_unitGaugeForm_unitConfig_complex`,
`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_unitGaugeForm_unitConfig (hL : Odd L) (hm : 2 ≤ m) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (ys : Finset (Site m))
    (B B' : Form1 N (L * m)) :
    AnalyticAt ℝ (fun p ↦ unitGaugeForm L (unitConfig S r (U p) n e) ys B B') p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (U := U)
    (F := fun V ↦ unitGaugeForm L (unitConfig S r V n e) ys B B')
    (fun _ _ hV hV₀ ↦ analyticAt_unitGaugeForm_unitConfig_complex hL hm hr hr₁ hn hV
      (hV₀.trans h1) ys analyticAt_const analyticAt_const) hU

/-- **At the average `V^{(n)}` of a family through `1`, `𝐆^{(2)}(C B, C B')` is holomorphic**
(Core, `def:unit-form`, `lem:unit-average-bond`(i), `lem:group-mean`): along a family of
configurations `𝐔(p)` with values analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L`, `2 ≤ m` and
`0 < r ≤ 1`, the value of `𝐆^{(2)}` at `V^{(n)}(𝐔(p))` on `C B`, `C B'` is analytic at `p₀`, for
fixed forms `B`, `B'` (`analyticAt_unitGaugeForm_unitConfig_complex`,
`analyticAt_unitProj_unitConfig_complex`). -/
theorem analyticAt_unitGaugeForm_unitProj_unitConfig_complex (hL : Odd L) (hm : 2 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (ys : Finset (Site m))
    (cs : Finset (Fin 4 × Site m)) (B B' : Form1 N (L * m)) :
    AnalyticAt ℂ (fun p ↦ unitGaugeForm L (unitConfig S r (U p) n e) ys
      (unitProj r L (unitConfig S r (U p) n e) cs B)
      (unitProj r L (unitConfig S r (U p) n e) cs B')) p₀ :=
  analyticAt_unitGaugeForm_unitConfig_complex hL hm hr hr₁ hn hU h1 ys
    (analyticAt_unitProj_unitConfig_complex hL hm hr hr₁ hn hU h1 cs B)
    (analyticAt_unitProj_unitConfig_complex hL hm hr hr₁ hn hU h1 cs B')

/-- **At the average `V^{(n)}` of a real family through `1`, `𝐆^{(2)}(C B, C B')` is real
analytic** (Core, `def:unit-form`, `lem:unit-average-bond`(i), `lem:group-mean`; Supplement
`S-prop:current-terms`(d): `𝐆^{(2)}` and `𝒫` are "fixed analytic functions of the bond variables
of `V^{(k)}`"): along a family of fine configurations over a real normed space, with values real
analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L`, `2 ≤ m` and `0 < r ≤ 1`, the value of `𝐆^{(2)}` at
`V^{(n)}(𝐔(p))` on `C B`, `C B'` is real analytic at `p₀`
(`analyticAt_unitGaugeForm_unitProj_unitConfig_complex`,
`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_unitGaugeForm_unitProj_unitConfig (hL : Odd L) (hm : 2 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (ys : Finset (Site m))
    (cs : Finset (Fin 4 × Site m)) (B B' : Form1 N (L * m)) :
    AnalyticAt ℝ (fun p ↦ unitGaugeForm L (unitConfig S r (U p) n e) ys
      (unitProj r L (unitConfig S r (U p) n e) cs B)
      (unitProj r L (unitConfig S r (U p) n e) cs B')) p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (U := U) (F := fun V ↦
    unitGaugeForm L (unitConfig S r V n e) ys (unitProj r L (unitConfig S r V n e) cs B)
      (unitProj r L (unitConfig S r V n e) cs B'))
    (fun _ _ hV hV₀ ↦ analyticAt_unitGaugeForm_unitProj_unitConfig_complex hL hm hr hr₁ hn hV
      (hV₀.trans h1) ys cs B B') hU

/-- **The quadratic remainder lifted to the central bonds is holomorphic** (Core
`def:unit-average`(i), (ii), `lem:unit-average-bond`(i)). At the average of a family through
`1`, both arguments of the polar form may vary holomorphically. -/
theorem analyticAt_unitH_unitC2Bilin_unitConfig_complex (hL : Odd L)
    (hm : 2 ≤ m) (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (cs : Finset (Fin 4 × Site m))
    {B B' : E → Form1 N (L * m)} (hB : AnalyticAt ℂ B p₀) (hB' : AnalyticAt ℂ B' p₀) :
    AnalyticAt ℂ (fun p ↦ unitH r L (unitConfig S r (U p) n e) cs
      (unitC2Bilin r L (unitConfig S r (U p) n e) (B p) (B' p))) p₀ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hV, hloops, hq⟩ := analyticAt_unitConfig_apply_and_avgLoopsLtAt_and_isUnit_unitQc
    (e := e) hL hm hr hr₁ hn hU h1
  exact analyticAt_unitH_comp hL hr₁ hV (fun c _ ↦ hloops c.1 c.2) (fun c _ ↦ hq c)
    (analyticAt_unitC2Bilin_comp hL hr₁ hV hloops hB hB')

/-- **Real analyticity of `h C̃^{(2)}(B, B')` on arbitrary forms** (Core `eq:unit-form`,
`lem:unit-average-bond`(i)). Restrict the holomorphic dependence on the fine configuration
to a real analytic family through `1`. -/
theorem analyticAt_unitH_unitC2Bilin_unitConfig (hL : Odd L) (hm : 2 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1) (cs : Finset (Fin 4 × Site m))
    (B B' : Form1 N (L * m)) :
    AnalyticAt ℝ (fun p ↦ unitH r L (unitConfig S r (U p) n e) cs
      (unitC2Bilin r L (unitConfig S r (U p) n e) B B')) p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (U := U) (F := fun V ↦
    unitH r L (unitConfig S r V n e) cs (unitC2Bilin r L (unitConfig S r V n e) B B'))
    (fun _ _ hV hV₀ ↦ analyticAt_unitH_unitC2Bilin_unitConfig_complex hL hm hr hr₁ hn hV
      (hV₀.trans h1) cs analyticAt_const analyticAt_const) hU

end UnitConfig

end WilsonLoop

end CoreLean
