module

public import CoreLean.SS6c
public import CoreLean.RelativeAverageG
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import CoreLean.WilsonLoop.Core.HessianContinuous
public import CoreLean.WilsonLoop.Core.HolomorphicOnPairs
public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The chart of the pairs at a representative — holomorphy in the forms is holomorphy on pairs

The terms of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are shown holomorphic in the
forms `A'` of the representatives `𝐔 = e^{i a₀ A'} U` of the pairs at a fixed real part `U`
(`lem:pair-terms`(i), `lem:determinant-polymers`(ii)), and are asked to be holomorphic on an open
subset of the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs (sec:terms,
`def:regular-terms`(i)).  The passage is the proof of `lem:pair-terms`(ii): "every configuration
near `e^{i a₀ A'_0} U` in the complex manifold of the configurations on the bonds of `X` is
`e^{i a₀ A'} U` with `A'` near `A'_0`, the exponential being a local biholomorphism at the small
matrices (`lem:logarithm`)"; and the pairs `e^{i a₀ A'} U` with `A'` near `A'_0` satisfy the
conditions of `def:pair-space` with slightly larger constants, "all the conditions being bounds of
continuous functions".  This file proves both steps.

## Main definitions

* `CoreLean.WilsonLoop.PairOn.ofRep a U A J`: the pair `(e^{i a A} U, J)` on the bonds of `X`.
* `CoreLean.WilsonLoop.configChart hG a U A₀`: the chart `𝐘 ↦ (i a)⁻¹ π log(𝐘 U⁻¹)` of the
  configurations near `e^{i a A₀} U`, with values in the forms with values in `𝔤^c` on the bonds
  of `X` (`π` the projection onto `𝔤^c`, `piProj`), and `A₀` on the other bonds.
* `CoreLean.WilsonLoop.pairCoordsEquivAmbient hX`: the ambient coordinates of upstream's pairs on
  `X'` are those of the pairs on the bonds of `X` (`pairOnEquiv`).

## Main statements

* `CoreLean.WilsonLoop.exists_differentiableOn_eq_of_ofRep`: **a function of the pairs which is
  holomorphic in `(A, J)` near `(A₀, J₀)`, on the forms with values in `𝔤^c`, is near the pair
  `(e^{i a A₀} U, J₀)` the restriction to the manifold of the pairs of a holomorphic function of
  the ambient coordinates**: the function composed with the chart.  On the manifold the chart
  inverts `A ↦ e^{i a A} U` (`GaugeGroup.eventually_logM_mem_lieC_nhds_exp`).
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.eventually_mem_repForms`: the forms with values in
  `𝔤^c` near the form of a representative are forms of representatives with the same real part
  and any larger constants.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.exists_differentiableOn_eq`: the two together: a
  function of the pairs holomorphic in the forms of the representatives with larger constants is,
  near a representative, the restriction to the manifold of a holomorphic function of the ambient
  coordinates.
* `CoreLean.WilsonLoop.holomorphicOnPairs_of_forall_exists_differentiableOn_toAmbient`: the local
  criterion for upstream's `HolomorphicOnPairs` in these coordinates.

## References

* Core, `lem:pair-terms`(ii) ("the holomorphy"), `lem:logarithm`, `def:group`(iii),
  `def:pair-space`, sec:terms.
-/

@[expose] public section

open Set Filter Topology Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The pair of a representative -/

/-- **The pair of a representative** `(e^{i a A} U, J)` on the bonds of `X`, for a real part `U`,
a form `A` and a second entry `J` (Core, `def:pair-space`, with `a = a₀`). -/
def PairOn.ofRep (a : ℂ) (U : SupportField G X) (A : Form1 N n) (J : bondsIn X → Mat) :
    PairOn N X :=
  ⟨fun b ↦ expU ((I * a) • A b.1.1 b.1.2) * (U b : GLN), J⟩

@[simp]
theorem PairOn.ofRep_U (a : ℂ) (U : SupportField G X) (A : Form1 N n) (J : bondsIn X → Mat)
    (b : bondsIn X) : (PairOn.ofRep a U A J).U b = expU ((I * a) • A b.1.1 b.1.2) * (U b : GLN) :=
  rfl

@[simp]
theorem PairOn.ofRep_J (a : ℂ) (U : SupportField G X) (A : Form1 N n) (J : bondsIn X → Mat) :
    (PairOn.ofRep a U A J).J = J :=
  rfl

/-- The configuration of the pair of a representative is the moved real part on the bonds of
`X`. -/
theorem PairOn.eqOnBondsIn_toConfig_ofRep (a : ℂ) (U : SupportField G X) (A : Form1 N n)
    (J : bondsIn X → Mat) :
    EqOnBondsIn X (PairOn.ofRep a U A J).toConfig
      (AverageHolo.moveC (U.extend 1).toConfig (a • A)) := by
  rintro ⟨μ, x⟩ hb
  rw [PairOn.toConfig_of_mem _ hb, PairOn.ofRep_U, AverageHolo.moveC, GField.toConfig_apply,
    SupportField.extend_of_mem 1 U hb, Pi.smul_apply, Pi.smul_apply, smul_smul]

/-- A representative is the pair of its real part and its form. -/
theorem IsPairSpaceConfigRep.eq_ofRep {C : CubeSystem} {Br : ℝ} {j : ℕ} {X : Finset (Site C.size)}
    {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}
    (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') : q = PairOn.ofRep (C.spacing 0) U A' q.J :=
  PairOn.ext (funext h.eq) rfl

/-- **The configuration of a representative is the moved real part** on the bonds of `X`:
`𝐔 = e^{i a₀ A'} U` (`IsPairSpaceConfigRep.eq`) is `AverageHolo.moveC` of the real part continued
by `1`, with the form `a₀ A'`. -/
theorem IsPairSpaceConfigRep.eqOnBondsIn_moveC {C : CubeSystem} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') :
    EqOnBondsIn X q.toConfig
      (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) := by
  have := PairOn.eqOnBondsIn_toConfig_ofRep (C.spacing 0 : ℂ) U A' q.J
  rwa [← h.eq_ofRep] at this

/-- Off the bonds of `X` the configuration of a pair is `1`.

This belongs in `Core/PairSpace.lean`, next to `PairOn.toConfig_of_mem`; it is here to avoid
rebuilding the 78 modules downstream of that file. -/
theorem PairOn.toConfig_of_not_mem (q : PairOn N X) {b : Fin 4 × Site n} (hb : b ∉ bondsIn X) :
    q.toConfig b.1 b.2 = 1 :=
  dite_eq_right_iff.2 fun h ↦ (hb h).elim

/-- The entries of the configuration of the pair of a representative are holomorphic in the
form. -/
theorem PairOn.analyticAt_toConfig_ofRep (a : ℂ) (U : SupportField G X) (J : bondsIn X → Mat)
    (μ : Fin 4) (x : Site n) (A₀ : Form1 N n) :
    AnalyticAt ℂ (fun A : Form1 N n ↦ ((PairOn.ofRep a U A J).toConfig μ x : Mat)) A₀ := by
  by_cases hb : (μ, x) ∈ bondsIn X
  · have e : (fun A : Form1 N n ↦ ((PairOn.ofRep a U A J).toConfig μ x : Mat)) =
        fun A ↦ NormedSpace.exp ((I * a) • A μ x) * ((U ⟨(μ, x), hb⟩ : GLN) : Mat) :=
      funext fun A ↦ by
        rw [PairOn.toConfig_of_mem _ (b := (μ, x)) hb, PairOn.ofRep_U, Units.val_mul, expU_val]
    have hl : AnalyticAt ℂ (fun A : Form1 N n ↦ A μ x) A₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) μ)).analyticAt A₀
    rw [e]
    exact ((NormedSpace.exp_analytic _).comp (hl.const_smul (c := I * a))).mul analyticAt_const
  · have e : (fun A : Form1 N n ↦ ((PairOn.ofRep a U A J).toConfig μ x : Mat)) = fun _ ↦ 1 :=
      funext fun A ↦ by rw [PairOn.toConfig_of_not_mem _ (b := (μ, x)) hb, Units.val_one]
    rw [e]
    exact analyticAt_const

/-! ### The representatives near a representative -/

/-- **The forms near the form of a representative are forms of representatives with larger
constants** (Core, the proof of `lem:pair-terms`(ii): "the pairs `(e^{i a₀ A'} U, 𝐉)` with
`(A', 𝐉)` near `(A'_0, 𝐉_0)` satisfy the conditions with constants which exceed the given ones by
a factor as close to one as we please, all the conditions being bounds of continuous functions"):
for constants `α₀ < α₀'`, `α₁ < α₁'`, the forms `A` near the form `A₀` of a representative with
the real part `U`, with values in `𝔤^c` on the bonds of `X`, are forms of representatives with the
real part `U` and the constants `α₀'`, `α₁'`.  The conditions on `U` weaken as the constants grow
(`IsPairSpaceConfigRep.mono`), and those on `A` and on the plaquettes of `e^{i a₀ A} U` are strict
at `A₀` for the larger constants. -/
theorem IsPairSpaceConfigRep.eventually_mem_repForms [NeZero N] {C : CubeSystem} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ α₀' α₁' : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A₀ : Form1 N C.size} (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A₀) (hBr : 0 ≤ Br)
    (h₀ : α₀ < α₀') (h₁ : α₁ < α₁') :
    ∀ᶠ A in 𝓝 A₀, (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC) → A ∈ repForms C G Br j α₀' α₁' U := by
  have hm := h.mono hBr h₀.le h₁.le
  have hc : 0 < (C.spacing 0 / C.spacing j) ^ 2 := by
    have := C.spacing_pos 0
    have := C.spacing_pos j
    positivity
  -- (ii): the bounds of the form and of its covariant differences
  have hform : ∀ᶠ A in 𝓝 A₀, ∀ b ∈ bondsIn X, C.spacing j * ‖A b.1 b.2‖ < α₁' :=
    (eventually_all_finset _).2 fun b hb ↦
      (continuous_const.mul ((continuous_apply b.2).comp
        (continuous_apply b.1)).norm).continuousAt.eventually_lt continuousAt_const
        ((h.form_le b hb).trans_lt h₁)
  have hgrad : ∀ᶠ A in 𝓝 A₀, ∀ x μ ν, plaqCorners x μ ν ⊆ X →
      C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A ν) x‖ < α₁' := by
    refine eventually_all.2 fun x ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ ?_
    by_cases hp : plaqCorners x μ ν ⊆ X
    · have hcont : Continuous fun A : Form1 N C.size ↦
          C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A ν) x‖ :=
        continuous_const.mul
          (continuous_Dfw_apply _ continuous_const (continuous_apply ν) μ x).norm
      exact (hcont.continuousAt.eventually_lt continuousAt_const
        ((h.grad_le x μ ν hp).trans_lt h₁)).mono fun _ hA _ ↦ hA
    · exact Eventually.of_forall fun _ h ↦ (hp h).elim
  -- (iii): the plaquettes of the pair
  have hplaq : ∀ᶠ A in 𝓝 A₀, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs (((plaq (PairOn.ofRep (C.spacing 0) U A q.J).toConfig μ ν x : GLN) : Mat) -
        1) < α₀' * (C.spacing 0 / C.spacing j) ^ 2 := by
    refine eventually_all.2 fun y ↦ eventually_all.2 fun κ ↦ eventually_all.2 fun ρ ↦ ?_
    by_cases hp : κ ≠ ρ ∧ plaqCorners y κ ρ ⊆ X
    swap
    · exact Eventually.of_forall fun _ h₁ h₂ ↦ (hp ⟨h₁, h₂⟩).elim
    have hentry : ∀ μ x, AnalyticAt ℂ
        (fun A : Form1 N C.size ↦ ((PairOn.ofRep (C.spacing 0) U A q.J).toConfig μ x : Mat)) A₀ :=
      fun μ x ↦ PairOn.analyticAt_toConfig_ofRep _ U q.J μ x A₀
    have hcont : ContinuousAt (fun A : Form1 N C.size ↦ hs (((plaq (PairOn.ofRep (C.spacing 0) U
        A q.J).toConfig κ ρ y : GLN) : Mat) - 1)) A₀ :=
      continuous_hs.continuousAt.comp
        ((RetainedSmallField.plaq_family_analyticAt _ hentry κ ρ y).continuousAt.sub
          (continuousAt_const (y := (1 : Mat))))
    refine (hcont.eventually_lt continuousAt_const ?_).mono fun _ hA _ _ ↦ hA
    rw [← h.eq_ofRep]
    exact (h.plaq_pair_le y κ ρ hp.1 hp.2).trans_lt (mul_lt_mul_of_pos_right h₀ hc)
  filter_upwards [hform, hgrad, hplaq] with A hA hgA hpA hAg
  exact ⟨_, ⟨fun _ ↦ rfl, hm.plaq_le, hm.box, hAg, fun b hb ↦ (hA b hb).le,
    fun x μ ν hp ↦ (hgA x μ ν hp).le, fun x μ ν hμν hp ↦ (hpA x μ ν hμν hp).le⟩⟩

/-! ### The chart -/

section Chart

variable (hG : G.LieInput)

/-- **The chart of the configurations near `e^{i a A₀} U`** (Core, the proof of
`lem:pair-terms`(ii), `lem:logarithm`, `def:group`(iii)): `𝐘 ↦ (i a)⁻¹ π log(𝐘 U⁻¹)` on the bonds
of `X`, with the projection `π` onto `𝔤^c` (`piProj`), and `A₀` on the other bonds.  On the
configurations of `G^c` near `e^{i a A₀} U` it inverts `A ↦ e^{i a A} U`
(`PairOn.ofRep_configChart`); the projection makes it take its values in `𝔤^c` on the bonds of
`X` everywhere (`configChart_mem_lieC`). -/
def configChart (a : ℂ) (U : SupportField G X) (A₀ : Form1 N n) (Y : bondsIn X → Mat) :
    Form1 N n :=
  fun σ x ↦ if h : (σ, x) ∈ bondsIn X then
    (I * a)⁻¹ • piProj hG (LogM (Y ⟨(σ, x), h⟩ * (((U ⟨(σ, x), h⟩ : GLN)⁻¹ : GLN) : Mat)))
  else A₀ σ x

variable {hG}

theorem configChart_of_mem {a : ℂ} {U : SupportField G X} {A₀ : Form1 N n} {Y : bondsIn X → Mat}
    (b : bondsIn X) : configChart hG a U A₀ Y b.1.1 b.1.2 =
      (I * a)⁻¹ • piProj hG (LogM (Y b * (((U b : GLN)⁻¹ : GLN) : Mat))) :=
  dite_eq_left b.2

/-- The chart takes its values in `𝔤^c` on the bonds of `X`. -/
theorem configChart_mem_lieC (a : ℂ) (U : SupportField G X) (A₀ : Form1 N n)
    (Y : bondsIn X → Mat) (b : bondsIn X) : configChart hG a U A₀ Y b.1.1 b.1.2 ∈ G.lieC := by
  rw [configChart_of_mem]
  exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)

/-- The domain `‖𝐘 U⁻¹ - 1‖ < 1` of the chart, on every bond of `X`. -/
def configChartDomain (U : SupportField G X) : Set (bondsIn X → Mat) :=
  {Y | ∀ b, ‖Y b * (((U b : GLN)⁻¹ : GLN) : Mat) - 1‖ < 1}

theorem isOpen_configChartDomain (U : SupportField G X) : IsOpen (configChartDomain U) := by
  rw [configChartDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_lt
    (((continuous_apply b).mul continuous_const).sub continuous_const).norm continuous_const

/-- **The chart at the centre** (`lem:chart`(iv), `log e^Z = Z` for `‖Z‖ < log 2`): for `A₀` with
values in `𝔤^c` on the bonds of `X` and `‖a A₀‖ < log 2` there, the chart maps the configuration
`e^{i a A₀} U` to `A₀`. -/
theorem configChart_ofRep {a : ℂ} (ha : a ≠ 0) (U : SupportField G X) {A₀ : Form1 N n}
    (hA₀ : ∀ b ∈ bondsIn X, A₀ b.1 b.2 ∈ G.lieC)
    (hA₀' : ∀ b ∈ bondsIn X, ‖a • A₀ b.1 b.2‖ < Real.log 2) (J : bondsIn X → Mat) :
    configChart hG a U A₀ (PairOn.ofRep a U A₀ J).toAmbient.1 = A₀ := by
  funext σ x
  by_cases h : (σ, x) ∈ bondsIn X
  · rw [configChart_of_mem ⟨(σ, x), h⟩, PairOn.toAmbient_fst, PairOn.ofRep_U, Units.val_mul,
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, expU_val, mul_smul,
      LogM_exp (by rw [norm_smul, norm_I, one_mul]; exact hA₀' _ h),
      RelativeAverage.piProj_self hG
        ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (hA₀ _ h))),
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero I_ne_zero ha), one_smul]
  · simp [configChart, h]

/-- **The chart inverts the representatives on the manifold** (`lem:logarithm`): at a
configuration `𝐘` in the domain of the chart with `log(𝐘 U⁻¹) ∈ 𝔤^c` on every bond, the pair of
the representative of the chart of `𝐘` has the configuration `𝐘`. -/
theorem PairOn.ofRep_configChart {a : ℂ} (ha : a ≠ 0) {U : SupportField G X} (A₀ : Form1 N n)
    {p : PairOn N X} (hp : p.toAmbient.1 ∈ configChartDomain U)
    (hlog : ∀ b, LogM ((p.U b : Mat) * (((U b : GLN)⁻¹ : GLN) : Mat)) ∈ G.lieC) :
    PairOn.ofRep a U (configChart hG a U A₀ p.toAmbient.1) p.J = p := by
  refine PairOn.ext (funext fun b ↦ Units.ext ?_) rfl
  rw [PairOn.ofRep_U, configChart_of_mem, PairOn.toAmbient_fst,
    RelativeAverage.piProj_self hG (hlog b),
    smul_smul, mul_inv_cancel₀ (mul_ne_zero I_ne_zero ha), one_smul, Units.val_mul, expU_val,
    exp_LogM (W := (p.U b : Mat) * _) (hp b), mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

variable [NeZero N]

/-- **The chart is holomorphic on its domain** (`lem:chart`(iv): the logarithm series is
holomorphic on `‖W - 1‖ < 1`; `π` is linear). -/
theorem differentiableOn_configChart (a : ℂ) (U : SupportField G X) (A₀ : Form1 N n) :
    DifferentiableOn ℂ (configChart hG a U A₀) (configChartDomain U) := by
  refine differentiableOn_pi.2 fun σ ↦ differentiableOn_pi.2 fun x ↦ ?_
  by_cases h : (σ, x) ∈ bondsIn X
  · simp only [configChart, h, ↓reduceDIte]
    intro Y hY
    set K : Mat := (((U ⟨(σ, x), h⟩ : GLN)⁻¹ : GLN) : Mat)
    have h₁ : DifferentiableAt ℂ (fun Y : bondsIn X → Mat ↦ Y ⟨(σ, x), h⟩ * K) Y :=
      (differentiableAt_apply (𝕜 := ℂ) _ Y).mul_const K
    have hlog := (analyticOnNhd_LogM _ (hY ⟨(σ, x), h⟩)).differentiableAt
    exact (((RetainedSmallField.piProj_analyticAt hG _).differentiableAt.comp Y
      (hlog.comp Y h₁)).const_smul (I * a)⁻¹).differentiableWithinAt
  · simp only [configChart, h, ↓reduceDIte]
    exact differentiableOn_const _

/-! ### Holomorphy in the forms is holomorphy on the manifold of the pairs -/

/-- **A function of the pairs holomorphic in the representatives is holomorphic on the manifold
of the pairs near a representative** (Core, the proof of `lem:pair-terms`(ii), "the
holomorphy"): let `f` be a function of the pairs on the bonds of `X` such that
`(A, J) ↦ f(e^{i a A} U, J)` is holomorphic on a set `S` which contains the pairs `(A, J)` near
`(A₀, J₀)` with values in `𝔤^c` (`A` on the bonds of `X`).  Then near the pair
`(e^{i a A₀} U, J₀)`, `f` agrees on the manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` with a holomorphic function
of the ambient coordinates: `f` composed with the chart (`configChart`, and `π` on the second
entry).  Every configuration of `G^c` near `e^{i a A₀} U` is `e^{i a A} U` with `A` near `A₀`
(`GaugeGroup.eventually_logM_mem_lieC_nhds_exp`); this needs `G` compact and the exponent
`a A₀` small, `‖a A₀‖ ≤ 1/1024` on the bonds of `X`. -/
theorem exists_differentiableOn_eq_of_ofRep [CompactSpace G.carrier] {a : ℂ} (ha : a ≠ 0)
    {U : SupportField G X} {A₀ : Form1 N n} (hA₀ : ∀ b ∈ bondsIn X, A₀ b.1 b.2 ∈ G.lieC)
    (hA₀' : ∀ b ∈ bondsIn X, ‖a • A₀ b.1 b.2‖ ≤ 1 / 1024) {J₀ : bondsIn X → Mat}
    (hJ₀ : ∀ b, J₀ b ∈ G.lieC) {f : PairOn N X → ℂ} {S : Set (Form1 N n × (bondsIn X → Mat))}
    (hS : ∀ᶠ AJ in 𝓝 (A₀, J₀),
      (∀ b ∈ bondsIn X, AJ.1 b.1 b.2 ∈ G.lieC) → (∀ b, AJ.2 b ∈ G.lieC) → AJ ∈ S)
    (hf : DifferentiableOn ℂ (fun AJ ↦ f (PairOn.ofRep a U AJ.1 AJ.2)) S) :
    ∃ V ∈ 𝓝 (PairOn.ofRep a U A₀ J₀).toAmbient, ∃ F : PairOn.Ambient N X → ℂ,
      DifferentiableOn ℂ F V ∧
        ∀ p : PairOn N X, p.MemComplexified G → p.toAmbient ∈ V → f p = F p.toAmbient := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  set q₀ := PairOn.ofRep a U A₀ J₀
  -- the chart of the pairs: `configChart` on the configuration, `π` on the second entry
  let Ψ : PairOn.Ambient N X → Form1 N n × (bondsIn X → Mat) :=
    fun y ↦ (configChart hG a U A₀ y.1, fun b ↦ piProj hG (y.2 b))
  have hlog2 : ∀ b ∈ bondsIn X, ‖a • A₀ b.1 b.2‖ < Real.log 2 := fun b hb ↦
    (hA₀' b hb).trans_lt (by linarith [Real.log_two_gt_d9])
  -- the centre: the configuration `e^{i a A₀}` relative to `U`, inside the domain of the chart
  have hW₀ : ∀ b : bondsIn X, (q₀.U b : Mat) * (((U b : GLN)⁻¹ : GLN) : Mat) =
      NormedSpace.exp (I • (a • A₀ b.1.1 b.1.2)) := fun b ↦ by
    rw [PairOn.ofRep_U, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one, expU_val, mul_smul]
  have hdom : q₀.toAmbient.1 ∈ configChartDomain U := fun b ↦ by
    rw [PairOn.toAmbient_fst, hW₀]
    exact norm_exp_sub_one_lt_one (by rw [norm_smul, norm_I, one_mul]; exact hlog2 _ b.2)
  have hΨ₀ : Ψ q₀.toAmbient = (A₀, J₀) :=
    Prod.ext (configChart_ofRep ha U hA₀ hlog2 J₀)
      (funext fun b ↦ RelativeAverage.piProj_self hG (hJ₀ b))
  have hΨc : ContinuousAt Ψ q₀.toAmbient :=
    (((differentiableOn_configChart a U A₀).continuousOn.continuousAt
      ((isOpen_configChartDomain U).mem_nhds hdom)).comp continuous_fst.continuousAt).prodMk
      (continuous_pi fun b ↦ (continuous_piProj hG).comp
        ((continuous_apply b).comp continuous_snd)).continuousAt
  -- near the centre, the configurations of `G^c ⊔ G` relative to `U` have their logarithm in `𝔤^c`
  have hW : ∀ᶠ y in 𝓝 q₀.toAmbient, ∀ b : bondsIn X, ∀ V ∈ G.complexified ⊔ G.carrier,
      (V : Mat) = y.1 b * (((U b : GLN)⁻¹ : GLN) : Mat) →
        LogM (y.1 b * (((U b : GLN)⁻¹ : GLN) : Mat)) ∈ G.lieC := by
    refine eventually_all.2 fun b ↦ ?_
    have hc : Tendsto (fun y : PairOn.Ambient N X ↦ y.1 b * (((U b : GLN)⁻¹ : GLN) : Mat))
        (𝓝 q₀.toAmbient) (𝓝 (NormedSpace.exp (I • (a • A₀ b.1.1 b.1.2)))) := by
      rw [← hW₀]
      exact (((continuous_apply b).comp continuous_fst).mul continuous_const).tendsto _
    exact hc.eventually (GaugeGroup.eventually_logM_mem_lieC_nhds_exp G
      ((G.lieCSubmodule hG).smul_mem a (hA₀ _ b.2)) (hA₀' _ b.2))
  have hD : ∀ᶠ y in 𝓝 q₀.toAmbient, y.1 ∈ configChartDomain U :=
    continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_configChartDomain U).mem_nhds hdom)
  obtain ⟨V, hV, hVP⟩ := (hD.and ((hΨc.eventually (hΨ₀ ▸ hS)).and hW)).exists_mem
  refine ⟨V, hV, fun y ↦ f (PairOn.ofRep a U (Ψ y).1 (Ψ y).2), ?_, ?_⟩
  · refine DifferentiableOn.comp (t := S)
      (g := fun AJ : Form1 N n × (bondsIn X → Mat) ↦ f (PairOn.ofRep a U AJ.1 AJ.2)) (f := Ψ) hf
      (fun y hy ↦ ?_) fun y hy ↦
      (hVP y hy).2.1 (fun b hb ↦ configChart_mem_lieC a U A₀ y.1 ⟨b, hb⟩) fun b ↦ proj_mem hG _
    refine ((((differentiableOn_configChart a U A₀).differentiableAt
      ((isOpen_configChartDomain U).mem_nhds (hVP y hy).1)).comp y differentiableAt_fst).prodMk
      (differentiableAt_pi.2 fun b ↦ ?_)).differentiableWithinAt
    exact (RetainedSmallField.piProj_analyticAt hG _).differentiableAt.comp y
      ((differentiableAt_apply (𝕜 := ℂ) b y.2).comp y differentiableAt_snd :
        DifferentiableAt ℂ (fun z : PairOn.Ambient N X ↦ z.2 b) y)
  · rintro p hp hpV
    obtain ⟨hpD, -, hpW⟩ := hVP _ hpV
    have hlog : ∀ b, LogM ((p.U b : Mat) * (((U b : GLN)⁻¹ : GLN) : Mat)) ∈ G.lieC := fun b ↦
      hpW b (p.U b * (U b : GLN)⁻¹) (Subgroup.mul_mem _ (Subgroup.mem_sup_left (hp b).1)
        (Subgroup.mem_sup_right (G.carrier.inv_mem (U b).2))) (Units.val_mul _ _)
    have hJ : (Ψ p.toAmbient).2 = p.J := funext fun b ↦ RelativeAverage.piProj_self hG (hp b).2
    simp only
    rw [hJ, PairOn.ofRep_configChart ha A₀ hpD hlog]

/-- **A function of the pairs holomorphic in the forms of the representatives is, near a
representative, the restriction to the manifold of the pairs of a holomorphic function of the
ambient coordinates** (Core, the proof of `lem:pair-terms`(ii), "the holomorphy"): for a
representative `q = e^{i a₀ A₀} U` with constants `α₀, α₁`, `α₁ ≤ 1/1024`, the second entry in
`𝔤^c`, and a function `f` of the pairs which is complex differentiable in `(A, 𝐉)` on the forms of
the representatives at the real part `U` with constants `α₀' > α₀`, `α₁' > α₁` and on a
neighbourhood `T` of the second entry of `q`.  The forms in `𝔤^c` near `A₀` are such forms
(`IsPairSpaceConfigRep.eventually_mem_repForms`), and `a₀ ‖A₀‖ ≤ a_j ‖A₀‖ ≤ α₁` on the bonds of
`X` is small enough for the chart (`exists_differentiableOn_eq_of_ofRep`). -/
theorem IsPairSpaceConfigRep.exists_differentiableOn_eq [CompactSpace G.carrier]
    {C : CubeSystem} {Br : ℝ} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ α₀' α₁' : ℝ}
    {q : PairOn N X} {U : SupportField G X} {A₀ : Form1 N C.size}
    (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A₀) (hBr : 0 ≤ Br) (h₀ : α₀ < α₀')
    (h₁ : α₁ < α₁') (hα₁ : α₁ ≤ 1 / 1024) (hJ : ∀ b, q.J b ∈ G.lieC)
    {T : Set (bondsIn X → Mat)} (hT : T ∈ 𝓝 q.J) {f : PairOn N X → ℂ}
    (hf : DifferentiableOn ℂ
      (fun AJ : Form1 N C.size × (bondsIn X → Mat) ↦ f (PairOn.ofRep (C.spacing 0) U AJ.1 AJ.2))
      (repForms C G Br j α₀' α₁' U ×ˢ T)) :
    ∃ V ∈ 𝓝 q.toAmbient, ∃ F : PairOn.Ambient N X → ℂ, DifferentiableOn ℂ F V ∧
      ∀ p : PairOn N X, p.MemComplexified G → p.toAmbient ∈ V → f p = F p.toAmbient := by
  have hsmall : ∀ b ∈ bondsIn X, ‖(C.spacing 0 : ℂ) • A₀ b.1 b.2‖ ≤ 1 / 1024 := fun b hb ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]
    exact ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le j))
      (norm_nonneg _)).trans (h.form_le b hb)).trans hα₁
  have hS : ∀ᶠ AJ in 𝓝 (A₀, q.J), (∀ b ∈ bondsIn X, AJ.1 b.1 b.2 ∈ G.lieC) →
      (∀ b, AJ.2 b ∈ G.lieC) → AJ ∈ repForms C G Br j α₀' α₁' U ×ˢ T :=
    ((h.eventually_mem_repForms hBr h₀ h₁).prodMk_nhds hT).mono
      fun AJ hAJ hA _ ↦ ⟨hAJ.1 hA, hAJ.2⟩
  have := exists_differentiableOn_eq_of_ofRep
    (Complex.ofReal_ne_zero.2 (C.spacing_pos 0).ne') h.form_mem hsmall hJ hS hf
  rwa [← h.eq_ofRep] at this

end Chart

/-! ### Upstream's pairs -/

section Upstream

open Lattices RetainedSmallField

variable {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

include hX in
/-- **The ambient coordinates of upstream's pairs on the bonds of `X'` are those of the pairs on
the bonds of `X`** (`pairOnEquiv`): the coordinates are read along `bondsInEquivOfEq`. -/
def pairCoordsEquivAmbient : PairCoords (N := N) S' X' ≃L[ℂ] PairOn.Ambient N X :=
  ((LinearEquiv.funCongrLeft ℂ Mat (bondsInEquivOfEq hX)).prodCongr
    (LinearEquiv.funCongrLeft ℂ Mat (bondsInEquivOfEq hX))).toContinuousLinearEquiv

/-- The coordinates of a pair of upstream, read on the bonds of `X`, are those of the pair. -/
theorem pairCoordsEquivAmbient_pairCoords (q : RetainedSmallField.PairOn (N := N) S' X') :
    pairCoordsEquivAmbient hX (pairCoords S' q) = ((pairOnEquiv hX).symm q).toAmbient :=
  rfl

/-- Upstream's manifold of the pairs is ours (`PairOn.MemComplexified`). -/
theorem mem_pairManifold_iff {q : RetainedSmallField.PairOn (N := N) S' X'} :
    q ∈ PairManifold S' G X' ↔ ((pairOnEquiv hX).symm q).MemComplexified G :=
  ⟨fun hq b ↦ hq _, fun hq b ↦ by simpa using hq ((bondsInEquivOfEq hX).symm b)⟩

/-- **The local criterion for upstream's holomorphy, in the coordinates of the pairs on the bonds
of `X`** (`holomorphicOnPairs_of_forall_exists_differentiableOn` along `pairOnEquiv`): a function
of upstream's pairs which near every pair of `𝔇` agrees on the manifold of the pairs with a
function of our ambient coordinates complex differentiable on a neighbourhood is holomorphic on
`𝔇` (`HolomorphicOnPairs`). -/
theorem holomorphicOnPairs_of_forall_exists_differentiableOn_toAmbient
    {f : RetainedSmallField.PairOn (N := N) S' X' → ℂ}
    {𝔇 : Set (RetainedSmallField.PairOn (N := N) S' X')}
    (hf : ∀ q ∈ 𝔇, ∃ V ∈ 𝓝 ((pairOnEquiv hX).symm q).toAmbient, ∃ F : PairOn.Ambient N X → ℂ,
      DifferentiableOn ℂ F V ∧
        ∀ p : PairOn N X, p.MemComplexified G → p.toAmbient ∈ V →
          f (pairOnEquiv hX p) = F p.toAmbient) :
    HolomorphicOnPairs S' G f 𝔇 := by
  refine holomorphicOnPairs_of_forall_exists_differentiableOn fun q hq ↦ ?_
  obtain ⟨V, hV, F, hF, hfF⟩ := hf q hq
  refine ⟨pairCoordsEquivAmbient hX ⁻¹' V,
    (pairCoordsEquivAmbient hX).continuous.continuousAt.preimage_mem_nhds
    (by rwa [pairCoordsEquivAmbient_pairCoords]), F ∘ pairCoordsEquivAmbient hX,
    hF.comp (pairCoordsEquivAmbient hX).differentiableOn fun _ ↦ id, fun q' hq' hq'V ↦ ?_⟩
  have := hfF _ ((mem_pairManifold_iff hX).1 hq') (by rwa [← pairCoordsEquivAmbient_pairCoords])
  rwa [Equiv.apply_symm_apply, ← pairCoordsEquivAmbient_pairCoords] at this

end Upstream

end WilsonLoop

end CoreLean
