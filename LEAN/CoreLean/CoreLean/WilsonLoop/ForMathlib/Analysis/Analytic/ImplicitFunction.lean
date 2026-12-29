module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Invertible
public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Contracting

/-!
# The analytic implicit function theorem, and fixed points depending on parameters

Let `f : E₁ × E₂ → F` be analytic at `u`, with `∂₂ f (u)` invertible.  A function `g`,
continuous at `u.1`, with `g u.1 = u.2` and `f (x, g x) = f u` for `x` near `u.1`, is analytic at
`u.1` (`AnalyticAt.analyticAt_of_eventually_apply_eq`): near `u` the level set of `f` is the graph
of Mathlib's implicit function `ContDiffAt.implicitFunction`, which is of class `C^ω`, i.e.
analytic.

Applied to `(p, z) ↦ z - Φ (p, z)`, this says that the fixed points of a family of maps `Φ (p, ·)`
of a Banach space `Z` depend analytically on the parameter `p` (`analyticAt_of_isFixedPt`), if `Φ`
is analytic, the family of fixed points is continuous and `1 - ∂_z Φ` is invertible.  The typical
use is a family of contractions: if `Φ (p, ·)` is `K`-Lipschitz on a set `s` for every `p`, with
`K < 1`, the fixed points in `s` are continuous in `p`
(`continuousAt_of_isFixedPt_of_lipschitzOnWith`), and at an interior point of `s`,
`‖∂_z Φ‖ ≤ K < 1`.  The fixed point of an analytic family of contractions is analytic in the
parameter (`analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`).

## Main statements

* `AnalyticAt.analyticAt_of_eventually_apply_eq`: the analytic implicit function theorem;
  `AnalyticAt.exists_analyticAt_eventually_apply_eq`: the existence of the analytic implicit
  function.
* `AnalyticAt.exists_analyticAt_isFixedPt`,
  `AnalyticAt.exists_analyticAt_isFixedPt_of_norm_fderiv_lt_one`: an analytic family of fixed
  points through a fixed point at which `1 - ∂_z Φ` is invertible.
* `analyticAt_of_isFixedPt`, `analyticAt_of_isFixedPt_of_norm_fderiv_lt_one`: analyticity of a
  continuous family of fixed points.
* `analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`: analyticity of the fixed points of an analytic
  family of contractions, at the parameters whose fixed point is interior.

## Implementation notes

The fixed points are given as a function `f`, with `Function.IsFixedPt (fun z ↦ Φ (p, z)) (f p)`,
rather than constructed: in applications the fixed point is usually defined first, by a
contraction argument on a set which need not be all of `Z`, with its own API.
-/

@[expose] public section

open Filter Function Set

open scoped Topology NNReal ContDiff

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {Φ : P × Z → Z}
  {p₀ : P} {z₀ : Z}

/-- The partial derivative in `z` of `(p, z) ↦ z - Φ (p, z)` at `(p₀, z₀)` is
`1 - ∂_z Φ (p₀, z₀)`: if the latter is invertible, the implicit function theorem applies to the
equation `z = Φ (p, z)`. -/
theorem DifferentiableAt.isInvertible_fderiv_snd_sub_comp_inr
    (hΦ : DifferentiableAt 𝕜 Φ (p₀, z₀))
    (hinv : (ContinuousLinearMap.id 𝕜 Z - fderiv 𝕜 (fun z ↦ Φ (p₀, z)) z₀).IsInvertible) :
    ((fderiv 𝕜 (fun v : P × Z ↦ v.2 - Φ v) (p₀, z₀)).comp
      (ContinuousLinearMap.inr 𝕜 P Z)).IsInvertible := by
  have hd : fderiv 𝕜 (fun v : P × Z ↦ v.2 - Φ v) (p₀, z₀) =
      ContinuousLinearMap.snd 𝕜 P Z - fderiv 𝕜 Φ (p₀, z₀) :=
    (hasFDerivAt_snd.sub hΦ.hasFDerivAt).fderiv
  rwa [hd, ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr,
    ← hΦ.fderiv_comp_prodMk_right]

end Derivative

variable {𝕜 : Type*} [RCLike 𝕜]

section ImplicitFunction

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **The analytic implicit function theorem**: let `f` be analytic at `u`, with
`∂₂ f (u) = D f (u) ∘ inr` invertible.  If `g` is continuous at `u.1`, `g u.1 = u.2` and
`f (x, g x) = f u` for `x` near `u.1`, then `g` is analytic at `u.1`.  Near `u.1`, `g` is Mathlib's
implicit function `ContDiffAt.implicitFunction`, which is of class `C^ω`. -/
theorem AnalyticAt.analyticAt_of_eventually_apply_eq {f : E₁ × E₂ → F} {u : E₁ × E₂}
    {g : E₁ → E₂} (hf : AnalyticAt 𝕜 f u)
    (hinv : ((fderiv 𝕜 f u).comp (ContinuousLinearMap.inr 𝕜 E₁ E₂)).IsInvertible)
    (hg : ContinuousAt g u.1) (hgu : g u.1 = u.2) (heq : ∀ᶠ x in 𝓝 u.1, f (x, g x) = f u) :
    AnalyticAt 𝕜 g u.1 := by
  have hpn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have cdf : ContDiffAt 𝕜 ω f u := hf.contDiffAt
  refine (cdf.contDiffAt_implicitFunction hpn hinv).analyticAt.congr ?_
  have hgraph : Tendsto (fun x ↦ (x, g x)) (𝓝 u.1) (𝓝 u) := by
    have := (continuousAt_id.prodMk hg).tendsto
    rwa [hgu] at this
  filter_upwards [hgraph.eventually (cdf.eventually_apply_eq_iff_implicitFunction hpn hinv),
    heq] with x hx hfx
  exact hx.1 hfx

/-- **The analytic implicit function theorem, existence**: let `f` be analytic at `u`, with
`∂₂ f (u) = D f (u) ∘ inr` invertible.  There is a function `g`, analytic at `u.1`, with
`g u.1 = u.2` and `f (x, g x) = f u` for `x` near `u.1`: Mathlib's implicit function
`ContDiffAt.implicitFunction`, which is of class `C^ω`. -/
theorem AnalyticAt.exists_analyticAt_eventually_apply_eq {f : E₁ × E₂ → F} {u : E₁ × E₂}
    (hf : AnalyticAt 𝕜 f u)
    (hinv : ((fderiv 𝕜 f u).comp (ContinuousLinearMap.inr 𝕜 E₁ E₂)).IsInvertible) :
    ∃ g : E₁ → E₂, AnalyticAt 𝕜 g u.1 ∧ g u.1 = u.2 ∧ ∀ᶠ x in 𝓝 u.1, f (x, g x) = f u := by
  have hpn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have cdf : ContDiffAt 𝕜 ω f u := hf.contDiffAt
  exact ⟨cdf.implicitFunction hpn hinv, (cdf.contDiffAt_implicitFunction hpn hinv).analyticAt,
    cdf.implicitFunction_apply_self hpn hinv, cdf.eventually_apply_implicitFunction hpn hinv⟩

end ImplicitFunction

section FixedPoint

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
  {Φ : P × Z → Z} {f : P → Z} {p₀ : P}

/-- **An analytic family of fixed points through a fixed point**: if `z₀` is a fixed point of
`Φ (p₀, ·)`, `Φ` is analytic at `(p₀, z₀)` and `1 - ∂_z Φ (p₀, z₀)` is invertible, there is a
function `f`, analytic at `p₀`, with `f p₀ = z₀` and `f p` a fixed point of `Φ (p, ·)` for `p` near
`p₀`: the implicit function of `(p, z) ↦ z - Φ (p, z)`
(`AnalyticAt.exists_analyticAt_eventually_apply_eq`). -/
theorem AnalyticAt.exists_analyticAt_isFixedPt {z₀ : Z} (hΦ : AnalyticAt 𝕜 Φ (p₀, z₀))
    (hz₀ : IsFixedPt (fun z ↦ Φ (p₀, z)) z₀)
    (hinv : (ContinuousLinearMap.id 𝕜 Z - fderiv 𝕜 (fun z ↦ Φ (p₀, z)) z₀).IsInvertible) :
    ∃ f : P → Z, AnalyticAt 𝕜 f p₀ ∧ f p₀ = z₀ ∧
      ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p) := by
  obtain ⟨f, hf, hf₀, heq⟩ := (analyticAt_snd.sub hΦ).exists_analyticAt_eventually_apply_eq
    (hΦ.differentiableAt.isInvertible_fderiv_snd_sub_comp_inr hinv)
  refine ⟨f, hf, hf₀, heq.mono fun p hp ↦ ?_⟩
  have h0 : z₀ - Φ (p₀, z₀) = 0 := sub_eq_zero.2 hz₀.eq.symm
  exact (sub_eq_zero.1 (hp.trans h0)).symm

/-- **An analytic family of fixed points through a fixed point**, with `‖∂_z Φ (p₀, z₀)‖ < 1` in
the place of the invertibility of `1 - ∂_z Φ (p₀, z₀)` (`AnalyticAt.exists_analyticAt_isFixedPt`).
-/
theorem AnalyticAt.exists_analyticAt_isFixedPt_of_norm_fderiv_lt_one {z₀ : Z}
    (hΦ : AnalyticAt 𝕜 Φ (p₀, z₀)) (hz₀ : IsFixedPt (fun z ↦ Φ (p₀, z)) z₀)
    (hlt : ‖fderiv 𝕜 (fun z ↦ Φ (p₀, z)) z₀‖ < 1) :
    ∃ f : P → Z, AnalyticAt 𝕜 f p₀ ∧ f p₀ = z₀ ∧
      ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p) :=
  hΦ.exists_analyticAt_isFixedPt hz₀ (ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one hlt)

/-- **Analyticity of a continuous family of fixed points**: if `f p` is a fixed point of
`Φ (p, ·)` for `p` near `p₀`, `f` is continuous at `p₀`, `Φ` is analytic at `(p₀, f p₀)` and
`1 - ∂_z Φ (p₀, f p₀)` is invertible, then `f` is analytic at `p₀`.  This is the analytic implicit
function theorem (`AnalyticAt.analyticAt_of_eventually_apply_eq`) for `(p, z) ↦ z - Φ (p, z)`. -/
theorem analyticAt_of_isFixedPt (hΦ : AnalyticAt 𝕜 Φ (p₀, f p₀))
    (hfix : ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p)) (hf : ContinuousAt f p₀)
    (hinv : (ContinuousLinearMap.id 𝕜 Z - fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀)).IsInvertible) :
    AnalyticAt 𝕜 f p₀ := by
  refine AnalyticAt.analyticAt_of_eventually_apply_eq (f := fun v : P × Z ↦ v.2 - Φ v)
    (u := (p₀, f p₀)) (analyticAt_snd.sub hΦ)
    (hΦ.differentiableAt.isInvertible_fderiv_snd_sub_comp_inr hinv) hf rfl ?_
  filter_upwards [hfix] with p hp
  rw [hp.eq, hfix.self_of_nhds.eq, sub_self, sub_self]

/-- **Analyticity of a continuous family of fixed points**, with `‖∂_z Φ (p₀, f p₀)‖ < 1` in the
place of the invertibility of `1 - ∂_z Φ (p₀, f p₀)` (`analyticAt_of_isFixedPt`). -/
theorem analyticAt_of_isFixedPt_of_norm_fderiv_lt_one (hΦ : AnalyticAt 𝕜 Φ (p₀, f p₀))
    (hfix : ∀ᶠ p in 𝓝 p₀, IsFixedPt (fun z ↦ Φ (p, z)) (f p)) (hf : ContinuousAt f p₀)
    (hlt : ‖fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀)‖ < 1) :
    AnalyticAt 𝕜 f p₀ :=
  analyticAt_of_isFixedPt hΦ hfix hf (ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one hlt)

/-- **The fixed points of an analytic family of contractions are analytic in the parameter.**  Let
`U` be open, and for `p ∈ U` let `Φ (p, ·)` be `K`-Lipschitz on `s`, with `K < 1`, with a fixed
point `f p` in the interior of `s`, at which `Φ` is analytic.  Then `f` is analytic on `U`: it is
continuous (`continuousAt_of_isFixedPt_of_lipschitzOnWith`), and at an interior point of `s`,
`‖∂_z Φ (p, f p)‖ ≤ K` (`analyticAt_of_isFixedPt_of_norm_fderiv_lt_one`). -/
theorem analyticOnNhd_of_isFixedPt_of_lipschitzOnWith {U : Set P} {s : Set Z} {K : ℝ≥0}
    (hU : IsOpen U) (hK : K < 1) (hΦ : ∀ p ∈ U, AnalyticAt 𝕜 Φ (p, f p))
    (hfix : ∀ p ∈ U, IsFixedPt (fun z ↦ Φ (p, z)) (f p))
    (hlip : ∀ p ∈ U, LipschitzOnWith K (fun z ↦ Φ (p, z)) s) (hs : ∀ p ∈ U, f p ∈ interior s) :
    AnalyticOnNhd 𝕜 f U := by
  intro p₀ hp₀
  have hU' : ∀ᶠ p in 𝓝 p₀, p ∈ U := hU.mem_nhds hp₀
  have hcont : ContinuousAt f p₀ := by
    refine continuousAt_of_isFixedPt_of_lipschitzOnWith (Φ := fun p z ↦ Φ (p, z)) (s := s) hK ?_
      (hU'.mono hlip) (hU'.mono hfix) (hU'.mono fun p hp ↦ interior_subset (hs p hp))
    exact (hΦ p₀ hp₀).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  refine analyticAt_of_isFixedPt_of_norm_fderiv_lt_one (hΦ p₀ hp₀) (hU'.mono hfix) hcont ?_
  have hd : HasFDerivAt (fun z ↦ Φ (p₀, z)) (fderiv 𝕜 (fun z ↦ Φ (p₀, z)) (f p₀)) (f p₀) :=
    (hΦ p₀ hp₀).curry_right.differentiableAt.hasFDerivAt
  exact (hd.le_of_lipschitzOn (mem_interior_iff_mem_nhds.1 (hs p₀ hp₀)) (hlip p₀ hp₀)).trans_lt
    (by exact_mod_cast hK)

end FixedPoint
