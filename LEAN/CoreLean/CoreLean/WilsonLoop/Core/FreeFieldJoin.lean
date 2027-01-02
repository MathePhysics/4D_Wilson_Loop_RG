module

public import CoreLean.WilsonLoop.Core.FreeFieldExplicit
public import CoreLean.WilsonLoop.Core.FreeFieldFormations
public import CoreLean.WilsonLoop.Core.NearPairJoin

/-!
# The join of a pair with a free field over a formation of the kind (i)

Supplement `lem:free-field-pairs` over a formation of pairs of the kind (i), in the joined class
`derivedOver`, the reading of the sets `𝔓_j(X)` of Core `def:derived-terms` by joins to real pairs.
Let the roots `r z`, `z ∈ F`, be a formation of the kind (i) of `𝔈°_j(X; θρ̄)` with the gauge field
`U`, and let `𝐀`, `𝐉''` be a field and a second entry over the root at the parameter `w`. The pair
`(e^{ia𝐀}𝐔₀(w), 𝐉'')` is joined to real pairs by the one family

`t ↦ (e^{ia𝐀(t)}𝐔₀(Re w + t Im w), 𝐉''(t))`, `𝐀(t) = matLine 𝐀 t`, `𝐉''(t) = matLine 𝐉'' t`,

which is the pair at `t = i` and real at the small real `t`. Its parameters run over the segment
from the conjugate of `w` to `w`, so that **the domain of the formation must contain this segment**
(`FormationDomain.HasVerticalSegments`): a formation domain is only connected with a real point, and
`JoinedToReal` asks for a join along `y i`, `-1 ≤ y ≤ 1`, not along a path of the domain.

## Main definitions

* `parameterLine w t = Re w + t Im w`.
* `FormationDomain.HasVerticalSegments`: the domain contains `Re w + i y Im w`, `-1 ≤ y ≤ 1`, with
  every parameter `w`.
* `IsHolomorphicRootFamily`: the roots are holomorphic along the domain on all bonds of the lattice,
  with their bases.

## Main statements

* `exists_analyticAt_form_of_segment`, `exists_analyticAt_form1_of_segment`: the
  logarithm of a family of links which at the points of the segment has small exponents is
  holomorphic, equal to these exponents, and real at the real points.
* `IsKindOneFormation.joinedToReal_freeField`: the join within `𝔈°_j(X; ρ̄)`.
* `IsKindOneFormation.freeField_mem_derivedOver`: **Supplement `lem:free-field-pairs`** in the
  joined class, at one parameter.
* `IsKindOneFormation.freeField_derivedOver`: its last clause, the family along the formation.
* `IsKindOneFormation.freeField_prod_derivedOver`: the same for a field and a second entry which
  vary in independent parameters; only the domain of the base contains its vertical segments.

## Implementation notes

* The proof of the Supplement scales the second entry and then the field, and uses the bounds of the
  representative near the end point. Here the forms and the parameter move together. All points of
  the segment satisfy the conditions because the radii `ρ̄⁺` exceed `θρ̄` by the margin
  `ϰ = min(βθ/2, (1 - θ)(1 - β))` and the field increases the numbers by at most `13 C_α c ≤ θβ/4`
  (`eq:step-condition`). So `13 C_α c ≤ (1 - θ)(1 - β)` is a hypothesis of the theorems. It holds
  for `θ ≤ 12/13` (`StepRadii.IsValid.thirteen_mul_le_of_theta_le`), in particular for the `θ = 8/9`
  of Core `prop:chain-membership`, but it does not follow from `StepRadii.IsValid` for `θ` near `1`.
* `IsKindOneFormation` gives the forms of the pairs and of the bases at each parameter separately.
  They are recovered as holomorphic functions by the logarithm, since small exponents are unique.
* `freeField_mem_derivedOver_trivialRoot` is the case of the trivial root, without the condition on
  `θ` and without the domain.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:derived-terms`, `def:evaluation-pairs`, `def:other-terms` and the paragraph
  "Continuation along a formation", `eq:step-condition`, `eq:layer-factor-plus`,
  `prop:space-stability`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete RetainedGauge LatticePaths MovedPlaquette SpaceStability WalkFamilies

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The segments of the parameters -/

section Segments

variable {ι : Type*}

/-- **The complex line through a parameter and its real part**: `t ↦ Re w + t Im w`, which is `w` at
`t = i` and real at real `t`. -/
def parameterLine (w : ι → ℂ) (t : ℂ) : ι → ℂ := fun i ↦ (w i).re + t * (w i).im

/-- At `t = i` the line is at the parameter. -/
@[simp]
theorem parameterLine_I (w : ι → ℂ) : parameterLine w Complex.I = w :=
  funext fun i ↦ by rw [parameterLine, mul_comm, Complex.re_add_im]

/-- At the real points the line is real. -/
theorem star_parameterLine_ofReal (w : ι → ℂ) (t : ℝ) :
    star (parameterLine w t) = parameterLine w t :=
  funext fun i ↦ by simp [parameterLine]

/-- The line is holomorphic. -/
theorem analyticAt_parameterLine [Fintype ι] (w : ι → ℂ) (t : ℂ) :
    AnalyticAt ℂ (parameterLine w) t :=
  analyticAt_pi_iff.2 fun _ ↦ analyticAt_const.add (analyticAt_id.mul analyticAt_const)

/-- **The formation domain contains the vertical segments down to its real slice**: with a parameter
`w` it contains the segment of the points `Re w + i y Im w`, `-1 ≤ y ≤ 1`, from the conjugate of `w`
to `w`, which meets the real points at `Re w`. The pairs of `JoinedToReal` are joined to real pairs
along such a segment. -/
def FormationDomain.HasVerticalSegments (F : FormationDomain ι) : Prop :=
  ∀ w ∈ F, ∀ y ∈ Icc (-1 : ℝ) 1, parameterLine w (y * Complex.I) ∈ F

/-- **A convex formation domain which is stable under conjugation contains its vertical segments**:
for instance the polydiscs around real points. -/
theorem FormationDomain.hasVerticalSegments_of_convex {F : FormationDomain ι}
    (hF : Convex ℝ (F : Set (ι → ℂ))) (hs : ∀ w ∈ F, star w ∈ F) : F.HasVerticalSegments := by
  intro w hw y hy
  have h := hF hw (hs w hw) (a := (1 + y) / 2) (b := (1 - y) / 2) (by linarith only [hy.1])
    (by linarith only [hy.2]) (by ring)
  rwa [show parameterLine w (y * Complex.I) = ((1 + y) / 2) • w + ((1 - y) / 2) • star w from
    funext fun i ↦ by apply Complex.ext <;> simp [parameterLine] <;> ring]

/-- **The balls around real points contain their vertical segments** (the sup norm: polydiscs). -/
theorem FormationDomain.hasVerticalSegments_ball [Fintype ι] (x : ι → ℂ) (hx : star x = x) {r : ℝ}
    (hr : 0 < r) : (FormationDomain.ball x hx hr).HasVerticalSegments := by
  refine hasVerticalSegments_of_convex (convex_ball x r) fun w hw ↦ ?_
  change star w ∈ Metric.ball x r
  rw [← hx, Metric.mem_ball, dist_star_star]
  exact hw

/-- **The line meets the domain in real parameters near `t = 0`**, if it does at `t = 0`. -/
theorem FormationDomain.eventually_parameterLine_mem {F : FormationDomain ι} {w : ι → ℂ}
    (h : parameterLine w 0 ∈ F) : ∀ᶠ t : ℝ in 𝓝 0, parameterLine w (t : ℂ) ∈ F := by
  have hc : Continuous fun t : ℝ ↦ parameterLine w (t : ℂ) :=
    continuous_pi fun i ↦ by unfold parameterLine; fun_prop
  exact hc.continuousAt.eventually_mem (F.isOpen.mem_nhds (by simpa using h))

/-- A holomorphic map on the domain is holomorphic along the line. -/
theorem FormationDomain.analyticAt_comp_parameterLine [Finite ι] {F : FormationDomain ι}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f F) {w : ι → ℂ} {t : ℂ} (h : parameterLine w t ∈ F) :
    AnalyticAt ℂ (fun t ↦ f (parameterLine w t)) t := by
  have := Fintype.ofFinite ι
  exact (hf.analyticOnNhd_of_finiteDimensional F.isOpen _ h).comp_of_eq
    (analyticAt_parameterLine w _) rfl

end Segments

/-! ### The logarithm of a family -/

/-- **The form of a family of links over a fixed link** (Core `def:evaluation-pairs`, the pairs
`e^{iaA}U`): let the links `V t` be holomorphic at the points of the segment from `-i` to `i`, with
values in `G` at the small real `t`, and at every point of the segment of the form `e^{iaA}U` with a
form `A` of `𝔤^c` with `a‖A‖ ≤ 2⁻¹⁰`. Then there is one function `B` which is equal to these forms
on the segment, holomorphic there, and in `𝔤` at the small real `t`. It is the logarithm. -/
theorem exists_analyticAt_form_of_segment [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    {V : ℂ → Matˣ} {U : Matˣ} {A : ℝ → Mat} {a : ℝ} (ha : a ≠ 0) (hU : U ∈ G.carrier)
    (hV : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun t ↦ (V t : Mat)) (y * Complex.I))
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, V t ∈ G.carrier)
    (hrep : ∀ y ∈ Icc (-1 : ℝ) 1, V (y * Complex.I) = expU ((Complex.I * (a : ℂ)) • A y) * U)
    (hA : ∀ y ∈ Icc (-1 : ℝ) 1, A y ∈ G.lieC)
    (hsmall : ∀ y ∈ Icc (-1 : ℝ) 1, |a| * ‖A y‖ ≤ 1 / 1024) :
    ∃ B : ℂ → Mat, (∀ y ∈ Icc (-1 : ℝ) 1, B (y * Complex.I) = A y ∧
      AnalyticAt ℂ B (y * Complex.I)) ∧ ∀ᶠ t : ℝ in 𝓝 0, B t ∈ G.lie := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hn (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : ‖(a : ℂ) • A y‖ ≤ 1 / 1024 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact hsmall y hy
  have hI : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero ha'
  have hlog2 := Real.log_two_gt_d9
  have hquot (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      V (y * Complex.I) * U⁻¹ = expU (Complex.I • ((a : ℂ) • A y)) := by
    rw [hrep y hy, mul_inv_cancel_right, smul_smul]
  refine ⟨fun t ↦ (1 / (Complex.I * (a : ℂ))) • LogM ((V t * U⁻¹ : Matˣ) : Mat),
    fun y hy ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlt : ‖Complex.I • ((a : ℂ) • A y)‖ < Real.log 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]
      linarith only [hn y hy, hlog2]
    dsimp only
    rw [hquot y hy, expU_val, LogM_exp hlt, smul_smul, smul_smul, mul_assoc,
      one_div_mul_cancel hI, one_smul]
  · have h1 : ‖((V (y * Complex.I) * U⁻¹ : Matˣ) : Mat) - 1‖ < 1 := by
      rw [hquot y hy]
      exact (norm_expU_I_smul_sub_one_le_two_mul ((hn y hy).trans (by norm_num))).trans_lt
        (by linarith only [hn y hy])
    exact ((analyticOnNhd_LogM _ h1).comp_of_eq ((hV y hy).mul analyticAt_const)
      rfl).fun_const_smul
  · -- at the real points the logarithm of a link of `G` near `1` lies in `𝔤`
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have e0 : ((0 : ℝ) : ℂ) * Complex.I = ((0 : ℝ) : ℂ) := by simp
    have hV0 := (hV 0 h0).continuousAt
    have hr0 := hrep 0 h0
    rw [e0] at hV0 hr0
    have hc : ContinuousAt (fun t : ℝ ↦ (V (t : ℂ) : Mat)) 0 :=
      hV0.comp (f := fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.continuousAt
    have hq := hc.mul (continuousAt_const (y := ((U⁻¹ : Matˣ) : Mat)))
    have hlie := G.eventually_logM_mem_lieC_nhds_exp
      ((GaugeGroup.lieCSubmodule hG).smul_mem (a : ℂ) (hA 0 h0)) (hn 0 h0)
    have hq0 := hquot 0 h0
    rw [e0] at hq0
    have h1 : ‖((V ((0 : ℝ) : ℂ) * U⁻¹ : Matˣ) : Mat) - 1‖ < 1 := by
      rw [hq0]
      exact (norm_expU_I_smul_sub_one_le_two_mul ((hn 0 h0).trans (by norm_num))).trans_lt
        (by linarith only [hn 0 h0])
    rw [← expU_val, ← hq0] at hlie
    filter_upwards [hreal, (hq.sub continuousAt_const).norm.eventually_lt_const h1,
      hq.eventually hlie] with t k₁ k₂ k₃
    have hW := G.carrier.mul_mem k₁ (G.carrier.inv_mem hU)
    exact logForm_mem_lie hG hW k₂ (k₃ _ (Subgroup.mem_sup_right hW) rfl) a

/-- **The form of a family of configurations over a gauge field**, on the bonds of a set `R`
(`exists_analyticAt_form_of_segment` at every bond). -/
theorem exists_analyticAt_form1_of_segment [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    {R : Set (Site (SequenceAverages.N0 S))} {V : ℂ → Config N (SequenceAverages.N0 S)}
    {U : Config N (SequenceAverages.N0 S)} {A : ℝ → Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hV : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ,
      AnalyticAt ℂ (fun t ↦ (V t μ x : Mat)) (y * Complex.I))
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ, ∀ x ∈ bondsOf R μ, V t μ x ∈ G.carrier)
    (hrep : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ,
      V (y * Complex.I) μ x = expMul (aC S) (A y) U μ x)
    (hA : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ, A y μ x ∈ G.lieC)
    (hsmall : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ, a0 S * ‖A y μ x‖ ≤ 1 / 1024) :
    ∃ B : ℂ → Form1 N (SequenceAverages.N0 S),
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ, B (y * Complex.I) μ x = A y μ x) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf R μ,
        AnalyticAt ℂ (fun t ↦ B t μ x) (y * Complex.I)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ μ, ∀ x ∈ bondsOf R μ, B t μ x ∈ G.lie := by
  have hex (μ x) : ∃ C : ℂ → Mat, x ∈ bondsOf R μ →
      (∀ y ∈ Icc (-1 : ℝ) 1, C (y * Complex.I) = A y μ x ∧ AnalyticAt ℂ C (y * Complex.I)) ∧
        ∀ᶠ t : ℝ in 𝓝 0, C t ∈ G.lie := by
    by_cases hx : x ∈ bondsOf R μ
    · obtain ⟨C, hC⟩ := exists_analyticAt_form_of_segment hG (V := fun t ↦ V t μ x)
        (A := fun y ↦ A y μ x) (a0_pos S).ne' (hU μ x) (fun y hy ↦ hV y hy μ x hx)
        (hreal.mono fun t ht ↦ ht μ x hx) (fun y hy ↦ hrep y hy μ x hx)
        (fun y hy ↦ hA y hy μ x hx)
        fun y hy ↦ by rw [abs_of_pos (a0_pos S)]; exact hsmall y hy μ x hx
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose C hC using hex
  exact ⟨fun t μ x ↦ C μ x t, fun y hy μ x hx ↦ ((hC μ x hx).1 y hy).1,
    fun y hy μ x hx ↦ ((hC μ x hx).1 y hy).2, eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦
      eventually_imp_distrib_left.2 fun hx ↦ (hC μ x hx).2⟩

/-! ### The join along a formation -/

/-- **A holomorphic family of roots along a formation domain** (Core "Continuation along a
formation", after `def:other-terms`: "we form the pair holomorphically on a connected open set […]
with real arguments on `D ∩ ℝ^m`"), on all bonds of the lattice: the configurations of the pairs of
the roots `r z` are holomorphic in `z ∈ F` and have values in `G` at the real parameters, and so are
the bases of the roots on the bonds of `X`. `IsKindOneFormation` asks the first for the pairs on the
bonds of `X` only, and gives the form of the base pointwise; `JoinedToReal` reads the configuration
on all bonds, and the form of the base as a function of the parameter. -/
structure IsHolomorphicRootFamily {ι : Type*} (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT)))
    (F : FormationDomain ι) (r : (ι → ℂ) → Root S N) : Prop where
  /-- The configurations are holomorphic, on all bonds. -/
  config : ∀ μ x, DifferentiableOn ℂ (fun z ↦ ((r z).P.Ub μ x : Mat)) F
  /-- The configurations have values in `G` at the real parameters. -/
  config_mem : ∀ z ∈ F, star z = z → ∀ μ x, (r z).P.Ub μ x ∈ G.carrier
  /-- The bases are holomorphic on the bonds of `X`. -/
  base : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, DifferentiableOn ℂ (fun z ↦ ((r z).W μ x : Mat)) F
  /-- The bases have values in `G` at the real parameters, on the bonds of `X`. -/
  base_mem : ∀ z ∈ F, star z = z → ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (r z).W μ x ∈ G.carrier

namespace IsHolomorphicRootFamily

variable {ι : Type*} {X : Set (Tor (ellT S.L S.mT))} {F : FormationDomain ι}
  {r : (ι → ℂ) → Root S N}

/-- For roots whose configuration is their base, as all roots of the constructions (`stepRoots`),
the conditions on the configurations are enough. -/
theorem of_config (h : ∀ μ x, DifferentiableOn ℂ (fun z ↦ ((r z).P.Ub μ x : Mat)) F)
    (hG : ∀ z ∈ F, star z = z → ∀ μ x, (r z).P.Ub μ x ∈ G.carrier)
    (hW : ∀ z ∈ F, (r z).P.Ub = (r z).W) : IsHolomorphicRootFamily G X F r where
  config := h
  config_mem := hG
  base μ x _ := (h μ x).congr fun z hz ↦ by rw [hW z hz]
  base_mem z hz hzr μ x _ := hW z hz ▸ hG z hz hzr μ x

/-- The constant family of the trivial root. -/
theorem trivialRoot (X : Set (Tor (ellT S.L S.mT))) (F : FormationDomain ι) (k' : ℕ) :
    IsHolomorphicRootFamily G X F fun _ ↦ WilsonLoop.trivialRoot S N k' :=
  .of_config (fun _ _ ↦ differentiableOn_const _) (fun _ _ _ _ _ ↦ G.carrier.one_mem)
    fun _ _ ↦ rfl

end IsHolomorphicRootFamily

section Join

variable [NeZero N] [CompactSpace G.carrier] {Q : PairSetting hG S} {ρ : StepRadii}
  {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
  {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {ι : Type*} [Finite ι]
  {F : FormationDomain ι} {r : (ι → ℂ) → Root S N} {w : ι → ℂ}

/-- **The join of a pair with a free field over a formation of the kind (i)** (Supplement
`lem:free-field-pairs`, in the joined class): over the formation `r` along `F` with the gauge field
`U`, let the domain contain the segment from the conjugate of the parameter `w` to `w`, and let `𝐀`,
`𝐉` be a free field over `U`, the second entry with values in `𝔤^c` on all bonds and of the size
`r̄₀/(2C_J)` with the forms `K`, `ψ`, `p`. Then the pair `(e^{ia𝐀}𝐔₀(w), 𝐉)`, with these forms, some
form `B` of the pair and some form `B₀` of its base, is joined to real pairs within `𝔈°_j(X; ρ̄)`
(`IsDeepPair`), by the family `t ↦ (e^{ia matLine 𝐀 t}𝐔₀(Re w + t Im w), matLine 𝐉 t)`.

Assumed of the numbers: the radii are valid and `13 C_α c ≤ (1 - θ)(1 - β)`, with
`C_α = max(1, r̄₀/r̄₁)`. -/
theorem IsKindOneFormation.joinedToReal_freeField
    (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r) (hr : IsHolomorphicRootFamily G X F r)
    (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β))
    (hw : ∀ y ∈ Icc (-1 : ℝ) 1, parameterLine w (y * Complex.I) ∈ F)
    {A J p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} (hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X U A J)
    (hJ : ∀ μ x, J μ x ∈ G.lieC)
    (hK : DivergenceFormsOn S hG Q.βd X U j (r₀ / ρ.CJ / 2) J K ψ p) :
    ∃ B B₀ : Form1 N (SequenceAverages.N0 S),
      JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X p}
        (⟨j, Ω, X, move (r w).P.Ub A (a0 S), J, U⟩, ⟨B, K, ψ, p, B₀⟩) := by
  have hfr : ρ.IsFreeFieldRadii r₀ r₁ :=
    StepRadii.IsValid.isFreeFieldRadii (Cα := max 1 (r₀ / r₁)) hρ
  have h0 : parameterLine w 0 ∈ F := by simpa using hw 0 ⟨by norm_num, zero_le_one⟩
  have hU : ∀ μ x, U μ x ∈ G.carrier := by
    obtain ⟨-, _, _, _, _, hE⟩ := h.explicit _ h0
    exact h.gauge_eq _ h0 ▸ hE.real_mem
  have hl (M : Mat) (t : ℂ) : AnalyticAt ℂ (fun t ↦ matLine M t) t :=
    analyticAt_matLine _ analyticAt_id
  have hnear := FormationDomain.eventually_parameterLine_mem h0
  -- the moved configuration along the line
  obtain ⟨V, hV⟩ : ∃ V : ℂ → Config N (SequenceAverages.N0 S), ∀ t, V t =
    move (r (parameterLine w t)).P.Ub (fun μ x ↦ matLine (A μ x) t) (a0 S) := ⟨_, fun _ ↦ rfl⟩
  have hVa (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (μ x) :
      AnalyticAt ℂ (fun t ↦ (V t μ x : Mat)) (y * Complex.I) := by
    simp only [hV, DirectAction.move_eq_expMul]
    exact expMul_family_analyticAt _ (fun t ↦ (r (parameterLine w t)).P.Ub)
      (fun t μ x ↦ matLine (A μ x) t)
      (fun μ x ↦ FormationDomain.analyticAt_comp_parameterLine (hr.config μ x) (hw y hy))
      (fun _ _ ↦ hl _ _) μ x
  have hVr : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ x, V t μ x ∈ G.carrier := hnear.mono fun t ht μ x ↦ by
    simp only [hV, DirectAction.move_eq_expMul]
    exact expMul_mem_carrier (a0 S) (fun μ x ↦ matLine_real hG (hfree.form_mem μ x) t)
      (hr.config_mem _ ht (star_parameterLine_ofReal w t)) μ x
  -- the forms of the moved pairs and of the bases at each point of the segment
  have hex (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :=
    IsFreeField.exists_explicitConditions hρ hθ (h.below _ (hw y hy)) (h.explicit _ (hw y hy))
      (h.interior _ (hw y hy)) (h.gauge_eq _ (hw y hy) ▸ hfree.segment hU hy)
      (h.gauge_eq _ (hw y hy) ▸ hK.segment hU hy)
  choose! B hB using hex
  have : Nonempty (BaseForms N S) := ⟨⟨0, 0, 0, 0, 0⟩⟩
  choose! F₀ hF₀ using fun (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) ↦ h.base _ (hw y hy)
  have hlay {μ : Fin 4} {x} (hx : x ∈ bondsOf (fineSet S X) μ) : InLayer S Ω j j x :=
    ((h.interior _ h0).inLayer_iff (h.below _ h0).anti hx.1).2 rfl
  -- the forms are holomorphic along the line
  obtain ⟨B₁, hB₁, hB₁a, hB₁r⟩ := exists_analyticAt_form1_of_segment hG (V := V) (A := B) hU
    (fun y hy μ x _ ↦ hVa y hy μ x) (hVr.mono fun _ ht μ x _ ↦ ht μ x)
    (fun y hy μ x hx ↦ by rw [hV, ← h.gauge_eq _ (hw y hy)]; exact (hB y hy).rep μ x hx)
    (fun y hy ↦ (hB y hy).form_mem) fun y hy μ x hx ↦
      hρ.a0_mul_norm_le ((hB y hy).form_sup j x (hlay hx) μ hx)
  obtain ⟨B₂, hB₂, hB₂a, hB₂r⟩ := exists_analyticAt_form1_of_segment hG
    (V := fun t ↦ (r (parameterLine w t)).W) (A := fun y ↦ (F₀ y).base) hU
    (fun y hy μ x hx ↦ FormationDomain.analyticAt_comp_parameterLine (hr.base μ x hx) (hw y hy))
    (hnear.mono fun t ht ↦ hr.base_mem _ ht (star_parameterLine_ofReal w t))
    (fun y hy μ x hx ↦ by rw [← h.gauge_eq _ (hw y hy)]; exact (hF₀ y hy).form.rep μ x hx)
    (fun y hy ↦ (hF₀ y hy).form.form_mem) fun y hy μ x hx ↦
      hρ.a0_mul_norm_le ((hF₀ y hy).form.form_sup j x (hlay hx) μ hx)
  refine ⟨B₁ Complex.I, B₂ Complex.I, fun t ↦ ⟨j, Ω, X, V t, fun μ x ↦ matLine (J μ x) t, U⟩,
    fun t ↦ ⟨B₁ t, fun μ ν x ↦ matLine (K μ ν x) t, fun x ↦ matLine (ψ x) t,
      fun μ x ↦ matLine (p μ x) t, B₂ t⟩,
    by simp only [hV, matLine_apply_I, parameterLine_I], by simp only [matLine_apply_I],
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun y hy ↦ ⟨hVa y hy, fun _ _ ↦ hl _ _, ?_⟩, ?_, fun y hy ↦ ?_⟩
  · exact ⟨hB₁a y hy, fun _ _ _ _ _ ↦ hl _ _, fun _ _ ↦ hl _ _, fun _ _ _ ↦ hl _ _, hB₂a y hy⟩
  · filter_upwards [hVr, hB₁r, hB₂r] with t k₁ k₂ k₃
    exact ⟨fun μ x ↦ ⟨k₁ μ x, matLine_real hG (hJ μ x) t⟩, k₂,
      fun μ ν x hne hx ↦ matLine_real hG (hK.K_mem μ ν x hne hx) t,
      fun x hx ↦ matLine_real hG (hK.ψ_mem x hx) t,
      fun μ x hx ↦ matLine_real hG (hK.p_mem μ x hx) t, k₃⟩
  · have hz := hw y hy
    have hg := h.gauge_eq _ hz
    have hd := IsFreeField.isDeepPair (𝓡 := 𝓡) (hg ▸ hfree.segment hU hy) hfr (h.mem _ hz)
      (h.below _ hz) (h.explicit _ hz) (h.interior _ hz) (h.separated _ hz)
      (F₀ := ⟨0, 0, 0, 0, B₂ (y * Complex.I)⟩)
      ⟨(hF₀ y hy).form.congr_form (hB₂ y hy), (hF₀ y hy).regular⟩
      ((hB y hy).congr_form (hB₁ y hy))
    rw [hg, ← hV] at hd
    exact hd

/-- **Supplement `lem:free-field-pairs` over a formation of the kind (i), in the joined class**: let
the roots `r z`, `z ∈ F`, be a formation of the kind (i) of `𝔈°_j(X; θρ̄)` with the gauge field `U`,
holomorphic on all bonds (`IsHolomorphicRootFamily`), and let `F` contain the segment of the points
`Re w + i y Im w`, `-1 ≤ y ≤ 1`, of the parameter `w`. Let `𝐀` have values in `𝔤^c` on the bonds of
`X` and `a_j‖𝐀‖_∞, a_j²‖∇_U𝐀‖_∞ ≤ ρ̄₂ = c r̄₀` on `X` (`eq:free-field-pairs`), and let
`(e^{ia𝐀}𝐔₀(w), 𝐉)` with the real part `U` be a representative of `𝔘^c_j(X; α₀, α₁)`. Then this pair
on the bonds of `X`, with the gauge field `U`, is a pair of `𝔓_j(X)` in the reading `derivedOver`.

The parameter `w` lies in the domain `F`, which is open. A base at the edge of the domain, reached
only as the limit of an approach from `F`, is not covered here, while the Supplement covers it (the
equality in the bounds `eq:free-field-pairs` is covered).

Assumed of the numbers: `α₀ ≤ r̄₀/(2C_J)` (Core `eq:pairs-machinery`; the bound of `α₁` is not
used), the validity of the radii, and `13 C_α c ≤ (1 - θ)(1 - β)`, which the Supplement does not
ask; it follows from `θ ≤ 12/13` (`StepRadii.IsValid.thirteen_mul_le_of_theta_le`). -/
theorem IsKindOneFormation.freeField_mem_derivedOver
    (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r) (hr : IsHolomorphicRootFamily G X F r)
    (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β)) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hk : j ≤ S.k) (hw : ∀ y ∈ Icc (-1 : ℝ) 1, parameterLine w (y * Complex.I) ∈ F)
    {A J : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X A ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X U A ≤ c * r₀) {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X (move (r w).P.Ub A (a0 S)) J)
      (restrictSupport S (fineSet S X) U) A') :
    (restrictPair S X (move (r w).P.Ub A (a0 S)) J, restrictSupport S (fineSet S X) U) ∈
      derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X := by
  have hJ0 : 0 ≤ r₀ / ρ.CJ :=
    div_nonneg (hρ.ρ₀_nonneg 0) (zero_le_one.trans hρ.one_le_CJ)
  have hα : α₀ ≤ r₀ / ρ.CJ / 2 := by rwa [div_div, mul_comm]
  -- the second entry extended by zero from the bonds of `X`
  have hsize := isOfSize_restrict S hG Q.βd_pos.le subset_rfl le_rfl hk
    (fun μ x hx ↦ (configValue_on S (restrictSupport S (fineSet S X) U) hx).symm)
    (J' := formValue S X (restrictForm S X J)) (fun _ _ _ ↦ rfl) hrep.second_size
  rw [div_self (Lattices.sp_pos (k := S.k) S.Lpos j).ne', one_pow, one_mul] at hsize
  replace hsize := hsize.mono hα
  obtain ⟨-, K, ψ, p, hK⟩ := id hsize
  have hon (μ x) (hx : x ∈ bondsOf (fineSet S X) μ) :
      formValue S X (restrictForm S X A) μ x = A μ x := formValue_on S _ hx
  have hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X U (formValue S X (restrictForm S X A))
      (formValue S X (restrictForm S X J)) :=
    ⟨formValue_restrictForm_mem hA, by rwa [sup1On_congr hon], by rwa [supGradOn_congr hon],
      hsize.mono (half_le_self hJ0)⟩
  have hJ := formValue_restrictForm_mem (G := G) (X := X) (Af := J)
    fun μ x hx ↦ hrep.second_mem ⟨(μ, x), hx⟩
  obtain ⟨B, B₀, hjoin⟩ := h.joinedToReal_freeField (𝓡 := 𝓡) hr hρ hθ hw hfree hJ hK
  exact ⟨_, _, hjoin, (restrictSupport_move_formValue_restrictForm X _ _ _).symm,
    fun b _ ↦ (formValue_on S _ b.property).symm, rfl, A', hrep⟩

/-- **Supplement `lem:free-field-pairs`, the last clause, in the joined class**: over a formation of
the kind (i) whose domain contains its vertical segments, with holomorphic roots, let the field and
the second entry vary holomorphically along `F` on the bonds of `X`, with values in `𝔤` at the real
parameters, within the conditions of `IsKindOneFormation.freeField_mem_derivedOver` at every
parameter. Then the pairs `(e^{ia𝐀}𝐔₀, 𝐉)` on the bonds of `X` form a family along `F`, holomorphic
and real at its real parameters, and every member is a pair of `𝔓_j(X)` in the reading
`derivedOver`. The field and the base have the same parameters here; for a field on its own domain
see `IsKindOneFormation.freeField_prod_derivedOver`. `IsKindOneFormation.freeField` is the statement
for the larger class `deepRepOver`, on every formation domain. -/
theorem IsKindOneFormation.freeField_derivedOver
    (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r) (hr : IsHolomorphicRootFamily G X F r)
    (hF : F.HasVerticalSegments) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β)) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hk : j ≤ S.k) {A J : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) F)
    (hreal : ∀ z ∈ F, star z = z → ∀ b : XBonds S X,
      A z b.val.1 b.val.2 ∈ G.lie ∧ J z b.val.1 b.val.2 ∈ G.lie)
    (hA : ∀ z ∈ F, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A z μ x ∈ G.lieC)
    (hsup : ∀ z ∈ F, sp S.L S.k j * sup1On S X (A z) ≤ c * r₀)
    (hgrad : ∀ z ∈ F, sp S.L S.k j ^ 2 * supGradOn S X U (A z) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (move (r z).P.Ub (A z) (a0 S)) (J z))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
        (fun z ↦ restrictPair S X (move (r z).P.Ub (A z) (a0 S)) (J z)) ∧
      ∀ z ∈ F, (restrictPair S X (move (r z).P.Ub (A z) (a0 S)) (J z),
        restrictSupport S (fineSet S X) U) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X := by
  refine ⟨h.family_move hAJ hreal, fun z hz ↦ ?_⟩
  obtain ⟨A', hA'⟩ := hrep z hz
  exact h.freeField_mem_derivedOver hr hρ hθ hα₀ hk (hF z hz) (hA z hz) (hsup z hz) (hgrad z hz) hA'

/-- **Supplement `lem:free-field-pairs`, for independent parameters, in the joined class** (Core,
"Continuation along a formation": "for independent variables take the product with their balls or
polydiscs"): over a formation of the kind (i) along `F` with holomorphic roots, let the field and
the second entry vary holomorphically along another formation domain `F'`, with values in `𝔤` at its
real parameters, within the conditions of `IsKindOneFormation.freeField_mem_derivedOver` at every
pair of parameters of `F` and `F'`. Then the pairs form a family along the product `F.prod F'`, and
every member is a pair of `𝔓_j(X)` in the reading `derivedOver`. Only the domain `F` of the base is
asked to contain its vertical segments; `F'` is any formation domain.
`IsKindOneFormation.freeField_prod` is the statement for the larger class `deepRepOver`. -/
theorem IsKindOneFormation.freeField_prod_derivedOver {κ : Type*} [Finite κ]
    {F' : FormationDomain κ} (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hr : IsHolomorphicRootFamily G X F r) (hF : F.HasVerticalSegments)
    (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β)) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hk : j ≤ S.k) {A J : (κ → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun w ↦ (restrictForm S X (A w), restrictForm S X (J w))) F')
    (hreal : ∀ w ∈ F', star w = w → ∀ b : XBonds S X,
      A w b.val.1 b.val.2 ∈ G.lie ∧ J w b.val.1 b.val.2 ∈ G.lie)
    (hA : ∀ w ∈ F', ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A w μ x ∈ G.lieC)
    (hsup : ∀ w ∈ F', sp S.L S.k j * sup1On S X (A w) ≤ c * r₀)
    (hgrad : ∀ w ∈ F', sp S.L S.k j ^ 2 * supGradOn S X U (A w) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∀ w ∈ F', ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (move (r z).P.Ub (A w) (a0 S)) (J w))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) (F.prod F')
        (fun p ↦ restrictPair S X (move (r (FormationMap.fst F F' p)).P.Ub
          (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p))) ∧
      ∀ p ∈ F.prod F',
        (restrictPair S X (move (r (FormationMap.fst F F' p)).P.Ub
            (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p)),
          restrictSupport S (fineSet S X) U) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hmaps := (FormationMap.snd F F').mapsTo
  refine ⟨(h.comp (FormationMap.fst F F')).family_move (A := A ∘ FormationMap.snd F F')
    (J := J ∘ FormationMap.snd F F')
    (hAJ.comp (FormationMap.snd F F').differentiableOn hmaps)
    fun p hp hpr ↦ hreal _ (hmaps hp) ((FormationMap.snd F F').star_eq hp hpr), fun p hp ↦ ?_⟩
  have hz := (FormationMap.fst F F').mapsTo hp
  have hw := hmaps hp
  obtain ⟨A', hA'⟩ := hrep _ hz _ hw
  exact h.freeField_mem_derivedOver hr hρ hθ hα₀ hk (hF _ hz) (hA _ hw) (hsup _ hw) (hgrad _ hw) hA'

end Join

end CoreLean.WilsonLoop
