module

public import CoreLean.WilsonLoop.Core.ActivityRestrict
public import CoreLean.WilsonLoop.Core.ActivityTermConstants
public import CoreLean.WilsonLoop.Core.ConditionedTermContinuous
public import CoreLean.WilsonLoop.Core.MarkedPolymerSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The activities are continuous in a parameter of the data — `lem:activity-parameters`(ii)

Let the data of a fluctuation integral depend on a parameter `h`, with constants which do not (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:activity-parameters`(ii)): the potentials and the
marked factors are continuous in `h` where they are defined, and every cut-off `χ_b(X)` is, for
almost every `X`.  Then `f(Z₀; s)` is continuous in `(h, s)`, hence continuous in `h` uniformly for
`s` in compact subsets of the polydisc of `lem:activity-term`, and the activities `𝖧_{𝔊'}(Z)` are
continuous in `h`.

The proof is the Core's, by dominated convergence (`lem:activity-term`, its last statement and the
step F of its proof), which `ConditioningOperators.tendsto_condIntegral` contains; here the
operators and the mean may depend on `h` too.

## Main definitions

* `FluctuationGeometry.IsContinuousDataAt`: the potentials and the marked factors are continuous in
  `h` at `h₀`, at every field below the threshold near `h₀`.

## Main statements

* `IsActivitySetting.continuousAt_factorTerm`: the integrand `𝔠 𝖬_𝐃 𝒳` is continuous in `h` at every
  field at which `𝔠` is.
* `IsActivitySetting.continuousWithinAt_factorParamTerm`: **the last statement of
  `lem:activity-term`**: `f_{𝐃,P,𝔠}(s)` is continuous in `(h, s)`, with a mean;
  `tendstoUniformlyOn_factorParamTerm`: in `h`, uniformly for `s` in compact sets.
* `IsActivitySetting.continuousWithinAt_paramTerm`, `tendstoUniformlyOn_paramTerm`: `f(Z₀; s)` is
  continuous in `(h, s)`, and in `h` uniformly for `s` in compact sets.
* `IsActivitySetting.continuousAt_activity_paramTerm`,
  `continuousAt_activity_activityRestrict_paramTerm`: the activities, at the background and in the
  case (b), with a mean.
* `IsActivitySetting.tendstoUniformlyOn_restrictParamTerm`,
  `continuousAt_activity_restrictParamTerm`,
  `continuousAt_activity_activityRestrict_restrictParamTerm`:
  **`lem:activity-parameters`(ii)**, for the activities `𝖧_{𝔊'}(Z)` of every sub-family `𝔊'`.

## Implementation notes

* **The bound `𝗍(h) ≥ 𝗍₀` of the Core is not needed**: `1` is a bound of the factor of the cut-offs
  which does not depend on `h`, and the continuity does not use the small factor of `P`.
* **The activities** are finite sums of values of `f(Z₀; ·)` at the corners of unit boxes
  (`ParamExp.coeff_eq_boxDiff`), so that Cauchy's formula is not needed.
* **Where the potentials are defined.**  The data are total functions of the field, and the Core's
  potentials are defined below the threshold `𝗍(h)`.  The continuity at `h₀` is asked at the fields
  below the threshold for all `h` near `h₀`, as in `lem:activity-term`.

## References

* Core, `lem:activity-parameters`(ii) and its proof, `lem:activity-term` (the last statement and the
  step F of the proof), `def:fluctuation-activities`, `def:data-mean`(ii).
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap Filter Topology Finset Module

noncomputable section

universe u

namespace CoreLean

namespace WilsonLoop

/-- **The activity `𝖧(Z)` of a family `f(Z₀; ·)` is continuous in a parameter** if, for the pairs
`(Z, Z₀)`, the functions `f(Z₀; ·)` are analytic near the unit box of the parameters `Z \ Z'₀` and
continuous in the parameter at every point of the box. -/
theorem continuousAt_activity {𝓗 E' : Type*} [TopologicalSpace 𝓗] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {f : 𝓗 → Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx} {h₀ : 𝓗}
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ → ∀ h,
      AnalyticOnNhd ℂ (f h Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hc : ∀ Z₀, IsActivityPair g G Z Z₀ →
      ∀ s ∈ ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0,
        ContinuousAt (fun h ↦ f h Z₀ s) h₀) :
    ContinuousAt (fun h ↦ activity g G (f h) Z) h₀ :=
  tendsto_finsetSum _ fun Z₀ hZ₀ ↦ by
    have hp := mem_activityPairs.1 hZ₀
    exact ParamExp.tendsto_coeff (.of_forall (hf Z₀ hp)) (hf Z₀ hp h₀) (hc Z₀ hp)

/-! ### Data which depend continuously on a parameter -/

section Data

variable {T F P ι 𝔊 Q 𝓗 : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq Q]
  [∀ G, NormedAddCommGroup (E G)] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace 𝓗]

/-- **The potentials and the marked factors are continuous in `h` at `h₀`**, at the parameter
`λ = l` (Core, `lem:activity-term`, its last statement: "continuous in `h` at every `λ` and `A` at
which they are defined for all `h` near `h₀`"; `lem:activity-parameters`(ii)): at every field `A`
which, for `h` near `h₀`, is below the threshold `𝗍(h)` on the bonds of the domain, or of the marked
set.  The domains and the marked sets do not depend on `h`: they are those of `K`. -/
structure FluctuationGeometry.IsContinuousDataAt (K : FluctuationGeometry T ι 𝔊 Q)
    (ν : Seminorm ℝ F) (t : 𝓗 → ℝ) (D : 𝓗 → FluctuationData T F P ι 𝔊 E) (l : P) (h₀ : 𝓗) :
    Prop where
  /-- The potentials are continuous where they are defined near `h₀`. -/
  continuousAt_potential : ∀ y (A : T → F),
    (∀ᶠ h in 𝓝 h₀, ∀ b ∈ K.bondsIn (K.domainCubes y), ν (A b) < t h) →
      ContinuousAt (fun h ↦ (D h).potential y l A) h₀
  /-- The marked factors are continuous where they are defined near `h₀`. -/
  continuousAt_marked : ∀ G (A : T → F),
    (∀ᶠ h in 𝓝 h₀, ∀ b ∈ K.bondsIn (K.markedCubes G), ν (A b) < t h) →
      ContinuousAt (fun h ↦ (D h).marked G l A) h₀

variable {K : FluctuationGeometry T ι 𝔊 Q} {ν : Seminorm ℝ F} {t : 𝓗 → ℝ}
  {D : 𝓗 → FluctuationData T F P ι 𝔊 E} {l : P} {h₀ : 𝓗}

/-- Data with fewer marked factors are continuous in the parameter. -/
theorem FluctuationGeometry.IsContinuousDataAt.comapMarks {𝔊' : Type*}
    (hD : K.IsContinuousDataAt ν t D l h₀) (f : 𝔊' → 𝔊) :
    (K.comapMarks f).IsContinuousDataAt ν t (fun h ↦ (D h).comapMarks f) l h₀ :=
  ⟨hD.continuousAt_potential, fun G ↦ hD.continuousAt_marked (f G)⟩

/-- **The factor of the cut-offs of a pair is continuous in the parameter at almost every field** on
the bonds of `Z₀(𝐃, P)` if every cut-off is at almost every `X` (Core, the proof of
`lem:activity-parameters`(ii): "the exceptional set being a finite union of the null sets of the
single bonds"). -/
theorem FluctuationData.ae_continuousAt_cutoffFactor {T F P ι 𝔊 Q 𝓗 : Type*} {E : 𝔊 → Type*}
    [Fintype T] [DecidableEq Q] [Fintype 𝔊] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace 𝓗] (K : FluctuationGeometry T ι 𝔊 Q) {D : 𝓗 → FluctuationData T F P ι 𝔊 E}
    {h₀ : 𝓗} (hχ : ∀ b, ∀ᵐ X : F, ContinuousAt (fun h ↦ (D h).cutoff b X) h₀) (𝒟 : Finset ι)
    (B : Finset T) :
    ∀ᵐ A : K.bondsIn (K.pairUnion 𝒟 B) → F, ContinuousAt
      (fun h ↦ ((D h).cutoffFactor K 𝒟 B (extendByZero ℝ F (↑) A) : ℂ)) h₀ := by
  have h : ∀ᵐ A : K.bondsIn (K.pairUnion 𝒟 B) → F, ∀ b : K.bondsIn (K.pairUnion 𝒟 B),
      ContinuousAt (fun h ↦ (D h).cutoff (b : T) (A b)) h₀ :=
    ae_all_iff.2 fun b ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : K.bondsIn (K.pairUnion 𝒟 B) ↦ (volume : Measure F)) b).ae (hχ b)
  filter_upwards [h] with A hA
  have hA' : ∀ b ∈ K.bondsIn (K.pairUnion 𝒟 B),
      ContinuousAt (fun h ↦ (D h).cutoff b (extendByZero ℝ F (↑) A b)) h₀ := fun b hb ↦ by
    have hb' : extendByZero ℝ F (↑) A b = A ⟨b, hb⟩ :=
      extendByZero_apply_apply Subtype.val_injective A ⟨b, hb⟩
    simpa only [hb'] using hA ⟨b, hb⟩
  refine Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul ?_).mul ?_)
  · exact tendsto_finsetProd _ fun b hb ↦ hA' b
      (FluctuationGeometry.bondsIn_mono (K.baseUnion_subset_pairUnion 𝒟 B) hb)
  · exact tendsto_finsetProd _ fun b hb ↦
      (hA' b (K.subset_bondsIn_pairUnion 𝒟 B hb)).const_sub 1

end Data

/-- Operators with the bounds of the walk expansions on the polydisc are continuous in `s` there, at
every `λ ∈ 𝓛`: they are holomorphic in `(s, λ)`. -/
theorem IsActivityOperators.continuousOn {T F W ι 𝔊 P : Type*} [Fintype T] [DecidableEq T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {c : FibrePairing F W}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
    {σ : Finset G.Idx} {κ₁ γ η CB : ℝ} {𝓛 : Set P} {l : P}
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB) (hl : l ∈ 𝓛) :
    ContinuousOn (O l Z₀) (CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) :=
  (ConditioningOperators.IsWalkBoundedOn.continuousOn hO).comp
    (f := fun s : G.Idx → ℂ ↦ (s, l)) (by fun_prop) fun _ hs ↦ ⟨hs, hl⟩

/-! ### The integrand -/

namespace IsActivitySetting

section Integrand

variable {T F P ι 𝔊 E' Q 𝓗 : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [TopologicalSpace 𝓗] {K : FluctuationGeometry T ι 𝔊 Q}
  {D : 𝓗 → FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV κ₁ δI M Xsup cA CA : ℝ} {t : 𝓗 → ℝ} {l : P} {h₀ : 𝓗} {𝒟 : Finset ι}
  {𝔠 : 𝓗 → (T → F) → ℂ} {A : T → F}

/-- **The integrand `𝔠 𝖬_𝐃 𝒳` is continuous in the parameter** at every field at which `𝔠` is (Core,
`lem:activity-term`, the proof, step F), for factors `𝔠_h` which vanish unless the field is below
`𝗍(h)` on `Y₀(𝐃)`.  Where `𝔠_{h₀}(A) ≠ 0`, `𝔠_h(A) ≠ 0` near `h₀`, so that the field is below the
threshold and the potentials and the marked factors are continuous; where `𝔠_{h₀}(A) = 0`, the other
factors are bounded uniformly (`norm_factorTerm_le_norm_mul`). -/
theorem continuousAt_factorTerm
    (hS : ∀ h, IsActivitySetting K (D h) m ν 𝓛 κ E₀ εV (t h) κ₁ δI M Xsup cA CA) (hl : l ∈ 𝓛)
    (hD : K.IsContinuousDataAt ν t D l h₀)
    (h𝔠 : ∀ h, (∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t h ≤ ν (A b)) → 𝔠 h A = 0)
    (hA : ContinuousAt (fun h ↦ 𝔠 h A) h₀) :
    ContinuousAt (fun h ↦ (D h).factorTerm m l (𝔠 h) 𝒟 A) h₀ := by
  by_cases h0 : 𝔠 h₀ A = 0
  · have hlim := hA.norm.mul_const (activityBound K 𝒟 ∅ κ E₀ εV M Xsup 1 cA *
      Real.exp (4 * PolymerGrid.D7 * (cA / M ^ 4) * ∑ b ∈ K.bondsIn (K.baseUnion 𝒟), ‖A b‖ ^ 2))
    simp only [ContinuousAt, h0, norm_zero, zero_mul] at hlim
    rw [ContinuousAt, FluctuationData.factorTerm_def, h0, zero_mul, zero_smul]
    exact squeeze_zero_norm (fun h ↦ (hS h).norm_factorTerm_le_norm_mul hl (h𝔠 h) subset_rfl) hlim
  have hlt : ∀ᶠ h in 𝓝 h₀, ∀ b ∈ K.bondsIn (K.baseUnion 𝒟), ν (A b) < t h :=
    (hA.eventually_ne h0).mono fun h hne b hb ↦
      lt_of_not_ge fun hle ↦ hne (h𝔠 h ⟨b, hb, hle⟩)
  have hV : ∀ y ∈ 𝒟, ContinuousAt (fun h ↦ Complex.exp ((D h).potential y l A) - 1) h₀ :=
    fun y hy ↦ (hD.continuousAt_potential y A (hlt.mono fun h hh b hb ↦ hh b
      (FluctuationGeometry.bondsIn_mono (K.domainCubes_subset_baseUnion hy) hb))).cexp.sub_const 1
  have hX : ContinuousAt (fun h G ↦ (D h).marked G l A) h₀ :=
    continuousAt_pi.2 fun G ↦ hD.continuousAt_marked G A (hlt.mono fun h hh b hb ↦ hh b
      (FluctuationGeometry.bondsIn_mono ((K.markedCubes_subset_markedUnion (mem_univ G)).trans
        (K.markedUnion_subset_baseUnion 𝒟)) hb))
  simp only [FluctuationData.factorTerm_def, FluctuationData.mayerTerm_eq_prod]
  exact (hA.mul (tendsto_finsetProd _ hV)).smul (m.cont.continuousAt.comp hX)

end Integrand

/-! ### The terms and `f(Z₀; s)` -/

section Term

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' 𝓗 : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  [TopologicalSpace 𝓗] [FirstCountableTopology 𝓗] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : 𝓗 → FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P} {c : FibrePairing F W}
  {γf CB κ E₀ εV κ₁ δI M Xsup K𝔠 cA CA : ℝ} {t : 𝓗 → ℝ} {a : 𝓗 → (T → F) × (T → F)}
  {O : 𝓗 → P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {𝔠 : 𝓗 → (T → F) → ℂ} {l : P} {h₀ : 𝓗} {s₀ : G.Idx → ℂ}

section

variable
  (hS : ∀ h, IsActivitySetting K (D h) m ν 𝓛 κ E₀ εV (t h) κ₁ δI M Xsup cA CA) (hγ : 0 < γf)
  (hCB : 0 ≤ CB) (hcA : cA ≤ activityThreshold γf CB (finrank ℝ F)) (hl : l ∈ 𝓛)
  (hO : ∀ h, IsActivityOperators c K (O h) Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
  (hOc : ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2)
    (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s₀))
  (ha : ContinuousAt a h₀) (hD : K.IsContinuousDataAt ν t D l h₀)
include hS hγ hCB hcA hl hO hOc ha hD

/-- **`lem:activity-term`, its last statement** (Core; the step F of the proof), with operators and
a mean which depend on the parameter `h` too: in the setting of the lemma at every `h`, with
constants which do not depend on `h`, and for factors `𝔠_h` of `eq:activity-term-general` with one
`K_𝔠`, let the potentials and the marked factors be continuous at `h₀` where they are defined,
`𝔠_h(A)` at almost every field `A` on the bonds of `Z₀`, the mean, and the operators in `(h, s)`.
Then the term `f_{𝐃,P,𝔠}(s)` is continuous in `(h, s)` at `(h₀, s₀)`, `s` within the polydisc of
the lemma. -/
theorem continuousWithinAt_factorParamTerm
    (h𝔠 : ∀ h, K.IsActivityFactor ν 𝒟 Z₀ (t h) (cA / M ^ 4) K𝔠 (𝔠 h))
    (h𝔠c : ∀ᵐ A : K.bondsIn Z₀ → F, ContinuousAt (fun h ↦ 𝔠 h (extendByZero ℝ F (↑) A)) h₀)
    (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀) :
    ContinuousWithinAt
      (fun p : 𝓗 × (G.Idx → ℂ) ↦ (D p.1).factorParamTerm K m c (O p.1) l (a p.1) (𝔠 p.1) 𝒟 Z₀ p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s₀) := by
  have hn := isCondSmall_of_le_activityThreshold hγ hCB (hS h₀).cA_pos hcA (hS h₀).one_le_M
  have hfst : Tendsto Prod.fst (𝓝[Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ
      (Real.exp (κ₁ + 1))] (h₀, s₀)) (𝓝 h₀) := continuousWithinAt_fst
  have hr : Continuous (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict :
      (T → F) × (T → F) → _) :=
    (Finset.continuous_restrict _).prodMap (Finset.continuous_restrict _)
  refine ConditioningOperators.tendsto_condIntegral (V := activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA)
    hOc ((hr.tendsto (a h₀)).comp (ha.tendsto.comp hfst)) ?_
    (eventually_nhdsWithin_of_forall fun p hp ↦ (hO p.1).isWalkBounded (p.2, l) ⟨hp.2, hl⟩) hn
    (.of_forall fun p ↦
      (hS p.1).aestronglyMeasurable_factorTerm_extendByZero hl (h𝔠 p.1).measurable 𝒟)
    (.of_forall fun p A ↦ (hS p.1).norm_factorTerm_extendByZero_le hl (h𝔠 p.1) hZ₀ A)
  filter_upwards [h𝔠c] with A hA
  exact (continuousAt_factorTerm hS hl hD (fun h ↦ (h𝔠 h).eq_zero_of_le _) hA).tendsto.comp hfst

/-- **The term `f_{𝐃,P}(s)` of `eq:mayer-resummed` is continuous in `(h, s)`** (Core, the proof of
`lem:activity-parameters`(ii)): the case of `continuousWithinAt_factorParamTerm` of the factor of
the cut-offs, if every cut-off `χ_b(X)` is continuous at `h₀` for almost every `X`. -/
theorem continuousWithinAt_pairParamTerm
    (hχ : ∀ b, ∀ᵐ X : F, ContinuousAt (fun h ↦ (D h).cutoff b X) h₀) {B : Finset T}
    (hZ : K.pairUnion 𝒟 B = Z₀) :
    ContinuousWithinAt
      (fun p : 𝓗 × (G.Idx → ℂ) ↦ (D p.1).pairParamTerm K m c (O p.1) l (a p.1) 𝒟 B p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s₀) := by
  subst hZ
  exact continuousWithinAt_factorParamTerm (𝔠 := fun h A ↦ ((D h).cutoffFactor K 𝒟 B A : ℂ))
    hS hγ hCB hcA hl hO hOc ha hD
    (fun h ↦ ((hS h).isActivityFactor_cutoffFactor 𝒟 B).mono_const
      (pow_le_one₀ cutoffWeight_pos.le (cutoffWeight_le_one (hS h).cA_pos.le)))
    (FluctuationData.ae_continuousAt_cutoffFactor K hχ 𝒟 B) (K.baseUnion_subset_pairUnion 𝒟 B)

/-- **`f(Z₀; s)` is continuous in `(h, s)`** (Core, the proof of `lem:activity-parameters`(ii)),
with operators and a mean which depend on `h` too: under the hypotheses of
`continuousWithinAt_factorParamTerm`, if every cut-off `χ_b(X)` is continuous at `h₀` for almost
every `X`.  It is the finite sum of its terms `f_{𝐃,P}(s)`. -/
theorem continuousWithinAt_paramTerm
    (hs₀ : s₀ ∈ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)))
    (hχ : ∀ b, ∀ᵐ X : F, ContinuousAt (fun h ↦ (D h).cutoff b X) h₀) :
    ContinuousWithinAt
      (fun p : 𝓗 × (G.Idx → ℂ) ↦ (D p.1).paramTerm K m c (O p.1) l (a p.1) Z₀ p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s₀) := by
  have heq : ∀ (h : 𝓗), ∀ s ∈ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)),
      (D h).paramTerm K m c (O h) l (a h) Z₀ s =
        K.pairSum (fun 𝒟 B ↦ (D h).pairParamTerm K m c (O h) l (a h) 𝒟 B s) Z₀ := fun h s hs ↦ by
    refine (D h).paramTerm_eq_sum_pairParamTerm K m c (O h) l (a h) Z₀ s fun 𝒟 B _ hZ ↦ ?_
    subst hZ
    exact (hS h).isCondIntegrable_factorTerm hγ hCB hcA
      ((hS h).isActivityFactor_cutoffFactor 𝒟 B) (K.baseUnion_subset_pairUnion 𝒟 B) (hO h)
      ⟨hs, hl⟩ _
  refine ContinuousWithinAt.congr (f := fun p : 𝓗 × (G.Idx → ℂ) ↦
    K.pairSum (fun 𝒟 B ↦ (D p.1).pairParamTerm K m c (O p.1) l (a p.1) 𝒟 B p.2) Z₀) ?_
    (fun p hp ↦ heq p.1 p.2 hp.2) (heq h₀ s₀ hs₀)
  exact tendsto_finsetSum _ (FluctuationGeometry.forall_mem_pairsOf.2 fun 𝒟 B _ hZ ↦
    continuousWithinAt_pairParamTerm hS hγ hCB hcA hl hO hOc ha hD hχ hZ)

end

section

variable
  (hS : ∀ h, IsActivitySetting K (D h) m ν 𝓛 κ E₀ εV (t h) κ₁ δI M Xsup cA CA) (hγ : 0 < γf)
  (hCB : 0 ≤ CB) (hcA : cA ≤ activityThreshold γf CB (finrank ℝ F)) (hl : l ∈ 𝓛)
  (hD : K.IsContinuousDataAt ν t D l h₀)
  (hχ : ∀ b, ∀ᵐ X : F, ContinuousAt (fun h ↦ (D h).cutoff b X) h₀)
include hS hγ hCB hcA hl hD hχ

omit hχ in
/-- **The term `f_{𝐃,P,𝔠}(s)` is continuous in `h`, uniformly for `s` in compact subsets of the
polydisc** of `lem:activity-term` (Core, its last statement), under the hypotheses of
`continuousWithinAt_factorParamTerm` at every point of the compact set. -/
theorem tendstoUniformlyOn_factorParamTerm
    (hO : ∀ h, IsActivityOperators c K (O h) Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    {S : Set (G.Idx → ℂ)} (hSc : IsCompact S)
    (hSU : S ⊆ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)))
    (hOc : ∀ s ∈ S, ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s))
    (ha : ContinuousAt a h₀)
    (h𝔠 : ∀ h, K.IsActivityFactor ν 𝒟 Z₀ (t h) (cA / M ^ 4) K𝔠 (𝔠 h))
    (h𝔠c : ∀ᵐ A : K.bondsIn Z₀ → F, ContinuousAt (fun h ↦ 𝔠 h (extendByZero ℝ F (↑) A)) h₀)
    (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀) :
    TendstoUniformlyOn (fun h ↦ (D h).factorParamTerm K m c (O h) l (a h) (𝔠 h) 𝒟 Z₀)
      ((D h₀).factorParamTerm K m c (O h₀) l (a h₀) (𝔠 h₀) 𝒟 Z₀) (𝓝 h₀) S :=
  hSc.tendstoUniformlyOn_of_continuousWithinAt_prod fun s hs ↦
    (continuousWithinAt_factorParamTerm hS hγ hCB hcA hl hO (hOc s hs) ha hD h𝔠 h𝔠c hZ₀).mono
      (Set.prod_mono subset_rfl hSU)

/-- **`f(Z₀; s)` is continuous in `h`, uniformly for `s` in compact subsets of the polydisc** of
`lem:activity-term` (Core, `lem:activity-parameters`(ii), first conclusion), with operators and a
mean which depend on `h` too. -/
theorem tendstoUniformlyOn_paramTerm
    (hO : ∀ h, IsActivityOperators c K (O h) Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    {S : Set (G.Idx → ℂ)} (hSc : IsCompact S)
    (hSU : S ⊆ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)))
    (hOc : ∀ s ∈ S, ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s))
    (ha : ContinuousAt a h₀) :
    TendstoUniformlyOn (fun h ↦ (D h).paramTerm K m c (O h) l (a h) Z₀)
      ((D h₀).paramTerm K m c (O h₀) l (a h₀) Z₀) (𝓝 h₀) S :=
  hSc.tendstoUniformlyOn_of_continuousWithinAt_prod fun s hs ↦
    (continuousWithinAt_paramTerm hS hγ hCB hcA hl hO (hOc s hs) ha hD (hSU hs) hχ).mono
      (Set.prod_mono subset_rfl hSU)

/-- `f(Z₀; s)` is continuous in `h` at every `s` in the polydisc. -/
theorem continuousAt_paramTerm
    (hO : ∀ h, IsActivityOperators c K (O h) Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hs₀ : s₀ ∈ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)))
    (hOc : ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2)
      (Set.univ ×ˢ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) (h₀, s₀))
    (ha : ContinuousAt a h₀) :
    ContinuousAt (fun h ↦ (D h).paramTerm K m c (O h) l (a h) Z₀ s₀) h₀ :=
  (tendstoUniformlyOn_paramTerm hS hγ hCB hcA hl hD hχ hO isCompact_singleton
    (Set.singleton_subset_iff.2 hs₀) (by simpa using hOc) ha).tendsto_at (Set.mem_singleton s₀)

variable [CompleteSpace E'] {ã : 𝓗 → P → (T → F) × (T → F)} {Z : Finset G.Idx}
  {C : 𝓗 → Finset ι → Finset T → ℝ}

/-- **The activities are continuous in `h`** (Core, `lem:activity-parameters`(ii), second
conclusion), at the background, with operators and a mean `ã_h(λ)` which depend on `h` too, the
terms with the mean being holomorphic and bounded at every `h` (`IsFactorTermBoundedOn`:
`lem:activity-term`, or `lem:data-mean`(iii) with a mean). -/
theorem continuousAt_activity_paramTerm
    (hO : ∀ h, IsBackgroundActivityOperators c K (O h) κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hOc : ∀ Z₀ : Finset g.Idx, Z₀.Nonempty → ∀ s ∈ CubeGrid.activityPolydisc g G Z₀
      (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1)),
        ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2) (Set.univ ×ˢ
          CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ
            (Real.exp (κ₁ + 1))) (h₀, s))
    (ha : ContinuousAt (fun h ↦ ã h l) h₀)
    (hb : ∀ h 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      (D h).IsFactorTermBoundedOn K m c (O h) (ã h) (fun A ↦ ((D h).cutoffFactor K 𝒟 B A : ℂ)) 𝒟
        (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛) (C h 𝒟 B)) :
    ContinuousAt (fun h ↦ activity g G ((D h).paramTerm K m c (O h) l (ã h l)) Z) h₀ := by
  have hbox := fun Z₀ ↦ (hS h₀).unitBox_subset_activityPolydisc_compl (G := G) Z₀
    (Z \ CubeGrid.activityCentre g G Z₀)
  exact continuousAt_activity (fun Z₀ hZ₀ h ↦
    (FluctuationData.analyticOnNhd_paramTerm_of_isFactorTermBoundedOn (hb h) hZ₀.nonempty hl).mono
      (hbox Z₀)) fun Z₀ hZ₀ s hs ↦ continuousAt_paramTerm hS hγ hCB hcA hl hD hχ
        (fun h ↦ hO h Z₀ hZ₀.nonempty) (hbox Z₀ hs) (hOc Z₀ hZ₀.nonempty s (hbox Z₀ hs)) ha

/-- **The activities of the case (b) are continuous in `h`** (Core, `lem:activity-parameters`(ii),
last sentence): as `continuousAt_activity_paramTerm`, for the activity `𝖧(Z)` formed at a quadruple
of the case (b) for `Z` (`activityRestrict`), with the operators and the terms of the activity pairs
of `Z` on the polydiscs of the parameters of `Z \ Z'₀`. -/
theorem continuousAt_activity_activityRestrict_paramTerm
    (hO : ∀ h, IsActivityOperatorsOn c K (O h) Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hOc : ∀ Z₀, IsActivityPair g G Z Z₀ → ∀ s ∈ CubeGrid.activityPolydisc g G Z₀
      (Z \ CubeGrid.activityCentre g G Z₀) (Real.exp (κ₁ + 1)),
        ContinuousWithinAt (fun p : 𝓗 × (G.Idx → ℂ) ↦ O p.1 l Z₀ p.2) (Set.univ ×ˢ
          CubeGrid.activityPolydisc g G Z₀ (Z \ CubeGrid.activityCentre g G Z₀)
            (Real.exp (κ₁ + 1))) (h₀, s))
    (ha : ContinuousAt (fun h ↦ ã h l) h₀)
    (hb : ∀ h 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      (D h).IsFactorTermBoundedOn K m c (O h) (ã h) (fun A ↦ ((D h).cutoffFactor K 𝒟 B A : ℂ)) 𝒟
        (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛) (C h 𝒟 B)) :
    ContinuousAt (fun h ↦ activity g G
      (activityRestrict g G Z ((D h).paramTerm K m c (O h) l (ã h l))) Z) h₀ := by
  refine continuousAt_activity (fun Z₀ hZ₀ h ↦
    (FluctuationData.analyticOnNhd_activityRestrict_paramTerm_of_isFactorTermBoundedOn (hb h) hZ₀
      hl).mono ((hS h₀).unitBox_subset_activityPolydisc_compl Z₀ _)) fun Z₀ hZ₀ s hs ↦ ?_
  simp only [activityRestrict_of_isActivityPair hZ₀]
  have hs' := CubeGrid.unitBox_subset_activityPolydisc Z₀ _ (hS h₀).one_lt_exp
    (ParamExp.piecewise_zero_mem_unitBox (Z \ CubeGrid.activityCentre g G Z₀) hs)
  exact continuousAt_paramTerm hS hγ hCB hcA hl hD hχ (fun h ↦ hO h Z₀ hZ₀) hs'
    (hOc Z₀ hZ₀ _ hs') ha

end

end Term

/-! ### `lem:activity-parameters`(ii) -/

section Core

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' E'' : Type u} {𝓗 : Type*} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup E'']
  [NormedSpace ℂ E''] {n : ℕ} [NeZero n] [TopologicalSpace 𝓗] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : 𝓗 → FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P} {c : FibrePairing F W}
  {γf CB κ E₀ εV κ₁ δI M Xsup cA CA : ℝ} {t : 𝓗 → ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {l : P} {h₀ : 𝓗} {Z : Finset G.Idx}
  (hS : ∀ h, IsActivitySetting K (D h) m ν 𝓛 κ E₀ εV (t h) κ₁ δI M Xsup cA CA)
  (hX : ∀ G, ∃ C, ∀ h, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ (D h).markedBonds G, ν (A b) < t h) →
    ‖(D h).marked G l A‖ ≤ C)
  (S : Set 𝔊) [Fintype S] (f : ContinuousMultilinearMap ℂ (fun x : S ↦ E x) E'')
include hS hX

omit [FiniteDimensional ℝ F] [BorelSpace F] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, BorelSpace (E G)] [TopologicalSpace 𝓗] [DecidableEq T] [NeZero n] in
/-- The setting of `lem:activity-term` for the data with the marked factors of a sub-family `𝔊'`,
with one bound of their product for all `h`, if every marked factor is bounded uniformly in `h`
(Core, `lem:activity-parameters`(ii): "the suprema `‖𝒳_G‖_sup` are bounded uniformly in `h`"). -/
theorem exists_isActivitySetting_restrictMarks :
    ∃ Xsup', ∀ h, IsActivitySetting (K.restrictMarks S) ((D h).restrictMarks S) f ν 𝓛 κ E₀ εV (t h)
      κ₁ δI M Xsup' cA CA := by
  choose C hC using hX
  refine ⟨‖f‖ * ∏ x : S, C x, fun h ↦ (hS h).comapMarks Subtype.val fun l hl A hA ↦
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ hC x h l hl A (hA x)

variable [FirstCountableTopology 𝓗] (hγ : 0 < γf)
  (hcA : cA ≤ activityThreshold γf |CB| (finrank ℝ F)) (hl : l ∈ 𝓛)
  (hD : K.IsContinuousDataAt ν t D l h₀)
  (hχ : ∀ b, ∀ᵐ X : F, ContinuousAt (fun h ↦ (D h).cutoff b X) h₀)
include hγ hcA hl hD hχ

/-- **`lem:activity-parameters`(ii)** (Core), first conclusion: for data which depend on `h`, in the
setting of `lem:activity-term` with constants `κ, E₀, ε_V` which do not, marked factors bounded
uniformly in `h`, potentials and marked factors continuous at `h₀` where they are defined, and
cut-offs `χ_b(X)` continuous at `h₀` for almost every `X`, the function `f(Z₀; s)` of the data with
the marked factors of any sub-family `𝔊' = S` is continuous in `h` at `h₀`, uniformly for `s` in
compact subsets of the polydisc of `lem:activity-term`.  The operators do not depend on `h`; those
of a quadruple of the case (b) are allowed.  It is the case of `tendstoUniformlyOn_paramTerm`
without a mean. -/
theorem tendstoUniformlyOn_restrictParamTerm
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    {S' : Set (G.Idx → ℂ)} (hSc : IsCompact S')
    (hSU : S' ⊆ CubeGrid.activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1))) :
    TendstoUniformlyOn (fun h ↦ (D h).restrictParamTerm K S f c O l 0 Z₀)
      ((D h₀).restrictParamTerm K S f c O l 0 Z₀) (𝓝 h₀) S' := by
  obtain ⟨Xsup', hS'⟩ := exists_isActivitySetting_restrictMarks hS hX S f
  exact tendstoUniformlyOn_paramTerm (a := fun _ ↦ 0) (O := fun _ ↦ O) hS' hγ (abs_nonneg CB) hcA hl
    (hD.comapMarks Subtype.val) hχ (fun _ ↦ hO.mono_consts le_rfl le_rfl (le_abs_self CB)) hSc hSU
    (fun s hs ↦ (hO.continuousOn hl).comp continuousOn_snd Set.mapsTo_snd_prod (h₀, s)
      ⟨Set.mem_univ _, hSU hs⟩) continuousAt_const

variable [CompleteSpace E''] (hCA : 2 ≤ CA)
include hCA

/-- **`lem:activity-parameters`(ii)** (Core), second conclusion: under the hypotheses of
`tendstoUniformlyOn_restrictParamTerm`, with the operators of the background, the activities
`𝖧_{𝔊'}(Z)` of every sub-family `𝔊' = S` of the marks are continuous in `h` at `h₀`. -/
theorem continuousAt_activity_restrictParamTerm
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) :
    ContinuousAt (fun h ↦ activity g G ((D h).restrictParamTerm K S f c O l 0) Z) h₀ := by
  obtain ⟨Xsup', hS'⟩ := exists_isActivitySetting_restrictMarks hS hX S f
  have hc := isActivityTermConstants_of_le_activityThreshold.{u} (c := c) hγ (hS h₀).cA_pos hcA hCA
  exact continuousAt_activity_paramTerm (ã := fun _ _ ↦ 0) (O := fun _ ↦ O) hS' hγ (abs_nonneg CB)
    hcA hl (hD.comapMarks Subtype.val) hχ
    (fun _ ↦ hO.mono_consts le_rfl le_rfl (le_abs_self CB))
    (fun Z₀ hZ₀ s hs ↦ ((hO Z₀ hZ₀).continuousOn hl).comp continuousOn_snd Set.mapsTo_snd_prod
      (h₀, s) ⟨Set.mem_univ _, hs⟩) continuousAt_const
    fun h 𝒟 B hB hZ₀ ↦ hc.isFactorTermBoundedOn_pair (hS' h) hB hZ₀ disjoint_compl_left (hO _ hZ₀)

/-- **`lem:activity-parameters`(ii)** (Core), last sentence: the activities `𝖧_{𝔊'}(Z)` formed at a
fixed quadruple of the case (b) of `lem:activity-term` for `Z` are continuous in `h` at `h₀`. -/
theorem continuousAt_activity_activityRestrict_restrictParamTerm
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) :
    ContinuousAt (fun h ↦ activity g G
      (activityRestrict g G Z ((D h).restrictParamTerm K S f c O l 0)) Z) h₀ := by
  obtain ⟨Xsup', hS'⟩ := exists_isActivitySetting_restrictMarks hS hX S f
  have hc := isActivityTermConstants_of_le_activityThreshold.{u} (c := c) hγ (hS h₀).cA_pos hcA hCA
  exact continuousAt_activity_activityRestrict_paramTerm (ã := fun _ _ ↦ 0) (O := fun _ ↦ O) hS' hγ
    (abs_nonneg CB) hcA hl (hD.comapMarks Subtype.val) hχ
    (fun _ ↦ hO.mono_consts le_rfl le_rfl (le_abs_self CB))
    (fun Z₀ hZ₀ s hs ↦ ((hO Z₀ hZ₀).continuousOn hl).comp continuousOn_snd Set.mapsTo_snd_prod
      (h₀, s) ⟨Set.mem_univ _, hs⟩) continuousAt_const
    fun h 𝒟 B hB hZ₀ ↦ hc.isFactorTermBoundedOn_pair (hS' h) hB hZ₀.nonempty sdiff_disjoint
      (hO _ hZ₀)

end Core

end IsActivitySetting

end WilsonLoop

end CoreLean
