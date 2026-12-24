module

public import CoreLean.WilsonLoop.Core.ActivitySumFactors
public import CoreLean.WilsonLoop.Core.DataMean
public import CoreLean.WilsonLoop.Core.FluctuationPolymers

@[expose] public section

/-!
# The terms of the activities with a mean — `lem:data-mean`(ii), (iii)

The expectations of the step are fluctuation integrals around a complex mean `ã` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:data-mean`).  `lem:data-mean`(iii) bounds the terms
`f_{𝐃,P,𝔠}` of the activities with the mean as `lem:activity-term` bounds those of the data, with
the further factor `e^{C_m η_m² M⁴ #(Z₀)}`; its proof is that of `lem:activity-term` for the data
shifted by `Re ã`, with the source `B(s)X + iQ(s) Im ã₀` in the step E.  `lem:data-mean`(ii)
identifies the activities with a real mean with those of the shifted data, and the quotient
`eq:data-mean-integral` with their polymer sum.

## Main definitions

* `IsMeanActivitySetting`: **the setting of `lem:data-mean`(iii)**: a mean `ã`
  (`FibrePairing.IsMean`), the setting of `lem:activity-term` for the data shifted by every real
  `μ` with `ν(μ(b)) ≤ t/3` at the threshold `4/3 t`, the comparison `‖X‖ ≤ C_ν ν(X)` of the norm
  of the fibre with the norm `ν` of the data.
* `IsMeanTermConstants`: numbers `c_A ∈ (0, 1]`, `C_A ≥ 2` and `C_m ≥ 0` with the property of
  `lem:data-mean`(iii) and of `lem:activity-term` (`IsActivityTermConstants`, which it extends);
  its field `bound_mean` is `eq:activity-term-general` for the terms with the mean, with the factor
  `e^{C_m η_m² M⁴ #(Z₀)}`.

## Main statements

* `exists_isMeanTermConstants`: **`lem:data-mean`(iii)**: there is `C_m`, and for every small `c_A`
  and every `C_A ≥ 2` the property holds (sorried, beside `exists_isActivityTermConstants`).
* `IsMeanTermConstants.isFactorTermBoundedOn_pair`: `eq:activity-term` for the terms `f_{𝐃,P}` with
  the mean; `IsMeanTermConstants.isBoundedActivityTermFamily_pairParamTerm`: they form a family of
  terms of `lem:activity-sum`(iii) with `θ = C_m η_m² M⁴`, which is the form in which
  `prop:mean-integral`(i) sums them.
* `IsMeanTermConstants.activity_paramTerm_eq`: the activity with the mean is the activity of the
  sum of its terms (`lem:activity-sum`(i) with a mean);
  `IsMeanTermConstants.differentiableOn_activity_paramTerm`: it is holomorphic in `λ`;
  `IsMeanTermConstants.analyticOnNhd_paramTerm`: `f(Z₀; ·)` with the mean is analytic on the boxes
  of the coefficients.
* `IsActivityTermConstants.activity_paramTerm_mean_real`: **`lem:data-mean`(ii)**, the second
  statement: the activities with a real mean `μ` are those of the data shifted by `μ`;
  `IsActivityTermConstants.integral_shift_eq_polymerSum`: at the background the quotient
  `eq:data-mean-integral` is the polymer sum `eq:fluctuation-polymers` of these activities.

## Implementation notes

* **The terms with the mean are those of the data** (`FluctuationData.factorParamTerm` with the
  mean `a(λ)`), with the factor `𝔠` in the coordinates of the data.  The Core states the bound in
  the coordinates of the data shifted by `Re ã`, where the factor is `A ↦ 𝔠(A - Re ã)`, which
  depends on `λ` through `Re ã`, a function that is not holomorphic; so the hypotheses on `𝔠` are
  asked of `A ↦ 𝔠(A - μ)` for every real `μ` with `ν(μ(b)) ≤ t/3`.  For the factors of the cut-offs
  of the data this is the factor of the cut-offs of the shifted data
  (`IsMeanActivitySetting.isActivityFactor_cutoffFactor`).
* **The setting of the shifted data** is asked for every real `μ` with `ν(μ(b)) ≤ t/3`, as
  `prop:mean-integral` does ("the data shifted by every real `μ` with `‖μ(b)‖ ≤ t/3` are data with
  the threshold `4/3 t` and the constants `(κ, E₀, ε'_V)`"), and not only for `μ = Re ã(λ)`:
  the integrand of the term is read at the field on `S₀` extended by zero, so that the shift its
  proof meets is `Re ã` restricted to `S₀` and extended by zero.  `lem:data-mean`(i)
  (`FluctuationData.IsMeanData.isData_shift`) gives the conditions `IsData` of these shifts.
* **The comparison of the norms.**  The step E bounds `‖iQν₀‖₂² ≤ C' η_m² M⁴ #(Z₀)` from
  `‖Im ã(b)‖ ≤ η_m` through `|ν₀(b)| ≤ ‖ν₀(b)‖`, where the Core's `|X| ≥ ‖X‖` holds elsewhere
  (`IsActivitySetting.le_norm`).  The norm `|·|` of the fibre is bounded by `C_ν ‖·‖`
  (`IsMeanActivitySetting.norm_le_mul`), `C_ν` depending on `G` only (`√N` for `𝔰𝔲(N)` with the
  operator norm), and `C_m` may depend on `C_ν`, as on `γ_f` and `C_B`.
* **The pairing and the bound of `Q`.**  The terms read the mean through
  `Q(A, Re ã) + iQ(A, Im ã)`; that this is holomorphic in `λ` where `ã` is needs the Core's
  pairing, the restriction of a complex bilinear form, which every `FibrePairing` is
  (`FibrePairing.pair_apply`; a pairing which is only real bilinear can make it antiholomorphic).
  The step E of the mean uses `‖Q‖₂ ≤ C` (the Core: "the step B and the bounds of the families"),
  a clause of the bounds of the operators
  (`ConditioningOperators.IsWalkBoundedOn.norm_condForm_le`).
* **`C_m` comes before `c_A`**: the Core's `C_m` depends on `L` and `G` only, so
  `exists_isMeanTermConstants` gives one `C_m` for all the small `c_A`.
* **One proof, two sorries.**  `exists_isActivityTermConstants` and `exists_isMeanTermConstants`
  rest on one proof of the Core (the steps A–E of `lem:activity-term`, with the source
  `B(s)X + iQ(s)ν₀` in the step E for the mean).

## References

* Core, `def:data-mean`, `lem:data-mean`, `eq:data-mean-integral`, `lem:activity-term`,
  `eq:activity-term`, `eq:activity-term-general`, `lem:activity-sum`, `prop:mean-integral`,
  `lem:fluctuation-identity`, `eq:fluctuation-polymers`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The setting -/

/-- **The setting of `lem:data-mean`(iii)** (Core), for numbers `c_A`, `C_A`: a mean `ã = a(λ)` for
the data (`FibrePairing.IsMean`, with `‖Re ã(b)‖ ≤ t/3` and `‖Im ã(b)‖ ≤ η_m` in the norm `ν` of the
data), the setting of `lem:activity-term` (`IsActivitySetting`) for the data shifted by every real
`μ` with `ν(μ(b)) ≤ t/3`, with the threshold `4/3 t` and constants `(κ, E₀, ε_V)` (the Core's
`ε'_V`; `lem:data-mean`(i) gives `ε'_V = (1 + 2¹¹M⁸t²)ε_V`), the comparison `‖X‖ ≤ C_ν ν(X)`
of the norm of the fibre with `ν`, which the bound of `Im ã` in the step E uses.  The terms read
the mean as a holomorphic function of `ã` through the pairing, the restriction of the complex
bilinear `tr` of `𝔤^c` (`FibrePairing.form`).  The setting is asked of all the small real shifts,
as in `prop:mean-integral`. -/
structure IsMeanActivitySetting {T F P ι 𝔊 E' Q W : Type*} {E : 𝔊 → Type*} [Fintype T]
    [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℂ W] (K : FluctuationGeometry T ι 𝔊 Q)
    (D : FluctuationData T F P ι 𝔊 E) (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
    (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν : ℝ)
    (a : P → (T → F) × (T → F)) : Prop where
  /-- `ã` is a mean: `‖Re ã(b)‖ ≤ t/3`, `‖Im ã(b)‖ ≤ η_m`, holomorphic in `λ`. -/
  isMean : c.IsMean ν 𝓛 t ηm a
  /-- The norm of the fibre is at most `C_ν` times `ν`. -/
  norm_le_mul : ∀ X, ‖X‖ ≤ Cν * ν X
  /-- The setting of `lem:activity-term` for the data shifted by a real `μ` with
  `ν(μ(b)) ≤ t/3`, at the threshold `4/3 t`. -/
  isActivitySetting_shift : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
    IsActivitySetting K (D.shift μ) m ν 𝓛 κ E₀ εV (4 / 3 * t) κ₁ δI M Xsup cA CA

namespace IsMeanActivitySetting

variable {T F P ι 𝔊 E' Q W : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℂ W] {K : FluctuationGeometry T ι 𝔊 Q}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν : ℝ}
  {a : P → (T → F) × (T → F)}
  (h : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
include h

/-- The setting of `lem:activity-term` for the data shifted by `Re ã(λ)`, `λ ∈ 𝓛`. -/
theorem isActivitySetting {l : P} (hl : l ∈ 𝓛) :
    IsActivitySetting K (D.shift (a l).1) m ν 𝓛 κ E₀ εV (4 / 3 * t) κ₁ δI M Xsup cA CA :=
  h.isActivitySetting_shift _ (h.isMean.re_le l hl)

/-- The setting of `lem:data-mean`(iii) holds for every smaller `C_A`. -/
theorem mono_CA {CA' : ℝ} (hCA : CA' ≤ CA) :
    IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA' ηm Cν a :=
  { h with isActivitySetting_shift := fun μ hμ ↦ (h.isActivitySetting_shift μ hμ).mono_CA hCA }

/-- **The setting of `lem:data-mean`(iii) for the data with the marked factors `𝒳_{f G'}`**
(Core, `lem:marked-activity`, "With a mean", for the marked factors of `𝔊'` only): it holds if it
holds for the data and the product `m'` of these marked factors of every shifted data is bounded
by `X'_sup` below the threshold `4/3 t` (`IsActivitySetting.comapMarks`). -/
theorem comapMarks {𝔊' E'' : Type*} [Fintype 𝔊'] [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    (f : 𝔊' → 𝔊) {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E''} {Xsup' : ℝ}
    (hm' : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) → ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ G, ∀ b ∈ D.markedBonds (f G), ν (A b) < 4 / 3 * t) →
        ‖m' fun G ↦ D.marked (f G) l (A - μ)‖ ≤ Xsup') :
    IsMeanActivitySetting (K.comapMarks f) (D.comapMarks f) m' c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup' cA
      CA ηm Cν a where
  isMean := h.isMean
  norm_le_mul := h.norm_le_mul
  isActivitySetting_shift μ hμ :=
    D.comapMarks_shift μ f ▸ (h.isActivitySetting_shift μ hμ).comapMarks f (hm' μ hμ)

end IsMeanActivitySetting

/-- **The factor of the cut-offs of a pair, in the coordinates of the shifted data, is a factor of
`lem:activity-term`** at the threshold `4/3 t` (Core, the proof of `lem:data-mean`(iii)), with
`K_𝔠 = (e^{-½γ₂r²})^{#P}`, `γ₂ = c_A M⁻⁴`, `r = 2/3 t`: at a real `μ` with `ν(μ(b)) ≤ t/3`,
`A ↦ χ(A - μ)` is the factor of the cut-offs of the data shifted by `μ`. -/
theorem IsMeanActivitySetting.isActivityFactor_cutoffFactor {T F P ι 𝔊 E' Q W : Type*}
    {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
    {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν : ℝ} {a : P → (T → F) × (T → F)}
    (h : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
    (𝒟 : Finset ι) (B : Finset T) {μ : T → F} (hμ : ∀ b, ν (μ b) ≤ t / 3) :
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) (4 / 3 * t) (cA / M ^ 4)
      (cutoffWeight cA M (4 / 3 * t) ^ #B) fun A ↦ (D.cutoffFactor K 𝒟 B (A - μ) : ℂ) := by
  simpa only [FluctuationData.cutoffFactor_shift] using
    (h.isActivitySetting_shift μ hμ).isActivityFactor_cutoffFactor 𝒟 B

/-! ### `lem:data-mean`(iii) -/

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The numbers `c_A ∈ (0, 1]`, `C_A ≥ 2` and `C_m ≥ 0` of `lem:data-mean`(iii)** (Core), for the
fibre `c`, the numbers `γ_f` and `C_B` of the bounds of the operators
(`ConditioningOperators.IsWalkBoundedOn`) and the comparison `C_ν` of the norms (in the Core all
of them depend on `L` and `G`).  In the setting of the lemma (`IsMeanActivitySetting`: a mean `ã`
with `‖Im ã(b)‖ ≤ η_m`, the setting of `lem:activity-term` for the data shifted by the small real
`μ`, at the threshold `4/3 t`, with the constants `(κ, E₀, ε_V)`, and the Core's pairing), let
`(𝐃, P)` be a pair
with `Z₀ = Z₀(𝐃, P)` nonempty, `σ` a set of cubes of `π_{n+1}` outside the centre `Z'₀`, and let
the operators satisfy the bounds of the walk expansions on the polydisc `|s(Δ)| < e^{κ₁+1}`,
`Δ ∈ σ`, times `𝓛`, with `η = c_A M⁻⁴` (`IsActivityOperators`), at the same quadruple as for the
shifted data.  Then for every `𝔠` such that `A ↦ 𝔠(A - μ)` is a factor of
`eq:activity-term-general` at the threshold `4/3 t` for every such `μ`
(`FluctuationGeometry.IsActivityFactor`, with `γ₂ = c_A M⁻⁴`), the term `f_{𝐃,P,𝔠}(s)` with the
mean `ã` is defined, holomorphic in `(s, λ)`, and
`‖f_{𝐃,P,𝔠}(s)‖ ≤ e^{C_m η_m² M⁴ #(Z₀)} X_sup K_𝔠 e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y`
(`FluctuationData.IsFactorTermBoundedOn` with the mean `a`).

The terms with the mean are the terms of the data with the mean `a(λ)`, the factor `𝔠` in the
coordinates of the data; in those of the data shifted by `Re ã` it is `A ↦ 𝔠(A - Re ã)` (see the
module docstring).  The numbers have the property of `lem:activity-term`
(`IsActivityTermConstants`), its case `ã = 0`, as well: the two rest on one proof of the Core, and
`prop:mean-integral` uses both.  The types of the setting are quantified in a universe `u`. -/
structure IsMeanTermConstants (c : FibrePairing F W) (γf CB Cν cA CA Cm : ℝ) : Prop
    extends IsActivityTermConstants.{u} c γf CB cA CA where
  /-- `C_m ≥ 0`. -/
  Cm_nonneg : 0 ≤ Cm
  /-- `eq:activity-term-general` for the terms with the mean, with the factor
  `e^{C_m η_m² M⁴ #(Z₀)}`, the holomorphy and the convergence of the integrals. -/
  bound_mean : ∀ {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
    [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
    [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
    {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
    {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t κ₁ δI M Xsup K𝔠 ηm : ℝ} {a : P → (T → F) × (T → F)}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
    {σ : Finset G.Idx} {𝒟 : Finset ι} {B : Finset T} {𝔠 : (T → F) → ℂ},
    IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a →
    B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → Z₀.Nonempty →
    Disjoint σ (CubeGrid.activityCentre g G Z₀) →
    IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB →
    (∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
      K.IsActivityFactor ν 𝒟 Z₀ (4 / 3 * t) (cA / M ^ 4) K𝔠 fun A ↦ 𝔠 (A - μ)) →
    D.IsFactorTermBoundedOn K m c O a 𝔠 𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
      (Real.exp (Cm * ηm ^ 2 * M ^ 4 * #Z₀) * activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA)

/-- **`lem:data-mean`(iii)** (Core): for every fibre, every `γ_f > 0`, every `C_B` and every `C_ν`
there are `C_m ≥ 0` and `c_{A,0} ∈ (0, 1]` such that every `c_A ∈ (0, c_{A,0}]` and every
`C_A ≥ 2` have the property of the lemma (`IsMeanTermConstants`); `C_m` does not depend on `c_A`
(the Core: "`C_m` depends on `L` and `G` only").  The Core's proof follows that of
`lem:activity-term` for the shifted data, whose steps A–D are unchanged, with the source
`w = B(s)X + iQ(s)ν₀` in the step E: `‖iQν₀‖₂² ≤ C' η_m² M⁴ #(Z₀)` gives the factor
`e^{C_m η_m² M⁴ #(Z₀)}`.  It rests on the same proof as `exists_isActivityTermConstants`, whose
statement is its case `ã = 0` in substance, and its numbers have that property too
(`IsMeanTermConstants` extends `IsActivityTermConstants`: the mean setting asks for the data
shifted by all the small real `μ`, so that the case `ã = 0` of `bound_mean` does not give the
property of `lem:activity-term`); the numbers enter as there. -/
theorem exists_isMeanTermConstants (c : FibrePairing F W) {γf : ℝ} (hγ : 0 < γf) (CB Cν : ℝ) :
    ∃ cA₀ Cm, 0 < cA₀ ∧ cA₀ ≤ 1 ∧ ∀ cA, 0 < cA → cA ≤ cA₀ → ∀ CA, 2 ≤ CA →
      IsMeanTermConstants.{u} c γf CB Cν cA CA Cm := by
  sorry

namespace IsMeanTermConstants

variable {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup ηm : ℝ} {a : P → (T → F) × (T → F)}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {B : Finset T}

/-- **The property of `lem:data-mean`(iii) holds for every larger `C_A`**: `C_A` enters only the
hypothesis `C_A e^{32(κ₁+1)} e^{-c_A M} ≤ c_A M⁻⁴` of `eq:activity-conditions`. -/
theorem mono_CA {CA' : ℝ} (hc : IsMeanTermConstants.{u} c γf CB Cν cA CA Cm) (hCA : CA ≤ CA') :
    IsMeanTermConstants.{u} c γf CB Cν cA CA' Cm :=
  { hc.toIsActivityTermConstants.mono_CA hCA with
    Cm_nonneg := hc.Cm_nonneg
    bound_mean := fun hS ↦ hc.bound_mean (hS.mono_CA hCA) }

variable (hc : IsMeanTermConstants.{u} c γf CB Cν cA CA Cm)
  (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
include hc hS

/-- **`eq:activity-term` for the terms with a mean** (Core, `lem:data-mean`(iii)): the term
`f_{𝐃,P}(s)` with the mean `ã` is defined, holomorphic in `(s, λ)`, and bounded by
`e^{C_m η_m² M⁴ #(Z₀)}` times the right side of `eq:activity-term` of the data shifted by `Re ã`,
`X_sup (e^{-½γ₂r²})^{#P} e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y` with `r = 2/3 t`
(`IsMeanActivitySetting.isActivityFactor_cutoffFactor`). -/
theorem isFactorTermBoundedOn_pair (hB : B ⊆ K.outerBonds 𝒟) (hZ₀ : (K.pairUnion 𝒟 B).Nonempty)
    (hσ : Disjoint σ (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))
    (hO : IsActivityOperators c K O (K.pairUnion 𝒟 B) σ κ₁ 𝓛 γf (cA / M ^ 4) CB) :
    D.IsFactorTermBoundedOn K m c O a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟 (K.pairUnion 𝒟 B)
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛)
      (Real.exp (Cm * ηm ^ 2 * M ^ 4 * #(K.pairUnion 𝒟 B)) * activityBound K 𝒟
        (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (cutoffWeight cA M (4 / 3 * t) ^ #B) cA) :=
  hc.bound_mean hS hB rfl hZ₀ hσ hO fun _ hμ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B hμ

variable (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hO

/-- **The terms `f_{𝐃,P}` with a mean form a family of terms of `lem:activity-sum`(iii)** (Core,
`prop:mean-integral`(i)), with `θ = C_m η_m² M⁴` and the factors `K_𝔠 = w^{#P}`,
`w = e^{-½γ₂r²}`, `r = 2/3 t`, of the cut-offs of the shifted data: the form in which
`IsActivitySetting.norm_activity_pairSum_le` sums them. -/
theorem isBoundedActivityTermFamily_pairParamTerm :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (fun l ↦ D.pairParamTerm K m c O l (a l))
      (K.activityTermBound (Cm * ηm ^ 2 * M ^ 4) κ E₀ εV M Xsup
        (fun _ B ↦ cutoffWeight cA M (4 / 3 * t) ^ #B) cA) :=
  FluctuationData.isBoundedActivityTermFamily_of_isFactorTermBoundedOn
    (𝔠 := fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) fun _ _ hB hZ₀ ↦
      hc.isFactorTermBoundedOn_pair hS hB hZ₀ disjoint_compl_left (hO _ hZ₀)

/-- **The activity `𝖧(Z)` with a mean is the activity of the sum of its terms `f_{𝐃,P}`** (Core,
the proof of `lem:activity-sum`(i), for the activities with a mean): `𝖧_𝔠(Z)` for the factors of
the cut-offs of the data, with the mean `ã(λ)`. -/
theorem activity_paramTerm_eq [CompleteSpace E'] {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l (a l)) Z =
      activity g G
        (D.paramTermOfFactors K m c O l (a l) fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z :=
  FluctuationData.activity_paramTerm_eq_of_isFactorTermBoundedOn
    (by linarith [(hS.isActivitySetting hl).one_le_κ₁])
    (fun _ _ hB hZ₀ ↦ hc.isFactorTermBoundedOn_pair hS hB hZ₀ disjoint_compl_left (hO _ hZ₀)) hl Z

/-- **`f(Z₀; ·)` with a mean `ã(λ)` is analytic on every box of parameters at `0`** (Core,
`lem:data-mean`(iii) with `lem:fluctuation-identity`(i)), at every `λ ∈ 𝓛`, for every nonempty
`Z₀`: on the polydisc of all the parameters outside the centre it is the sum of its terms
(`FluctuationData.analyticOnNhd_paramTerm_of_isFactorTermBoundedOn`); the counterpart of
`IsActivityTermConstants.analyticOnNhd_paramTerm` for the terms with a mean. -/
theorem analyticOnNhd_paramTerm [CompleteSpace E'] {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) {l : P}
    (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    AnalyticOnNhd ℂ (D.paramTerm K m c O l (a l) Z₀) (ParamExp.unitBox σ 0) :=
  (FluctuationData.analyticOnNhd_paramTerm_of_isFactorTermBoundedOn
    (fun _ _ hB hZ₀ ↦ hc.isFactorTermBoundedOn_pair hS hB hZ₀ disjoint_compl_left (hO _ hZ₀))
    hZ₀ hl).mono ((hS.isActivitySetting hl).unitBox_subset_activityPolydisc_compl Z₀ σ)

/-- **The activity `𝖧(Z)` with a mean is holomorphic in `λ ∈ 𝓛`** (Core, `lem:data-mean`(iii) and
`lem:activity-sum`; `prop:mean-integral`(iii) uses it), for every union `Z` of cubes of
`π_{n+1}`. -/
theorem differentiableOn_activity_paramTerm [CompleteSpace E'] (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTerm K m c O l (a l)) Z) 𝓛 := by
  rcases 𝓛.eq_empty_or_nonempty with h𝓛 | ⟨l₀, hl₀⟩
  · exact h𝓛 ▸ differentiableOn_empty
  refine ((hS.isActivitySetting hl₀).differentiableOn_activity_pairSum
    (hc.isBoundedActivityTermFamily_pairParamTerm hS hO).toIsActivityTermFamily Z).congr
    fun l hl ↦ ?_
  rw [hc.activity_paramTerm_eq hS hO hl]
  rfl

end IsMeanTermConstants

/-! ### `lem:data-mean`(ii): real means -/

namespace IsActivityTermConstants

variable {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {μ : T → F}

/-- **`lem:data-mean`(ii), real means** (Core: "If `ã` is real, they are the activities of the
shifted data"): in the setting of `lem:activity-term` for the data shifted by a real `μ`, with the
bounds of the walk expansions on the polydiscs of all the parameters outside the centres, the
activities with the mean `μ` are those of the data shifted by `μ`
(`FluctuationData.activity_paramTerm_mean`). -/
theorem activity_paramTerm_mean_real {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [CompleteSpace E'] {m : ContinuousMultilinearMap ℂ E E'}
    (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K (D.shift μ) m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l (μ, 0)) Z =
      activity g G ((D.shift μ).paramTerm K m c O l 0) Z := by
  have hD : D.IsLocal K.toDomainGeometry := by
    simpa [FluctuationData.shift_shift] using
      FluctuationData.IsLocal.shift _ hS.isData.isLocal (-μ)
  have hQ : ∀ Z₀ : Finset g.Idx, Z₀.Nonempty → ∀ s ∈ CubeGrid.activityPolydisc g G Z₀
      (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1)),
      (O l Z₀ s).condForm c (K.bondsIn Z₀) ∈ complexGaussianForms (K.bondsIn Z₀ → F) :=
    fun Z₀ hZ₀ s hs ↦ (hO Z₀ hZ₀).condForm_mem_complexGaussianForms (by positivity) ⟨hs, hl⟩
  refine activity_paramTerm_mean g G hD hS.isMarkedOn m c O l μ 0
    (fun Z₀ ↦ CubeGrid.isOpen_activityPolydisc_compl Z₀ _)
    (fun Z₀ ↦ hS.unitBox_subset_activityPolydisc_compl Z₀ _) (fun Z₀ hZ₀ ↦ ?_) hQ Z
  refine (hc.analyticOnNhd_paramTerm_activityPolydisc hS hZ₀ (hO Z₀ hZ₀) hl).congr
    (CubeGrid.isOpen_activityPolydisc_compl Z₀ _) fun s hs ↦ ?_
  exact (FluctuationData.paramTerm_mean_real m c O hD hS.isMarkedOn l μ Z₀ s (hQ Z₀ hZ₀ s hs)).symm

end IsActivityTermConstants

/-! ### `lem:data-mean`(ii): the polymer sum at the background -/

namespace IsActivityTermConstants

variable {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E ℂ} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ} {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {l : P} {μ : T → F} {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

/-- **`lem:data-mean`(ii), the polymer sum** (Core: "at the background
`eq:data-mean-integral` is the polymer sum `eq:fluctuation-polymers` of these activities"): without
marks, the quotient
`∫ Π_b χ_b(A) exp(Σ_Y 𝐕(Y; A)) e^{-½Γ(A + μ)} dA / ∫ e^{-½Γ(A)} dA` of `eq:data-mean-integral`,
at a real mean `μ`, is the polymer sum `Ξ` over the polymers which meet `Λ` of the activities with
the mean `μ`.  The quotient is the fluctuation integral of the data shifted by `μ`
(`FluctuationData.integral_shift`), and the activities with the mean those of the shifted data
(`activity_paramTerm_mean_real`), so that this is `eq:fluctuation-polymers`
(`integral_eq_polymerSum`) for the shifted data.

The Core's lemma takes the hypotheses of `def:data-mean` only, and its proof applies
`lem:fluctuation-identity` to the shifted data; the statement takes the hypotheses of that lemma
for the shifted data (the setting of `lem:activity-term`, which `lem:data-mean`(i) gives at the
threshold `4/3 t` with `ε'_V`, and the obligations of the walk families at the background), as
`prop:mean-integral` does. -/
theorem integral_shift_eq_polymerSum (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K (D.shift μ) m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) :
    (∫ A, Real.exp (-Γ A / 2))⁻¹ • ∫ A, Real.exp (-Γ (A + μ) / 2) • D.integrand m l A =
      Cubes.polymerSum (Cubes.polymersMeeting Λ)
        fun Z ↦ activity g G (D.paramTerm K m c O l (μ, 0)) Z.1 := by
  rw [← FluctuationData.integral_shift,
    hc.integral_eq_polymerSum hγ hS hg hK hKc hm hO hl hΓ hY hB]
  simp_rw [hc.activity_paramTerm_mean_real hγ hS hO.isBackgroundActivityOperators hl]

end IsActivityTermConstants

end CoreLean.WilsonLoop
