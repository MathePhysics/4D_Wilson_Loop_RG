module

public import CoreLean.AnalyticSeries
public import CoreLean.AverageHoloLogRel
public import CoreLean.WilsonLoop.Core.WalkParameters

/-!
# The holomorphy and the covariance of an operator with parameters —
`lem:walk-expansion-parameters`(ii),(iii)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), §12.1, `lem:walk-expansion-parameters`(ii): if the
parameters `s` vanish outside `σ ⊆ σ₀`, then for a fixed gauge field the operator with parameters
`K(s) = Σ_ι s_ιK_ι` of a family of walk terms is a holomorphic function of the numbers `s(Δ)`,
`Δ ∈ σ`, with `|s(Δ)| < e^{κ₁}`, and of `(A', 𝐉)` on the set of the admissible pairs on the bonds of
`Y(σ)`; and it is covariant under the complex gauge transformations of the sites of `Y(σ)` which
map an admissible pair to an admissible pair.  (iii): if the family is an expansion of `K` at an
admissible pair on `T^{(0)}`, then `K(s)` is defined at this pair for every `s`.

The proof of the Core: every term is the product of a monomial in the `s(Δ)` and of a holomorphic
function of the pair ((W2)); the set of the admissible pairs is open, being given by finitely many
conditions; the bound of (i) is uniform in `s` and in the pair; so the series converges uniformly
and its sum is holomorphic.  The terms are covariant by (W2) and the `s_ι` do not depend on the
pair.

## Main statements

* `WalkFamilies.IsLocalDomains.eventually_admissible_move`: admissibility for local domains is open
  in the entries `(A', K, ψ, p)` with values in `𝔤^c`.
* `WalkFamilies.analyticAt_walkParam`: `s_ω` is a polynomial in the `s(Δ)`.
* `WalkTermFamily.IsFamily.norm_walkParam_smul_term_le`: the bound of a term of `K(s)` in the
  operator norm, by numbers which do not depend on `s` or on the quadruple;
  `WalkTermFamily.IsFamily.exists_summable_majorant_nhds_move`: one summable majorant near a
  parameter and a pair.
* `WalkTermFamily.IsFamily.norm_smul_term_le_of_weight`,
  `WalkTermFamily.IsFamily.exists_summable_majorant_of_weight`,
  `WalkTermFamily.IsFamily.summable_smul_term_of_weight`: for any parameters `s_ω` with a weight
  bound, the operator norms of the terms of `K(s)` and one summable majorant of them.
* `WalkTermFamily.MapsToOn.mapsTo_opParamWithCLM`: `K(s)` maps `V₁` into a closed subspace `V₂` if
  its terms do.
* `WalkTermFamily.IsFamily.analyticOnNhd_opParamWithCLM_of_weight`: at a fixed quadruple, `K(s)` is
  holomorphic in parameters `s_ω` depending holomorphically on a point of an open set, under one
  weight bound.
* `WalkTermFamily.IsFamily.summable_walkParam_smul_term`,
  `WalkTermFamily.IsFamily.opParamCLM_apply`: for every `s` at which `K(s)` is defined, the series
  of operators converges, and `K(s)` is the continuous linear map `WalkTermFamily.opParamCLM`, the
  sum of this series.
* `WalkTermFamily.IsFamily.analyticAt_opParamCLM`: `lem:walk-expansion-parameters`(ii), the
  holomorphy of the operator `K(s)`; `WalkTermFamily.IsFamily.analyticAt_opParam`: the same for
  `K(s)f`.
* `WalkTermFamily.IsFamily.opParam_gauge_YSigma`: `lem:walk-expansion-parameters`(ii), the
  covariance, for every `s` vanishing off `σ`, complete outputs and a continuous linear action
  (`IsFamily.opParam_gauge_of_summable`);
  `WalkTermFamily.IsFamily.opParam_gauge_YSigma_of_isMulAction`: the same for outputs which need
  not be complete, under a linear group action (`IsFamily.opParam_gauge`);
  `WalkTermFamily.IsFamily.opParamCLM_gauge`: the covariance of the operator,
  `K(s)(Φ^u) = Ad_u K(s)(Φ) Ad_u⁻¹`, for every `s`, under linear group actions.
* `WalkTermFamily.paramDefined_univ`: `lem:walk-expansion-parameters`(iii), `K(s)` is defined at
  an admissible quadruple on the torus for every `s`.

## Implementation notes

* **Holomorphy as in (W2).**  Upstream's `IsWalkFamily.holo` states the holomorphy of a term in the
  entries `(A', K, ψ, p)` with values in `𝔤^c` (the pairs of `def:pair-setting`) along every
  complex-linear family `w ↦ v + φw` of such entries.  `IsFamily.analyticAt_opParamCLM` states
  the holomorphy of the operator `K(s)` in the same form, jointly with the parameters
  `t = (s(Δ))_{Δ ∈ σ}`, and `IsFamily.analyticAt_opParam` that of `K(s)f` for every input `f`, as
  in upstream's statement.  Upstream's `WalkExpansionParametersStatement` asks it in all
  matrix-valued entries `v`, which (W2) does not give.
* **The operator.**  `opParamCLM` sums the series of the operators `s_ω(ι)K_ι` in the operator
  norm; the bound of (i) is linear in `‖f‖`, so that this series converges wherever `K(s)` is
  defined, and the sum acts as upstream's `opParam`, the series of the values.
* **Hypotheses.**  The openness of the admissible set is the definition of local domains
  (`IsLocalDomains`), which upstream's `IsWalkFamily` does not contain.  The bound of (i) is in the
  block norms at the configuration `e^{ia₀A'}U` of the quadruple; carrying it to the norm uniformly
  near a quadruple needs the constants of the block norms to be locally uniform in the
  configuration (`ObjKind.IsLocallyUniform`; `Core/BlockSeminormKinds.lean` proves it for
  upstream's kinds of data, sources, fields and sources in divergence form, and shows that
  `pointDataKind` has it only if every site is a point of `𝐁`).  The covariance needs the gauge
  action on the outputs to be continuous and linear (`ObjKind.IsLinearAction`).
* **The covariance for every `s`.**  The Core states the lemma under the standing hypothesis
  `|s(Δ)| ≤ e^{κ₁}`; upstream's statement asks the covariance for every `s` vanishing off `σ`,
  with `opParam` the `tsum`, `0` where the series diverges.  In the Core's setting the bound on
  `s` only sets the constant of the block bound: `σ₀` being finite, `|s_ι|` is bounded uniformly
  in `ι` (`WalkFamilies.norm_walkParam_le_prod_max`), so that the series converges for every `s`
  at which `K(s)` is defined (`IsFamily.summable_opParam`,
  `IsFamily.summable_walkParam_smul_term`), and the covariance holds for every `s`
  (`IsFamily.opParam_gauge_YSigma`).  This uses complete outputs.  A sufficient condition which
  needs no completeness and no block norms is a group action on the outputs
  (`ObjKind.IsMulAction`, which every family of matrices at sites has): `Ad_u` is then a
  continuous linear equivalence, the series at `Φ^u` converges exactly when the series at `Φ`
  does, and the junk values `0` correspond (`IsFamily.opParam_gauge`).

## References

* Core, `def:walk-expansion`, `lem:walk-expansion-parameters`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **Admissibility is open in the entries** (Core, proof of `lem:walk-expansion-parameters`(ii):
"for a fixed gauge field the set of the admissible pairs on the bonds of `Y(σ)` is open in
`(A', 𝐉)`, being determined by the finitely many conditions of the cubes"): for local domains, if
the quadruple `move U v` with entries `v` in `𝔤^c` is admissible on `Y`, so is `move U v'` for the
entries `v'` in `𝔤^c` near `v`. -/
theorem IsLocalDomains.eventually_admissible_move {G : GaugeGroup N}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    {U : Config N (SequenceAverages.N0 S)}
    {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v)
    {Y : Set (Site (SequenceAverages.N0 S))} (h : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    ∀ᶠ v' in 𝓝 v, LieCQuad G v' → Admissible hD RW 𝔔 Y (Quad.move U v') := by
  have key : ∀ q, ∀ r ∈ Finset.range (RW + 1), ∀ᶠ v' in 𝓝 v, LieCQuad G v' →
      (toDomainsDirichlet S hM hR hD).InD q → enl q (r + 9) ⊆ Y → Quad.move U v' ∈ 𝔔 q r := by
    intro q r hr
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q ∧ enl q (r + 9) ⊆ Y
    · filter_upwards [h𝔔.2 q r U v hv
        (h q r hq.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) hq.2)] with v' hv' hl _ _
      exact hv' hl
    · exact Eventually.of_forall fun _ _ h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  filter_upwards [eventually_all.2 fun q ↦ (eventually_all_finset _).2 (key q)] with v' hv' hl q
    r hq hr hY
  exact hv' q r (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) hl hq hY

/-! ### The parameters -/

@[simp]
theorem extendParam_of_mem {σ : Finset (Tor (ellT S.L S.mT))} (t : σ → ℂ)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ σ) : extendParam σ t c = t ⟨c, hc⟩ := by
  simp [extendParam, hc]

@[simp]
theorem extendParam_of_notMem {σ : Finset (Tor (ellT S.L S.mT))} (t : σ → ℂ)
    {c : Tor (ellT S.L S.mT)} (hc : c ∉ σ) : extendParam σ t c = 0 := by
  simp [extendParam, hc]

/-- `|s(Δ)| ≤ r` for the parameters `s` extended by zero from `σ` if this holds on `σ`. -/
theorem norm_extendParam_le {σ : Finset (Tor (ellT S.L S.mT))} {t : σ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ c, ‖t c‖ ≤ r) (c : Tor (ellT S.L S.mT)) : ‖extendParam σ t c‖ ≤ r := by
  by_cases hc : c ∈ σ
  · rw [extendParam_of_mem t hc]; exact ht _
  · rw [extendParam_of_notMem t hc, norm_zero]; exact hr

/-- The parameter of a cube is a linear function of the parameters on `σ`. -/
theorem analyticAt_extendParam (σ : Finset (Tor (ellT S.L S.mT))) (c : Tor (ellT S.L S.mT))
    (t : σ → ℂ) : AnalyticAt ℂ (fun t : σ → ℂ ↦ extendParam σ t c) t := by
  by_cases hc : c ∈ σ
  · simp only [extendParam_of_mem _ hc]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) ⟨c, hc⟩).analyticAt t
  · simp only [extendParam_of_notMem _ hc]
    exact analyticAt_const

/-- **The parameter of a walk is a polynomial in the parameters of the cubes** (Core, proof of
`lem:walk-expansion-parameters`(ii): "each term is the product of a monomial in the numbers
`s(Δ)`"): if every `s(Δ)` is analytic in `x`, so is `s_ω`. -/
theorem analyticAt_walkParam {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : X → Tor (ellT S.L S.mT) → ℂ} {x : X} (hs : ∀ c, AnalyticAt ℂ (fun x ↦ s x c) x)
    (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : RWalk hD RW) :
    AnalyticAt ℂ (fun x ↦ walkParam m n Yc (s x) ω) x := by
  simp_rw [walkParam_eq_prod_meetCells]
  exact Finset.analyticAt_fun_prod _ fun c _ ↦ hs c

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop.WalkTermFamily

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] {F : WalkTermFamily hD RW N E₁ E₂} {G : GaugeGroup N}
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
  {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### `lem:walk-expansion-parameters`(iii) -/

/-- **`lem:walk-expansion-parameters`(iii), the domain** (Core, l. 9743): at a quadruple on the
torus which is admissible for `𝔔`, `K(s)` is defined for every `s`, every set `X(ω(ι))` lying in
the torus.  The value at `s = 1` is `IsExpansion.opParamWith_one`. -/
theorem paramDefined_univ (F : WalkTermFamily hD RW N E₁ E₂) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 univ Φ) (s : Tor (ellT S.L S.mT) → ℂ) :
    ParamDefined m n Yc 𝔔 F.walk s univ Φ :=
  ⟨hΦ, fun _ _ ↦ subset_univ _⟩

/-! ### The covariance -/

/-- **A term of `K(s)` is covariant** (Core, proof of `lem:walk-expansion-parameters`(ii): "the
numbers `s_ι` do not depend on the pair, and the terms are covariant by (W2)"): if `K(s)` is
defined at `Φ` on the bonds of `Y` and the gauge transform `Φ^u` by a complex gauge
transformation is admissible on `Y`, then `s_ιK_ι(Φ^u)(Ad_uf) = Ad_u(s_ιK_ι(Φ)f)` for every
index `ι`. -/
theorem IsFamily.walkParam_smul_term_gauge (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₂ : κ₂.IsLinearAction) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : WalkFamilies.Admissible hD RW 𝔔 Y (Φ.gauge u))
    (ι : F.Idx) (f : E₁) :
    walkParam m n Yc s (F.walk ι) • F.term ι (Φ.gauge u) (κ₁.act u f) =
      κ₂.act u (walkParam m n Yc s (F.walk ι) • F.term ι Φ f) := by
  by_cases h : walkParam m n Yc s (F.walk ι) = 0
  · rw [h, zero_smul, zero_smul, hκ₂.map_zero]
  rw [hF.covariant ι Φ u hu (hdef.1.mono (hdef.2 ι h)) (hΦu.mono (hdef.2 ι h)) f,
    hκ₂.map_smul]

/-- **`K(s)` is covariant where its series converges** (Core, proof of
`lem:walk-expansion-parameters`(ii)): if `K(s)` is defined at `Φ` and the gauge transform `Φ^u`
by a complex gauge transformation is admissible on the same set, then
`K(s)(Φ^u)(Ad_uf) = Ad_u(K(s)(Φ)f)`, the series at `Φ` converging (which it does in the Core's
setting, `IsFamily.summable_opParam`).  For a group action the convergence is not
needed (`IsFamily.opParam_gauge`). -/
theorem IsFamily.opParam_gauge_of_summable (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₂ : κ₂.IsLinearAction) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : WalkFamilies.Admissible hD RW 𝔔 Y (Φ.gauge u))
    (f : E₁) (hsum : Summable fun ι ↦ walkParam m n Yc s (F.walk ι) • F.term ι Φ f) :
    F.opParam m n Yc s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (F.opParam m n Yc s Φ f) := by
  rw [opParam_apply, opParam_apply, hκ₂.map_tsum u hsum]
  exact tsum_congr fun ι ↦ hF.walkParam_smul_term_gauge hκ₂ hdef hu hΦu ι f

/-- **`K(s)` is covariant under a group action** (Core, proof of
`lem:walk-expansion-parameters`(ii)): if `K(s)` is defined at `Φ`, the gauge transform `Φ^u` by a
complex gauge transformation is admissible on the same set, and the gauge transformations act on
the outputs by a linear group action, then `K(s)(Φ^u)(Ad_uf) = Ad_u(K(s)(Φ)f)`, with no
hypothesis on the convergence: `Ad_u` is then a continuous linear equivalence, so that the series
at `Φ^u` converges if and only if the series at `Φ` does, and both sides are `0` if they do
not. -/
theorem IsFamily.opParam_gauge (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₂ : κ₂.IsLinearAction)
    (hκ₂m : κ₂.IsMulAction) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : WalkFamilies.Admissible hD RW 𝔔 Y (Φ.gauge u))
    (f : E₁) :
    F.opParam m n Yc s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (F.opParam m n Yc s Φ f) := by
  rw [opParam_apply, opParam_apply, hκ₂.map_tsum_of_isMulAction hκ₂m u]
  exact tsum_congr fun ι ↦ hF.walkParam_smul_term_gauge hκ₂ hdef hu hΦu ι f

/-- **`lem:walk-expansion-parameters`(ii), the covariance** (Core, l. 9743): if `s` vanishes on the
cubes of `σ₀` outside `σ`, then `K(s)` is covariant under the complex gauge transformations which
map a quadruple admissible on `Y(σ)` to one admissible on `Y(σ)`, the gauge transformations acting
on the outputs, which form a complete space, by continuous linear maps.  No bound on `s` is
needed: the series converges for every `s` (`IsFamily.summable_opParam`).  For
outputs which need not be complete, `IsFamily.opParam_gauge_YSigma_of_isMulAction` gives the same
under a group action. -/
theorem IsFamily.opParam_gauge_YSigma [CompleteSpace E₂] (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₂a : κ₂.IsLinearAction)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) {σ : Set (Tor (ellT S.L S.mT))}
    (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ)
    {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Φ.gauge u)) (f : E₁) :
    F.opParam m n Yc s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (F.opParam m n Yc s Φ f) :=
  hF.opParam_gauge_of_summable hκ₂a (F.paramDefined_YSigma hσ hΦ) hu hΦu f
    (hF.summable_opParam hκ₁ hκ₂ hsep hδ (F.paramDefined_YSigma hσ hΦ) f)

/-- **`lem:walk-expansion-parameters`(ii), the covariance, for outputs which need not be
complete** (Core, l. 9743, in the form of upstream's `WalkExpansionParametersStatement`): if the
gauge transformations act on the outputs by a linear group action, `K(s)` is covariant under the
complex gauge transformations which map a quadruple admissible on `Y(σ)` to one admissible on
`Y(σ)`, for every `s` which vanishes on the cubes of `σ₀` outside `σ`.  No completeness and no
bound on the block norms is used: where the series diverge both sides are `0`.  For complete
outputs, `IsFamily.opParam_gauge_YSigma` is the minimal form of the same covariance under a
continuous linear action, which need not be a group action. -/
theorem IsFamily.opParam_gauge_YSigma_of_isMulAction (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₂ : κ₂.IsLinearAction) (hκ₂m : κ₂.IsMulAction) {σ : Set (Tor (ellT S.L S.mT))}
    (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ)
    {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Φ.gauge u)) (f : E₁) :
    F.opParam m n Yc s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (F.opParam m n Yc s Φ f) :=
  hF.opParam_gauge hκ₂ hκ₂m (F.paramDefined_YSigma hσ hΦ) hu hΦu f

/-! ### The operator with parameters as a continuous linear map -/

section CLM

variable (F)

/-- **The operator with parameters as a continuous linear map** (Core, `def:walk-expansion`,
`lem:walk-expansion-parameters`(ii): "`K(s)` is a holomorphic function"):
`K(s)(Φ) = Σ_ι s_ω(ι) K_ι(Φ)`, the series of operators summed in the operator norm.  Where this
series converges, `K(s)(Φ)` acts as `opParamWith` (`opParamWithCLM_apply_of_summable`);
elsewhere it is `0`. -/
def opParamWithCLM (par : RWalk hD RW → ℂ) (Φ : Quad S N) : E₁ →L[ℂ] E₂ :=
  ∑' ι, par (F.walk ι) • F.term ι Φ

/-- **Upstream's operator with parameters as a continuous linear map**: `opParamWithCLM` with the
parameters `s_ω` of `WalkFamilies.walkParam`. -/
def opParamCLM (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (s : Tor (ellT S.L S.mT) → ℂ) :
    Quad S N → E₁ →L[ℂ] E₂ :=
  F.opParamWithCLM (walkParam m n Yc s)

variable {F}

/-- Where the series of operators converges, `K(s)` acts on every input as the series of its
terms. -/
theorem opParamWithCLM_apply_of_summable {par : RWalk hD RW → ℂ} {Φ : Quad S N}
    (h : Summable fun ι ↦ par (F.walk ι) • F.term ι Φ) (f : E₁) :
    F.opParamWithCLM par Φ f = F.opParamWith par Φ f :=
  (ContinuousLinearMap.apply ℂ E₂ f).map_tsum h

theorem opParamCLM_apply_of_summable {Φ : Quad S N}
    (h : Summable fun ι ↦ walkParam m n Yc s (F.walk ι) • F.term ι Φ) (f : E₁) :
    F.opParamCLM m n Yc s Φ f = F.opParam m n Yc s Φ f :=
  opParamWithCLM_apply_of_summable h f

open Classical in
/-- **The operator norm of a term of `K(s)` by a weight** (Core, proof of
`lem:walk-expansion-parameters`(ii)), for any parameters `s_ω` of the walks: at a quadruple `Φ` on
the bonds of `Y` at which `K(s)` is defined (`ParamDefinedWith`), if
`|s_ι|e^{-δd_{ω(ι)}(y, y')} ≤ w(y, y')` with `w ≥ 0`, `[f]_y ≤ C₁‖f‖` and `‖g‖ ≤ C₂Σ_y[g]_y` at
the configuration of `Φ`, then
`‖s_ιK_ι(Φ)‖ ≤ C₂C₁Σ_y b_ι[y ∈ □̃_0^{r_0+4}] a_{j(y)}^p Σ_{y' ∈ Y} w(y, y')`
(`IsFamily.blk_smul_term_le_of_weight`). -/
theorem IsFamily.norm_smul_term_le_of_weight (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) {Y : Set Fine} {Φ : Quad S N}
    {par : RWalk hD RW → ℂ} (hdef : ParamDefinedWith 𝔔 F.walk par Y Φ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ f y, κ₁.blk Φ.U f y ≤ C₁ * ‖f‖) (hC₁0 : 0 ≤ C₁)
    (hC₂ : ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk Φ.U g y) (hC₂0 : 0 ≤ C₂) (ι : F.Idx)
    {w : WalkLocal.Bp S → WalkLocal.Bp S → ℝ}
    (hw : ∀ y y', ‖par (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤ w y y')
    (hw0 : ∀ y y', 0 ≤ w y y') :
    ‖par (F.walk ι) • F.term ι Φ‖ ≤
      C₂ * C₁ * ∑ y : WalkLocal.Bp S,
        (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
          (vectorBlockSpacing S y.1 ^ p *
            ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y), w y y') := by
  set W : WalkLocal.Bp S → ℝ := fun y ↦
    (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
      (vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y), w y y')
  have hW : ∀ y, 0 ≤ W y := fun y ↦ mul_nonneg (by split_ifs; exacts [hF.b_nonneg ι, le_rfl])
    (mul_nonneg (zpow_pos (vectorBlockSpacing_pos S y.1) _).le
      (Finset.sum_nonneg fun _ _ ↦ hw0 _ _))
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC₂0 hC₁0) (Finset.sum_nonneg fun y _ ↦ hW y)) fun f ↦ ?_
  have hblk (y : WalkLocal.Bp S) :
      κ₂.blk Φ.U ((par (F.walk ι) • F.term ι Φ) f) y ≤ W y * (C₁ * ‖f‖) := by
    refine (hF.blk_smul_term_le_of_weight hκ₁ hκ₂ hdef ι f y (hw y) (hw0 y)).trans ?_
    simp only [W, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    gcongr with y'
    · split_ifs; exacts [hF.b_nonneg ι, le_rfl]
    · exact (zpow_pos (vectorBlockSpacing_pos S y.1) _).le
    · exact hw0 _ _
    · exact hC₁ f y'
  calc ‖(par (F.walk ι) • F.term ι Φ) f‖
      ≤ C₂ * ∑ y, W y * (C₁ * ‖f‖) :=
        (hC₂ _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hblk y) hC₂0)
    _ = C₂ * C₁ * (∑ y, W y) * ‖f‖ := by rw [← Finset.sum_mul]; ring

open Classical in
/-- **The operator norm of a term of `K(s)`** (Core, proof of `lem:walk-expansion-parameters`(ii):
"the bound of (i) does not depend on `s` or on the pair"): at a quadruple `Φ` on the bonds of `Y`
at which `K(s)` is defined, if `[f]_y ≤ C₁‖f‖` and `‖g‖ ≤ C₂Σ_y[g]_y` at the configuration of `Φ`,
then `‖s_ιK_ι(Φ)‖` is bounded by a number which depends on `Φ` and `s` only through `C₁` and
`C₂`. -/
theorem IsFamily.norm_walkParam_smul_term_le (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ f y, κ₁.blk Φ.U f y ≤ C₁ * ‖f‖) (hC₁0 : 0 ≤ C₁)
    (hC₂ : ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk Φ.U g y) (hC₂0 : 0 ≤ C₂) (ι : F.Idx) :
    ‖walkParam m n Yc s (F.walk ι) • F.term ι Φ‖ ≤
      C₂ * C₁ * ∑ y : WalkLocal.Bp S,
        (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
          (Real.exp (16 * κ) * vectorBlockSpacing S y.1 ^ p *
            ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ Y),
              Real.exp (-(δ / 2 * S.dF y.1 y'.1))) := by
  refine (hF.norm_smul_term_le_of_weight hκ₁ hκ₂ hdef hC₁ hC₁0 hC₂ hC₂0 ι
    (fun y y' ↦ norm_walkParam_mul_exp_le hP hκ hδ hδM hs _ y.1 y'.1)
    fun _ _ ↦ by positivity).trans_eq ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

open Classical in
/-- **One summable majorant of the terms of `K(s)` for all the parameters with one weight** (Core,
proof of `lem:walk-expansion-parameters`(ii): "the bound of (i) does not depend on `s`"): at a
quadruple at which the block norms of the inputs are bounded by a multiple of the norm and those
of the outputs dominate it, there is a summable family `M` such that `‖s_ιK_ι‖ ≤ M_ι` for every
index `ι` and all the parameters `s_ω` with which `K(s)` is defined on `Y` and
`|s_ι|e^{-δd_{ω(ι)}(y, y')} ≤ w(y, y')` for every `ι`, for a fixed weight `w ≥ 0`. -/
theorem IsFamily.exists_summable_majorant_of_weight (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) {Φ : Quad S N} (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖)
    (hκ₂ : κ₂.IsBlockNorm) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (Y : Set Fine)
    {w : WalkLocal.Bp S → WalkLocal.Bp S → ℝ} (hw0 : ∀ y y', 0 ≤ w y y') :
    ∃ M : F.Idx → ℝ, Summable M ∧ ∀ par : RWalk hD RW → ℂ,
      ParamDefinedWith 𝔔 F.walk par Y Φ →
      (∀ ι y y', ‖par (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤ w y y') →
        ∀ ι, ‖par (F.walk ι) • F.term ι Φ‖ ≤ M ι := by
  obtain ⟨C₁, hC₁⟩ := hC₁
  obtain ⟨C₂, hC₂⟩ := hκ₂.dominates Φ.U
  have hκ₂0 (g : E₂) : 0 ≤ ∑ y, κ₂.blk Φ.U g y := Finset.sum_nonneg fun y _ ↦ hκ₂.nonneg _ _ _
  exact ⟨_, (summable_sum fun y _ ↦
    (IsWalkFamily.tsum_bound_le hF hsep y.1).1.mul_right _).mul_left (max C₂ 0 * max C₁ 0),
    fun par hdef hw ι ↦ hF.norm_smul_term_le_of_weight hκ₁ hκ₂ hdef
      (fun f y ↦ (hC₁ f y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
      (le_max_right _ _)
      (fun g ↦ (hC₂ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hκ₂0 g)))
      (le_max_right _ _) ι (hw ι) hw0⟩

/-- **The series of operators of `K(s)` converges, by a weight**, for any parameters `s_ω` of the
walks: at a quadruple at which `K(s)` is defined, if `|s_ι|e^{-δd_{ω(ι)}(y, y')} ≤ w(y, y')` for
every index `ι`, with `w ≥ 0` independent of `ι`, the block norms of the inputs at its
configuration are bounded by a multiple of the norm and those of the outputs dominate it
(`IsFamily.exists_summable_majorant_of_weight`). -/
theorem IsFamily.summable_smul_term_of_weight [CompleteSpace E₂]
    (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₁ : κ₁.IsBlockNorm) {Φ : Quad S N}
    (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖) (hκ₂ : κ₂.IsBlockNorm)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {Y : Set Fine} {par : RWalk hD RW → ℂ}
    (hdef : ParamDefinedWith 𝔔 F.walk par Y Φ) {w : WalkLocal.Bp S → WalkLocal.Bp S → ℝ}
    (hw : ∀ ι y y', ‖par (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤ w y y')
    (hw0 : ∀ y y', 0 ≤ w y y') :
    Summable fun ι ↦ par (F.walk ι) • F.term ι Φ :=
  have ⟨_, hM, hle⟩ := hF.exists_summable_majorant_of_weight hκ₁ hC₁ hκ₂ hsep Y hw0
  .of_norm_bounded hM (hle par hdef hw)

/-- **The series of operators of `K(s)` converges** (Core, `lem:walk-expansion-parameters`(i),(ii):
the bound on `s` only sets the constants) for every `s` at which `K(s)` is defined, with `δ ≥ 0`,
if the block norms of the inputs at the configuration of the quadruple are bounded by a multiple of
the norm (`IsContinuousBlockSeminorm.exists_le_mul_norm`, `IsLocallyUniform.exists_le_mul_norm`)
and those of the outputs dominate it: `|s_ι| ≤ Π_{Δ ∈ σ₀} max(1, |s(Δ)|)` uniformly in `ι`
(`norm_walkParam_le_prod_max`) and `e^{-δd_ω} ≤ 1`. -/
theorem IsFamily.summable_walkParam_smul_term [CompleteSpace E₂]
    (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₁ : κ₁.IsBlockNorm) {Φ : Quad S N}
    (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖) (hκ₂ : κ₂.IsBlockNorm)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) {Y : Set Fine}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) :
    Summable fun ι ↦ walkParam m n Yc s (F.walk ι) • F.term ι Φ :=
  hF.summable_smul_term_of_weight hκ₁ hC₁ hκ₂ hsep hdef
    (fun _ _ _ ↦ norm_walkParam_mul_exp_le_prod_max m n Yc s hδ _ _ _) fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _)

/-- **`K(s)` is the continuous linear map `opParamCLM`** (Core, `lem:walk-expansion-parameters`(i))
for every `s` at which it is defined, with `δ ≥ 0`: the series of operators converges
(`IsFamily.summable_walkParam_smul_term`), and its sum acts on every input as the series of the
terms. -/
theorem IsFamily.opParamCLM_apply [CompleteSpace E₂] (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) {Φ : Quad S N} (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖)
    (hκ₂ : κ₂.IsBlockNorm) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ)
    {Y : Set Fine} (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) (f : E₁) :
    F.opParamCLM m n Yc s Φ f = F.opParam m n Yc s Φ f :=
  opParamCLM_apply_of_summable (hF.summable_walkParam_smul_term hκ₁ hC₁ hκ₂ hsep hδ hdef) f

/-- **`lem:walk-expansion-parameters`(ii), the covariance of the operator** (Core, l. 9743), for
every `s`: if `K(s)` is defined at `Φ`, the gauge transform `Φ^u` by a complex gauge
transformation is admissible on the same set, and the gauge transformations act on the inputs and
on the outputs by linear group actions, then `K(s)(Φ^u) = Ad_u K(s)(Φ) Ad_u⁻¹`, the operators
being the sums of the series of operators.  The series need not converge: conjugation by `Ad_u`
is a continuous linear equivalence of the spaces of operators. -/
theorem IsFamily.opParamCLM_gauge (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsLinearAction) (hκ₁m : κ₁.IsMulAction) (hκ₂ : κ₂.IsLinearAction)
    (hκ₂m : κ₂.IsMulAction) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : WalkFamilies.Admissible hD RW 𝔔 Y (Φ.gauge u)) :
    F.opParamCLM m n Yc s (Φ.gauge u) =
      (hκ₁.actCLE hκ₁m u).arrowCongr (hκ₂.actCLE hκ₂m u) (F.opParamCLM m n Yc s Φ) := by
  simp only [opParamCLM, opParamWithCLM, ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun ι ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearEquiv.arrowCongr_apply, ObjKind.IsLinearAction.coe_actCLE_symm,
    ObjKind.IsLinearAction.coe_actCLE, smul_apply, smul_apply,
    ← hF.walkParam_smul_term_gauge hκ₂ hdef hu hΦu ι, hκ₁m.act_act_inv]

/-- **`lem:walk-expansion-parameters`(ii), the covariance of the operator, composed**:
`K(s)(Φ^u) Ad_u = Ad_u K(s)(Φ)` (`IsFamily.opParamCLM_gauge`). -/
theorem IsFamily.opParamCLM_gauge_comp (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsLinearAction) (hκ₁m : κ₁.IsMulAction) (hκ₂ : κ₂.IsLinearAction)
    (hκ₂m : κ₂.IsMulAction) {Y : Set Fine} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 F.walk s Y Φ) {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : WalkFamilies.Admissible hD RW 𝔔 Y (Φ.gauge u)) :
    (F.opParamCLM m n Yc s (Φ.gauge u)).comp (hκ₁.actCLM u) =
      (hκ₂.actCLM u).comp (F.opParamCLM m n Yc s Φ) := by
  ext x
  simp [hF.opParamCLM_gauge hκ₁ hκ₁m hκ₂ hκ₂m hdef hu hΦu, hκ₁m.act_inv_act]

/-- **`K(s)` maps `V₁` into `V₂` if its terms do** (Core, `def:unit-walks`(iii),
`lem:real-walk-families`: the operators act between objects with values in `𝔤^c`), for any
parameters `s_ω` of the walks: if the terms map `V₁` into a closed subspace `V₂` at the quadruples
admissible on the sets of their walks, `K(s)` is defined at `Φ` and its series of operators
converges, then `K(s)(Φ)` maps `V₁` into `V₂`. -/
theorem MapsToOn.mapsTo_opParamWithCLM {V₁ : Set E₁} {V₂ : Submodule ℂ E₂}
    (hV₂ : IsClosed (V₂ : Set E₂)) (hF : F.MapsToOn 𝔔 V₁ V₂) {Y : Set Fine} {Φ : Quad S N}
    {par : RWalk hD RW → ℂ} (hdef : ParamDefinedWith 𝔔 F.walk par Y Φ)
    (hsum : Summable fun ι ↦ par (F.walk ι) • F.term ι Φ) :
    Set.MapsTo (F.opParamWithCLM par Φ) V₁ V₂ := fun f hf ↦
  hV₂.mem_of_tendsto (hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ E₂ f))
    (Eventually.of_forall fun _ ↦ V₂.sum_mem fun ι _ ↦ by
      by_cases h : par (F.walk ι) = 0
      · simp [h]
      · exact V₂.smul_mem _ (hF ι Φ (hdef.1.mono (hdef.2 ι h)) hf))

end CLM

/-! ### The holomorphy in the parameters -/

/-- **`K(s)` is holomorphic in the parameters, by a weight** (Core, proof of
`lem:walk-expansion-parameters`(ii): "each term is the product of a monomial in the numbers `s(Δ)`
and of a holomorphic function, and the bound of (i) does not depend on `s`"), at a fixed quadruple
`Φ`, for parameters `s_ω = P(x)(ω)` of the walks depending on a point `x` of an open set `D`: if
every `P(·)(ω)` is holomorphic on `D`, `K(P(x))` is defined at `Φ` on the bonds of `Y` for every
`x ∈ D`, and `|P(x)(ω(ι))|e^{-δd_{ω(ι)}(y, y')} ≤ w(y, y')` for every `x ∈ D` and every `ι`, with a
weight `w ≥ 0`, then the operator `K(P(x))(Φ)` is holomorphic on `D`.  The block norms of the inputs
at the configuration of `Φ` are bounded by a multiple of the norm, and those of the outputs dominate
it. -/
theorem IsFamily.analyticOnNhd_opParamWithCLM_of_weight [CompleteSpace E₂]
    (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₁ : κ₁.IsBlockNorm) {Φ : Quad S N}
    (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖) (hκ₂ : κ₂.IsBlockNorm)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {P : X → RWalk hD RW → ℂ} {D : Set X} (hD : IsOpen D)
    (hP : ∀ ω, AnalyticOnNhd ℂ (fun x ↦ P x ω) D) {Y : Set Fine}
    (hdef : ∀ x ∈ D, ParamDefinedWith 𝔔 F.walk (P x) Y Φ)
    {w : WalkLocal.Bp S → WalkLocal.Bp S → ℝ}
    (hw : ∀ x ∈ D, ∀ ι y y', ‖P x (F.walk ι)‖ * Real.exp (-(δ * (F.walk ι).dist y.1 y'.1)) ≤
      w y y') (hw0 : ∀ y y', 0 ≤ w y y') :
    AnalyticOnNhd ℂ (fun x ↦ F.opParamWithCLM (P x) Φ) D := fun x₀ hx₀ ↦ by
  obtain ⟨M, hM, hle⟩ := hF.exists_summable_majorant_of_weight hκ₁ hC₁ hκ₂ hsep Y hw0
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hD x₀ hx₀
  exact AnalyticSeries.analyticAt_tsum hR
    (fun ι x hx ↦ ((hP (F.walk ι)).mono hball x hx).smul analyticAt_const)
    (fun ι x hx ↦ hle (P x) (hdef x (hball hx)) (hw x (hball hx)) ι) hM

/-! ### The holomorphy -/

section Holomorphy

variable {σ : Finset (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}

open Classical in
/-- **One summable majorant of the terms of `K(s)` near a parameter and a pair** (Core, proof of
`lem:walk-expansion-parameters`(ii): "the bound of (i) does not depend on `s` or on the pair", the
admissible pairs forming an open set): if `|t(Δ)| < e^{κ₁}` and `move U v` is admissible on
`Y(σ)`, then for the parameters `s` extended by zero from parameters on `σ` near `t`, and the
quadruples `move U (v + φw)` with `w` near `0`, the quadruple is admissible on `Y(σ)` (so that
`K(s)` is defined there, `paramDefined_YSigma`) and the operator norms of the terms of `K(s)` are
bounded by one summable family. -/
theorem IsFamily.exists_summable_majorant_nhds_move (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (h𝔔 : IsLocalDomains G 𝔔) (hκ₁ : κ₁.IsBlockNorm) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂u : κ₂.IsLocallyUniform) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m) {t : σ → ℂ}
    (ht : ∀ c, ‖t c‖ < Real.exp κ) (hφ : ∀ w, LieCQuad G (v + φ w))
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v)) :
    ∃ M : F.Idx → ℝ, Summable M ∧ ∀ᶠ q : (σ → ℂ) × W in 𝓝 (t, 0),
      WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U (v + φ q.2)) ∧
      ∀ ι, ‖walkParam m n Yc (extendParam σ q.1) (F.walk ι) •
        F.term ι (Quad.move U (v + φ q.2))‖ ≤ M ι := by
  set Φ : (σ → ℂ) × W → Quad S N := fun q ↦ Quad.move U (v + φ q.2)
  have hv : Continuous fun q : (σ → ℂ) × W ↦ v + φ q.2 :=
    continuous_const.add (φ.continuous.comp continuous_snd)
  have hU : Continuous fun q : (σ → ℂ) × W ↦ (Φ q).U := by
    change Continuous fun q : (σ → ℂ) × W ↦
      AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • (v + φ q.2).1)
    exact (RetainedUnit.continuous_moveC.comp (continuous_const.prodMk continuous_id)).comp
      (hv.fst.const_smul ((SequenceAverages.a0 S : ℝ) : ℂ))
  obtain ⟨C₁, hC₁⟩ := hκ₁u.le_norm (Φ (t, 0)).U
  obtain ⟨C₂, hC₂⟩ := hκ₂u.dominates (Φ (t, 0)).U
  have hlim : Tendsto (fun q : (σ → ℂ) × W ↦ v + φ q.2) (𝓝 (t, 0)) (𝓝 v) := by
    simpa using hv.tendsto (t, 0)
  refine ⟨fun ι ↦ max C₂ 0 * max C₁ 0 * ∑ y : WalkLocal.Bp S,
      (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
        (Real.exp (16 * κ) * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S ↦ y'.1 ∈ YSigma (S := S) m n Yc σ),
            Real.exp (-(δ / 2 * S.dF y.1 y'.1))),
    (summable_sum fun y _ ↦ (IsWalkFamily.tsum_bound_le hF hP.sep y.1).1.mul_right _).mul_left _,
    ?_⟩
  filter_upwards [eventually_all.2 fun c ↦ (isOpen_lt (continuous_norm.comp
      ((continuous_apply c).comp continuous_fst)) continuous_const).mem_nhds (ht c),
    hlim.eventually (h𝔔.eventually_admissible_move (by simpa using hφ 0) hadm),
    (hU.tendsto (t, 0)).eventually hC₁, (hU.tendsto (t, 0)).eventually hC₂] with q h1 h2 h3 h4
  refine ⟨h2 (hφ q.2), fun ι ↦ hF.norm_walkParam_smul_term_le hκ₁ hκ₂ hP hκ hδ hδM
    (fun c _ ↦ norm_extendParam_le (Real.exp_pos κ).le (fun c ↦ (h1 c).le) c)
    (F.paramDefined_YSigma (fun c _ hc ↦ extendParam_of_notMem _ hc) (h2 (hφ q.2)))
    (fun f y ↦ (h3 f y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
    (le_max_right _ _) (fun g ↦ (h4 g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun y _ ↦ hκ₂.nonneg _ _ _))) (le_max_right _ _) ι⟩

/-- **`lem:walk-expansion-parameters`(ii), the holomorphy of the operator** (Core, l. 9743): let
`s` be the parameters which vanish outside a finite set `σ` of cubes and have the values `t` on
`σ`, with `|t(Δ)| < e^{κ₁}` and `δM ≥ 2¹⁴κ₁`.  For a fixed gauge field `U`, entries `v` with values
in `𝔤^c` at which the quadruple `move U v` is admissible on `Y(σ)`, and a complex-linear family
`w ↦ v + φw` of entries with values in `𝔤^c`, the operator `K(s)(move U (v + φw))` is holomorphic
in `(t, w)` at `(t, 0)`.  The local domains are open (`IsLocalDomains`), and the constants of the
block norms are locally uniform in the configuration (`ObjKind.IsLocallyUniform`); see the module
docstring. -/
theorem IsFamily.analyticAt_opParamCLM [CompleteSpace E₂] (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (h𝔔 : IsLocalDomains G 𝔔) (hκ₁ : κ₁.IsBlockNorm) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂u : κ₂.IsLocallyUniform) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m) {t : σ → ℂ}
    (ht : ∀ c, ‖t c‖ < Real.exp κ) (hφ : ∀ w, LieCQuad G (v + φ w))
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v)) :
    AnalyticAt ℂ (fun q : (σ → ℂ) × W ↦
      F.opParamCLM m n Yc (extendParam σ q.1) (Quad.move U (v + φ q.2))) (t, 0) := by
  obtain ⟨M, hM, hev⟩ :=
    hF.exists_summable_majorant_nhds_move h𝔔 hκ₁ hκ₁u hκ₂ hκ₂u hP hκ hδ hδM ht hφ hadm
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine AnalyticSeries.analyticAt_tsum hR (fun ι q hq ↦ ?_) (fun ι q hq ↦ (hball q hq).2 ι) hM
  -- each term is analytic on the ball
  by_cases hz : ∃ t' : σ → ℂ, walkParam m n Yc (extendParam σ t') (F.walk ι) ≠ 0
  · obtain ⟨t', ht'⟩ := hz
    have hK : AnalyticAt ℂ (fun w ↦ F.term ι (Quad.move U (v + φ q.2 + φ w))) 0 :=
      hF.holo ι U (v + φ q.2) φ (fun w ↦ by rw [add_assoc, ← map_add]; exact hφ _)
        ((hball q hq).1.mono (RWalk.X_subset_YSigma (fun c _ hc ↦ extendParam_of_notMem _ hc) ht'))
    have hK' : AnalyticAt ℂ (fun q' : (σ → ℂ) × W ↦ F.term ι (Quad.move U (v + φ q'.2))) q := by
      convert hK.comp_of_eq (analyticAt_snd.sub analyticAt_const) (sub_self _) using 2 with q'
      simp [map_sub]
    exact (analyticAt_walkParam (fun c ↦ (analyticAt_extendParam σ c _).comp analyticAt_fst)
      m n Yc _).smul hK'
  · push Not at hz
    simp only [hz, zero_smul]
    exact analyticAt_const

/-- **`lem:walk-expansion-parameters`(ii), the holomorphy, for each input** (Core, l. 9743):
`K(s)(move U (v + φw))f` is holomorphic in `(t, w)` at `(t, 0)`, the operator being holomorphic
(`IsFamily.analyticAt_opParamCLM`) and equal to the series of the terms near `(t, 0)`. -/
theorem IsFamily.analyticAt_opParam [CompleteSpace E₂] (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (h𝔔 : IsLocalDomains G 𝔔) (hκ₁ : κ₁.IsBlockNorm) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂u : κ₂.IsLocallyUniform) (hP : ParamSetting S RW m n) {κ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m) {t : σ → ℂ}
    (ht : ∀ c, ‖t c‖ < Real.exp κ) (hφ : ∀ w, LieCQuad G (v + φ w))
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v))
    (f : E₁) :
    AnalyticAt ℂ (fun q : (σ → ℂ) × W ↦
      F.opParam m n Yc (extendParam σ q.1) (Quad.move U (v + φ q.2)) f) (t, 0) := by
  obtain ⟨M, hM, hev⟩ :=
    hF.exists_summable_majorant_nhds_move h𝔔 hκ₁ hκ₁u hκ₂ hκ₂u hP hκ hδ hδM ht hφ hadm
  exact (((ContinuousLinearMap.apply ℂ E₂ f).analyticAt _).comp
    (hF.analyticAt_opParamCLM h𝔔 hκ₁ hκ₁u hκ₂ hκ₂u hP hκ hδ hδM ht hφ hadm)).congr
    (hev.mono fun _ hq ↦ opParamCLM_apply_of_summable (.of_norm_bounded hM hq.2) f)

end Holomorphy

end CoreLean.WilsonLoop.WalkTermFamily
