module

public import CoreLean.WilsonLoop.Proof.DressedLoopTail
public import CoreLean.WilsonLoop.Lattice.BondCast
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair
public import CoreLean.WilsonLoop.Proof.StepRemainder
public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.LevelTubeSetting
public import CoreLean.WilsonLoop.Core.InitialDensity
public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Statement

/-!
# Dressed loops along the run — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:dressed-loops`) calls an
ensemble *dressed at the step `k`* if `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`, the sum over the
labelled terms of `ϱ_k`, with a dressed loop `𝒲_k` of the step `k` on each of them.  The numerator
`N_n` of the run is in Lean the density `ϱ^h_n` with each term multiplied by the loop carried to it
(`ParameterConstants.TubeSetting.numeratorDensity`, `ParameterConstants.TubeSetting.carriedLoop`),
so that the ensemble is dressed at the step `n` if the carried loop is a dressed loop
(`IsDressedLoop`) on each term of `ϱ^h_n`.  `thm:inductive-step` carries this from the step `k` to
the step `k + 1` with the same constants, and `cor:dressed-every-step` follows by induction from the
step `0`, at which the carried loop is the observable `W_𝒞`, the product of the leading words of
the loops at `V₀`.

The statements here and in `Proof/DressedLoopStep.lean` are the **structural part** of
`thm:inductive-step` and `cor:dressed-every-step`: the form `eq:dressed-loop`, the covariance of
the insertions, the normalisation (the step factors of the construction, the scalar bounds
`eq:scalar-bounds` with the remainders `eq:step-remainder`), and the insertion bound
`eq:insertion-bound`, for the clauses of
`def:dressed-loop` which are formalised (`Proof/DressedLoop.lean`).

## Main definitions

* `ParameterConstants.TubeSetting.IsDressedAt`: the loop carried to every term of `ϱ^h_n` is a
  dressed loop of the step `n`, for given loops, representations, bounds and normalisation.
* `ParameterConstants.TubeSetting.ensembleObservable`, `ParameterConstants.TubeSetting.loopPath`:
  the observable `W_𝒞` of an ensemble on the lattice of the order `j₀`, read on the fine lattice,
  and the loops of the ensemble as paths of the fine lattice.
* `RGConstruction.ensembleStepFactor`: `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)`, the normalisation of a
  dressed loop of the step `n`.
* `CoreLean.WilsonLoop.DressedRunConstants`: the constants of the class along the run: those of the
  clauses, the constants of the small parameters (`eq:class-parameters`), of the remainders
  (`eq:step-remainder`), `C_lt`, the constants of `eq:insertion-bound`, the constant `C^𝐑_cr` of
  `eq:cross-bound` and the constant `C_c` of `eq:sup-clause`.
* `ParameterConstants.TubeSetting.stepRemainderData`, `ParameterConstants.TubeSetting.runBounds`:
  the numbers of the step `j` of the run for an ensemble, and the bounds
  `Σ_{1 ≤ j ≤ n} ε_j(𝒞, T)` and `C_lt τ̂_j²` of `eq:scalar-bounds`, the coefficients of
  `eq:insertion-bound`, the bounds `A^×_j` of `eq:cross-bound` and `C_c ρ_n` of `eq:sup-clause`.
* `ParameterConstants.TubeSetting.runBoundsBeforeOperation`: the bounds of the step `n` before its
  `𝐑`-operation (`prop:r-flat-part`, `eq:cross-bound`), with
  `DressedRunConstants.crossStepBound`, the bound `A^×_j` from the numbers of the step.
* `Tube.stoppingCouplingInvSq`: `γ_q⁻² = ḡ⁻² + b j_q - C_W` (`eq:stopping-coupling`).
* `DressedRunConstants.AmplitudeLE`: the order of the constants of the class by their amplitudes.
* `ParameterConstants.TubeSetting.IsEnsembleDressedAt`: **the ensemble is dressed at the step `n`**
  ([WL], after `def:dressed-loop`), on the run of a chain run, with the normalisation of the step
  factors of an RG construction and the bounds of the run.

## Main statements

* `Density.backgroundField_initialTerm`: the background of the term of `ϱ₀` is its field `V₀`.
* `ParameterConstants.TubeSetting.ensembleObservable_eq_leadingWord`: `W_𝒞` is the product of the
  leading words of the loops (`Ensemble.prod_ntrL_toHom_hol_eq_observable`).
* `ConstructionConstants.zpow_γsharp_le_stoppingCouplingInvSq_tube`: `γ_q ≤ γ_♯(c)` for the tube
  of a target at every level `q ≥ q_♯(c, ḡ)`.
* `ParameterConstants.TubeSetting.runBounds_nonneg`: the bounds of the run are nonnegative at the
  steps `n ≤ k`.
* `ParameterConstants.TubeSetting.isDressedAt_zero`, `isEnsembleDressedAt_zero`: **the ensemble is
  dressed at the step `0`** ([WL], the remark after `def:dressed-loop`).
* `ParameterConstants.TubeSetting.isDressedAt_succ_iff`, `isEnsembleDressedAt_succ_iff`: dressed at
  the step `n + 1` is dressed on the terms of `𝐑 F_{n+1} T ϱ^h_n`, with the factor which the step
  and the operation carry (`carriedLoop_succ`), and `RGConstruction.ensembleStepFactor_succ`.
  The inductive step itself is in `Proof/DressedLoopStep.lean`.

## Implementation notes

* **The gate.**  The class is that of `IsDressedLoop`, without the clauses of `def:dressed-loop`
  which are not yet formalised: the remaining bounds of (ii), the holomorphy of (iii), the torus
  consistency (vi) and the bounds of (vii) (see `Proof/DressedLoop.lean`).  No analytic
  conclusion may take `IsDressedAt` or `IsEnsembleDressedAt` as a hypothesis until those clauses
  are in.
* **`ḡ` and `q` as in `thm:main`** ([WL] `sec:results`, `app:constants`): `ḡ ∈ (0, γ₀]` and
  `γ_q ≤ γ_♯(c_𝒞)`, for thresholds `γ₀ > 0` and `γ_♯` positive and nonincreasing
  (`StoppingCouplingBound`) which depend on the constants of the construction and on `Λ_*`
  (`sec:cauchy-proof`: the requirements of the first kind bound `ḡ`, those of the second kind bound
  `γ_q` in terms of `c_𝒞`).  The statements take the
  constants `C : PreCouplingConstants L` chosen before `γ`, give `γ_♯` and the constants of the
  class existentially after `C`, and hold for all small `γ` (`∀ᶠ γ in 𝓝[>] 0`) on the chain runs of
  the constants `C` at `γ`: [WL] chooses `γ` last, and the requirements of the first kind follow
  from `ḡ ≤ γ` (`Tube.gbar_le_gamma`).  `γ_q ≤ γ_♯(c)` is `γ_♯(c)⁻² ≤ γ_q⁻²`
  (`Tube.stoppingCouplingInvSq`), which `Parameters.stoppingCoupling_le` derives from
  `q ≥ q_♯(c, ḡ)`.  For the tube of a target the constants `b`, `C_W` of the tube are those of
  `thm:coupling-flow` in `Parameters` (`ConstructionConstants.stoppingCouplingInvSq_tube`,
  `ConstructionConstants.zpow_γsharp_le_stoppingCouplingInvSq_tube`).
* **The ensemble.**  The loops are those of an ensemble `𝒞` on the lattice of the order
  `j₀ = K - q` of the torus (the lattice `𝕋_q` of the loops at the level `q`), read on the fine
  lattice by `refinePath` (`loopPath`), with the representations of the ensemble; the observable
  is `W_𝒞` (`Ensemble.observable`).  The admissibility of the loops ([WL]: "whose loops are
  admissible") is a hypothesis.
* **The normalisation** is `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` with the step factors `κ_j` of an RG
  construction (`RGConstruction.stepFactor`, [WL] `def:step-factor`) which are those recovered from
  the words of the run (`RGConstruction.HasRunRecoveredStepFactorsAt`, [WL] `eq:recover-step`) on
  the loops of the ensemble, which lie on tori of the chain (`RGConstruction.IsChainLoopAt`).  The
  run is that of a chain run (`ParameterConstants.ChainRun`) on the torus of the setting; the
  steps are those up to `K' = K - j_q`, with `j_q = rg.stoppingIndex ḡ q` the stopping index of
  the construction, which for the construction of [WL] is that of its stopping data
  (`IsWLConstruction.stoppingIndex_eq`).
* **The scalar bounds.**  `E_const,n` is bounded by `Σ_{1 ≤ j ≤ n} ε_j(𝒞, T)` with the remainders
  `eq:step-remainder` of the step `j` of the run: the perimeters and corner isolations of the
  ensemble at the step `j` are those on `𝕋_q` times `a_j = L^{j₀ - j}`, the torus margin is
  `ι_{T,j} = N^{(j)}/4` (the torus is cubic, `eq:torus-margin`), the block size `M`, the cube size
  `R_j`, the coupling `g_j` of the history, `p_⋆ = 2 p₁ - 14 r`, and the indicator of an `𝐑`-step
  (`DepthConstants.IsRStep`).  The local terms of the step `j` are bounded by `C_lt τ̂_j²`.
* **Quantifiers** ([WL] `def:dressed-loop`(v), `app:constants`, `cor:dressed-every-step`): the
  constants of the class are chosen after the constants `C` of the construction and `Λ_*`, as a
  function of `c_𝒞`, before the coupling `γ`, the RG construction `rg`, the tube, the cutoff, the
  run, the level, the number of loops and the loops.  [WL] fixes the reserve `ν` with `Λ_*` and
  asks the other constants of the class nondecreasing in `c_𝒞` (`app:constants`, (v)).  The
  statements take the rates independent of `c_𝒞` as well, which is our reading and is implied by
  [WL], since the bounds weaken as the rates decrease (take the rates at `c_𝒞 = 0`): the function
  `c_𝒞 ↦ c` is monotone on `[0, ∞)` for the order which compares the amplitudes of constants with
  the same reserve and rates (`DressedRunConstants.AmplitudeLE`).
* **The collar of the marks** at the step `n` of the run has `2(⌊R_n/8⌋ + 1)` layers, with the
  cube size `R_n` of the step (`cubeRange`): [WL]'s collar has `2𝗊_n` layers with the range
  `𝗊_n = ⌈(r_m + R_K + 1)/M⌉ ≤ ⌊R_n/8⌋ + 1` of the step (`lem:regions`(iii),
  `stepRange_le_cubeRange`), which the run does not record, so that the marks of the run are at
  least [WL]'s.
* **The run** is that of a history of the tube which is a flow (`historyCoeff β x j = 0`), with
  run data whose numbers satisfy the Core's hypotheses at every step (`RunData.IsStepNumbers`), the
  setting of `isStepGaugeInvariant_carriedLoop_of_pos` (`Proof/NumeratorIntegral.lean`).
* **The spacing of the current.**  The insertions are evaluated at the pair of the background with
  its current at the fine spacing `a₀ = L^{-k}` of the scales of the run (`Scales.spacing 0`), the
  physical units in which the Core's sets of pairs measure the second entry (`HasDivergenceSize`,
  and the sets `𝒮_n(U)` of `eq:space-of-step`, `stepNbhd`).  [WL] `def:dressed-loop`(iii) gives
  the domain and the functions "in the units of the fine lattice", where the current is
  `J_fine = a₀³ J`; the two descriptions differ by the dilation by `a₀`, which is the same at all
  the steps of the run, so that the insertions at the later steps are "the same function of the
  configuration and of the current" in either.
* **The unit constant** `u_⋆` of the remainders is [WL]'s `2⁸ K_D Λ_*` (`unitConstant`).

## References

* [WL] `def:dressed-loop` and the definition after it of an ensemble dressed at a step,
  `thm:inductive-step`, `cor:dressed-every-step`, `eq:numerator-integral`, `def:step-factor`,
  `eq:recover-step`, `eq:scalar-bounds`, `eq:step-remainder`.
-/

@[expose] public section

open Finset Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The background of the term of `ϱ₀` is its field** `V₀`, read on the fine torus (Core, the
proof of `thm:inductive`: "the background `V₀`"). -/
@[simp]
theorem Density.backgroundField_initialTerm {C : CubeSystem} [CompactSpace G.carrier] (g₀ : ℝ)
    (V : GField G (C.cellNum 0)) :
    (Density.initialTerm (C := C) (G := G) g₀).backgroundField V = V.cast C.cellNum_zero := by
  change (SupportField.restrict _ (Data.ofZero V).background).extend (Data.ofZero V).background = _
  rw [SupportField.extend_restrict, Data.background_ofZero]

/-- **The leading words do not see a relabelling of the lattice**: the product of the leading words
of the paths `γ_c` at `V` is that of the transported paths at the transported field. -/
theorem GField.leadingWord_cast {κ : Type*} [Fintype κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {m m' : ℕ} (h : m = m') (V : GField G m) (γ : κ → List (Bond m)) :
    (V.cast h).leadingWord π (fun c ↦ (γ c).map (Bond.cast h)) = V.leadingWord π γ := by
  subst h
  simp only [Bond.map_cast_rfl, GField.cast_rfl]

/-- **The observable is the product of the leading words** of the loops refined to the lattice of
the field ([WL] `sec:dressed-loops`(c) and `eq:ensemble-observable`). -/
theorem Ensemble.leadingWord_refinePath {n : ℕ} (E : Ensemble n G) (r : ℕ) (V : GField G (r * n)) :
    V.leadingWord (fun c : Fin E.loops.length ↦ E.loops[c].2.toUnitaryRep)
      (fun c ↦ refinePath r E.loops[c].1.bonds) = E.observable r V := by
  rw [← E.prod_ntrL_toHom_hol_eq_observable V]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← UnitaryRep.coe_apply_hol]
  rfl

/-- **The step factors of the steps `1, …, n` of the loops of an ensemble** ([WL]
`eq:dressed-loop`): `κ^{(n)} = Π_i Π_{j ≤ n} κ_j(C_i, χ_i)`, with the step factors of the
construction (`RGConstruction.stepFactor`, of which the index `j` is the step `j + 1`).  At the
stopping step `K - j_q` it is the denominator `Π_i κ_K^{(q)}(C_i, χ_i)` of the renormalised
expectation (`ensembleStepFactor_stop`). -/
def RGConstruction.ensembleStepFactor {L : ℕ} (rg : RGConstruction G L) (K q : ℕ) (gbar : ℝ)
    {n : ℕ} (E : Ensemble n G) (m : ℕ) : ℂ :=
  (E.loops.map fun p ↦ ∏ j ∈ range m, rg.stepFactor K q gbar j p.1 p.2).prod

@[simp]
theorem RGConstruction.ensembleStepFactor_zero {L : ℕ} (rg : RGConstruction G L) (K q : ℕ)
    (gbar : ℝ) {n : ℕ} (E : Ensemble n G) : rg.ensembleStepFactor K q gbar E 0 = 1 := by
  simp [ensembleStepFactor]

/-- **The normalisation of the step `m + 1`** ([WL] `eq:dressed-loop`, `thm:inductive-step`: "the
normalisation gains the step factors `κ_{m+1}(C_i, χ_i)`"):
`κ^{(m+1)} = κ^{(m)} Π_i κ_{m+1}(C_i, χ_i)`. -/
theorem RGConstruction.ensembleStepFactor_succ {L : ℕ} (rg : RGConstruction G L) (K q : ℕ)
    (gbar : ℝ) {n : ℕ} (E : Ensemble n G) (m : ℕ) :
    rg.ensembleStepFactor K q gbar E (m + 1) =
      rg.ensembleStepFactor K q gbar E m *
        (E.loops.map fun p ↦ rg.stepFactor K q gbar m p.1 p.2).prod := by
  simp only [ensembleStepFactor, prod_range_succ, List.prod_map_mul]

theorem RGConstruction.ensembleStepFactor_stop {L : ℕ} (rg : RGConstruction G L) (K q : ℕ)
    (gbar : ℝ) {n : ℕ} (E : Ensemble n G) :
    rg.ensembleStepFactor K q gbar E (K - rg.stoppingIndex gbar q) =
      (E.loops.map fun p ↦ rg.normalisation K q gbar p.1 p.2).prod :=
  rfl

/-- **The normalisation of the step `n + 1` with the recovered step factors** ([WL]
`eq:recover-step`, `sec:normalisation`): if the step factors of `rg` are those recovered from the
words of the run `R` on the loops of an ensemble on the tori of the chain
(`HasRunRecoveredStepFactorsAt`), then at a step `n + 1 ≤ K - j_q`,
`κ^{(n+1)} = κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` with the recovered factors
(`ParameterConstants.ChainRun.recoveredStepFactor`). -/
theorem RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt
    [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L] {PC : ParameterConstants L}
    {tube : Tube PC.toTubeClass} {K : ℕ} {rg : RGConstruction G L}
    {R : PC.ChainRun G tube K} {q m n : ℕ} [NeZero m] {E : Ensemble m G}
    (hC : rg.IsChainLoopAt tube K q m)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt R q p.1 p.2)
    (hn : n < K - rg.stoppingIndex tube.gbar q) :
    rg.ensembleStepFactor K q tube.gbar E (n + 1) =
      rg.ensembleStepFactor K q tube.gbar E n *
        (E.loops.map fun p ↦ R.recoveredStepFactor q n p.1 p.2).prod := by
  rw [RGConstruction.ensembleStepFactor_succ]
  congr 2
  exact List.map_congr_left fun p hp ↦ (hκ p hp).stepFactor_eq hC hn

/-- **The constants of the class along the run** ([WL] `def:dressed-loop`(v), Appendix
`app:constants`), for the bound `Λ = Λ_*` of the chord–arc constants: those of the clauses
(`DressedLoopConstants`), the constants of the small parameters of the steps
(`eq:class-parameters`, with the radius `A₁ (log g⁻²)^{p₀}` of the construction), those of the
remainders of the steps (`eq:step-remainder`, with the cross rate `ν_× ≤ ν_e`), the constant
`C_lt` of the local terms (`eq:scalar-bounds`), the constants `C_χ`, `C`, `C`, `C_{S'}` of the
four terms of the insertion bound (`eq:insertion-bound`), the constant `C^𝐑_cr` of the cross groups
which the `𝐑`-operation makes (`eq:cross-bound`; its `C_cr` is that of `eq:step-remainder`), and the
constant `C_c` of the supremum clause (`eq:sup-clause`).  The constants are free here; when they
are fixed ([WL] `app:constants`), the order `C_{S'} ≤ C_cr` has to be among the conditions: the
proof of the cross clause on the term without large-field regions at the next step reads
`2 C_{S'} ρ_j ≤ C_cr 𝔞_j` ([WL] `thm:inductive-step`, clause (ii), `lem:cross-wrapping`(iii)). -/
structure DressedRunConstants (Λ A₁ p₀ : ℝ) extends DressedLoopConstants Λ where
  /-- The constants of `τ_k`, `ρ_k`, `ρ_{t,k}`, `ρ̂_k`. -/
  params : ClassParameterConstants A₁ p₀
  /-- The constants of `ε_j`. -/
  remainder : StepRemainderConstants
  /-- `ν_× ≤ ν_e` ([WL] `app:constants`). -/
  νx_le : remainder.νx ≤ extentRate ν Λ
  /-- `C_lt`. -/
  Clt : ℝ
  Clt_nonneg : 0 ≤ Clt
  /-- `C_χ`, the constant of the deviation in `eq:insertion-bound`. -/
  Cχ : ℝ
  Cχ_nonneg : 0 ≤ Cχ
  /-- The constant `C` of the attached term `C ρ̂_k e^{-c_att d_k(𝔫)/M}`. -/
  Catt : ℝ
  Catt_nonneg : 0 ≤ Catt
  /-- The constant `C` of the marks term `C ρ_{t,k} 𝔪_k(𝔫)`. -/
  Cmark : ℝ
  Cmark_nonneg : 0 ≤ Cmark
  /-- `C_{S'}`, the constant of the wrapping term. -/
  CS' : ℝ
  CS'_nonneg : 0 ≤ CS'
  /-- `C^𝐑_cr`, the constant of the cross groups which the `𝐑`-operation makes
  (`eq:cross-bound`).  The proof chooses it after the constant `C_𝐑` of Supplement
  `S-prop:operation-groups`(iv), which bounds the production of those groups: `C_𝐑` may depend on
  the other constants of the class but not on `C^𝐑_cr` (nor on the constants `C^R_E`, `C^{𝐑×}_E`
  of the remainders of the operation).  [WL] `app:constants` does not list `C^𝐑_cr` among the
  constants of the class (group (b)), and the Supplement lets `C_𝐑` depend "on the constants of
  the construction, of the class, and on `Λ_*`". -/
  CRcr : ℝ
  CRcr_nonneg : 0 ≤ CRcr
  /-- `C_c`, the constant of the supremum clause. -/
  Cc : ℝ
  Cc_nonneg : 0 ≤ Cc

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- **The order of the constants of the class by their amplitudes** ([WL] `def:dressed-loop`(v),
`app:constants`): `c'` has the same reserve `ν` and rates (`c_att`, `c'_*`, and those of the small
parameters and of the remainders) as `c`, and its other constants are at least those of `c`, so
that its bounds are weaker.  [WL] fixes the reserve `ν` with `Λ_*` and asks the other constants
to be nondecreasing functions of `c_𝒞`.  Rates independent of `c_𝒞` (some are formulas in `ν`,
such as `c^T_E = ν/(128 M L)` and `c^Z = ν/(512 M)`) are our reading, implied by [WL] since the
bounds weaken as the rates decrease: a function of `c_𝒞` monotone for this order. -/
structure AmplitudeLE (c c' : DressedRunConstants Λ A₁ p₀) : Prop where
  toDressedLoopConstants_eq : c.toDressedLoopConstants = c'.toDressedLoopConstants
  params_le : c.params ≤ c'.params
  remainder_le : c.remainder ≤ c'.remainder
  Clt_le : c.Clt ≤ c'.Clt
  Cχ_le : c.Cχ ≤ c'.Cχ
  Catt_le : c.Catt ≤ c'.Catt
  Cmark_le : c.Cmark ≤ c'.Cmark
  CS'_le : c.CS' ≤ c'.CS'
  CRcr_le : c.CRcr ≤ c'.CRcr
  Cc_le : c.Cc ≤ c'.Cc

instance : Preorder (DressedRunConstants Λ A₁ p₀) where
  le := AmplitudeLE
  le_refl _ := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.toDressedLoopConstants_eq.trans h'.toDressedLoopConstants_eq,
    h.params_le.trans h'.params_le, h.remainder_le.trans h'.remainder_le, h.Clt_le.trans h'.Clt_le,
    h.Cχ_le.trans h'.Cχ_le, h.Catt_le.trans h'.Catt_le, h.Cmark_le.trans h'.Cmark_le,
    h.CS'_le.trans h'.CS'_le, h.CRcr_le.trans h'.CRcr_le, h.Cc_le.trans h'.Cc_le⟩

theorem le_def {c c' : DressedRunConstants Λ A₁ p₀} : c ≤ c' ↔ AmplitudeLE c c' := Iff.rfl

/-- **The bound of the cross species made at a step** ([WL] `eq:cross-bound`), from the numbers
`d` of the step and the least distance `d_𝒞` of two loops of the ensemble on its lattice
(`Ensemble.loopDist`, `⊤` for a single loop):
`A^× = P [C_cr 𝔞 e^{-ν_× a d_𝒞/M} + 𝟏_𝐑 C^𝐑_cr 𝔢̄ e^{-ν a d_𝒞/(2 u_⋆ M)}]`, with the perimeter `P`
and the scale `a` of the step.  The second term is that of the groups which the `𝐑`-operation of
the step makes, absent before it (`StepRemainderData.withoutOperation`). -/
def crossStepBound (c : DressedRunConstants Λ A₁ p₀) (dist : ℕ∞) (d : StepRemainderData) : ℝ :=
  d.perimeter * (c.remainder.Ccr * d.amplitude *
      expDecay (c.remainder.νx * d.scale / d.blockSize) dist +
    d.rIndicator * c.CRcr * d.rAmplitude *
      expDecay (c.ν * d.scale / (2 * unitConstant Λ * d.blockSize)) dist)

theorem crossStepBound_nonneg (c : DressedRunConstants Λ A₁ p₀) (dist : ℕ∞)
    {d : StepRemainderData} (hP : 0 ≤ d.perimeter) (ha : 0 ≤ d.amplitude)
    (he : 0 ≤ d.rAmplitude) (h1 : 0 ≤ d.rIndicator) : 0 ≤ c.crossStepBound dist d := by
  have := c.remainder.Ccr_nonneg
  have := c.CRcr_nonneg
  have := expDecay_nonneg (c.remainder.νx * d.scale / d.blockSize) dist
  have := expDecay_nonneg (c.ν * d.scale / (2 * unitConstant Λ * d.blockSize)) dist
  unfold crossStepBound
  positivity

/-- **The operation only adds to the cross bound** (`StepRemainderData.withoutOperation`). -/
theorem crossStepBound_withoutOperation_le (c : DressedRunConstants Λ A₁ p₀) (dist : ℕ∞)
    {d : StepRemainderData} (hP : 0 ≤ d.perimeter) (he : 0 ≤ d.rAmplitude)
    (h1 : 0 ≤ d.rIndicator) :
    c.crossStepBound dist d.withoutOperation ≤ c.crossStepBound dist d := by
  have := c.CRcr_nonneg
  have := expDecay_nonneg (c.ν * d.scale / (2 * unitConstant Λ * d.blockSize)) dist
  unfold crossStepBound
  simp only [StepRemainderData.rIndicator_withoutOperation, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hP

end DressedRunConstants

/-- **`L₀^× = 1.5 · 10⁶ u_⋆` at `Λ = 1`** ([WL] `eq:blocking-factor-condition`,
`app:constants`): the two literals of `K_D` agree. -/
theorem blockingConstant_eq_unitConstant : blockingConstant = 1500000 * unitConstant 1 := by
  norm_num [blockingConstant, unitConstant]

/-- **The inverse square of the coupling of the stopping scale** ([WL] `eq:stopping-coupling`):
`γ_q⁻² = ḡ⁻² + b j_q - C_W`, with the constants `b`, `C_W` of the window of the tube, for the
stopping index `j_q`.  The couplings `g_k`, `k ≤ K'`, of the histories of the tube are at most
`γ_q`, and the requirements of [WL] which involve the representations of an ensemble are upper
bounds on `γ_q` (`sec:results`). -/
def Tube.stoppingCouplingInvSq {𝔠 : TubeClass} (T : Tube 𝔠) (jq : ℕ) : ℝ :=
  T.gbar ^ (-2 : ℤ) + T.b * jq - T.CW

namespace ConstructionConstants

variable {L : ℕ} {C : ConstructionConstants L} {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ C.γ₀)

/-- **The constants `b`, `C_W` of the tube of a target are those of `thm:coupling-flow`**: for
the tube of the target `ḡ`, the inverse square `γ_q⁻²` of [WL] `eq:stopping-coupling` is
`ḡ⁻² + b j_q - C_W` with the `b` and `C_W` of the constants of the statement. -/
@[simp]
theorem stoppingCouplingInvSq_tube (jq : ℕ) :
    (tube hg hle).stoppingCouplingInvSq jq = gbar ^ (-2 : ℤ) + C.b * jq - C.CW :=
  rfl

/-- **`γ_q ≤ γ_♯(c)` for the tube of a target** ([WL] `eq:stopping-coupling-bound`,
`eq:level-threshold-consequence`): for every bound `γ_♯` and at every level `q ≥ q_♯(c, ḡ)` of the
level threshold which it defines, `γ_♯(c)⁻² ≤ γ_q⁻²` for the stopping index `j_q` of the
statement. -/
theorem zpow_γsharp_le_stoppingCouplingInvSq_tube (γs : StoppingCouplingBound) {c : ℝ} {q : ℕ}
    (hq : (C.toParameters γs).constants.qsharp c gbar ≤ q) :
    γs c ^ (-2 : ℤ) ≤
      (tube hg hle).stoppingCouplingInvSq (C.stoppingData.stoppingIndex gbar q) :=
  (C.toParameters γs).stoppingCoupling_le hg hle hq

end ConstructionConstants

variable [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-! ### The ensemble on the fine lattice -/

section Ensemble

variable {j₀ : ℕ} (hj : j₀ ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum j₀) G)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The fine lattice holds `L^{j₀}` bonds of the lattice of the order `j₀` per bond. -/
theorem pow_mul_cellNum_eq_size (hj : j₀ ≤ S.mT + S.k) :
    L ^ j₀ * S.cubeSystem.cellNum j₀ = S.cubeSystem.size :=
  (S.cellNum_zero_eq_pow_mul hj).symm.trans S.cubeSystem.cellNum_zero

/-- **The loops of an ensemble on the fine lattice**: the loop `C_c` of the lattice of the order
`j₀`, as the path of the fine lattice which runs through its bonds (`refinePath`, the bonds
transported to the lattice of `S.cubeSystem.size` sites per side by `Bond.cast`). -/
def loopPath (c : Fin E.loops.length) : List (Bond S.cubeSystem.size) :=
  (refinePath (L ^ j₀) E.loops[c].1.bonds).map (Bond.cast (S.pow_mul_cellNum_eq_size hj))

/-- **The observable of an ensemble on the lattice of the order `j₀`** ([WL]
`eq:ensemble-observable`): `W_𝒞(V₀) = Π_i χ_i(V₀(C_i))`, the loops read on the fine lattice,
`L^{j₀}` times finer. -/
def ensembleObservable (V : GField G (S.cubeSystem.cellNum 0)) : ℂ :=
  E.observable (L ^ j₀) (V.cast (S.cellNum_zero_eq_pow_mul hj))

omit [CompactSpace G.carrier] [NeZero N] in
theorem measurable_ensembleObservable : Measurable (S.ensembleObservable hj E) :=
  ((E.continuous_observable _).comp (GField.continuous_cast _)).measurable

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The observable is the product of the leading words of the loops** on the fine lattice. -/
theorem ensembleObservable_eq_leadingWord (V : GField G (S.cubeSystem.cellNum 0)) :
    S.ensembleObservable hj E V =
      (V.cast S.cubeSystem.cellNum_zero).leadingWord (fun c ↦ E.loops[c].2.toUnitaryRep)
        (S.loopPath hj E) := by
  rw [← GField.cast_cast (S.cellNum_zero_eq_pow_mul hj) (S.pow_mul_cellNum_eq_size hj)]
  unfold loopPath
  rw [GField.leadingWord_cast, Ensemble.leadingWord_refinePath]
  rfl

end Ensemble

/-! ### Dressed at a step -/

variable (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) {κ : Type*} [Fintype κ]
  [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) (γ : κ → List (Bond S.cubeSystem.size))

/-- **The loop carried to every term is a dressed loop** ([WL], after `def:dressed-loop`:
"`N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`, the sum over the labelled terms of `ϱ_k`, with a dressed loop
`𝒲_k` of the step `k` on each of them"): the loop carried to every term of `ϱ^h_n` (the factor of
the term in `N_n`, `numeratorDensity`) is a dressed loop of the step `n` for the loops `γ_c` with
the representations `π_c`, the constants `c`, the bounds `b`, the spacing `a` of the current and
the normalisation `κ₀`.  For an ensemble this is `IsEnsembleDressedAt`. -/
def IsDressedAt {Λ : ℝ} (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ) (hn : n ≤ S.k) : Prop :=
  ∀ i, IsDressedLoop ((S.historyDensity 𝔇 β x n hn).term i) π γ c b a hG κ₀
    (S.carriedLoop 𝔇 β x W hW n hn i)

/-- **Dressed at the step `n + 1`, term by term on `𝐑 F_{n+1} T ϱ^h_n`** ([WL] `eq:carried-step`,
`thm:inductive-step`; Supplement `S-prop:ensemble-operation`): the loop carried to the terms of
`ϱ^h_{n+1}` is a dressed loop if and only if, on every term `(j, r, ρ)` of the density
`𝐑 F_{n+1} T ϱ^h_n` (`RunData.next`, `historyDensity_succ`), the factor which the operation
carries from the factor which the step carries from the loop of the step `n`
(`RunData.nextFactor`: `Density.rCoreMeanFactorOn` of `Density.stepOptFactor`,
`carriedLoop_succ`) is one.  The bounds `b` and the normalisation `κ₀` are those of the step
`n + 1`. -/
theorem isDressedAt_succ_iff {Λ : ℝ} (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ) (h : n + 1 ≤ S.k) :
    S.IsDressedAt 𝔇 β x W hW π γ c b a hG κ₀ (n + 1) h ↔
      ∀ p, IsDressedLoop
        ((𝔇.next (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
          (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n)).term p) π γ c b a
        hG κ₀ (𝔇.nextFactor (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h))
          (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) h
          (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) p) :=
  Iff.rfl

variable {W π γ} in
/-- **Dressed at the step `0`** ([WL], the remark after `def:dressed-loop`: "A dressed loop of the
step `0` is therefore the product `Π_i f^{(i)}_0` of the leading words at the background of order
zero, which is the field `V₀` itself, and this product is the observable `W_𝒞`"), with every
constant, the normalisation `1` and bounds of which those read at the step `0` are nonnegative
(at the step `0` there is no large-field region, so that the insertion bound has only its
deviation and wrapping terms), for an observable which is the product of the leading words of the
loops. -/
theorem isDressedAt_zero (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ)
    {Λ : ℝ} (c : DressedLoopConstants Λ) {b : DressedLoopBounds} (hb : b.Nonneg) (a : ℂ)
    (hG : G.LieInput) (h : 0 ≤ S.k) :
    S.IsDressedAt 𝔇 β x W hW π γ c b a hG 1 0 h := fun i ↦ by
  obtain ⟨F, hF, hFW⟩ := isDressedLoop_leadingWord
    ((S.historyDensity 𝔇 β x 0 h).term i) π γ c b a hG 1 hb fun _ _ ↦
      insertionBound_nonneg_of_Z_eq_empty c hb (Label.Z_zero _) _ _
  refine ⟨F, hF, fun y hy ↦ Eq.trans ?_ (hFW y hy)⟩
  change W y = 1 * (Density.initialTerm _).leadingWord π γ y
  rw [one_mul]
  exact (hWγ y).trans
    (congrArg (GField.leadingWord π γ) (Density.backgroundField_initialTerm _ y).symm)

/-! ### The bounds of the run -/

/-- **The numbers of the step `j` of the run for an ensemble** ([WL] `eq:step-remainder`), for the
ensemble `𝒞` on the lattice `𝕋_q` of the order `j₀ = K - q` and the history `x`: the amplitude
`𝔞_j`, the perimeters `P_{j-1}(𝒞)`, `P_j(𝒞)` and the corner isolations `r_{j-1}(𝒞)`, `r_j(𝒞)`
(those on `𝕋_q` times `a_{j-1}`, `a_j`, with `a_j = L^{j₀ - j}`), the number of corners, the torus
margin `ι_{T,j} = N^{(j)}/4`, `a_j`, `M`, `R_j`, `𝔢̄(g_j)` with `p_⋆ = 2 p₁ - 14 r`, and the
indicator of an `𝐑`-step.  Only the steps `j ≥ 1` are used; at `j = 0` the numbers of the step
`j - 1` are those of the step `0`. -/
def stepRemainderData {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) (j : ℕ) : StepRemainderData where
  amplitude := c.params.amplitude (S.parameterSystem x).coupling j
  perimeterPrev := E.perimeterSum * (L : ℝ) ^ (j₀ - (j - 1))
  perimeter := E.perimeterSum * (L : ℝ) ^ (j₀ - j)
  corners := E.cornerCount
  isolationPrev := E.minIsolation * (L : ℝ) ^ (j₀ - (j - 1))
  isolation := E.minIsolation * (L : ℝ) ^ (j₀ - j)
  margin := (S.cubeSystem.cellNum j : ℝ) / 4
  scale := (L : ℝ) ^ (j₀ - j)
  blockSize := S.cubeSystem.M
  cubeSize := S.cubeSystem.R j
  rAmplitude :=
    rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r) ((S.parameterSystem x).coupling j)
  rIndicator := if PC.IsRStep S.tube.gbar S.K j then 1 else 0

/-- **The bounds of the class at the step `n` of the run** ([WL] `eq:scalar-bounds`,
`eq:insertion-bound`), with the couplings `g_j` of the history and the radii `α_{0,n}`, `α_{1,n}`
of the step: `|E_const,n| ≤ Σ_{1 ≤ j ≤ n} ε_j(𝒞, T)` (with `u_⋆ = 2⁸ K_D Λ_*`, `unitConstant`),
the local terms of the step `j` at a traversal are at most `C_lt τ̂_j²`, and the coefficients of
`eq:insertion-bound` are `C_χ ρ̃_n` with `ρ̃_n = ρ_n / min(α_{0,n}, α_{1,n})`, `C ρ̂_n`,
`C ρ_{t,n}`, and `Σ_{1 ≤ j ≤ n} 2 C_{S'} L^{n-j} ρ_j e^{-c_att N^{(j)}/M}`, with the period
`N^{(j)}` of the torus in units of the scale `j` (the torus is cubic).  The bound of the cross
species made at the step `j` is
`A^×_j = P_j(𝒞) [C_cr 𝔞_j e^{-ν_× d_j/M} + 𝟏_𝐑(j) C^𝐑_cr 𝔢̄(g_j) e^{-ν d_j/(2 u_⋆ M)}]`, with the
least distance `d_j = a_j d(𝒞)` of two loops in units of the scale `j` (`Ensemble.loopDist`, `⊤`
for a single loop, where the exponentials are `0`), and that of the supremum clause is
`C_c ρ_n`, over a space of the step which contains the sets `𝒮_n(U)` of the radius
`𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` (`stepRadius`, `eq:step-radius`); those of the groups made
at the step `n` (`eq:production-clause`, `eq:species-production`) are `2 C_{S'} ρ_n`,
`2 C_{S'} ρ_n e^{-ν_× d_n/M}` and `2 C_{S'} ρ_n e^{-c_att N^{(n)}/M}`.  The masses of the cross
species made at the step `j` may have grown by `2^{n-j+1}` (`crossGrowth`, `eq:cross-bound`: at most
a factor `1 + C_𝐑 𝔢_k ≤ 2` at each step).  The collar of the marks
has `2(⌊R_n/8⌋ + 1)` layers, with the cube size `R_n` of the step, which contains [WL]'s collar of
`2𝗊_n` layers (`stepRange_le_cubeRange`). -/
def runBounds {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) (n : ℕ) : DressedLoopBounds where
  constBound :=
    ∑ j ∈ Icc 1 n, stepRemainder c.remainder c.ν (unitConstant Λ) (S.stepRemainderData c x E j)
  localBound j := c.Clt * c.params.tauHatSq ((S.parameterSystem x).coupling j)
  devCoeff := c.Cχ * c.params.rho ((S.parameterSystem x).coupling n) /
    min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)
  attCoeff := c.Catt * c.params.rhoHat ((S.parameterSystem x).coupling n)
  markCoeff := c.Cmark * c.params.rhoT ((S.parameterSystem x).coupling n)
  collarRange := cubeRange (S.cubeSystem.R n)
  wrapBound := ∑ j ∈ Icc 1 n, 2 * c.CS' * (L : ℝ) ^ (n - j) *
    c.params.rho ((S.parameterSystem x).coupling j) *
      Real.exp (-(c.catt * S.cubeSystem.cellNum j / S.cubeSystem.M))
  crossBound j := c.crossStepBound E.loopDist (S.stepRemainderData c x E j)
  crossGrowth j := 2 ^ (n - j + 1)
  supBound := c.Cc * c.params.rho ((S.parameterSystem x).coupling n)
  stepRadius := stepRadius c.cf ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)
  productionBound := 2 * c.CS' * c.params.rho ((S.parameterSystem x).coupling n)
  crossProductionBound := 2 * c.CS' * c.params.rho ((S.parameterSystem x).coupling n) *
    expDecay (c.remainder.νx * (L : ℝ) ^ (j₀ - n) / S.cubeSystem.M) E.loopDist
  wrapProductionBound := 2 * c.CS' * c.params.rho ((S.parameterSystem x).coupling n) *
    Real.exp (-(c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M))

omit [CompactSpace G.carrier] [NeZero N] in
theorem perimeter_stepRemainderData_nonneg {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (j : ℕ) :
    0 ≤ (S.stepRemainderData c x E j).perimeter := by
  simp only [stepRemainderData]
  positivity

omit [CompactSpace G.carrier] [NeZero N] in
theorem rIndicator_stepRemainderData_nonneg {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (j : ℕ) :
    0 ≤ (S.stepRemainderData c x E j).rIndicator := by
  simp only [stepRemainderData]
  split_ifs <;> norm_num

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The numbers of the step `j` of the run are nonnegative** (those which `stepRemainder_nonneg`
reads). -/
theorem stepRemainder_stepRemainderData_nonneg {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (j : ℕ) :
    0 ≤ stepRemainder c.remainder c.ν (unitConstant Λ) (S.stepRemainderData c x E j) := by
  refine stepRemainder_nonneg _ _ _ (c.params.amplitude_nonneg _ j) ?_ ?_ ?_ ?_ ?_
    (rAmplitude_nonneg _ _ _) ?_ <;> simp only [stepRemainderData]
  all_goals positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The bounds of the run are nonnegative** at the steps `n ≤ k` (`DressedLoopBounds.Nonneg`;
the coefficient `C_χ ρ̃_n` of the deviation needs the positive radii of these steps). -/
theorem runBounds_nonneg {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ)
    {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) {n : ℕ} (hn : n ≤ S.k) :
    (S.runBounds c x E n).Nonneg where
  constBound := by
    simp only [runBounds]
    exact Finset.sum_nonneg fun j _ ↦ S.stepRemainder_stepRemainderData_nonneg c x E j
  localBound _ := mul_nonneg c.Clt_nonneg (c.params.tauHatSq_nonneg _)
  devCoeff := div_nonneg (mul_nonneg c.Cχ_nonneg (c.params.rho_nonneg _))
    (le_min ((S.parameterSystem x).α₀_pos n hn).le ((S.parameterSystem x).α₁_pos n hn).le)
  wrapBound := by
    simp only [runBounds]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have := c.CS'_nonneg
    have := c.params.rho_nonneg ((S.parameterSystem x).coupling j)
    positivity
  crossBound j := c.crossStepBound_nonneg _ (S.perimeter_stepRemainderData_nonneg c x E j)
    (c.params.amplitude_nonneg _ j) (rAmplitude_nonneg _ _ _)
    (S.rIndicator_stepRemainderData_nonneg c x E j)
  crossGrowth _ := by
    simp only [runBounds]
    positivity
  supBound := mul_nonneg c.Cc_nonneg (c.params.rho_nonneg _)
  productionBound := by
    have := c.CS'_nonneg
    have := c.params.rho_nonneg ((S.parameterSystem x).coupling n)
    simp only [runBounds]
    positivity
  crossProductionBound := by
    have := c.CS'_nonneg
    have := c.params.rho_nonneg ((S.parameterSystem x).coupling n)
    have := expDecay_nonneg (c.remainder.νx * (L : ℝ) ^ (j₀ - n) / S.cubeSystem.M) E.loopDist
    simp only [runBounds]
    positivity
  wrapProductionBound := by
    have := c.CS'_nonneg
    have := c.params.rho_nonneg ((S.parameterSystem x).coupling n)
    simp only [runBounds]
    positivity

/-! ### The bounds of a step before its operation -/

/-- **The numbers of the step `j` of the run before the `𝐑`-operation of the step `n`**: those of
`stepRemainderData`, without the terms of the operation at `j = n`
(`StepRemainderData.withoutOperation`). -/
def stepRemainderDataBefore {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ)
    {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (n j : ℕ) : StepRemainderData :=
  if j = n then (S.stepRemainderData c x E j).withoutOperation else S.stepRemainderData c x E j

/-- **The proposed bounds of the class at the step `n` before its `𝐑`-operation**: [WL] states the
class after the operation only (`sec:assembly`), and these are the bounds which the dressed loops of
the fresh density `F_n T ϱ^h_{n-1}`, on which the operation acts, are proposed to satisfy.  They are
those of `runBounds` except in the fields to which the operation contributes, the terms with
`𝟏_𝐑(n)` of [WL]:
* `constBound`: at `j = n` only the first line of `eq:step-remainder`; its two lines with `𝟏_𝐑(n)`
  are the remainder `E^{∘,𝐑}_n` and the cross part `E^{𝐑×}_n` of the flat part which the operation
  contributes (`prop:r-flat-part`);
* `crossBound`: the bound `A^×_n` of `eq:cross-bound` without its term
  `𝟏_𝐑(n) C^𝐑_cr 𝔢̄(g_n) e^{-ν d_n/(2u_⋆M)}`, the bound of the cross groups which the operation
  makes (Supplement `S-prop:operation-groups`(iv));
* `crossGrowth`: `2^{n-j}` in the place of the `2^{n-j+1}` of `eq:cross-bound`: the operation of
  the step `n` multiplies the masses of the cross species by at most `1 + C_𝐑 𝔢_n ≤ 2`
  (`sec:assembly`).
On the term without large-field regions the cross bound is `A^×_j` before and after the
operation. -/
def runBoundsBeforeOperation {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ)
    {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) (n : ℕ) : DressedLoopBounds :=
  { S.runBounds c x E n with
    constBound := ∑ j ∈ Icc 1 n,
      stepRemainder c.remainder c.ν (unitConstant Λ) (S.stepRemainderDataBefore c x E n j)
    crossBound j := c.crossStepBound E.loopDist (S.stepRemainderDataBefore c x E n j)
    crossGrowth j := 2 ^ (n - j) }

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The bounds of a step before its operation are nonnegative** at the steps `n ≤ k`. -/
theorem runBoundsBeforeOperation_nonneg {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G) {n : ℕ} (hn : n ≤ S.k) :
    (S.runBoundsBeforeOperation c x E n).Nonneg :=
  have hd (j : ℕ) : 0 ≤ (S.stepRemainderDataBefore c x E n j).amplitude ∧
      0 ≤ (S.stepRemainderDataBefore c x E n j).perimeter ∧
      0 ≤ (S.stepRemainderDataBefore c x E n j).rAmplitude ∧
      0 ≤ (S.stepRemainderDataBefore c x E n j).rIndicator := by
    unfold stepRemainderDataBefore
    split_ifs
    · exact ⟨c.params.amplitude_nonneg _ j, S.perimeter_stepRemainderData_nonneg c x E j,
        rAmplitude_nonneg _ _ _, le_rfl⟩
    · exact ⟨c.params.amplitude_nonneg _ j, S.perimeter_stepRemainderData_nonneg c x E j,
        rAmplitude_nonneg _ _ _, S.rIndicator_stepRemainderData_nonneg c x E j⟩
  { S.runBounds_nonneg c x E hn with
    constBound := by
      simp only [runBoundsBeforeOperation]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      unfold stepRemainderDataBefore
      split_ifs
      · refine stepRemainder_nonneg _ _ _ (c.params.amplitude_nonneg _ j) ?_ ?_ ?_ ?_ ?_
          (rAmplitude_nonneg _ _ _) le_rfl <;>
        simp only [StepRemainderData.withoutOperation, stepRemainderData] <;> positivity
      · exact S.stepRemainder_stepRemainderData_nonneg c x E j
    crossBound j := c.crossStepBound_nonneg _ (hd j).2.1 (hd j).1 (hd j).2.2.1 (hd j).2.2.2
    crossGrowth _ := by
      simp only [runBoundsBeforeOperation]
      positivity }

/-! ### The radii of the steps of the run -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The radius `𝖺_n` of the space of the step is positive** at the steps `n ≤ k` of the run. -/
theorem runBounds_stepRadius_pos {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) {n : ℕ} (hn : n ≤ S.k) :
    0 < (S.runBounds c x E n).stepRadius :=
  stepRadius_pos c.cf_pos ((S.parameterSystem x).α₀_pos n hn) ((S.parameterSystem x).α₁_pos n hn)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **[WL] `lem:space-inclusion`(i) along the run**: `𝒮_n(U) ⊂ 𝒮_j(U)` for `j ≤ n ≤ k`, with the
radii `𝖺_n`, `𝖺_j` of the steps of the run.  The thresholds satisfy
`α_{i,n} ≤ (1 + β₀) (n - j)^{1/2} α_{i,j}` (`couplingThreshold_ref_le_mul_sqrt`, [WL]
`sec:carried-complex`(d) with `eq:tube-two-eight`), and `stepNbhd_stepRadius_subset` applies with
`κ = 1 + β₀ ≤ L`.  [WL] states the comparison with `ϰ_m = (1 + β₀)² m^{1/2}`, which is larger, and
uses `eq:carried-blocking-condition`, `L ≥ 20 (1 + β₀)²`, for `ϰ_m L^{-m} ≤ 1`; here `L ≥ 2`
suffices.  The exponent `q₀` of `α_{0,·}` is nonnegative: [WL] `app:constants` asks
`q₀ > p₀ + 3r` (`ConstructionExponents.IsStageZero.q₀_pos`). -/
theorem stepNbhd_runBounds_subset {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) (hq₀ : 0 ≤ PC.q₀) {j n : ℕ} (hjn : j ≤ n)
    (hn : n ≤ S.k) (U : Config N S.cubeSystem.size) (X : Finset (Site S.cubeSystem.size)) :
    stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius U X ⊆
      stepNbhd G S.cubeSystem.toScales c.βd c.cF j (S.runBounds c x E j).stepRadius U X := by
  rcases hjn.eq_or_lt with rfl | hjn
  · exact subset_rfl
  have hL : 1 + PC.β₀ ≤ (S.cubeSystem.toScales.L : ℝ) := by
    have h3 : (3 : ℝ) ≤ S.cubeSystem.toScales.L := by
      exact_mod_cast S.cubeSystem.toScales.three_le_L
    linarith [PC.toTubeClass.β₀_le_one]
  have hj := (S.parameterSystem x).α₀_pos j (hjn.le.trans hn)
  have hj' := (S.parameterSystem x).α₁_pos j (hjn.le.trans hn)
  exact stepNbhd_stepRadius_subset hjn.le (by linarith [PC.β₀_pos]) hL c.cf_pos.le hj.le hj'.le
    ((S.parameterSystem x).α₀_pos n hn).le ((S.parameterSystem x).α₁_pos n hn).le c.βd_pos.le
    c.cF_pos.le (S.couplingThreshold_ref_le_mul_sqrt PC.Cα₀_pos.le hq₀ hjn hn)
    (S.couplingThreshold_ref_le_mul_sqrt PC.Cα₁_pos.le PC.q₁_nonneg hjn hn)

/-! ### The ensemble along a chain run -/

variable {tube : Tube PC.toTubeClass} {K : ℕ}

/-- **The ensemble is dressed at the step `n`** ([WL], after `def:dressed-loop`), on the run of the
chain run `R` on the torus of the setting `S`: the loop carried to every term of `ϱ^h_n` is a
dressed loop of the step `n` for the loops of the ensemble `𝒞` on the lattice `𝕋_q` of the order
`K - q` read on the fine lattice, with their representations, the constants `c`, the bounds of the
run (`runBounds`), the current at the fine spacing `a₀` of the scales of the run (the units of
`stepNbhd`; [WL] `def:dressed-loop`(iii) writes it in the units of the fine lattice, a dilation of
these), and the normalisation
`Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the step factors of the construction `rg`. -/
def IsEnsembleDressedAt (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k) : Prop :=
  S.IsDressedAt (R.runData ⟨S, hS⟩) R.β R.x (S.ensembleObservable hq E)
    (S.measurable_ensembleObservable hq E) (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hq E)
    c.toDressedLoopConstants (S.runBounds c R.x E n) (S.cubeSystem.toScales.spacing 0 : ℂ) hG
    (rg.ensembleStepFactor S.K q S.tube.gbar E n) n hn

/-- **The ensemble is dressed at the step `0`** ([WL], the remark after `def:dressed-loop`), with
every constant. -/
theorem isEnsembleDressedAt_zero (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (h : 0 ≤ S.k) : S.IsEnsembleDressedAt rg R hS c q hq E hG 0 h := by
  unfold IsEnsembleDressedAt
  rw [RGConstruction.ensembleStepFactor_zero]
  exact S.isDressedAt_zero _ _ _ _ (S.ensembleObservable_eq_leadingWord hq E) _
    (S.runBounds_nonneg c R.x E h) _ hG h

/-- **The ensemble is dressed at the step `n + 1` with the normalisation `κ`, term by term on
`𝐑 F_{n+1} T ϱ^h_n`**: on every term of the density `𝐑 F_{n+1} T ϱ^h_n` of the run, the factor
which the step and the operation carry from the loop of the step `n`
(`Density.rCoreMeanFactorOn` of `Density.stepOptFactor`; [WL] `eq:carried-step`) is a dressed loop
of the step `n + 1` with the bounds of the run and the normalisation `κ`: the conclusion of [WL]
`thm:inductive-step`.  With `κ = κ^{(n+1)}` it is `IsEnsembleDressedAt` at the step `n + 1`
(`isEnsembleDressedAt_succ_iff`). -/
def IsEnsembleDressedNext (R : PC.ChainRun G tube K) (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ}
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ) (hq : S.K - q ≤ S.mT + S.k)
    (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G) (hG : G.LieInput) (n : ℕ)
    (h : n + 1 ≤ S.k) (κ : ℂ) : Prop :=
  ∀ p, IsDressedLoop (((R.runData ⟨S, hS⟩).next
      (S.historyForm (R.runData ⟨S, hS⟩) R.β R.x n (Nat.le_of_succ_le h)) h
      (S.historyMarks (R.runData ⟨S, hS⟩) R.β R.x n (Nat.le_of_succ_le h))
      (historyCoeff R.β R.x n)).term p)
    (fun c ↦ E.loops[c].2.toUnitaryRep) (S.loopPath hq E) c.toDressedLoopConstants
    (S.runBounds c R.x E (n + 1)) (S.cubeSystem.toScales.spacing 0 : ℂ) hG κ
    ((R.runData ⟨S, hS⟩).nextFactor
      (S.historyForm (R.runData ⟨S, hS⟩) R.β R.x n (Nat.le_of_succ_le h))
      (S.carriedLoop (R.runData ⟨S, hS⟩) R.β R.x (S.ensembleObservable hq E)
        (S.measurable_ensembleObservable hq E) n (Nat.le_of_succ_le h)) h
      (S.historyMarks (R.runData ⟨S, hS⟩) R.β R.x n (Nat.le_of_succ_le h))
      (historyCoeff R.β R.x n) p)

/-- **The ensemble is dressed at the step `n + 1`, term by term on `𝐑 F_{n+1} T ϱ^h_n`**
(`isDressedAt_succ_iff`): on every term of the density `𝐑 F_{n+1} T ϱ^h_n` of the run, the factor
which the step and the operation carry from the loop of the step `n` is a dressed loop of the
step `n + 1` with the bounds of the run and the normalisation
`κ^{(n+1)} = κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` (`RGConstruction.ensembleStepFactor_succ`). -/
theorem isEnsembleDressedAt_succ_iff {rg : RGConstruction G L} {R : PC.ChainRun G tube K}
    {hS : S.tube = tube ∧ S.K = K} {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ}
    {hq : S.K - q ≤ S.mT + S.k} {E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G}
    {hG : G.LieInput} {n : ℕ} {h : n + 1 ≤ S.k} :
    S.IsEnsembleDressedAt rg R hS c q hq E hG (n + 1) h ↔
      S.IsEnsembleDressedNext R hS c q hq E hG n h
        (rg.ensembleStepFactor S.K q S.tube.gbar E (n + 1)) :=
  S.isDressedAt_succ_iff ..

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
