module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.OperationTestsSmall
public import CoreLean.WilsonLoop.Core.PairMoveFamilies
public import CoreLean.WilsonLoop.Core.WilsonPartNumbers
public import CoreLean.WilsonLoop.Core.WilsonTailAtSecondArgument

/-!
# The Wilson tail at the real pairs of the constructions — `lem:component-hypotheses`(ii)

`lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): at the real
points of `𝔈_n(Y; θρ)` the hypotheses of `lem:wilson-tail` hold, for `γ` small.
`MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument` has this under conditions on the
numbers.  Here these hold at every order `n` of every admissible system with a small last coupling,
for `r_⋄ = ε = ĝ_n^{1/2}` as in `Core/WilsonPartNumbers.lean`, and the pairs are those of the set
`𝔈_n(Y; θρ)` (`scaledConstructionPairs`) for the new sequence, with radii `ρ_{0,i} ≤ α_{0,i}` and
`ρ_{1,i} ≤ α_{1,i}`.

**The order of the constants.**  First the numbers of `thm:minimiser`, of `thm:background-field`, of
the box and of the two configurations, all of which depend on `L`, `G` and `M_c`; with them `ϑ₁`,
`C₃` and `c₀`; then `a_⋆ ≤ c₀/2` and the bound `c`; then the constants of the admissible system and
the block size `M`; and `γ₀` last.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonTailCentreAt`: the conditions on the centres of
  the body at the gauge field `U` of the base.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonTailArgumentAt`: the conditions on the pair which
  are not part of `def:evaluation-pairs`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonTailAtRealPairs`: the hypotheses of
  `lem:wilson-tail`, and those of the bound of `ω'_T` on the centres and the links of the body, hold
  at the real pairs over a gauge field `U`, for given centres of the body.
* `CoreLean.WilsonLoop.MinimiserConstants.IsWilsonTailBound`: `lem:component-hypotheses`(ii) holds
  with given numbers for the couplings up to `γ₀`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsWilsonTailConstants`: so with given numbers for `γ`
  small, in the order of the constants above.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_labelDataSize_sqrt_le`: the size of the fields of
  a component at `ε = ĝ_n^{1/2}` is small.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isWilsonTailConstants`: the numbers exist.
* `CoreLean.WilsonLoop.MinimiserConstants.IsWilsonTailBound.exists_hasWilsonTailAt_of_mem`: the
  statement at the real pairs of `𝔈_n(Y; θρ)`.

## Implementation notes

* **The conditions on the pair.**  That `c₁` is defined at the pair is a part of `𝔈_n` in the Core
  (the remark after `prop:membership-operation`), and the conditions of
  `prop:second-configuration` hold there by `lem:argument-admissible`.  Both are hypotheses here
  (`IsWilsonTailArgumentAt`).
* **The number `ς`.**  The condition `Mς ≤ c` contains the constants `t` and `t_Λ` of the reference
  field, where `c` is at most a multiple of `a_⋆`.  At the new background `t = C_Rα` and
  `t_Λ = B_ΛMα` for every `α` for which it is in `𝔘(α)`
  (`Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge`).  With the bound (E1) of the
  plaquettes, `α` is a multiple of the largest radius `ρ_{0,i}`
  (`Label.RChoice.ChainHyp.restrict_mem_regularFields_of_plaqDev_le`), which tends to zero with
  `γ`.  With `α = B₃ε₁`, a multiple of `a_⋆`, the condition need not hold.
* **The number `ε = ĝ_n^{1/2}`** belongs to the centres.  It is not in the conclusion, whose bound
  is a multiple of `a_⋆`.  The errors of `prop:wilson-local-complex` read the sizes of the pairs,
  `ρ_{0,n}` and `ρ_{1,n}`, and not this number.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `def:evaluation-pairs`,
  `prop:first-configuration`, `prop:second-configuration`, `lem:argument-admissible`,
  `prop:membership-operation`, `lem:label-data-real`, `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The size of the fields of a component at `ε = ĝ_n^{1/2}` is small at small couplings** (Core,
`lem:label-data-real` with `def:admissible`): `AdmissibleConstants.exists_labelDataSize_le` for the
number `r_⋄ = ĝ_n^{1/2}` of `lem:wilson-configurations` in the place of a multiple of `ε_n`. -/
theorem AdmissibleConstants.exists_labelDataSize_sqrt_le (a : AdmissibleConstants) {L : ℕ}
    (hL : 1 < L) (M : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (aStar : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.oldOrder n < n → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
        Label.labelDataSize S.toCubeSystem P n δ √(ĝ n) ≤ c := by
  obtain ⟨γ₁, hγ₁, h₁⟩ := a.exists_labelDataSize_le hL M hδ (half_pos hc) aStar 0
  have hsqrt : ∀ᶠ g in 𝓝[>] (0 : ℝ), (M : ℝ) ^ 7 * √g ≤ c / 2 := by
    have h := (Real.continuous_sqrt.tendsto 0).const_mul ((M : ℝ) ^ 7)
    rw [Real.sqrt_zero, mul_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (half_pos hc))
  obtain ⟨γ₂, hγ₂, h₂⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref hsqrt)).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ hS hSL hSM hg P hPa n hn hold hdep hδ' ↦ ?_⟩
  have h₁ := (h₁ hS hSL hSM (hg.trans (min_le_left _ _)) P hPa n hn hold hdep hδ').2
  have h₂ := h₂ hS (hg.trans (min_le_right _ _)) n hn
  rw [← hSM] at h₂
  rw [Label.labelDataSize] at h₁ ⊢
  rw [zero_mul, mul_zero, zero_add] at h₁
  linarith

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-! ### The conditions on the centres and on the pair -/

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
  (c₉ B₈ : ℝ)

/-- **The conditions on the centres of the body at the gauge field `U` of the base** (Core,
`lem:component-hypotheses`(ii), at the new background `U = U_n`): the centres of
`lem:wilson-configurations` are formed at `U` and at the real fields `f`, with the number `ε` and
the constant `ε_⋆` of the regular data of `c₁`; and `U` satisfies the hypotheses of
`prop:first-configuration` with the constant `t ≤ ϑ₁` and those of `prop:second-configuration` with
the constants `t` and `t_Λ ≥ 0`, on the domains `𝖻_X^{∼2}` and `𝖻_X^{∼1}` of the body, where the
numbers of the centres are at most `aᵥ`. -/
structure IsWilsonTailCentreAt (ϑ₁ aᵥ ε εs t tΛ : ℝ) (Zr Zr₂ : MinimiserCentre G C.toScales)
    (U : GField G C.size) : Prop where
  /-- The centres are formed at `U` and at `f`. -/
  isWilsonPartCentreAt : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U
  /-- The fields of the component are real, of the sizes of the operation. -/
  isRealFields : (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U n) (f X).old
    (f X).box (𝒵.label X).coord
  /-- `ε_⋆` is not negative. -/
  star_nonneg : 0 ≤ εs
  /-- The data of `c₁` are regular enough for `thm:background-field`. -/
  star_le : Kd.Cd' * εs ≤ K.a₁v
  /-- The constant of the reference field is small. -/
  t_le : t ≤ ϑ₁
  /-- The constant of the gauge of the box is not negative. -/
  tΛ_nonneg : 0 ≤ tΛ
  /-- The hypotheses of `prop:first-configuration`. -/
  isFirstCentre : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
    (𝒵.chainAt (f X)) t
  /-- The hypotheses of `prop:second-configuration`. -/
  isSecondCentre : h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
    (𝒵.chainAt (f X)) t tΛ
  /-- The numbers of the centres are small. -/
  hasSmallNumbers : (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v aᵥ

/-- **The conditions on a pair with the first entry `V` which are not part of
`def:evaluation-pairs`** (Core, `lem:component-hypotheses`(ii)): the configuration `c₁` of
`def:chain-pair` is defined at `V` with the forms `𝐇₁, 𝐇₂, 𝐇₃` (`prop:membership-operation`); the
data of the chain at the pair satisfy the conditions of `prop:first-configuration` and
`prop:second-configuration` at real arguments (`lem:argument-admissible`), with a number `ς` with
`Mς ≤ c`; and `𝐇₁` has its values in `𝔤` and at most the size `c` in the units of the step on the
bonds of `𝖻_X ∖ X^{∼1}`.  These contain the outer bonds of the localisation to `𝖻_X`, at which
the data of `c₁` are formed with `𝐇₁`.  The fields of the chain have there the bound
`K_𝐇 e^{-½δ₅MR_n}` (`Label.AreSmallOld.AreRealBodyFields.areBodyFormsSmall`).  Here `k₃` is the
transformation of the first configuration. -/
structure IsWilsonTailArgumentAt (hr : G.IsLogRadius r) (C₂₄ C₃ ϑ₁ c ε t tΛ : ℝ)
    (Zr Zr₂ : MinimiserCentre G C.toScales)
    (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (V : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size) : Prop where
  /-- `c₁` is defined at the pair. -/
  isBodyConfigDefined :
    h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f V H₁ H₂ H₃
  /-- The arguments of the two configurations are admissible and real. -/
  exists_isArgument : ∃ (τ₀ ς : ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 A'' : Form1 N C.size),
    h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
      (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A''
        (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f H₁ H₂ H₃) ∧
    h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
      𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
        (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f H₁ H₂ H₃) (k₃ B 𝔄 H₃) ∧
    h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
      (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f H₁ H₂ H₃) ∧
    C.M * ς ≤ c
  /-- The first form is small and has its values in `𝔤` near the boundary of the body. -/
  form_mem_and_le : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
    H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ c

end Label.AreSmallOld

/-! ### The hypotheses at the real pairs over a gauge field -/

/-- **The hypotheses of `lem:wilson-tail` hold at the real pairs over the gauge field `U`** (Core,
`lem:component-hypotheses`(ii)), for given centres `𝒵`, `Zr`, `Zr₂` of the body and real fields `f`
of the component, with the number `ε` of the centres, `b = 0` and the bound `β` of the plaquettes of
the five configurations.  This is the conclusion of `MinimiserConstants.IsWilsonTailBound`.
With them hold the hypotheses of the bound of `ω'_T` (Core, `prop:lumped-real`) on the centres,
whose polydiscs have at most the size `aᵥ`, and on the links of the body, whose plaquettes have the
constant `L⁻²a_⋆` (`Label.AreSmallOld.HasRealBodyLinks`).

There are the field `y₃` and the transformation `k₃` of the first configuration, such that the
hypotheses hold at every pair over `U` with values in `G`, with the explicit conditions of
`𝔈_n(Y; θρ)` for the new sequence and radii `ρ_{0,i} ≤ α_{0,i}`, `ρ_{1,i} ≤ α_{1,i}`, which
satisfies `Label.AreSmallOld.IsWilsonTailArgumentAt`. -/
def Label.AreSmallOld.HasWilsonTailAtRealPairs {S : ParameterSystem} {n : ℕ}
    {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
    {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G)
    (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G)
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c ε t tΛ β : ℝ) (Zr Zr₂ : MinimiserCentre G S.toScales)
    {Y : Finset (Site S.size)} (U : SupportField G Y) : Prop :=
  ∃ (y₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Form1 N S.size)
    (k₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Site S.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ),
    h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
      (c₉ * (S.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁) y₃ k₃ ∧
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size},
    HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q U 𝔄₀ →
    (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, q.toConfig = F.toConfig → ∀ {H₁ H₂ H₃ : Form1 N S.size},
    h𝒳.IsWilsonTailArgumentAt hL 𝔫 R (X := X) 𝒵 f K Kd ν c₉ B₈ hr C₂₄ C₃ ϑ₁ c ε t tΛ Zr Zr₂ k₃
      F.toConfig H₁ H₂ H₃ →
    h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0 β ∧
      h𝒳.HasRealBodyLinks hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f H₁ H₂ H₃ F aᵥ (P.aStar / S.L ^ 2)

/-! ### The numbers -/

/-- **The hypotheses of `lem:wilson-tail` at the real pairs for the couplings up to `γ₀`** (Core,
`lem:component-hypotheses`(ii)), for the numbers `K` of `thm:minimiser`, `Kd` of
`thm:background-field`, `M_c = L^{eMc}`, `ν` of the flows, `c₉`, `B₈` of `prop:free-data`, `C₂₄` of
`prop:box-pair`, the numbers `C₃`, `ϑ₁`, `aᵥ` and `c`, the constant `a_⋆`, and the constants `a` and
the block size `M` of an admissible system.

At every order `n` of every admissible system with `ĝ_k ≤ γ₀`, for the operation with the constant
`a_⋆` and with the depth and the thresholds `δ'_i` of `def:admissible`: let `U` be the restriction
to `Y ⊇ 𝖻_X^{∼2}` of a gauge field `U₀`, with centres of the body formed at `U₀` with
`ε = ĝ_n^{1/2}` (`Label.AreSmallOld.IsWilsonTailCentreAt`).  Then the hypotheses of
`lem:wilson-tail` hold at the real pairs over `U` which satisfy
`Label.AreSmallOld.IsWilsonTailArgumentAt` with the number `c`
(`Label.AreSmallOld.HasWilsonTailAtRealPairs`), with `b = 0` and `t = 2L²B₃a_⋆`.

The Core prints `t = 2B₃a_⋆`.  `thm:minimiser`(i) gives this constant, in the units of the layer
`j`, for a plaquette with all its corners in `Ω_j`.  But `lem:wilson-tail` charges a plaquette to
the layer of its base point, and another corner can lie in the layer below; this costs the factor
`L²` (`Label.AreSmallOld.WilsonTailRegular.isWilsonTailAt`). -/
def MinimiserConstants.IsWilsonTailBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers)
    (c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c : ℝ) (a : AdmissibleConstants) (M : ℕ) (γ₀ : ℝ) : Prop :=
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales},
    h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    h𝒳.HasWilsonTailAtRealPairs hL 𝔫 R X 𝒵 f K hr Kd ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c √(ĝ n) t tΛ
      (2 * (L : ℝ) ^ 2 * K.B₃ * aStar) Zr Zr₂ U

/-- **The hypotheses of `lem:wilson-tail` at the real pairs, for `γ` small** (Core,
`lem:component-hypotheses`(ii)), as a property of the numbers of `IsWilsonTailBound` and `c₀`: for
every `a_⋆ ≤ c₀/2` there is `c > 0`, and for all constants `a` of an admissible system and every `M`
there is `γ₀ > 0` with which they hold.

The number `c` is only known to be positive, and it is chosen before `M`.  So the condition `Mς ≤ c`
of `Label.AreSmallOld.IsWilsonTailArgumentAt` is met for small `γ` by numbers `ς` with `Mς → 0` as
`γ → 0` at fixed `M`; for a multiple of `a_⋆` it need not hold (see the implementation notes). -/
def MinimiserConstants.IsWilsonTailConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers)
    (c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c₀ : ℝ) : Prop :=
  ∀ aStar : ℝ, 0 < aStar → 2 * aStar ≤ c₀ → ∃ c : ℝ, 0 < c ∧
    ∀ (a : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
      K.IsWilsonTailBound hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c a M γ₀

/-- **`lem:component-hypotheses`(ii) for `γ` small** (Core): there is `aᵥ⁰ > 0`, which depends
on `G`, `r_G` and `L` only, such that for every `aᵥ ≤ aᵥ⁰` and for given numbers of `thm:minimiser`,
of `lem:support-moved-minimiser`, of the box, of `lem:two-minimisers`(ii) and of the two
configurations there are `ϑ₁ > 0`, `C₃ ≥ 1` and `c₀ > 0` with which the hypotheses of
`lem:wilson-tail` hold at the real pairs. -/
theorem MinimiserConstants.exists_isWilsonTailConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∃ aᵥ₀ > (0 : ℝ), ∀ {aᵥ : ℝ}, aᵥ ≤ aᵥ₀ →
      ∀ {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
      {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      HasSupportMovedMinimiser K hr hG Kd → K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∀ {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ c₀ > (0 : ℝ),
        K.IsWilsonTailConstants hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c₀ := by
  obtain ⟨aᵥ₀, haᵥ₀, H⟩ :=
    MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument (G := G) hr hG hL28
  refine ⟨aᵥ₀, haᵥ₀, ?_⟩
  intro aᵥ haᵥ K Kd Kd' eMc Q c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hS hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ ν
    ϑcol ϑf ϑ Cl Cfl cg Cβ hν₀ hν₁ hrate hbound hβ₀ hβ₁ hfl hl
  obtain ⟨ϑ₁, hϑ₁, C₃, hC₃, C₂₉, hC₂₉, Kc, Cτ, c₀, δ, hKc, -, hc₀, hδ, H⟩ :=
    H hS hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ hν₀ hν₁ hrate hbound hβ₀ hβ₁ hfl hl
  refine ⟨ϑ₁, hϑ₁, C₃, hC₃, c₀, hc₀, fun aStar ha ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, -, -, hc', H⟩ := H aStar ha ha₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hd : 0 < aStar / (L : ℝ) ^ 2 := by positivity
  refine ⟨min c (aStar / (L : ℝ) ^ 2 / C₂₉), by positivity, fun a M ↦ ?_⟩
  have hL1 : 1 < L := by omega
  obtain ⟨γ₁, hγ₁, hsm⟩ := a.exists_isWilsonPartMoveSmall hL1 M h₁₀ hc' hKc
    (zero_le_one.trans hC₂₄) hδ le_rfl 0 Cτ a.Cα₀ a.q₀ a.Cα₁ a.q₁
  obtain ⟨γ₂, hγ₂, hα⟩ := (eventually_mem_nhdsWithin.and a.eventually_α₀_le_and_α₁_le).exists
  obtain ⟨γ₃, hγ₃, hsize⟩ := a.exists_labelDataSize_sqrt_le hL1 M hδ hc' aStar
  obtain ⟨γ₄, hγ₄, hplaq⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref
    ((tendsto_couplingThreshold a.Cα₀ a.q₀).eventually (ge_mem_nhds hd)))).exists
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  intro S ĝ hS' hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' Y hY U₀ U hU R f 𝒵 εs t tΛ Zr Zr₂ hZ
  simp only [le_min_iff] at hg
  have hn := ℓ.ord_le
  replace hα := hα hS' hg.1.2 n hn
  obtain ⟨y₃, k₃, hmap, H⟩ := H h𝔫 h𝔱 hPa (hsm hS' h𝔫.L_eq hSM hg.1.1 P.toOperationParams n hn hdep
    le_rfl le_rfl (S.α₀_pos n hn).le (hS'.α₀_eq n hn).le (S.α₁_pos n hn).le
      (hS'.α₁_eq n hn).le).toIsWilsonMoveSmall
    (hsize hS' h𝔫.L_eq hSM hg.2.1 P hPa n hn (h𝒳 X hX).oldOrder_lt hdep hδ') hZ.star_nonneg
      hZ.star_le hY hU hZ.isWilsonPartCentreAt hZ.isRealFields hZ.t_le hZ.tΛ_nonneg hZ.isFirstCentre
        hZ.isSecondCentre ⟨hZ.hasSmallNumbers.toHasSmallPolydisc.mono haᵥ,
          hZ.hasSmallNumbers.bound_mul_radius_reference_le.trans haᵥ⟩
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Ps Rρ κ q 𝔄₀ hq hρ₀ hρ₁ F hqF H₁ H₂ H₃ hA
  obtain ⟨A', E, hrep⟩ := hq.1
  obtain ⟨τ₀, ς, B, g₂, 𝔄, A'', hA₁, hA₂, hreal, hς⟩ := hA.exists_isArgument
  have hle (i : ℕ) : Rρ.θ * layerFactor Ps.β n i ≤ 1 :=
    (mul_le_of_le_one_left (layerFactor_nonneg Ps.β_lt_one.le n i) Rρ.θ_lt_one.le).trans
      (layerFactor_le_one Ps.β_pos.le n i)
  obtain ⟨hcentre, H⟩ := H hrep
    (fun i hi ↦ (mul_le_of_le_one_left (Rρ.ρ₀_pos i).le (hle i)).trans
      ((hρ₀ i hi).trans (hα i hi).1))
    (fun i hi ↦ (mul_le_of_le_one_left (Rρ.ρ₁_pos i).le (hle i)).trans
      ((hρ₁ i hi).trans (hα i hi).2)) hqF
  rw [le_min_iff] at hς
  obtain ⟨hlink, H⟩ := H hA.isBodyConfigDefined hA₁ hA₂ hreal hς.1
  obtain ⟨F₃, F₂, hlink⟩ := hlink fun b hb ↦ (hA.form_mem_and_le b hb).1
  refine ⟨H hc'.le le_rfl fun b hb ↦ ⟨(hA.form_mem_and_le b hb).1,
    (hA.form_mem_and_le b hb).2.trans (min_le_left _ _)⟩,
      hcentre hZ.hasSmallNumbers.toHasSmallPolydisc, F₃, F₂, hlink.mono (max_le ?_ ?_)⟩
  · rw [hPa, h𝔫.L_eq, hS'.α₀_eq n hn]
    exact hplaq hS' hg.2.2 n hn
  · rw [hPa, h𝔫.L_eq]
    exact (le_div_iff₀' (zero_lt_one.trans_le hC₂₉)).1 hς.2

/-- **The hypotheses of `lem:wilson-tail` at the real points of `𝔈_n(Y; θρ)`** (Core,
`lem:component-hypotheses`(ii)), for the numbers of `MinimiserConstants.IsWilsonTailBound` and radii
`ρ_{0,i} ≤ α_{0,i}`, `ρ_{1,i} ≤ α_{1,i}`.  Every real pair `q` of this set, for the new sequence and
`Y ⊇ 𝖻_X^{∼2}`, has the gauge field `U` of the base of a formation with the conditions of the set,
and a gauge field `F` with the values of its first entry, such that for all centres of the body
formed with `ε = ĝ_n^{1/2}` at a gauge field `U₀` which is `U` on the bonds of `Y` the hypotheses
hold at `F`, with `b = 0` and `t = 2L²B₃a_⋆` (`2B₃a_⋆` in the Core, see
`MinimiserConstants.IsWilsonTailBound`), where the pair satisfies
`Label.AreSmallOld.IsWilsonTailArgumentAt`, and with them those of `prop:lumped-real` on the centres
and the links of the body. -/
theorem MinimiserConstants.IsWilsonTailBound.exists_hasWilsonTailAt_of_mem
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers} {c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c : ℝ}
    {a : AdmissibleConstants} {M : ℕ} {γ₀ : ℝ}
    (h : K.IsWilsonTailBound hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c a M γ₀)
    {S : ParameterSystem} {ĝ : ℕ → ℝ} (hS : S.IsAdmissible a ĝ) (hSM : S.M = M) (hg : ĝ S.k ≤ γ₀)
    {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
    {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hPa : P.aStar = aStar)
    (hdep : P.depth = S.depth a ĝ n) (hδ' : ∀ i ≤ n, P.δ' i = a.opThreshold ĝ i)
    {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 2 ⊆ Y)
    {Ps : PairSpaceParams N S.toCubeSystem G} {D : ℕ → Set (Finset (Site S.size))}
    {Rρ : EvaluationRadii} {𝓚 : ConstructionClasses S.toCubeSystem G}
    (hρ₀ : ∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) (hρ₁ : ∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) {q : PairOn N Y}
    (hq : q ∈ scaledConstructionPairs Ps D Rρ 𝓚 (h𝒳.chainNewSeq hL).Ω n Y) (hqr : q.IsReal G) :
    ∃ (o : ℕ∞) (κ : ConstructionKind) (U : SupportField G Y) (𝔄₀ : Form1 N S.size)
      (F : GField G S.size),
      IsConstructionPair Ps D Rρ 𝓚 o κ (h𝒳.chainNewSeq hL).Ω n Y q U 𝔄₀ ∧
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q U 𝔄₀ ∧ q.toConfig = F.toConfig ∧
      ∀ {U₀ : GField G S.size} {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (S.pi n ℓ.ord_le).Idx →
          Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
        {Zr Zr₂ : MinimiserCentre G S.toScales}, SupportField.restrict Y U₀ = U →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
      ∃ (y₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Form1 N S.size)
        (k₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Site S.size →
          (Matrix (Fin N) (Fin N) ℂ)ˣ),
        h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
          (c₉ * (S.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t √(ĝ n) ϑ₁) y₃ k₃ ∧
        ∀ {H₁ H₂ H₃ : Form1 N S.size},
        h𝒳.IsWilsonTailArgumentAt hL 𝔫 R (X := X) 𝒵 f K Kd ν c₉ B₈ hr C₂₄ C₃ ϑ₁ c √(ĝ n) t tΛ
          Zr Zr₂ k₃ F.toConfig H₁ H₂ H₃ →
        h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0
          (2 * (L : ℝ) ^ 2 * K.B₃ * aStar) ∧
        h𝒳.HasRealBodyLinks hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f H₁ H₂ H₃ F aᵥ
          (P.aStar / S.L ^ 2) := by
  obtain ⟨o, κ, U, 𝔄₀, hc, hs⟩ := hq
  have hF : q.toConfig = GField.toConfig fun μ x ↦ ⟨_, hqr.isGField_toConfig μ x⟩ := rfl
  refine ⟨o, κ, U, 𝔄₀, _, hc, hs, hF, fun hU hZ ↦ ?_⟩
  obtain ⟨y₃, k₃, hmap, H⟩ := h hS hSM hg h𝔫 h𝔱 hPa hdep hδ' hY hU hZ
  exact ⟨y₃, k₃, hmap, H hs hρ₀ hρ₁ hF⟩

end CoreLean.WilsonLoop
