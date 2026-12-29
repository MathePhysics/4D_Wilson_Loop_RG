module

public import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic
public import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
public import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelBlockFormCosets
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelStepTranslation
public import CoreLean.WilsonLoop.Core.StepOperatorsWithAnalytic
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic

/-!
# The three terms of the form of the step are real analytic on the Bloch cosets

Supplement `S-sec:symbols` ("Cosets") and `S-prop:current-terms`(c).  On the torus `𝕋_m` of the
chain for the step `n + 1`, at the level `j ≤ n`, the form `Δ^{(j)}(U, c)` of the step
(`stepUnitForm`, `S-eq:step-form`) is the symmetrisation of the sum of three terms
(`unitFormWith`):

`⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩ - 2 ⟨H₁(U, J(U)) h C̃^{(2)}(B, B'), c⟩ + 𝐆^{(2)}(B, B')`.

The analyticity of the form on the chart of the Bloch block of a coset `𝒪 ≠ ℤp`, along continuous
linear families of fields and invariant currents near `(U, c) = (1, 0)`, is a property of a family
of forms of the steps (`ZeroCouplingSetting.IsCosetAnalyticForm`) which is stable under sums, real
multiples and transposition.  This file names it, proves these closure properties, and reduces
the analyticity of the form of the step to that of its three terms, which are of different
natures:

* the first term reads `G₁(U, c)` through compressed Drazin inverses.  Built with the regular
  gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` in place of `φ = (D^*D)ᴰ D^*`, which jumps at `U = 1` on
  the constant `0`-forms, it is analytic for all forms
  (`eventually_isCosetAnalyticForm_stepBlockFormReg`, from
  `analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData`), and on the blocks of the cosets
  `𝒪 ≠ ℤp`, where `Σ` vanishes, the two agree near `0`
  (`eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm`, from
  `ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq`): hence
  `eventually_isCosetAnalyticForm_stepBlockForm`;
* the second term leaves the block (`C̃^{(2)}` of two vectors of the block of `𝒪` has a component on
  the coset `ℤp`) and reads the operator `H₁(U, J(U)) = H₁(U)` of the pair on the whole space,
  built from the global inverses of Core `def:landau-operators`, analytic in the configuration
  near `U = 1` along the families with values in `G^c` (`analyticAt_stepH1_levelUnitData`, from
  `analyticAt_H1_levelUnitData`), applied to `h C̃^{(2)}(C B, C B')`, an explicit analytic function
  of the average of the configuration (`analyticAt_unitH_unitC2Bilin_levelUnitData`,
  `analyticAt_proj_levelUnitData`). This gives `analyticAt_currentForm_levelUnitData`, hence
  `eventually_isCosetAnalyticForm_stepCurrentForm`;
* the third term `𝐆^{(2)}` is an explicit analytic function of the average of the configuration
  (`analyticAt_unitGaugeForm_unitProj_unitConfig`): `analyticAt_unitGaugeForm_proj_levelUnitData`
  at the forms `C B`, `C B'` of the blocks, hence `eventually_isCosetAnalyticForm_unitGaugeForm`;
  at any forms it is `analyticAt_unitGaugeForm_levelUnitData`.

The second and third terms are analytic for all forms, not only on the blocks, along every
analytic family of configurations through `1` with values in `G^c`, and so analytic on the cosets
(`eventually_isCosetAnalyticForm_of_analyticAt`): the Landau configurations `U(ℓ x)` are such a
family (`eventually_analyticAt_chainLandauConfig_comp`,
`ZeroCouplingSetting.eventually_isGField_levelLandauConfig`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsCosetAnalyticForm P β`: along every continuous linear
  family of fields `ℓ` and of currents `κ` invariant under the kernel `T_p` of a character, the real
  parts of the values of the forms `β(U(ℓ x), κ x)` of the data of the levels on the chart of two
  vectors of a Bloch block of a coset `𝒪 ≠ ℤp` are real analytic at `x = 0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsCosetEventuallyEq P β β'`: with the same data, the
  values of `β` and `β'` agree for `x` near `0`.

## Main statements

* `IsCosetAnalyticForm.add`, `sub`, `ofReal_smul`, `flip`, `congr`,
  `congr_isCosetEventuallyEq`: closure properties.
* `eventually_isCosetAnalyticForm_of_analyticAt`: a family of forms analytic along the analytic
  families of configurations through `1` with values in `G^c`, for all forms, is analytic on the
  cosets.
* `analyticAt_unitH_unitC2Bilin_levelUnitData` gives analyticity of the lifted quadratic
  remainder on two fixed forms of a level.
* `analyticAt_unitFormCurrentWith_levelUnitData` gives analyticity of the current term for
  analytic families of operators, currents and both input forms.
* `analyticAt_stepH1_levelUnitData`, `analyticAt_currentForm_levelUnitData`,
  `analyticAt_unitGaugeForm_proj_levelUnitData`: the operator `H₁` of the pair, the current term and
  the gauge-fixing term of the data of a level are real analytic along the analytic families of
  configurations through `1` (with values in `G^c` for the first two), for all forms.
* `analyticAt_unitGaugeForm_levelUnitData`: so is the gauge-fixing form at any two forms of the
  unit lattice.
* `eventually_isCosetAnalyticForm_stepBlockFormReg`: the first term built with `φ̃` has the
  property.
* `eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm`: on the cosets the first terms
  built with `φ̃` and with `φ` agree near `0`
  (`ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq`).
* `eventually_isCosetAnalyticForm_stepBlockForm`,
  `eventually_isCosetAnalyticForm_stepCurrentForm`, `eventually_isCosetAnalyticForm_unitGaugeForm`:
  the three terms have the property.
* `eventually_isCosetAnalyticForm_stepUnitForm`: the form of the step has the property, from its
  three terms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b),
  (c), `S-eq:step-form`.
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

universe u v

/-- **A family of forms of the steps is analytic on the Bloch cosets** (Supplement
`S-sec:symbols`, "Cosets"; `S-prop:current-terms`(c): "On `X_𝒪`, `𝓕` is real-analytic in `(t, j)`
near `(0, 0)`"): on every torus of the chain, for continuous linear
maps `ℓ` into the fields of `T^{(n+1)}` and `κ` into the currents of the level `j ≤ n`, a finite
group `H` acting on `T^{(n+1)}` by the translations `θ` and a character `ψ₀` of `H` whose kernel
`T_p` fixes every `ℓ x` and every `κ x`, every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and `v`, `w` in
the block on `O`, `x ↦ Re β(U(ℓ x), κ x)(C v, C w)` is real analytic at `0`.  Here `β(U, c)` is the
form `β` at the data of the level at `U` (`levelUnitData`) and the current `c`, `U(ℓ x)` is the
Landau configuration of the chain (`chainLandauConfig`), and `C = P ∘ lieForm` is the chart of the
data (`UnitFormData.proj`). -/
def IsCosetAnalyticForm (P : ZeroCouplingSetting G L)
    (β : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
      Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m))) : Prop :=
  ∀ n m : ℕ, ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace))
      {H : Type v} [AddCommGroup H] [Fintype H]
      (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
      (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
        ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
          (∀ x, ∀ y ∈ ψ₀.ker, ∀ μ z,
            (κ x).ofLp (μ, P.levelFineTranslationHom n m j hj (θ y) + z) = (κ x).ofLp (μ, z)) →
          ∀ v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          ∀ w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          AnalyticAt ℝ (fun x ↦ (β (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x)))
            (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ (κ x))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp v)))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp w)))).re) 0

/-- **Two families of forms of the steps agree on the Bloch cosets near `0`**: with the data of
`IsCosetAnalyticForm` (the continuous linear families `ℓ` of fields and `κ` of currents invariant
under the kernel `T_p` of a character, a block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, and `v`, `w` in the
block on `O`), `β(U(ℓ x), κ x)(C v, C w) = β'(U(ℓ x), κ x)(C v, C w)` for `x` near `0`.  Analyticity
on the cosets passes from `β` to `β'` (`IsCosetAnalyticForm.congr_isCosetEventuallyEq`).

This is a device of the formalisation, for transporting the analyticity of Supplement
`S-sec:symbols` ("Cosets") from a family of forms analytic everywhere to one which the source only
reads on the coset spaces; the source has no such notion. -/
def IsCosetEventuallyEq (P : ZeroCouplingSetting G L)
    (β β' : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
      Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m))) : Prop :=
  ∀ n m : ℕ, ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace))
      {H : Type v} [AddCommGroup H] [Fintype H]
      (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
      (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
        ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
          (∀ x, ∀ y ∈ ψ₀.ker, ∀ μ z,
            (κ x).ofLp (μ, P.levelFineTranslationHom n m j hj (θ y) + z) = (κ x).ofLp (μ, z)) →
          ∀ v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          ∀ w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          ∀ᶠ x in 𝓝 0, β (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x)))
            (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ (κ x))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp v)))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp w))) =
            β' (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x)))
            (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ (κ x))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp v)))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp w)))

namespace IsCosetAnalyticForm

variable {P : ZeroCouplingSetting G L}
  {β β' : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
    Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m))}

/-- The property depends on the forms only. -/
theorem congr (h : P.IsCosetAnalyticForm.{u, v} β)
    (hβ : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) c, β d c = β' d c) :
    P.IsCosetAnalyticForm.{u, v} β' := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [hβ] using h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw

/-- Analyticity on the cosets passes to a family which agrees with the first on the cosets near
`0`. -/
theorem congr_isCosetEventuallyEq (h : P.IsCosetAnalyticForm.{u, v} β)
    (hβ : P.IsCosetEventuallyEq.{u, v} β β') : P.IsCosetAnalyticForm.{u, v} β' := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  refine (h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).congr ?_
  filter_upwards [hβ n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw] with x hx
  rw [hx]

/-- The sum of two families analytic on the cosets is analytic on the cosets. -/
theorem add (h : P.IsCosetAnalyticForm.{u, v} β) (h' : P.IsCosetAnalyticForm.{u, v} β') :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ β d c + β' d c := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.add_apply, Complex.add_re] using
    (h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).fun_add
      (h' n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- The difference of two families analytic on the cosets is analytic on the cosets. -/
theorem sub (h : P.IsCosetAnalyticForm.{u, v} β) (h' : P.IsCosetAnalyticForm.{u, v} β') :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ β d c - β' d c := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.sub_apply, Complex.sub_re] using
    (h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).fun_sub
      (h' n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- A real multiple of a family analytic on the cosets is analytic on the cosets. -/
theorem ofReal_smul (h : P.IsCosetAnalyticForm.{u, v} β) (r : ℝ) :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ (r : ℂ) • β d c := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] using
    analyticAt_const.fun_mul (h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- The transposes of a family analytic on the cosets are analytic on the cosets: the two vectors
range over the same block. -/
theorem flip (h : P.IsCosetAnalyticForm.{u, v} β) :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ (β d c).flip := by
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.BilinForm.flip_apply] using h n m ℓ θ ψ₀ hℓ O hO j hj κ hκ w hw v hv

end IsCosetAnalyticForm

/-! ### The three terms of the form of the step -/

/-- **The Landau configurations along an analytic family of fields through `0` form an analytic
family through `1`**, in the regime, on every torus of the chain: for a family `f` of fields of
`T^{(n+1)}` real analytic at `x₀` with `f x₀ = 0`, `U(f x₀) = 1` and the values of `U(f x)` on the
positive bonds are real analytic at `x₀` (`analyticAt_chainLandauConfig`).  These are
the hypotheses of the statements on the data of the levels along families of configurations below,
and the families `f` of `IsCosetAnalyticForm` are continuous linear maps. -/
theorem eventually_analyticAt_chainLandauConfig_comp :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : F → Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace} {x₀ : F},
      AnalyticAt ℝ f x₀ → f x₀ = 0 →
        P.chainLandauConfig n m (f x₀) = 1 ∧ ∀ σ w, AnalyticAt ℝ (fun x ↦
          ((P.chainLandauConfig n m (f x) σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) x₀ := by
  refine .of_forall fun P n m F _ _ f x₀ hf h0 ↦ ?_
  exact ⟨by rw [h0, P.chainLandauConfig_zero n m], fun σ w ↦
    (P.analyticAt_chainLandauConfig n m σ w).comp_of_eq hf h0⟩

/-- **A family of forms analytic along the analytic families of configurations through `1` is
analytic on the cosets**, in the regime: if, on every torus of the chain
and at every level `j ≤ n`, along every family `U(p)` of configurations of the torus whose
values on the positive bonds are real analytic at `0` with `U(0) = 1` and values in `G^c` near `0`,
and every family `c(p)` of currents real analytic at `0` with `c(0) = 0`, the values
`β(U(p), c(p))(C B, C B')` of the forms at the data of the level are real analytic at `0` for all
forms `B`, `B'` of the unit lattice, then `β` is analytic on the cosets.  The Landau
configurations `U(ℓ x)` are such a family (`eventually_analyticAt_chainLandauConfig_comp`, with
values in `G` near `0`, `eventually_isGField_levelLandauConfig`), and the currents `κ x` are linear
in `x`, so that `κ 0 = 0`; no invariance and no Bloch block is used. -/
theorem eventually_isCosetAnalyticForm_of_analyticAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ β : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
        Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m)),
      (∀ n m : ℕ, ∀ j (hj : j ≤ n)
        {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : E → Config N (P.chainScales n m).size},
        (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) 0) → U 0 = 1 →
        (∀ᶠ p in 𝓝 0, ∀ σ w, U p σ w ∈ G.complexified) →
        ∀ {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}, AnalyticAt ℝ c 0 →
        c 0 = 0 →
        ∀ B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)),
          AnalyticAt ℝ (fun p ↦ β (P.levelUnitData n m j hj (U p)) (c p)
            ((P.levelUnitData n m j hj (U p)).proj B)
            ((P.levelUnitData n m j hj (U p)).proj B')) 0) →
      P.IsCosetAnalyticForm.{u, v} β := by
  filter_upwards [eventually_analyticAt_chainLandauConfig_comp] with P hU β hβ
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  obtain ⟨h1, hA⟩ := hU n m (ℓ.analyticAt 0) (map_zero ℓ)
  have hGc : ∀ᶠ x in 𝓝 (0 : F), ∀ σ w,
      P.chainLandauConfig n m (ℓ x) σ w ∈ G.complexified := by
    have h0 : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
    filter_upwards [h0.eventually (P.eventually_isGField_chainLandauConfig n m)] with x hx σ w
    exact G.carrier_le_complexified (hx σ w)
  have hc : AnalyticAt ℝ (fun x ↦ LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ x)) 0 :=
    ((LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj))).toContinuousLinearMap.analyticAt _).comp
        (κ.analyticAt 0)
  exact (Complex.reCLM.analyticAt _).comp
    (hβ n m j hj hA h1 hGc hc (by rw [map_zero, map_zero]) _ _)

/-- **The operator `H₁` of the pair of a level is real analytic in the configuration near `1`**
(Core `def:landau-operators`(iv), `thm:landau-operators`(i); Supplement `S-prop:current-terms`(d):
"the analyticity of these operators in a small complex field on the trivial gauge field"), for
every setting, on every torus of the chain, at every level `j ≤ n`: along a family `U(p)` of
configurations of the torus whose values on the positive bonds are real analytic at `p₀`, with
`U(p₀) = 1` and values in `G^c` near `p₀`, the operator `H₁(U, J(U))` of the pair of the data of
the level at `U = U(p)` (`PairConcrete.Data.stepH1` at the current of the pair), applied to any
function on the bonds of the layers, is real analytic at `p₀`.

Near `p₀` the inverses of Core `def:landau-operators`(iv) exist
(`eventually_landauInvertible_levelUnitData_of_tendsto`, along `U(p) → 1`), so that
`H₁(U, J(U)) = H₁(U)` (`PairConcrete.Data.stepH1_current_eq_H1`), which is analytic
(`analyticAt_H1_levelUnitData`).

**The values in `G^c`.**  The source states the holomorphy at the complex pairs `e^{ia₀A'}U`, which
lie in `G^c`; the family need not have its values in `G`.  `H₁(U, j)` is built from the gauge
parameter `φ`, which jumps at `U = 1`; at `j = J(U)` the jumps cancel by the gauge invariance of
the action (`PairConcrete.Data.pairForm1_hessianDifference_current`), on the `𝔤^c`-valued forms,
which the operators preserve at configurations in `G^c`.  The proof uses the values in `G^c`;
whether `H₁(U, J(U))` is analytic along families with values in `GL(N, ℂ)` is open (tentative). -/
theorem analyticAt_stepH1_levelUnitData {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (hUc : ∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.complexified)
    (A : SequenceIndex.LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) :
    AnalyticAt ℝ (F := Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) (fun p ↦
      (P.levelUnitData n m j hj (U p)).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj (U p)).J A) p₀ := by
  refine (analyticAt_H1_levelUnitData hj hU h1 A).congr ?_
  have hT := Config.AnalyticFamilyAt.tendsto hU h1
  filter_upwards [P.eventually_landauInvertible_levelUnitData_of_tendsto n m j hj hT, hUc]
    with p hp hpc
  rw [← PairConcrete.Data.stepH1_current_eq_H1 (levelUnitData_U_mem_complexified_of_forall hj hpc)
    (DomainSeq.cast_current_spacing_zero _ _ j (U p)) hp]
  have hJ : (P.levelUnitData n m j hj (U p)).pair.J = (P.levelUnitData n m j hj (U p)).J := rfl
  rw [hJ]

/-- **The gauge-fixing term of the form of a level is real analytic in the configuration near
`1`** (Core `def:unit-form`(ii), `lem:unit-average-bond`(i), `lem:group-mean`; Supplement
`S-prop:current-terms`(d): `𝐆^{(2)}` and `𝒫` are "fixed analytic functions of the bond variables of
`V^{(k)}`"): for every setting, on every torus of the chain and at every level `j ≤ n`, along a
family `U(p)` of configurations of the torus whose values on the positive bonds are real analytic
at `p₀`, with `U(p₀) = 1`, the value `𝐆^{(2)}(C B, C B')` of the gauge-fixing form of the data of
the level at `U(p)` on the chart `C` of any two forms `B`, `B'` of the unit lattice is real analytic
at `p₀`.  The data read `U(p)` through the average `V^{(j)}`
(`levelUnitData_config_eq_unitConfig`), and `analyticAt_unitGaugeForm_unitProj_unitConfig`
applies. -/
theorem analyticAt_unitGaugeForm_proj_levelUnitData {P : ZeroCouplingSetting G L} {n m j : ℕ}
    (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitGaugeForm (P.chainScales n m).L
      (P.levelUnitData n m j hj (U p)).config (P.levelUnitData n m j hj (U p)).gaugeSites
      ((P.levelUnitData n m j hj (U p)).proj B) ((P.levelUnitData n m j hj (U p)).proj B')) p₀ := by
  simp only [UnitFormData.proj_apply, levelUnitData_config_eq_unitConfig, levelUnitData_r,
    levelUnitData_sets]
  exact analyticAt_unitGaugeForm_unitProj_unitConfig (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (Config.AnalyticFamilyAt.cast hU _) (by rw [h1, Config.cast_one]) _ _ _ _

/-- **The gauge-fixing form of a level is real analytic in the configuration near `1`** (Core
`eq:unit-gauge-fixing`, `lem:unit-average-bond`(i), `lem:group-mean`): for every setting, on every
torus of the chain and at every level `j ≤ n`, along a family `U(p)` of configurations of the torus
whose values on the positive bonds are real analytic at `p₀`, with `U(p₀) = 1`, the value
`𝐆^{(2)}(B, B')` of the gauge-fixing form of the data of the level at `U(p)` on any two forms `B`,
`B'` of the unit lattice is real analytic at `p₀`: the data read `U(p)` through the average
`V^{(j)}` (`levelUnitData_config_eq_unitConfig`), and `analyticAt_unitGaugeForm_unitConfig`
applies. -/
theorem analyticAt_unitGaugeForm_levelUnitData {P : ZeroCouplingSetting G L} {n m j : ℕ}
    (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitGaugeForm (P.chainScales n m).L
      (P.levelUnitData n m j hj (U p)).config (P.levelUnitData n m j hj (U p)).gaugeSites B B')
      p₀ := by
  simp only [levelUnitData_config_eq_unitConfig]
  exact analyticAt_unitGaugeForm_unitConfig (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (Config.AnalyticFamilyAt.cast hU _) (by rw [h1, Config.cast_one]) _ _ _

section Current

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)
  {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1)

include hU h1

/-- **The lifted quadratic remainder `h C̃^{(2)}(B, B')` of a level is analytic** (Core
`eq:unit-form`, `lem:unit-average-bond`(i)). It depends on the configuration through its
average at level `j`. -/
theorem analyticAt_unitH_unitC2Bilin_levelUnitData
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitH P.r (P.chainScales n m).L
      (P.levelUnitData n m j hj (U p)).config (P.levelSets n m j hj).coarse
      (unitC2Bilin P.r (P.chainScales n m).L (P.levelUnitData n m j hj (U p)).config B B')) p₀ := by
  simp only [levelUnitData_config_eq_unitConfig]
  exact analyticAt_unitH_unitC2Bilin_unitConfig (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (hU.cast _) (by rw [h1, Config.cast_one]) _ B B'

/-- **The current term is analytic with its operator, current and both arguments** (Core
`eq:unit-form`, `thm:unit-lattice`(iii), Supplement `S-prop:current-terms`(c)). Bilinearity
extends analyticity on fixed forms to varying forms, including the images under `C`. -/
theorem analyticAt_unitFormCurrentWith_levelUnitData
    {H : E → (SequenceIndex.LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hH : ∀ μ, AnalyticAt ℝ (fun p ↦ H p μ) p₀)
    {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))} (hc : AnalyticAt ℝ c p₀)
    {B B' : E → Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))}
    (hB : AnalyticAt ℝ B p₀) (hB' : AnalyticAt ℝ B' p₀) :
    AnalyticAt ℝ (fun p ↦ unitFormCurrentWith (P.levelUnitData n m j hj (U p))
      (H p) (c p) (B p) (B' p)) p₀ := by
  refine AnalyticAt.linearMap_apply_apply₂
    (β := fun p ↦ unitFormCurrentWith (P.levelUnitData n m j hj (U p)) (H p) (c p)) ?_ hB hB'
  intro X Y
  have hE := analyticAt_embed_levelUnitData hj (U := U)
    (analyticAt_unitH_unitC2Bilin_levelUnitData hj hU h1 X Y)
  simp only [levelUnitData_embed] at hE
  exact AnalyticAt.linearMap_apply_apply₂
    (β := fun _ ↦ ConcretePairing.pairForm1 (PairConcrete.aC (P.levelSeq n m j hj)))
    (fun _ _ ↦ analyticAt_const)
    (AnalyticAt.linearMap_apply_apply hH hE) hc

end Current

/-- **The current term of the form of a level is real analytic in the configuration and the current
near `(1, 0)`** (Supplement `S-prop:current-terms`(b), (c), (d)): for every setting, on every torus
of the chain and at every level `j ≤ n`, along a family `U(p)` of configurations of the torus whose
values on the positive bonds are real analytic at `p₀`, with `U(p₀) = 1` and values in `G^c` near
`p₀`, and a family `c(p)` of currents real analytic at `p₀`,
`⟨H₁(U, J(U)) h C̃^{(2)}(C B, C B'), c⟩` (`unitFormCurrentWith` at `PairConcrete.Data.stepH1` at
the current of the pair) of the data of the level at `U(p)` is real analytic at `p₀`, for any two
forms `B`, `B'` of the unit lattice.

The term is not read on a Bloch block: `C̃^{(2)}(C B, C B')` has a component on the coset `ℤp`.  But
its operator is that of the pair, `H₁(U, J(U))`, analytic on the whole space
(`analyticAt_stepH1_levelUnitData`); `h C̃^{(2)}(C B, C B')` is an explicit analytic function of the
average `V^{(j)}` of the configuration (`analyticAt_unitH_unitC2Bilin_levelUnitData`,
`analyticAt_proj_levelUnitData`). The operator and current enter through
`analyticAt_unitFormCurrentWith_levelUnitData`. -/
theorem analyticAt_currentForm_levelUnitData {P : ZeroCouplingSetting G L} {n m j : ℕ}
    (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (hUc : ∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.complexified)
    {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))} (hc : AnalyticAt ℝ c p₀)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitFormCurrentWith (P.levelUnitData n m j hj (U p))
      ((P.levelUnitData n m j hj (U p)).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj (U p)).J) (c p)
      ((P.levelUnitData n m j hj (U p)).proj B)
      ((P.levelUnitData n m j hj (U p)).proj B')) p₀ := by
  exact analyticAt_unitFormCurrentWith_levelUnitData hj hU h1
    (analyticAt_stepH1_levelUnitData hj hU h1 hUc) hc
    (analyticAt_proj_levelUnitData hj hU h1 B) (analyticAt_proj_levelUnitData hj hU h1 B')

variable (G L) in
/-- **The second term of the form of the step is analytic on the cosets** (Supplement
`S-prop:current-terms`(b), (c)), in the regime: `(B, B') ↦ ⟨H₁(U, J(U)) h C̃^{(2)}(B, B'), c⟩`
(`unitFormCurrentWith` at `PairConcrete.Data.stepH1` at the current of the pair).  It is the case
of `analyticAt_currentForm_levelUnitData` at the Landau configurations `U(ℓ x)`, which
holds for all forms, not only on the blocks. -/
theorem eventually_isCosetAnalyticForm_stepCurrentForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormCurrentWith d (d.pair.stepH1 G.lieInput_of_compactSpace d.J) c := by
  filter_upwards [eventually_isCosetAnalyticForm_of_analyticAt] with P hP
  exact hP _ fun n m j hj _ _ _ _ hU h1 hUc _ hc _ ↦
    analyticAt_currentForm_levelUnitData hj hU h1 hUc hc

variable (G L) in
/-- **The gauge-fixing term of the form of the step is analytic on the cosets** (Core
`def:unit-form`(ii)), in the regime: `𝐆^{(2)}` (`unitGaugeForm`).  It is the case of
`analyticAt_unitGaugeForm_proj_levelUnitData` at the Landau configurations `U(ℓ x)`, which holds for
all forms, not only on the blocks. -/
theorem eventually_isCosetAnalyticForm_unitGaugeForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun {L _} _ d _ ↦
      unitGaugeForm L d.config d.gaugeSites := by
  filter_upwards [eventually_isCosetAnalyticForm_of_analyticAt] with P hP
  exact hP _ fun n m j hj _ _ _ _ hU h1 _ _ _ _ ↦
    analyticAt_unitGaugeForm_proj_levelUnitData hj hU h1

variable (G L) in
/-- **The first term of the form of the step, with the regular gauge parameter, is analytic on the
cosets** (Supplement `S-prop:current-terms`(c)), in the regime:
`(B, B') ↦ ⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩` with `G₁(U, c)` built with the regular gauge parameter
`φ̃ = (D^*D + Σ)⁻¹ D^*` (`PairConcrete.Data.gaugeParameterReg`) in place of `φ = (D^*D)ᴰ D^*`.  It
is the case of `analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData` at the Landau configurations
`U(ℓ x)`, which holds for all forms, not only on the blocks: `φ̃` does not jump at `U = 1`.  The
regularisation is introduced here; the source works on the coset spaces directly. -/
theorem eventually_isCosetAnalyticForm_stepBlockFormReg [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormBlockWith d (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace d.S d.pair
        (d.pair.stepG1With G.lieInput_of_compactSpace
          (d.pair.gaugeParameterReg G.lieInput_of_compactSpace) c)) := by
  filter_upwards [eventually_isCosetAnalyticForm_of_analyticAt] with P hP
  exact hP _ fun n m j hj _ _ _ _ hU h1 _ _ hc hc0 ↦
    analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData hj hU h1 hc hc0

variable (G L) in
/-- **On the cosets, the first term of the form of the step does not see the gauge parameter on the
constant `0`-forms** (Supplement `S-sec:symbols`, "Cosets"), in the regime: on the blocks of the
cosets `𝒪 ≠ ℤp` and near `x = 0`, the first term `⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩` built with the
regular gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` (`PairConcrete.Data.gaugeParameterReg`) agrees with
the one built with `φ = (D^*D)ᴰ D^*` (`PairConcrete.Data.stepG1`).

Near `0` the configuration `U(ℓ x)` and the current `κ x` are invariant under the lifts of
`T_p = ker ψ₀`, and the compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃`
are invertible (by analyticity from `U = 1`: `eventually_regInvertible_levelUnitData`).  The
translations of `T_p` are then transports of the pair of the level to itself under which `Σ`
vanishes on the `0`-forms of zero sum over `T_p`, so that the two operators agree on the functions
on the bonds of the layers of zero sum over `T_p`
(`blockOperatorOf_stepG1Reg_levelUnitData_apply_eq`); the embedded chart of a vector of the block
of a coset `𝒪 ≠ ℤp` is such a function (`embed_proj_lieForm_mem_sumKer_of_mem_blochBlock`), and
the form reads the operator only there.
-/
theorem eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetEventuallyEq.{u, v}
      (fun d c ↦ unitFormBlockWith d (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace d.S
        d.pair (d.pair.stepG1With G.lieInput_of_compactSpace
          (d.pair.gaugeParameterReg G.lieInput_of_compactSpace) c)))
      fun d c ↦ unitFormBlockWith d (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace d.S
        d.pair (d.pair.stepG1 G.lieInput_of_compactSpace c)) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_analyticAt_chainLandauConfig_comp] with P hP hPR hA
  intro n m F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  classical
  obtain ⟨h1, hU⟩ := hA n m (ℓ.analyticAt 0) (map_zero ℓ)
  have hc : AnalyticAt ℝ (fun x ↦ LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ x)) 0 :=
    ((LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj))).toContinuousLinearMap.analyticAt _).comp
        (κ.analyticAt 0)
  have hc0 : LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ 0) = 0 := by
    rw [map_zero, map_zero]
  have h0 : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
  -- near `0`: the configuration is invariant under the lifts of `T_p` and in the regime, and the
  -- compressed operators built with `φ̃` are invertible
  filter_upwards [h0.eventually (hP n m n le_rfl),
    h0.eventually (P.eventually_isGField_chainLandauConfig n m),
    h0.eventually (hPR n m ⟨j, Nat.lt_succ_of_le hj⟩),
    eventually_regInvertible_levelUnitData hj hU h1 hc hc0] with x hx hxG hxR hR
  have hUx (y : H) (hy : y ∈ ψ₀.ker) :
      P.IsTopTranslationInvariant n m (P.chainLandauConfig n m (ℓ x)) (θ y) :=
    hx (θ y) (hℓ x y hy)
  -- the embedded chart of `w` has zero sum over `T_p`, where the two operators agree
  have key := blockOperatorOf_stepG1Reg_levelUnitData_apply_eq hj (τ := θ.comp ψ₀.ker.subtype)
    (fun y ↦ hUx y y.2) (fun y ↦ LieSpace.translateForm_valForm1L2_eq_self (hκ x y y.2)) hR
    (embed_proj_lieForm_mem_sumKer_of_mem_blochBlock (U := P.chainLandauConfig n m (ℓ x)) hj
      hxG hUx (AddChar.mem_nonzeroBlochPairs.1 hO).1 hw)
  simp only [unitFormBlockWith, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
  -- the current read at the sequence of the data, as in the goal (`exact` with the current read at
  -- `levelSeq` reaches the maximum recursion depth)
  have hc' : LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ x) =
      LieSpace.valForm1L2 G.lieInput_of_compactSpace
        (SequenceAverages.N0 (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).S) (κ x) :=
    rfl
  rw [hc'] at key
  exact congrArg (SequenceIndex.pairLB _ N _) key

variable (G L) in
/-- **The first term of the form of the step is analytic on the cosets** (Supplement
`S-sec:symbols`, "Cosets"; `S-prop:current-terms`(c)), in the regime:
`(B, B') ↦ ⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩` (`unitFormBlockWith` at `blockOperatorOf` of
`G₁(U, c)`, `PairConcrete.Data.stepG1`).

The gauge parameter `φ = (D^*D)ᴰ D^*` of `G₁(U, c)` jumps at `U = 1` on the constant `0`-forms,
which lie in the coset `ℤp`.  Built with the regular gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*`, which
does not jump, the term is analytic for all forms
(`eventually_isCosetAnalyticForm_stepBlockFormReg`), and on the blocks of the cosets `𝒪 ≠ ℤp` the
two agree near `0` (`eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm`). -/
theorem eventually_isCosetAnalyticForm_stepBlockForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormBlockWith d (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace d.S d.pair
        (d.pair.stepG1 G.lieInput_of_compactSpace c)) := by
  filter_upwards [eventually_isCosetAnalyticForm_stepBlockFormReg.{u, v} G L,
    eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm.{u, v} G L] with P hR hE
  exact hR.congr_isCosetEventuallyEq hE

variable (G L) in
/-- **The form of the step is analytic on the cosets** (Supplement `S-sec:symbols`, "Cosets";
`S-prop:current-terms`(c)), in the regime: for `v`, `w` in the block of a coset `𝒪 ≠ ℤp`,
`x ↦ Re Δ^{(j)}(U(ℓ x), κ x)(C v, C w)` is real analytic at `0`.  These are the matrix elements
`⟪Γ^{(j)}(U(ℓ x), κ x) v, w⟫` (`UnitFormData.inner_starGammaOf_toLp`), so the statement is the
analytic core of `eventually_analyticAt_levelStepGamma_chainLandauConfig`, and equivalent to it:
near `0` the operator preserves the block (`isKerIntertwining_levelStepGamma`), and a family in a
finite-dimensional subspace is analytic iff its matrix elements are
(`AnalyticAt.of_inner_of_eventually_mem`).

The form is the symmetrisation of the sum of its three terms (`unitFormWith`), each analytic on
the cosets (`eventually_isCosetAnalyticForm_stepBlockForm`,
`eventually_isCosetAnalyticForm_stepCurrentForm`,
`eventually_isCosetAnalyticForm_unitGaugeForm`).

**The current term (tentative source error, corrected).**  The Supplement's `Δ^{(k)}(U, j)` reads
`H₁(U, j)` in the second term; on the coset `ℤp`, where the gauge parameter `φ` jumps at `U = 1`
("Cosets", the constant `0`-forms), the part `h + K(U, c) = 𝐇 + K(U, c - J(U))` of `G₁(U, c)⁻¹`
jumps for `c ≠ J(U)`, and this statement would fail for `c ≠ 0` (checked numerically on an `SU(2)`
model).  `stepUnitForm` keeps `H₁` at `(U, J(U))`, which leaves the form at `c = 0` and at
`c = J(U)` unchanged; see its docstring. -/
theorem eventually_isCosetAnalyticForm_stepUnitForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      stepUnitForm G.lieInput_of_compactSpace d c := by
  filter_upwards [eventually_isCosetAnalyticForm_stepBlockForm.{u, v} G L,
    eventually_isCosetAnalyticForm_stepCurrentForm.{u, v} G L,
    eventually_isCosetAnalyticForm_unitGaugeForm.{u, v} G L] with P hB hC hG
  have hS := (hB.sub (hC.ofReal_smul 2)).add hG
  refine ((hS.add hS.flip).ofReal_smul 2⁻¹).congr fun d c ↦ ?_
  simp only [stepUnitForm, unitFormWith, unitFormSumWith, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
