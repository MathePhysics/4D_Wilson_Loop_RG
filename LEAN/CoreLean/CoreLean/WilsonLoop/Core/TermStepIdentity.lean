module

public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.TermFibre
public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.StepTermExchange

@[expose] public section

/-!
# The identity of the step for a term of a density

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) fixes the fields of
the components of `Z_n` and integrates first over `V_n` ("The integrand as a function of `V_n`",
`Core/TermFibre.lean`); on each fibre it verifies the hypotheses of `thm:step-identity` for the
function `Φ` ("The identity of the step") and applies the identity and the change of variables of
every region ("The change of variables", `integral_labelTest_eq_sum_regionChangeTerm`).  This file
composes the two: the left side of `eq:step-term` is the integral over the fields of the
components of the sums over `Ω_{n+1}`, `𝖱` and `Λ_{n+1}` of the terms of `(Ω_{n+1}, 𝖱, Λ_{n+1})`
at the fibre.

## Main definitions

* `HistoryTests.StepIdentitySetting.HasReferenceFamilies`: the case of a step of
  `thm:fluctuation-coordinates` holds in a setting for every data and every fixed field.
* `HistoryTests.StepIdentitySetting.withData`: the setting with other data and another fixed
  field, its numbers, supports and hypotheses kept; `StepIdentitySetting.componentFibre`: the
  setting at the fibre of the fields `φ` of the components of a term (the data `fibreData φ`, the
  fixed field `rest φ`).
* `HistoryTests.StepIdentitySetting.regionChangeSum`: the right side of `eq:step-identity` after
  the change of variables of every region, the sums over `Ω_{n+1}`, `𝖱` and `Λ_{n+1}` of the
  integrals over `V^{out}_n` and `W ∈ 𝒲` of the terms of `(Ω_{n+1}, 𝖱, Λ_{n+1})`.
* `DensityTerm.ComponentForm.IsStepGaugeInvariant`: `Φ` is invariant on almost every fibre under
  the gauge transformations of `thm:step-identity` (a named property).

## Main statements

* `HistoryTests.StepIdentitySetting.exists_forall_hasReferenceFamilies`: the reference families
  exist for every data and fixed field when `ε' = 2 L² (1 + κ_s) ε̂` is small
  (`exists_isStepReferenceFamily`).
* `CoreTerm.IsDensityTerm.complexIntegral_eq_integral_regionChangeSum`: **the identity of the
  step for a term** of a density, at almost every fibre, under the hypotheses of
  `thm:step-identity` on `Φ` (bounded, gauge invariant) and on the data (regular on `W⁺`).
* `CoreTerm.IsDensityTerm.dataRegular`: the data of a term of a density of an order `n ≥ 1` are
  regular on `W⁺` by `prop:history-regular`(i).
* `Density.IsDensity.complexIntegral_term_eq_integral_regionChangeSum`: the identity of the step
  for a term of a density of an order `n ≥ 1`, with `Φ` bounded and the data regular by
  `prop:history-regular`(i).
* `Density.IsDensity.exists_norm_expExponent_le`: `Φ` is bounded.

## Implementation notes

* **The settings of the fibres.**  `thm:step-identity` is stated in a setting with fixed data `V`
  and a fixed field `F` (`StepIdentitySetting`).  At the fibre of `φ` these are `fibreData φ` and
  `rest φ` (`DensityTerm.ComponentForm.StateLocal.data_fibrePoint`); the numbers, the supports and
  the hypotheses on the parameters do not depend on the fibre, and the reference families are
  asked for every data and field (`HasReferenceFamilies`), which the smallness of `ε'` gives.
* **The sums inside the integral over the components.**  The sums over `Ω_{n+1}`, `𝖱` and
  `Λ_{n+1}` stay inside the integral over the fields of the components.  Taking them out needs each
  summand to be integrable in `φ`, hence the measurability of the terms of the regions jointly in
  `φ` and the variables of the step; this is the measurability of the integrand of the new term
  `T^{(n+1)}` (survey B7d), and it is proved there.
* **`Φ`'s gauge invariance** is the property `ComponentForm.IsStepGaugeInvariant`, at almost every
  field and for almost every transformation; it is proved for the terms with the axial background in
  `CoreTerm.IsDensityTerm.isStepGaugeInvariant` (`Core/TermGaugeInvariance.lean`).  A term carries
  a Borel history set which is determined up to a `τ`-null set only (`IsDensityTerm.ae_history`),
  so the invariance at every field, as in the Core, need not hold for every term.
* **`prop:history-regular`(i)** is the named property `HistoryTests.HistoryRegular`
  (`Core/HistoryRegular.lean`); its hypotheses are not formalised.  The proposition is stated for
  the orders `m ≥ 1`; at `n = 0` the regularity of the data `V₀` comes from the tests of the step
  on the supports `Ω_1^∼`. The term-level identity asks the regularity only where the tests of the
  step pass (`DataRegularAtStep`).
* **`Φ` bounded** is `IsDensity.exists_norm_expExponent_le`.  It holds for the terms of a density
  (`Density.IsDensity`, whose regular families are bounded); for a term alone the regular families
  of the couplings are unconstrained.
* **The supports.**  The Core reads the regularity "on the support `W⁺`, which contains
  `Ω^∼_{n+1}` and `Λ_n`"; `thm:step-identity` asks it on the supports `W(Ω_{n+1})` of the setting.

## References

* Core, `lem:step-term` and its proof ("The integrand as a function of `V_n`", "The identity of
  the step", "The change of variables"), `thm:step-identity`, `prop:history-regular`(i),
  `prop:boundary-change`, `thm:fluctuation-coordinates`.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### The setting of `thm:step-identity` with other data -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The reference families exist for every data and every fixed field** (Core,
`thm:fluctuation-coordinates`, the case of a step): at every region `Ω_{n+1}`, every data `V`,
every fixed field `F` and every field `V^{out}_n`, the reference fields on `𝒲` form a reference
family (`IsStepReferenceFamily`), for the supports and the number `ε̂` of the setting.  It holds
when `ε' = 2 L² (1 + κ_s) ε̂` is small and the transports are the mean transports
(`exists_forall_hasReferenceFamilies`). -/
def HasReferenceFamilies : Prop :=
  ∀ (V : Data G C.toScales) (F : GField G (C.cellNum n)) (Ω : ℓ.newRegions hk)
    (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites V T.ε (GField.glue (ℓ.stepOutBonds Ω) Vout F)

/-- **The setting with the data `V` and the fixed field `F`**, the numbers, the supports and the
hypotheses on the parameters being those of `T`, for reference families at `V` and `F`. -/
def withData (V : Data G C.toScales) (F : GField G (C.cellNum n))
    (h : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
      H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites V T.ε
        (GField.glue (ℓ.stepOutBonds Ω) Vout F)) :
    H.StepIdentitySetting O K hr hG eMc ℓ hk :=
  { T with V := V, F := F, isStepReferenceFamily := h }

section withData

variable (V : Data G C.toScales) (F : GField G (C.cellNum n))
  (h : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites V T.ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))

@[simp] theorem withData_V : (T.withData V F h).V = V := rfl

@[simp] theorem withData_F : (T.withData V F h).F = F := rfl

@[simp] theorem withData_W : (T.withData V F h).W = T.W := rfl

@[simp] theorem withData_ε : (T.withData V F h).ε = T.ε := rfl

@[simp] theorem withData_g : (T.withData V F h).g = T.g := rfl

/-- The setting with its own data and fixed field is the setting. -/
@[simp] theorem withData_self : T.withData T.V T.F T.isStepReferenceFamily = T := rfl

end withData

/-- **The setting of the fibre of the fields `φ` of the components of a term** (Core, the proof
of `lem:step-term`: "we fix such a value and integrate first over `V_n`"): the data
`fibreData φ` of the label and the fixed field `rest φ`, at which the data at the fibre points
are those of the step identity (`DensityTerm.ComponentForm.StateLocal.data_fibrePoint`). -/
abbrev componentFibre {t : CoreTerm C G n} (T : H.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (f : t.ComponentForm) (φ : f.Fields) :
    H.StepIdentitySetting O K hr hG eMc t.label hk :=
  T.withData (f.fibreData φ) (f.rest φ) (hT _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The right side of `eq:step-identity` after the change of variables of every region** (Core,
`lem:step-term`, the sums of `eq:step-term`), at a threshold `t'` of the regions, a function `F`
of the gauge fields of `T^{(n+1)}` and a function `Φ` of those of `T^{(n)}`:

`Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫∫ F χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm dW dV^{out}_n`,

the sums over the regions `Label.newRegions`, the sets `𝖱` of cubes of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}` and the unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, the integral over `W` on `𝒲`.  It
is the right side of `integral_labelTest_eq_sum_regionChangeTerm`. -/
def regionChangeSum (t' : ℝ≥0∞) (F : GField G (C.cellNum (n + 1)) → ℝ)
    (Φ : GField G (C.cellNum n) → E) : E :=
  ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ,
    ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout,
      T.outerFactor Ω F w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout
      ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)

end HistoryTests.StepIdentitySetting

/-- **The reference families exist for every data and every fixed field when `ε'` is small**
(Core, `thm:fluctuation-coordinates`, the case of a step; `exists_isStepReferenceFamily`): for
numbers `K` of `thm:minimiser` there is `c > 0` such that every setting of `thm:step-identity`
with the mean transports and `ε' = 2 L² (1 + κ_s) ε̂ ≤ c` has the reference families. -/
theorem HistoryTests.StepIdentitySetting.exists_forall_hasReferenceFamilies [NeZero N]
    [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, ∃ c > (0 : ℝ), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∀ {eMc : ℕ} {C : CubeSystem} {H : HistoryTests C G} {O : OldTestsConstants}
      {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk),
      H.UsesMeanTransports → H.newDataConstant T.ε ≤ c → T.HasReferenceFamilies := by
  obtain ⟨e₀, R₀, h⟩ := HistoryTests.exists_isStepReferenceFamily hr hG L
  refine ⟨e₀, R₀, fun K ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h K
  exact ⟨c, hc, fun he hR _ _ _ _ _ _ _ T hm hε V F Ω Vout ↦ h he hR _ T.minimiserSetting hm _ T.hLR Ω (T.W Ω) V _ hε⟩

/-! ### `Φ` on the fibres -/

namespace Label

variable {n : ℕ} (ℓ : Label C n) {hk : n < C.k}

/-- **The bonds of a step lie farther than half a cube of `𝗋_n` from `Z_n`** (Core, the proof of `lem:step-term`: the transformations of the step "are
supported beyond this neighbourhood"): a bond with an end in `Ω_{n+1}` is not among the bonds which the densities of the components read. -/
theorem notMem_bondsNear_Z_of_mem_stepBonds {Ω : Finset (C.r (n + 1) hk).Idx} (hΩ : Ω ∈ ℓ.newRegions hk) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepBonds hk Ω) : b ∉ C.bondsNear n ℓ.ord_le (ℓ.Z n) := by
  rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
  have hd := ℓ.distGE_Z_of_mem_newRegions hΩ
  have hs : C.M * C.R n * C.L ^ n ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := C.M_mul_R_mul_pow_le (Nat.le_succ n) hk
  have h0 := C.one_le_M_mul_R_mul_pow (n + 1)
  have e : 8 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 8 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by ring
  rw [C.r_side] at h1 h2
  rcases C.mem_stepBonds.1 hb with h | h
  · have h3 := hd _ h x hx
    rw [e] at h3
    omega
  · have h3 := hd _ h y hy
    rw [e] at h3
    omega

end Label

namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)
  (D : DensityCouplings N C)

/-- **`Φ` is invariant on almost every fibre under the gauge transformations of
`thm:step-identity`** (Core, the proof of `lem:step-term`, "The identity of the step": "So
`Φ(V^u_n) = Φ(V_n)`", at "`∏_X τ_X`-almost every value of the other fields"): at almost every
value `φ` of the fields of the components, `Φ` (`fibreExpExponent`) is invariant, at almost every
extension of `rest φ` into the Haar bonds, under almost every gauge transformation which is `id` at
the points of `T^{(n+1)}` and outside the blocks of the points off `Z'^{∼5}_n`
(`Label.IsStepGaugeInvariant`).  It is proved for the terms with the axial background in
`CoreTerm.IsDensityTerm.isStepGaugeInvariant` (`Core/TermGaugeInvariance.lean`). -/
def IsStepGaugeInvariant (hk : n < C.k) : Prop :=
  ∀ᵐ φ ∂f.componentMeasure, t.label.IsStepGaugeInvariant hk (f.rest φ) (f.fibreExpExponent c D φ)

end DensityTerm.ComponentForm

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C}

/-- Where `Φ` does not vanish, the field lies in the history set and `χ_n(Ω_n)` does not vanish
there. -/
theorem mem_history_of_expExponent_ne_zero {x : t.Field} (hx : t.expExponent c D x ≠ 0) :
    x ∈ t.history ∧ t.testFunction c x ≠ 0 :=
  Set.mem_of_indicator_ne_zero hx

/-- **The data of a fibre are regular where `χ_n(Ω_n) Φ` does not vanish and the tests of the step pass** (Core, the proof of `lem:step-term`, "The identity of the step"): if the data of the term are
regular where the tests of a step pass (`DataRegularAtStep`) and the state reads the fields of the components only (`StateLocal`), then at every field `V_n = V_j ∪ rest φ` of the fibre of `φ` at which
`χ_n(Ω_n) Φ ≠ 0` and the tests of `σ` pass the data `fibreData φ` with `V_n` on the layer `n` are regular on the support of `σ`: the hypothesis of `thm:step-identity` on the regularity. -/
theorem DataRegularAtStep.isRegularData_fibre {ε₁ : ℝ} {hk : n < C.k} {W : t.label.newRegions hk → Finset (Site C.size)} (h : t.DataRegularAtStep c W ε₁) {f : t.ComponentForm}
    (hf : f.StateLocal) (φ : f.Fields) (Vj : t.haarBonds → G.carrier)
    (hne : c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) •
      f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0) (σ : t.label.StepChoice hk)
    (hP : c.historyTests.StepTestsPass t.label σ (GField.glue t.haarBonds Vj (f.rest φ))) :
    IsRegularData c.hr t.label.toDomainSeq (W σ.region)
      (Function.update (f.fibreData φ) n (GField.glue t.haarBonds Vj (f.rest φ))) ε₁ := by
  rw [fibreExpExponent_glue] at hne
  obtain ⟨hx, hχ⟩ := mem_history_of_expExponent_ne_zero (right_ne_zero_of_smul (right_ne_zero_of_smul hne))
  have e := hf.data_fibrePoint φ Vj
  rw [← e]
  exact h _ hx hχ σ (by rwa [e, Function.update_self])

/-- **The data of a term of a density of an order `n ≥ 1` are regular on `W⁺` with the constant
`δ̄_n`** (Core, the proof of `lem:step-term`, "The identity of the step", from
`prop:history-regular`(i)): at the fields of the history set the data have a history
(`IsDensityTerm.hasHistory_of_mem`), and the datum of the layer `n` is the block field
(`DensityTerm.ComponentForm.StateLocal.data_self`), at which `χ_n(Ω_n)` does not vanish. -/
theorem IsDensityTerm.dataRegular (ht : t.IsDensityTerm c D S) {f : t.ComponentForm}
    (hf : f.StateLocal) {δ : ℕ → ℝ}
    (h : c.historyTests.HistoryRegular δ) (hn : 1 ≤ n) (hδ : ∀ j ≤ n, δ j ≤ δ n) :
    t.DataRegular c (δ n) := fun x hx hχ ↦
  h.isRegularData hn hδ t.formation (ht.hasHistory_of_mem x hx)
    (by rwa [hf.data_self x])

variable {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- **The identity of the step for a term of a density** (Core, `lem:step-term` and its proof,
"The integrand as a function of `V_n`", "The identity of the step", "The change of variables"):
for a term of a density whose state off the Haar block reads the fields of the components only
(`StateLocal`), with an integrable integrand, at which `Φ` is bounded and invariant on the fibres
under the gauge transformations of the step (`IsStepGaugeInvariant`), and whose data are regular
on the supports of the setting with the constant `ε' = 2 L² (1 + κ_s) ε̂` where the tests of the
step pass (`DataRegularAtStep`), for a setting `T` of `thm:step-identity` with the reference
families at every data (`HasReferenceFamilies`); under the hypotheses of `prop:boundary-change` on the numbers with
`Λ_n ⊆ W(Ω_{n+1})`, a threshold `t' ≤ ϑ_n` of the regions, and a bounded Borel function `F` of the
gauge fields of `T^{(n+1)}`:

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = ∫ Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}}
  ∫∫ F χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm dW dV^{out}_n d∏_X τ_X(φ)`

(`StepIdentitySetting.regionChangeSum`), the right side at the setting of the fibre of `φ`
(`StepIdentitySetting.componentFibre`) and with the
function `Φ` of the fibre (`fibreExpExponent`).  The Fubini identity of the fibres
(`IsDensityTerm.complexIntegral_eq_integral_fibre`) and, at every fibre, `eq:step-identity` with
the change of variables of every region (`integral_labelTest_eq_sum_regionChangeTerm`), at the
fibres where `Φ` is invariant.  The sums stay inside the integral over the fields of the
components (see the module docstring). -/
theorem IsDensityTerm.complexIntegral_eq_integral_regionChangeSum
    (ht : t.IsDensityTerm c D S) {f : t.ComponentForm} (hf : f.StateLocal)
    (hint : Integrable t.integrand t.measure) (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M)
    (hΦu : f.IsStepGaugeInvariant c D hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegularAtStep c (fun Ω => (T.W Ω).sites) (c.historyTests.newDataConstant T.ε))
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.stepOuter Ω ⊆ (T.W Ω).sites) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F)
    (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∫ φ, (T.componentFibre hT f φ).regionChangeSum t' F (f.fibreExpExponent c D φ)
        ∂f.componentMeasure := by
  obtain ⟨cF, hcF⟩ := hFb
  have hFM : Measurable fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ) :=
    Complex.measurable_ofReal.comp (hF.comp (measurable_stepAverage _ _ _ _))
  rw [ht.complexIntegral_eq_integral_fibre f (t.integrable_smul_comp_toBlock hint
    hFM.stronglyMeasurable (c := cF) fun V ↦ by simpa using hcF _)]
  refine integral_congr_ae ?_
  filter_upwards [hΦu] with φ hφ
  refine Eq.trans ?_ (integral_labelTest_eq_sum_regionChangeTerm (T.componentFibre hT f φ) hB hN
    hΛ ht' (ht.measurable_fibreExpExponent_right f φ).stronglyMeasurable
    (f.exists_norm_fibreExpExponent_le hΦb φ) hφ (fun σ Vj hne hP ↦ ?_) hF ⟨cF, hcF⟩)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun Vj ↦ ?_)
    simp only [StepIdentitySetting.withData_F, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
  · exact hreg.isRegularData_fibre hf φ Vj hne σ hP

end CoreTerm

/-! ### The terms of a density -/

namespace Density

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {S : DensitySpaces N C}

/-- **`Φ` is bounded** (Core, the proof of `lem:step-term`, "The identity of the step": "It is
bounded, the terms being bounded, the relic terms bounded above (`def:other-terms`(iii)), and the
action of a configuration on the finite torus being bounded"), for every term of a density: `Φ`
vanishes off the fields of the history set at which `χ_n(Ω_n) ≠ 0`, and there the real part of
the exponent is bounded above, the background lying in the domains of the terms
(`IsDensityTerm.backgroundIn`), the regular families of the density being bounded on their sets
(`IsDensity.regular`, `IsDensity.regularC`), the `𝐑`-terms and the boundary terms on their domains
(`IsDensityTerm.rTerm`, `IsDensityTerm.boundary`), the relic terms bounded above at the real
arguments (`IsDensityTerm.relic`, `IsDensityTerm.fluct_mem`, `IsDensityTerm.boundaryField_mem`),
and the action of a configuration with values in the compact group bounded on the finite torus. -/
theorem IsDensity.exists_norm_expExponent_le (hϱ : ϱ.IsDensity c S) (i : ϱ.Index) :
    ∃ M, ∀ x, ‖(ϱ.term i).expExponent c ϱ.couplings x‖ ≤ M := by
  classical
  have ht := hϱ.term i
  set t := ϱ.term i with ht'
  let s : Set t.Field := t.history ∩ {x | t.testFunction c x ≠ 0}
  -- the functions which are bounded on the fields of the term
  let B : (t.Field → ℂ) → Prop := fun f ↦ ∃ M, ∀ x ∈ s, ‖f x‖ ≤ M
  have hadd : ∀ {f g : t.Field → ℂ}, B f → B g → B fun x ↦ f x + g x :=
    fun ⟨M, hM⟩ ⟨M', hM'⟩ ↦ ⟨M + M', fun x hx ↦ norm_add_le_of_le (hM x hx) (hM' x hx)⟩
  have hsub : ∀ {f g : t.Field → ℂ}, B f → B g → B fun x ↦ f x - g x :=
    fun ⟨M, hM⟩ ⟨M', hM'⟩ ↦ ⟨M + M', fun x hx ↦ norm_sub_le_of_le (hM x hx) (hM' x hx)⟩
  have hsum : ∀ {ι : Type} (I : Finset ι) {f : ι → t.Field → ℂ}, (∀ i ∈ I, B (f i)) →
      B fun x ↦ ∑ i ∈ I, f i x := fun I f hf ↦ by
    choose! M hM using hf
    exact ⟨∑ i ∈ I, M i, fun x hx ↦ norm_sum_le_of_le _ fun i hi ↦ hM i hi x hx⟩
  have hconst : ∀ z : ℂ, B fun _ ↦ z := fun z ↦ ⟨‖z‖, fun _ _ ↦ le_rfl⟩
  have hbg : ∀ x ∈ s, _ := fun x hx ↦ ht.backgroundIn x hx.1 hx.2
  -- the action on the compact space of the gauge fields
  have hact : ∀ w : Site C.size → ℝ, B fun x ↦ weightedAction w (t.backgroundConfig x) := fun w ↦ by
    have hc : Continuous fun F : GField G C.size ↦ weightedAction w F.toConfig :=
      (continuous_weightedAction w).comp GField.continuous_toConfig
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨M, fun x _ ↦ hM (t.backgroundField x) (Set.mem_univ _)⟩
  -- the regular part
  have hreg : B fun x ↦ t.action.regularPart ϱ.couplings t.label (C.spacing 0) c.hG
      (t.backgroundConfig x) := by
    refine hsum _ fun j _ ↦ hsub (hsum _ fun z _ ↦ ?_)
      (g := fun x ↦ ((ϱ.couplings.β (j + 1) + ϱ.couplings.βc (j + 1) : ℝ) : ℂ) *
        weightedAction (t.action.cutoff (j + 1)) (t.backgroundConfig x)) ?_
    · have hj := t.label.succ_le_k j
      have hE : ∀ V : t.Field → Config N C.size,
          (∀ x ∈ s, V x ∈ ({t.backgroundConfig x, 1} : Set _)) →
          B (fun x ↦ (ϱ.couplings.E (j + 1) hj).sumIn (C.spacing 0) c.hG (t.label.Λ (j + 1)) (V x) z) ∧
          B (fun x ↦ (ϱ.couplings.Ec (j + 1) hj).sumIn (C.spacing 0) c.hG (t.label.Λ (j + 1)) (V x) z) :=
        fun V hV ↦ by
        constructor
        · refine hsum _ fun X hX ↦ ⟨c.E₀
              * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X), fun x hx ↦ ?_⟩
          obtain ⟨hXd, hz, hXΛ⟩ := by simpa only [Finset.mem_filter] using hX
          exact (hϱ.regular _ hj (Nat.succ_pos _) j.isLt).norm_le X hXd z hz _
            ((hbg x hx).regular j X hXd hXΛ (V x) (hV x hx)).1
        · refine hsum _ fun X hX ↦ ⟨c.Ec (j + 1)
              * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X), fun x hx ↦ ?_⟩
          obtain ⟨hXd, hz, hXΛ⟩ := by simpa only [Finset.mem_filter] using hX
          exact (hϱ.regularC _ hj (Nat.succ_pos _) j.isLt).norm_le X hXd z hz _
            ((hbg x hx).regular j X hXd hXΛ (V x) (hV x hx)).2
      have h1 := hE (fun x ↦ t.backgroundConfig x) fun x _ ↦ Or.inl rfl
      have h2 := hE (fun _ ↦ 1) fun x _ ↦ Or.inr rfl
      exact hadd (hsub h1.1 h2.1) (hsub h1.2 h2.2)
    · obtain ⟨M, hM⟩ := hact (t.action.cutoff (j + 1))
      exact ⟨_, fun x hx ↦ norm_mul_le_of_le le_rfl (hM x hx)⟩
  -- the `𝐑`-part and the boundary part
  have hR : B fun x ↦ t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) := by
    refine hsum _ fun j _ ↦ hsum _ fun X hX ↦ hsub ⟨c.ϱ (j + 1)
      * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X), fun x hx ↦ ?_⟩ (hconst _)
    exact (ht.rTerm j).norm_le X (Finset.mem_filter.1 hX).1 _
      ((hbg x hx).rTerm j X hX _ (Or.inl rfl))
  have hB : B fun x ↦ t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x) := by
    refine hsum _ fun j _ ↦ hsum _ fun X hX ↦ ⟨c.B₀
      * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X), fun x hx ↦ ?_⟩
    obtain ⟨ρ, hρ, -⟩ := ht.boundary j
    exact hρ.norm_le X hX (t.fluct x) (t.pending x) _ ((hbg x hx).boundary j X hX)
  obtain ⟨M₁, hM₁⟩ := hsub (hadd (hadd (hadd (hsub (hconst 0)
    (hact (invCouplingSq ϱ.couplings.coupling t.action.cutoff n))) hreg) hR) hB)
    (hconst t.action.const)
  -- the relic terms at the real arguments
  have hrel : ∀ r ∈ t.label.relics.attach, ∃ M : ℝ, ∀ x ∈ s,
      ((t.action.relic r.1 (t.label.relic_scale_le_k r.2)).term
        {(t.action.relic r.1 (t.label.relic_scale_le_k r.2)).cube}
        (PairOn.ofCurrent (C.spacing 0) c.hG _ (t.backgroundConfig x)) (t.fluct x) (t.pending x) 1
        fun i ↦ t.boundaryField x (i + 1)).re ≤ M := fun r _ ↦ by
    obtain ⟨ρ, hρ, -⟩ := ht.relic r.1 r.2
    obtain ⟨M, hM⟩ := hρ.bddAbove
    exact ⟨M, fun x hx ↦ hM (t.fluct x) (t.pending x) _ ((hbg x hx).relic r.1 r.2)
      ⟨PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) (t.isGField_backgroundConfig x),
        ht.fluct_mem x hx.1, fun _ ↦ G.carrier.one_mem,
        fun i ↦ ht.boundaryField_mem x hx.1 (i + 1)⟩⟩
  choose! M₂ hM₂ using hrel
  refine ⟨Real.exp (M₁ + ∑ r ∈ t.label.relics.attach, M₂ r), fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · rw [CoreTerm.expExponent_of_mem hx.1 hx.2, Complex.norm_exp, CoreTerm.exponent, Complex.add_re]
    refine Real.exp_le_exp.2 (add_le_add ((Complex.re_le_norm _).trans ?_) ?_)
    · rw [TermAction.eval, ← zero_sub (weightedAction _ _)]
      exact hM₁ x hx
    · rw [TermAction.relicPart, Complex.re_sum]
      exact Finset.sum_le_sum fun r hr ↦ hM₂ r hr x hx
  · rw [CoreTerm.expExponent, Set.indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

variable {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- **The identity of the step for a term of a density of an order `n ≥ 1`** (Core, `lem:step-term`
and its proof, "The identity of the step"):
`IsDensityTerm.complexIntegral_eq_integral_regionChangeSum` with `Φ` bounded
(`IsDensity.exists_norm_expExponent_le`) and the data regular on `W⁺` with the constant `δ̄_n`
by `prop:history-regular`(i) (`HistoryTests.HistoryRegular`, `IsDensityTerm.dataRegular`),
under `δ̄_j ≤ δ̄_n` for `j ≤ n` and `δ̄_n ≤ 2 L² (1 + κ_s) ε̂` (the Core: "regular with the
constant `δ̄_n ≤ 2 L² (1 + κ_s) ε̂` on the support `W⁺`", with `ε̂ = max {ε_n, δ̄_n}`).

For `n = 0` the regularity comes from the tests of the step on the supports `Ω_1^∼` (`CoreTerm.DataRegularAtStep`); the term-level identity
`IsDensityTerm.complexIntegral_eq_integral_regionChangeSum` holds for every order. -/
theorem IsDensity.complexIntegral_term_eq_integral_regionChangeSum (hϱ : ϱ.IsDensity c S)
    (i : ϱ.Index) {f : (ϱ.term i).ComponentForm} (hf : f.StateLocal)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : f.IsStepGaugeInvariant c ϱ.couplings hk) {δ : ℕ → ℝ}
    (hH : c.historyTests.HistoryRegular δ) (hn : 1 ≤ n) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc (ϱ.term i).label hk)
    (hT : T.HasReferenceFamilies) (hW : ∀ Ω, (T.W Ω).sites ⊆ (ϱ.term i).label.supportPlus)
    (hε : δ n ≤ c.historyTests.newDataConstant T.ε) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : (ϱ.term i).label.newRegions hk, (ϱ.term i).label.stepOuter Ω ⊆ (T.W Ω).sites)
    {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n) {F : GField G (C.cellNum (n + 1)) → ℝ}
    (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (ϱ.term i).complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∫ φ, (T.componentFibre hT f φ).regionChangeSum t' F (f.fibreExpExponent c ϱ.couplings φ)
        ∂f.componentMeasure :=
  (hϱ.term i).complexIntegral_eq_integral_regionChangeSum hf hint
    (hϱ.exists_norm_expExponent_le i) hΦu T hT ((((hϱ.term i).dataRegular hf hH hn hδ).mono hε).atStep hW)
    hB hN hΛ ht' hF hFb

end Density

end WilsonLoop

end CoreLean
