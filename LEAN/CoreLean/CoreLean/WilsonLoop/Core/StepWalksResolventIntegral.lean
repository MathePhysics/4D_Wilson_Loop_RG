module

public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WilsonLoop.Core.WalkFamilyIntegral
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds

/-!
# Integrals of the families of the resolvents of a step

The families of `lem:square-root-walks` and `lem:logarithm-walks` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are integrals, over the parameter `x`, of weighted
families of the resolvents `(x + Γ_S(𝐔, 𝐉))^{-1}`: `Γ^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx`
and `log(Γ/γ_r) = -∫_0^{γ_r}(x + Γ)^{-1} dx - ∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1}) dx`.  The Core
integrates on `[0, γ_r]` the family of `lem:unit-second-entry`(iii) (`IsResolventWalks`) and on
`[γ_r, ∞)` families built by Neumann series: of the resolvents for the square root, whose
constants decrease like `x^{-1}`, and of the resolvents less `x^{-1}` for the logarithm, whose
constants decrease like `x^{-2}`.

This file integrates a family on the data on `S` depending on a parameter, on a set `s` of
parameters, with constants `B(x)` depending on `x` (`IsDataParamFamilyOn`, `Core/StepWalks.lean`),
against a weight (`IsDataParamFamilyOn.isDataFamilyOn_integral`,
`IsDataParamFamilyOn.exists_isExpansion_integral`), by the general integrals of families of walk
terms (`ParamWalkTermFamily.integral`); and applies this to the families of the resolvents less
`c(x)1_S` (`IsShiftedResolventWalksOn`), of which the resolvents (`IsResolventWalksOn`) are the
case `c = 0`.

## Main statements

* `IsDataFamilyOn.integral`: the integral of families on the data on `S` is one, with the
  integrated constant.
* `IsDataFamilyOn.union`, `IsDataFamilyOn.smul`: unions and multiples of families on the data on
  `S`.
* `IsDataParamFamilyOn.isDataFamilyOn_integral`, `IsDataParamFamilyOn.isPairFunction_integral`,
  `IsDataParamFamilyOn.exists_isExpansion_integral`: the integral of a weighted family depending
  on a parameter is a family on the data on `S`, with `lem:second-entry`(i), and an expansion of
  the integral of the weighted operators.
* `IsShiftedResolventWalksOn.isExpansion_integral`: the integral of a weighted family of the
  resolvents less `c(x)1_S` is an expansion of the integral of the weighted resolvents less
  `c(x)1_S`.
* `IsResolventWalksOn.exists_union_integral`: the union of the weighted integrals of the
  resolvents on `(0, γ_r]` and of the shifted resolvents on `(γ_r, ∞)`, the families of
  `lem:square-root-walks` and `lem:logarithm-walks`.

## References

* Core, `lem:unit-second-entry`(iii), `lem:square-root-walks`, `lem:logarithm-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw rM : ℝ}

/-! ### Integrals of the families on the data on `S` -/

omit [NeZero N] in
/-- **The data with values in `𝔤^c` form a closed set**: a subspace of a finite-dimensional
space. -/
theorem isClosed_lieCData (T : SeqDom) :
    IsClosed (lieCData hG T : Set (LBond T → Matrix (Fin N) (Fin N) ℂ)) :=
  have := IsBoundedSMul.continuousSMul (α := ℂ) (β := LBond T → Matrix (Fin N) (Fin N) ℂ)
  Submodule.isClosed_of_finiteDimensional _

section Integral

variable {s : Set ℝ} {B : ℝ → ℝ} {δ : ℝ} {F : DataParamFamily hD RW N}

/-- **The integral of families on the data on `S` is a family on the data on `S`** (Core, the proof
of `lem:square-root-walks`, "The integral"): if the family at each `x` of a measurable set `s` is a
family on the data on `S` with the constants `(B(x), 0, δ)`, with `B` integrable on `s`, `δ ≥ 0`
and terms continuous on `s`, its integral over `s` is one with the constants `(∫_s B, 0, δ)`. -/
theorem IsDataFamilyOn.integral (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (B x) δ (F.eval x)) (hB : IntegrableOn B s)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (h𝔔 : IsLocalDomains G 𝔔) :
    IsDataFamilyOn hG Sb 𝔔 (∫ x in s, B x) δ (F.integral (volume.restrict s)) where
  isFamily := F.isFamily_integral hs (fun x hx ↦ (hF x hx).isFamily) hB hcont hδ h𝔔
    (dataKind_isBlockSeminorm _).toIsBlockNorm dataKind_isLocallyUniform
    (dataKind_isBlockSeminorm _) dataKind_isLocallyUniform dataKind_isLinearAction
  mapsToOn := F.mapsToOn_integral hs (isClosed_lieCData hG _)
    (fun x hx ↦ (hF x hx).mapsToOn) fun _ Φ hadm ↦ F.integrableOn_term hs
      (fun x hx ↦ (hF x hx).isFamily) hB hcont hδ (dataKind_isBlockSeminorm _).toIsBlockNorm
      (dataKind_isBlockSeminorm _).toIsBlockNorm hadm
      (dataKind_isLocallyUniform.exists_le_mul_norm Φ.U)
  isCompressedBy := F.isCompressedBy_integral hs fun x hx ↦ (hF x hx).isCompressedBy

omit [NeZero N] in
/-- **The union of two families on the data on `S` is one**, with the sum of the constants
(`WalkTermFamily.IsFamily.union`). -/
theorem IsDataFamilyOn.union {B B' δ : ℝ} {F F' : DataFamily hD RW N}
    (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (h' : IsDataFamilyOn hG Sb 𝔔 B' δ F') :
    IsDataFamilyOn hG Sb 𝔔 (B + B') δ (F.union F') where
  isFamily := h.isFamily.union h'.isFamily
  mapsToOn := h.mapsToOn.union h'.mapsToOn
  isCompressedBy := h.isCompressedBy.union h'.isCompressedBy

/-- **A multiple of a family on the data on `S` is one**, with the constants `(|w|B, 0, δ)`
(`WalkTermFamily.IsFamily.smul`). -/
theorem IsDataFamilyOn.smul {B δ : ℝ} {F : DataFamily hD RW N} (h : IsDataFamilyOn hG Sb 𝔔 B δ F)
    (w : ℂ) : IsDataFamilyOn hG Sb 𝔔 (‖w‖ * B) δ (F.smul w) where
  isFamily := h.isFamily.smul (dataKind_isBlockSeminorm _).toIsBlockNorm dataKind_isLinearAction w
  mapsToOn := h.mapsToOn.smul w
  isCompressedBy := h.isCompressedBy.smul w

namespace IsDataParamFamilyOn

variable {w : ℝ → ℂ}

/-- **The weighted family is a family on the data on `S`** at each `x ∈ s`, with the constants
`(|w(x)|B(x), 0, δ)`. -/
theorem isDataFamilyOn_smul (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F) {x : ℝ} (hx : x ∈ s) :
    IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) :=
  (h.isDataFamilyOn x hx).smul hG (w x)

/-- **The integral of a weighted family is a family on the data on `S`** (Core, the proofs of
`lem:square-root-walks` and `lem:logarithm-walks`, "The integral"), with the constants
`(∫_s |w|B, 0, δ)`, for a weight `w` continuous on a measurable set `s` with `|w|B` integrable on
`s`. -/
theorem isDataFamilyOn_integral (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F)
    (hs : MeasurableSet s) (hw : ContinuousOn w s) (hB : IntegrableOn (fun x ↦ ‖w x‖ * B x) s)
    (hδ : 0 ≤ δ) (h𝔔 : IsLocalDomains G 𝔔) :
    IsDataFamilyOn hG Sb 𝔔 (∫ x in s, ‖w x‖ * B x) δ ((F.smul w).integral (volume.restrict s)) :=
  by
  have h1 := ParamWalkTermFamily.continuousOn_smul_term hw h.continuousOn
  have h2 : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) :=
    fun _ hx ↦ h.isDataFamilyOn_smul hG hx
  exact IsDataFamilyOn.integral hG hs h2 hB h1 hδ h𝔔

omit [NeZero N] in
/-- **The integral of a weighted family depends on the second entry only**
(`lem:second-entry`(i)). -/
theorem isPairFunction_integral (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F)
    (hs : MeasurableSet s) :
    ((F.smul w).integral (volume.restrict s)).IsPairFunction G 𝔔 :=
  ParamWalkTermFamily.isPairFunction_integral hs fun x hx ↦
    (h.isPairFunction x hx).smul (w x)

/-- **The integral of a weighted family is an expansion of the integral of the weighted
operators** (Core, the proofs of `lem:square-root-walks` and `lem:logarithm-walks`: "summation and
integration may be exchanged"): at a quadruple admissible for `𝔔` whose configuration is as in
`thm:walks`, if for every `x ∈ s` the family at `x` is an expansion of `f(x, X)` for some `X` with
`P(x, X)`, then there is a choice `X(x)` of these such that `w f(·, X)` is integrable on `s` and
the integral of the family is an expansion of `∫_s w(x) f(x, X(x)) dx`.  For the resolvents, `P`
says that `X` is an inverse of `x + Γ_S(𝐔, 𝐉)` and `f(x, X)` is `X`, or `X - x^{-1}1_S`.  The
separation of the walk sequence gives the convergence of the series of the norms of the terms. -/
theorem exists_isExpansion_integral (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F)
    (hs : MeasurableSet s) (hw : ContinuousOn w s) (hB : IntegrableOn (fun x ↦ ‖w x‖ * B x) s)
    (hδ : 0 ≤ δ) (hsep : 27 * ((20 + 2 * RW) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ)
    {Op : Type*} [Nonempty Op] {P : ℝ → Op → Prop}
    {f : ℝ → Op → (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) →
      Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) →
      Matrix (Fin N) (Fin N) ℂ)}
    (hP : ∀ x ∈ s, ∃ X, P x X ∧ (F.eval x).IsExpansion Φ (f x X)) :
    ∃ X : ℝ → Op, (∀ x ∈ s, P x (X x)) ∧ IntegrableOn (fun x ↦ w x • f x (X x)) s ∧
      ((F.smul w).integral (volume.restrict s)).IsExpansion Φ (∫ x in s, w x • f x (X x)) := by
  choose! X hX using hP
  have h1 := ParamWalkTermFamily.continuousOn_smul_term hw h.continuousOn
  have h2 : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) :=
    fun _ hx ↦ h.isDataFamilyOn_smul hG hx
  have h3 : ∀ x ∈ s, ((F.smul w).eval x).IsExpansion Φ (w x • f x (X x)) :=
    fun x hx ↦ (hX x hx).2.smul (w x)
  obtain ⟨hint, hexp⟩ := ParamWalkTermFamily.isExpansion_integral hs
    (fun x hx ↦ (h2 x hx).isFamily) hB h1 hδ (dataKind_isBlockSeminorm _).toIsBlockNorm
    (dataKind_isBlockSeminorm _).toIsBlockNorm hsep
    (fun _ ↦ hΦ.admissible.mono (subset_univ _))
    (dataKind_isLocallyUniform.exists_le_mul_norm Φ.U) h3
  exact ⟨X, fun x hx ↦ (hX x hx).1, hint, hexp⟩

end IsDataParamFamilyOn

/-- **The integral of a weighted family of the shifted resolvents is an expansion of the integral
of the weighted shifted resolvents** (Core, the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`: "summation and integration may be exchanged"): at every quadruple admissible
for `𝔔` whose configuration is as in `thm:walks` and every coordinate setting of the step there,
there are inverses `X(x)` of `x + Γ_S(𝐔, 𝐉)` on the data on `S` with values in `𝔤^c` for `x ∈ s`
such that `w(X - c 1_S)` is integrable on `s` and the integral of the family is an expansion of
`∫_s w(x)(X(x) - c(x)1_S) dx` (`IsDataParamFamilyOn.exists_isExpansion_integral`). -/
theorem IsShiftedResolventWalksOn.isExpansion_integral {c w : ℝ → ℂ}
    (h : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B δ F)
    (hs : MeasurableSet s) (hw : ContinuousOn w s) (hB : IntegrableOn (fun x ↦ ‖w x‖ * B x) s)
    (hδ : 0 ≤ δ) (hsep : 27 * ((20 + 2 * RW) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : IsStepCoord S n rM Φ.U σ) :
    ∃ X : ℝ → _, (∀ x ∈ s, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (X x)) ∧
      IntegrableOn (fun x ↦ w x • (X x - c x • restrS S n Sb)) s ∧
      ((F.smul w).integral (volume.restrict s)).IsExpansion Φ
        (∫ x in s, w x • (X x - c x • restrS S n Sb)) :=
  h.exists_isExpansion_integral hG hs hw hB hδ hsep hΦ
    (f := fun x X ↦ X - c x • restrS S n Sb) fun x hx ↦ h.isExpansion x hx Φ hΦ σ hσ

/-- **The union of the weighted integrals of the resolvents on `(0, γ_r]` and of the shifted
resolvents on `(γ_r, ∞)`** (Core, the proofs of `lem:square-root-walks` and `lem:logarithm-walks`,
"The integral"): for a weight `w` continuous on `(0, ∞)`, a family of the resolvents on
`(0, γ_r]` with the constants `B₂` and a family of the resolvents less `c(x)1_S` on `(γ_r, ∞)`
with the constants `B₃`, `|w|B₂` and `|w|B₃` being integrable, there is a family on the data on
`S` with the constants `(∫_0^{γ_r} |w|B₂ + ∫_{γ_r}^∞ |w|B₃, 0, δ)`, with `lem:second-entry`(i),
which at every quadruple admissible for `𝔔` whose configuration is as in `thm:walks` and every
coordinate setting of the step there is an expansion of
`∫_0^{γ_r} w(x)X(x) dx + ∫_{γ_r}^∞ w(x)(X(x) - c(x)1_S) dx` for inverses `X(x)` of
`x + Γ_S(𝐔, 𝐉)` on the data on `S` with values in `𝔤^c` for all `x > 0`, the two integrands being
integrable.  The family is the union of the integrals of the two weighted families. -/
theorem IsResolventWalksOn.exists_union_integral {γr : ℝ} {c w : ℝ → ℂ} {B₂ B₃ : ℝ → ℝ}
    {F₂ F₃ : DataParamFamily hD RW N} (h₂ : IsResolventWalksOn hG Sb 𝔔 aw rM (Ioc 0 γr) B₂ δ F₂)
    (h₃ : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM (Ioi γr) c B₃ δ F₃) (hγr : 0 ≤ γr)
    (hw : ContinuousOn w (Ioi 0)) (hB₂ : IntegrableOn (fun x ↦ ‖w x‖ * B₂ x) (Ioc 0 γr))
    (hB₃ : IntegrableOn (fun x ↦ ‖w x‖ * B₃ x) (Ioi γr)) (hδ : 0 ≤ δ) (h𝔔 : IsLocalDomains G 𝔔)
    (hsep : 27 * ((20 + 2 * RW) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R) :
    ∃ F : DataFamily hD RW N,
      IsDataFamilyOn hG Sb 𝔔 ((∫ x in Ioc 0 γr, ‖w x‖ * B₂ x) + ∫ x in Ioi γr, ‖w x‖ * B₃ x) δ F ∧
      F.IsPairFunction G 𝔔 ∧
      ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
        ∃ X : ℝ → _, (∀ x ∈ Ioi (0 : ℝ), IsInverseOn (restrS S n Sb)
          (lieCData hG (oldSeq S n) : Set _)
          ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (X x)) ∧
        IntegrableOn (fun x ↦ w x • X x) (Ioc 0 γr) ∧
        IntegrableOn (fun x ↦ w x • (X x - c x • restrS S n Sb)) (Ioi γr) ∧
        F.IsExpansion Φ ((∫ x in Ioc 0 γr, w x • X x) +
          ∫ x in Ioi γr, w x • (X x - c x • restrS S n Sb)) := by
  have hw₂ : ContinuousOn w (Ioc 0 γr) := hw.mono fun _ hx ↦ hx.1
  have hw₃ : ContinuousOn w (Ioi γr) := hw.mono fun _ hx ↦ hγr.trans_lt hx
  refine ⟨((F₂.smul w).integral (volume.restrict (Ioc 0 γr))).union
    ((F₃.smul w).integral (volume.restrict (Ioi γr))),
    (h₂.isDataFamilyOn_integral hG measurableSet_Ioc hw₂ hB₂ hδ h𝔔).union hG
      (h₃.isDataFamilyOn_integral hG measurableSet_Ioi hw₃ hB₃ hδ h𝔔),
    (h₂.isPairFunction_integral hG measurableSet_Ioc).union
      (h₃.isPairFunction_integral hG measurableSet_Ioi), fun Φ hΦ σ hσ ↦ ?_⟩
  obtain ⟨X₂, hX₂, hint₂, hexp₂⟩ := h₂.isExpansion_integral hG measurableSet_Ioc hw₂ hB₂ hδ hsep
    hΦ hσ
  obtain ⟨X₃, hX₃, hint₃, hexp₃⟩ := h₃.isExpansion_integral hG measurableSet_Ioi hw₃ hB₃ hδ hsep
    hΦ hσ
  -- the inverses on `(0, γ_r]` and on `(γ_r, ∞)`, glued
  set X : ℝ → _ := fun x ↦ if x ≤ γr then X₂ x else X₃ x with hX_def
  have hX₂' : EqOn (fun x ↦ w x • (X₂ x - (0 : ℝ → ℂ) x • restrS S n Sb)) (fun x ↦ w x • X x)
      (Ioc 0 γr) := fun x hx ↦ by
    simp [hX_def, hx.2]
  have hX₃' : EqOn (fun x ↦ w x • (X₃ x - c x • restrS S n Sb))
      (fun x ↦ w x • (X x - c x • restrS S n Sb)) (Ioi γr) := fun x hx ↦ by
    simp [hX_def, not_le.2 (mem_Ioi.1 hx)]
  have heq₂ := setIntegral_congr_fun (μ := volume) measurableSet_Ioc hX₂'
  have heq₃ := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hX₃'
  refine ⟨X, fun x hx ↦ ?_, hint₂.congr_fun hX₂' measurableSet_Ioc,
    hint₃.congr_fun hX₃' measurableSet_Ioi, (heq₂ ▸ hexp₂).union (heq₃ ▸ hexp₃)⟩
  by_cases hxγ : x ≤ γr
  · simpa [hX_def, hxγ] using hX₂ x ⟨hx, hxγ⟩
  · simpa [hX_def, hxγ] using hX₃ x (not_le.1 hxγ)

end Integral

end CoreLean.WilsonLoop
