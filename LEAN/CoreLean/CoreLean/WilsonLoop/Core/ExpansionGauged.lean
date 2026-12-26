module

public import CoreLean.WilsonLoop.Core.AxialMinimiserBase
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.ExpansionMoveSmall
public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.LandauBoundsOn
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation

/-!
# The minimiser is a gauged move of a regular base

`HasCriticalExpansion.exists_gauge_eq_of_isMinimal` writes a minimal configuration as
`(e^{ia₀𝓗(𝔟)}U₀)^u` with an admissible `u`, up to a transformation of the determining set.  By
`lem:admissible-explicit`(iv) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) this `u` is that of
the gauged move, so that the configuration is `𝒢(𝓗(𝔟); U₀)`.  Neither statement asks that the base
be critical or in the axial gauge.

## Main statements

* `CoreLean.WilsonLoop.HasCriticalExpansion.gaugedMove_expansionForm_eq_of_isMinimal`: the gauged
  move of the base by the expansion field is the minimal configuration in the axial gauge of the
  base.
* `CoreLean.WilsonLoop.HasCriticalExpansion.axialMinimiser_apply_eq_gauge_gaugedMove`: the minimiser
  in the axial gauge is this gauged move, put in the axial gauge.

## Implementation notes

* **The normalisation of the gauged move.**  The gauged move of the Core (`def:gauged-move`) has
  trivial transports along the chains of the determining set.  `DomainSeq.gaugedMove`, upstream's,
  has those of its base.  The two agree at a base in the axial gauge; at any other base the Core's
  is the transform of `DomainSeq.gaugedMove` by `DomainSeq.axialRep U₀`, by the uniqueness of
  `lem:axial-representative`.

## References

* Core, `lem:critical-expansion`, `lem:admissible-explicit`(iv), `def:gauged-move`,
  `lem:axial-representative`, `lem:third-link-identity`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational RetainedGauge SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {P : PropagatorNumbers L K.R₂}
  {Kc : CriticalExpansionNumbers} {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W₁ : Finset (Site S.size)} {a₀v a₁v B₃ α₀ α₁ : ℝ} {Mc : ℕ} {U₀ : GField G S.size} {V : Data G S}

/-- **The gauged move of a regular base by the expansion field is the minimal configuration in the
axial gauge of the base** (Core, `lem:critical-expansion` with `lem:admissible-explicit`(iv), the
proof of `lem:third-link-identity`).  The hypotheses are those of
`HasCriticalExpansion.exists_gauge_eq_of_isMinimal` and the condition `IsMoveSmall` on the
numbers.  The right side is the minimal configuration `U₁`, continued by the base `U₀` and carried
to its axial gauge; the equality is on all bonds of the lattice. -/
theorem HasCriticalExpansion.gaugedMove_expansionForm_eq_of_isMinimal
    (h : HasCriticalExpansion K hr hG P Kc) (hKc : Kc.c₄' ≤ regAvgSmallConst G r L)
    (hKm : Kc.IsMoveSmall G L) (hD : D.FitsBlock L K.eM₁ K.R₂) (W : D.Support K.eM₁ heM₁ K.R₂)
    (hWW : W.sites ⊆ W₁)
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites)
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))))
    (HU : D.MinimiserHyp hr W₁ hG a₀v a₁v B₃) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hs : Kc.IsSmall L Mc K.M₁ α₀ α₁)
    (hU₀ : SupportField.restrict W₁ U₀ ∈ regularFields D W₁ hG α₀)
    (hV : IsRegularData hr D W₁ V a₁v) {U₁ : SupportField G W₁}
    (hU₁ : IsMinimal hr D W₁ hG a₀v V U₁) (hU₁α : U₁ ∈ regularFields D W₁ hG α₀)
    (hoff : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      U₁ ⟨b, hb⟩ = U₀ b.1 b.2)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁) :
    D.gaugedMove (D.expansionForm hG W.sites (Data.averages hr U₀) U₀ (2 * α₁) Kc.a₅
        ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer D))
        U₀.toConfig =
      ((U₁.extend U₀).gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr U₀
        (U₁.extend U₀))).toConfig := by
  have hv := D.axialRepOf_mem_detGauges (𝔱 := TransportRule.mean S hr hG) (hr := hr) U₀
    (U₁.extend U₀)
  obtain ⟨hUoff, hax, hdevF, hfam, u, A, -, -, hadm, -, -, hb, hA, hUu⟩ :=
    h.hasExpansionAt_of_isMinimal hKc hD W hWW h𝒩 HU hα₀ hα₁ hs hU₀ hV hU₁ hU₁α hoff hdev rfl
  set F := (U₁.extend U₀).gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr U₀ (U₁.extend U₀))
    with hF
  have hUr : SupportField.restrict W₁ F = U₁.gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr
      U₀ (U₁.extend U₀)) := by
    rw [hF, SupportField.restrict_gauge, SupportField.restrict_extend]
  have hdat : SupportField.restrict W₁ F ∈ fieldsWithData hr D W₁ V :=
    hUr ▸ (hU₁.gauge_of_mem_detGauges HU.two_mul_L_le HU.containsLayerBlocks hv).1.2
  have hform : Form1.cast D.size_eq_N0 (D.expansionForm hG W.sites (Data.averages hr U₀) U₀
      (2 * α₁) Kc.a₅ ((Data.averages hr F).toLayer D)) = A := by
    rw [DomainSeq.cast_expansionForm, hA]
    rfl
  -- the rows lie in the real polydisc, so that the field is one of the family
  have hα₁c := hs.α₁_le_c₅ hKm hα₀.le
  have hB := D.dataRows_mem_rowPolydisc (V := Data.averages hr F) (V₀ := Data.averages hr U₀)
    G.isLogRadius_logRadius (by positivity : 0 ≤ 2 * α₁)
    (fun c ↦ (hdevF c).trans (hα₁c.trans hKm.c₅_le_logRadius)) fun c ↦
      (DomainSeq.norm_dataRows_le ((hdevF c).trans (hα₁c.trans hKm.c₅_le_half))).trans
        (by linarith [hdevF c])
  have hpi := (hfam.complex _ (rowPolydisc_subset_rowPolydiscC hB)).1
  rw [← hA] at hpi
  have hSL : S.L = L := hD.L_eq
  have hGF : LatticeKappa.IsGField G (U₀.toConfig.cast D.size_eq_N0) := by
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hM : 0 ≤ Kc.B₂ * (Kc.Cpf * α₀ + α₁) := by
    have := hKm.Cpf_nonneg; have := hKm.B₂_nonneg; positivity
  have hnorm := landauFieldNorm_le_of_landauBoundsOn hM hGF
    (W.isWide (by have := P.collar_add_six_le_R₂; omega)) hpi hb
  rw [← DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData HU.two_mul_L_le HU.hasCollar hdat hUoff]
  refine DomainSeq.gaugedMove_eq_of_admissible HU.two_mul_L_le HU.hasCollar hα₀.le
    (hSL ▸ hs.le_moveGaugeConst hKm (hSL ▸ S.L_pos)) hU₀ (hUr ▸ gauge_mem_regularFields hU₁α _)
    (fun μ x ↦ ?_) (hform.symm ▸ hUu) hax hadm
  rw [hform, hSL]
  exact ((vectorBlockSpacing_mul_norm_le_landauFieldNorm _ A μ x).trans hnorm).trans
    (hs.bound_le_moveGaugeConst hKm hα₀.le)

/-- **The minimiser in the axial gauge is a gauged move of a regular base** (Core, the proof of
`lem:third-link-identity`), put in the axial gauge by the transformation of
`lem:axial-representative`: on the bonds of `W₁`
`U^{ax}(V) = 𝒢(𝓗(𝔟); U₀)^a`, `𝔟 = 𝖻(V, V₀)`, `a = axialRep U₀`,
with `a = 1` on the determining set, and `a = 1` if `U₀` is in the axial gauge.  The right side is
the gauged move of `def:gauged-move`, whose transports are trivial; `DomainSeq.gaugedMove` has those
of its base. -/
theorem HasCriticalExpansion.axialMinimiser_apply_eq_gauge_gaugedMove
    (h : HasCriticalExpansion K hr hG P Kc) (hKc : Kc.c₄' ≤ regAvgSmallConst G r L)
    (hKm : Kc.IsMoveSmall G L) (hD : D.FitsBlock L K.eM₁ K.R₂) (W : D.Support K.eM₁ heM₁ K.R₂)
    (hWW : W.sites ⊆ W₁)
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites)
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))))
    (HU : D.MinimiserHyp hr W₁ hG a₀v a₁v B₃) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hs : Kc.IsSmall L Mc K.M₁ α₀ α₁)
    (hU₀ : SupportField.restrict W₁ U₀ ∈ regularFields D W₁ hG α₀)
    (hV : IsRegularData hr D W₁ V a₁v)
    (hU₁α : axialMinimiser hr D W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V ∈
      regularFields D W₁ hG α₀)
    (hoff : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      axialMinimiser hr D W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ = U₀ b.1 b.2)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W₁) :
    (axialMinimiser hr D W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ : GLN) =
      ((D.gaugedMove (D.expansionForm hG W.sites (Data.averages hr U₀) U₀ (2 * α₁) Kc.a₅
        ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer D))
        U₀.toConfig).gauge fun x ↦ (D.axialRep (TransportRule.mean S hr hG) hr U₀ x : GLN))
          b.1 b.2 := by
  have hmin := HU.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hV
  have hv := D.axialRepOf_mem_detGauges (𝔱 := TransportRule.mean S hr hG) (hr := hr) U₀
    ((axialMinimiser hr D W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V).extend U₀)
  rw [h.gaugedMove_expansionForm_eq_of_isMinimal hKc hKm hD W hWW h𝒩 HU hα₀ hα₁ hs hU₀ hV hmin
      hU₁α hoff hdev,
    HU.axialMinimiser_apply_eq_gauge_axialRep hV (F := (((axialMinimiser hr D W₁ hG
      (TransportRule.mean S hr hG) a₀v a₁v V).extend U₀).gauge ⇑(D.axialRepOf
        (TransportRule.mean S hr hG) hr U₀ _))) ?_ (DomainSeq.isAxialGaugeOf_gauge_axialRepOf _ _)
      hb]
  · rfl
  · rw [SupportField.restrict_gauge, SupportField.restrict_extend]
    exact hmin.gauge_of_mem_detGauges HU.two_mul_L_le HU.containsLayerBlocks hv

end CoreLean.WilsonLoop
