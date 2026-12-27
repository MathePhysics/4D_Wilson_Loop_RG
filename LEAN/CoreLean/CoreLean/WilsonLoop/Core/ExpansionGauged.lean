module

public import CoreLean.WilsonLoop.Core.AxialMinimiserBase
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.ExpansionMoveSmall
public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.LandauBoundsOn
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation

/-!
# The minimiser is a gauged move of a regular base

`HasCriticalExpansion.exists_axialExtend_eq_gauge` writes a minimal configuration as
`(e^{ia₀𝓗(𝔟)}U₀)^u` with an admissible `u`, up to a transformation of the determining set.  By
`lem:admissible-explicit`(iv) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) this `u` is that of
the gauged move, so that the configuration is `𝒢(𝓗(𝔟); U₀)`.  Neither statement asks that the base
be critical or in the axial gauge.

## Main statements

* `CoreLean.WilsonLoop.HasCriticalExpansion.expansionFormOn_bounds`: the expansion field has its
  values in `𝔤` and is at most `B₂(C_pf α₀ + α₁)`.
* `CoreLean.WilsonLoop.HasCriticalExpansion.gaugedMove_expansionFormOn_eq`: the gauged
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
  {W : D.Support K.eM₁ heM₁ K.R₂} {W₁ : Finset (Site S.size)} {a₀v a₁v B₃ α₀ α₁ : ℝ} {Mc : ℕ}
  {U₀ : GField G S.size} {V : Data G S} {U₁ : SupportField G W₁}

/-- **The bound of the expansion field at a minimal configuration** (Core,
`lem:critical-expansion`, `eq:landau-bounds`): the field `𝓗(𝔟)` of the expansion of a minimal
configuration about a regular base has its values in `𝔤` and is at most `B₂(C_pf α₀ + α₁)` in the
units of the layers, at numbers with the property `IsMoveSmall` and with `C_pf, B₂ ≥ 0`. -/
theorem HasCriticalExpansion.expansionFormOn_bounds (h : HasCriticalExpansion K hr hG P Kc)
    (hKm : Kc.IsMoveSmall G L) (hCpf : 0 ≤ Kc.Cpf) (hB₂ : 0 ≤ Kc.B₂)
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) (μ : Fin 4)
    (x : Site S.size) :
    D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V μ x ∈ G.lie ∧
      vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) *
        ‖D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V μ x‖ ≤
          Kc.B₂ * (Kc.Cpf * α₀ + α₁) := by
  obtain ⟨u, A, -, -, -, hAG, -, hb, hA, -⟩ := h.hasExpansionAt_axialExtend hX
  have hα₀ := hX.α₀_pos.le
  have hα₁ := hX.α₁_nonneg
  have hs := hX.isSmall
  have hdev := hX.norm_averages_axialExtend_le
  -- the rows lie in the real polydisc, so that the field is one of the family
  have hα₁c := hs.α₁_le_c₅ hCpf hα₀
  have hB := D.dataRows_mem_rowPolydisc (V := Data.averages hr (D.axialExtend hr hG U₀ U₁))
    (V₀ := Data.averages hr U₀) G.isLogRadius_logRadius (by positivity : 0 ≤ 2 * α₁)
    (fun c ↦ (hdev c).trans (hα₁c.trans hKm.c₅_le_logRadius)) fun c ↦
      (DomainSeq.norm_dataRows_le ((hdev c).trans (hα₁c.trans hKm.c₅_le_half))).trans
        (by linarith [hdev c])
  have hpi := ((h.isExpansionFamilyOn hX.toIsExpansionBase).complex _
    (rowPolydisc_subset_rowPolydiscC hB)).1
  rw [← hA] at hpi
  have hGF : LatticeKappa.IsGField G (U₀.toConfig.cast D.size_eq_N0) := by
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hM : 0 ≤ Kc.B₂ * (Kc.Cpf * α₀ + α₁) := by positivity
  have hnorm := landauFieldNorm_le_of_landauBoundsOn hM hGF
    (W.isWide (by have := P.collar_add_six_le_R₂; omega)) hpi hb
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V),
    hX.cast_expansionFormOn, ← hA]
  exact ⟨hAG _ _, (vectorBlockSpacing_mul_norm_le_landauFieldNorm _ A μ _).trans hnorm⟩

/-- **The gauged move of a regular base by the expansion field is the minimal configuration in the
axial gauge of the base** (Core, `lem:critical-expansion` with `lem:admissible-explicit`(iv), the
proof of `lem:third-link-identity`), at numbers with the property `IsMoveSmall` and with
`C_pf, B₂ ≥ 0`.  The right side is the minimal configuration `U₁`, continued by the base `U₀` and
carried to its axial gauge; the equality is on all bonds of the lattice. -/
theorem HasCriticalExpansion.gaugedMove_expansionFormOn_eq (h : HasCriticalExpansion K hr hG P Kc)
    (hKm : Kc.IsMoveSmall G L) (hCpf : 0 ≤ Kc.Cpf) (hB₂ : 0 ≤ Kc.B₂)
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) :
    D.gaugedMove (D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V) U₀.toConfig =
      (D.axialExtend hr hG U₀ U₁).toConfig := by
  obtain ⟨u, A, -, -, hadm, -, -, -, hA, hUu⟩ := h.hasExpansionAt_axialExtend hX
  have hSL : S.L = L := hX.fitsBlock.L_eq
  refine DomainSeq.gaugedMove_eq_of_admissible hX.minimiserHyp.two_mul_L_le
    hX.minimiserHyp.hasCollar hX.α₀_pos.le
    (hSL ▸ hX.isSmall.le_moveGaugeConst hKm (hSL ▸ S.L_pos)) hX.base_mem
    hX.axialExtend_mem_regularFields (fun μ x ↦ ?_) (hX.cast_expansionFormOn.trans hA.symm ▸ hUu)
    hX.inAxialGauge_axialExtend hadm
  have hb := (h.expansionFormOn_bounds hKm hCpf hB₂ hX μ (x.cast D.size_eq_N0.symm)).2
  rw [Site.cast_cast_symm] at hb
  rw [Form1.cast_apply_eq]
  exact hb.trans (hSL ▸ hX.isSmall.bound_le_moveGaugeConst hKm hCpf hB₂ hX.α₀_pos.le)

/-- **The minimiser in the axial gauge is a gauged move of a regular base** (Core, the proof of
`lem:third-link-identity`), put in the axial gauge by the transformation of
`lem:axial-representative`: on the bonds of `W₁`
`U^{ax}(V) = 𝒢(𝓗(𝔟); U₀)^a`, `𝔟 = 𝖻(V, V₀)`, `a = axialRep U₀`,
with `a = 1` on the determining set, and `a = 1` if `U₀` is in the axial gauge.  The gauged move of
`def:gauged-move`, whose transports are trivial, is identified with the right side:
`DomainSeq.gaugedMove` has the transports of its base.  The setting is that of any minimal
configuration `U₁` for the data, for instance the minimiser itself. -/
theorem HasCriticalExpansion.axialMinimiser_apply_eq_gauge_gaugedMove
    (h : HasCriticalExpansion K hr hG P Kc) (hKm : Kc.IsMoveSmall G L)
    (hCpf : 0 ≤ Kc.Cpf) (hB₂ : 0 ≤ Kc.B₂)
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W₁) :
    (axialMinimiser hr D W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ : GLN) =
      ((D.gaugedMove (D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V) U₀.toConfig).gauge
        fun x ↦ (D.axialRep (TransportRule.mean S hr hG) hr U₀ x : GLN)) b.1 b.2 := by
  rw [h.gaugedMove_expansionFormOn_eq hKm hCpf hB₂ hX,
    hX.minimiserHyp.axialMinimiser_apply_eq_gauge_axialRep hX.isRegularData hX.isMinimal_axialExtend
      DomainSeq.isAxialGaugeOf_axialExtend hb]
  rfl

end CoreLean.WilsonLoop
