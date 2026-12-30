module

public import CoreLean.RetainedMinimiserComparisonTheorem
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.MinimiserComparisonDefs

/-!
# The comparison of two minimisers: the proof — `prop:comparison`, `lem:two-moves-comparison`

Upstream proves `prop:comparison` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) and
`lem:two-moves-comparison` on its sequences `SeqDom`, with numbers which depend on `L` and `G` only
(`RetainedVariational.retained_minimiser_comparison_and_two_moves`,
`RetainedMinimiserComparisonTheorem.lean`), for forms given by their construction.  This file reads
the theorem at our sequences of domains, for every block size of the second sequence, in the form
stated in `Core/MinimiserComparisonDefs.lean`.

## Main statements

* `CoreLean.RetainedVariational.isSupportedComparisonOn_retainedSupportMovedForm`: upstream's
  conclusions give a pair `(𝓗', w)` (`IsSupportedComparisonOn`).
* `CoreLean.WilsonLoop.exists_hasRestrictionComparison`: **`prop:comparison`** with
  `lem:two-moves-comparison`, for our sequences of domains, at some block size and width, and at
  all larger ones by `CoreLean.WilsonLoop.HasRestrictionComparison.mono`.
* `CoreLean.WilsonLoop.hasRestrictionComparison_of_minimiserFloors_le`,
  `CoreLean.WilsonLoop.MinimiserConstants.hasRestrictionComparison`: the proposition at the numbers
  above the floors of `thm:minimiser` (`Core/MinimiserFloors.lean`), in particular at the block size
  and the width of the theorem.

## References

* Core, `prop:comparison`, `lem:two-moves-comparison`, `thm:minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet RelativeAverage SFBounds SmallFieldBlocks WalkFamilies
  RetainedAdmissiblePair

open WilsonLoop (ComparisonConstants)

namespace RetainedVariational

/-- **Upstream's conclusions give a pair `(𝓗', w)`** (Core, `prop:comparison`(ii), (iii),
`lem:two-moves-comparison`): if upstream's `RetainedSupportComparisonAt` and
`RetainedSupportTwoMovesAt` hold for the rows `‖B‖_∞ ≤ ρ`, its `RetainedSupportMovedMinimiserAt`
(`lem:support-moved-minimiser`) for the rows of norm less than `r' > ρ`, and `thm:minimiser`(ii)
for the moved data of the real rows, then upstream's form `retainedSupportMovedForm` and its
principal admissible transformation are such a pair, with the constant `B₆ + 48e^{4δ₂}`. -/
theorem isSupportedComparisonOn_retainedSupportMovedForm {S : SeqDom} {hG : G.LieInput}
    {W₀ Ω : Set (Tor (ellT S.L S.mT))} {W₁' : Set (Site (SequenceAverages.N0 S))} {m₁ R₁ : ℕ}
    {hΩ : S.IsWide Ω} {U' U₀ : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → GLN}
    {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat}
    {F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
    {Q : ComparisonConstants} {α r' B₆ Cmm : ℝ} (hr : Q.ρ < r')
    (hB₆ : Q.B₆ = B₆ + 48 * Real.exp (4 * Q.δ₂))
    (hcomp : RetainedSupportComparisonAt S hG W₀ W₁' m₁ R₁ Ω hΩ U' U₀ V₀ D F₀ Q.a₀ α Q.ρ Q.δ₂ B₆)
    (htwo : RetainedSupportTwoMovesAt hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ Q.ρ Q.δ₂
      (B₆ + 48 * Real.exp (4 * Q.δ₂)) Q.Ctm)
    (hmove : RetainedSupportMovedMinimiserAt hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ r' Q.a₀ Cmm)
    (horb : ∀ B : LBond S → Mat, ‖B‖ ≤ Q.ρ → (∀ c, B c ∈ G.lie) →
      SupportedRegularData S (S.ef ⁻¹' W₀) (retainedBackgroundMovedData V₀ B) Q.ε' ∧
        RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W₀) (retainedBackgroundMovedData V₀ B) Q.a₀
          (Q.B₃ * Q.ε')) :
    IsSupportedComparisonOn S hG (S.ef ⁻¹' W₀) Ω V₀ U₀ Q
      (retainedSupportMovedForm hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀)
      (fun B ↦ principalAdmissibleTransformation S .mean U₀ (AverageHolo.moveC U₀
        (aC S • retainedSupportMovedForm hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ B))) := by
  obtain ⟨-, -, rfl, hcomp⟩ := hcomp
  obtain ⟨h0, hw0, hmove⟩ := hmove
  have hlt : ∀ {B : LBond S → Mat}, B ∈ rowPolydiscC G (LBond S) Q.ρ → ‖B‖ < r' :=
    fun hB ↦ hB.2.trans_lt hr
  have hR : ∀ {B : LBond S → Mat}, B ∈ rowPolydisc G (LBond S) Q.ρ →
      B ∈ rowPolydiscC G (LBond S) Q.ρ := fun hB ↦ rowPolydisc_subset_rowPolydiscC hB
  choose hA hlieC hu _ hLandau _ hAxial hdata hreal _ using
    fun B (hB : B ∈ rowPolydiscC G (LBond S) Q.ρ) ↦ hmove B (hlt hB) hB.1
  choose hlie hcarrier hadm hmin using
    fun B (hB : B ∈ rowPolydisc G (LBond S) Q.ρ) ↦ hreal B (hR hB) hB.1
  refine
    { map_zero := h0
      gauge_zero := hw0
      analyticOnNhd := hA
      analyticOnNhd_gauge := fun x B hB ↦ (hu B hB x).1
      inLandauGauge := hLandau
      isWide := hΩ
      mem_lieC := hlieC
      gauge_mem_complexified := fun B hB x ↦ (hu B hB x).2
      inAxialGauge := hAxial
      layerData_eq := hdata
      size_le := fun B hB x ↦ ?_
      sub_size_le := fun B₁ hB₁ B₂ hB₂ x ↦ ?_
      sub_second_le := fun B₁ hB₁ B₂ hB₂ x ↦ ?_
      exists_relative_move := fun B₁ hB₁ B₂ hB₂ ↦ ?_
      mem_lie := hlie
      gauge_mem_carrier := hcarrier
      admissible := hadm
      minimalField := hmin
      regularData := fun B hB ↦ (horb B hB.2 hB.1).1
      minimalOrbit := fun B hB ↦ (horb B hB.2 hB.1).2 }
  · have h := ((hcomp B hB.1 hB.2).2.2.1 (blockPoint x) x rfl).1
    rw [blockPoint_coe, sc_bc] at h
    rw [hB₆]
    refine h.trans_eq (congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_))
    rw [Finset.mem_filter, not_and, not_not] at hc
    rw [hc (Finset.mem_univ c), norm_zero, mul_zero]
  · obtain ⟨p, hx, hp, hy⟩ := exists_mem_Δy_blockPoint x
    obtain ⟨y, hyp, -, -, -, h⟩ := htwo B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2 Finset.univ
      (fun c hc ↦ absurd (Finset.mem_univ c) hc) p
    obtain rfl := hy y hyp
    rw [← hp, hB₆]
    exact (h x hx).1
  · obtain ⟨p, hx, hp, hy⟩ := exists_mem_Δy_blockPoint x
    obtain ⟨y, hyp, -, -, -, h⟩ := htwo B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2 Finset.univ
      (fun c hc ↦ absurd (Finset.mem_univ c) hc) p
    obtain rfl := hy y hyp
    rw [← hp, hB₆]
    exact (h x hx).2.2
  · choose y hy _ hmoves _ hsize using htwo B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2 Finset.univ
      (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    refine ⟨_, hmoves (determiningBlockOfFine S 0), fun x ↦ ?_⟩
    obtain ⟨p, hx, hp, hyx⟩ := exists_mem_Δy_blockPoint x
    rw [← hp, ← hyx _ (hy p), hB₆]
    exact (hsize p x hx).2.1

end RetainedVariational

/-! ### The proposition for our sequences of domains -/

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

open RetainedVariational Lattices Finset
open BlockFormDirichlet (retainedLayerBonds)

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

variable (hG : G.LieInput)

/-- **Upstream's comparison at our sequences**: upstream's conclusions at the configuration `U'` of
a field `V` whose averages at the layers are defined, for the support `S.toTorus W`, give
`IsRestrictionComparison`. -/
theorem isRestrictionComparison_of_retainedSupportComparisonAt (hr : G.IsLogRadius r) [NeZero R]
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    {V : GField G S.size} (hV : V ∈ layerAvgDomain hr D univ)
    {U' U₀ : Config N (SequenceAverages.N0 D.toSeqDom)} (hU' : U' = V.toConfig.cast D.size_eq_N0)
    {W₁' : Set (Site (SequenceAverages.N0 D.toSeqDom))} {m₁ R₁ : ℕ}
    {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : D.toSeqDom.IsWide Ω}
    {F : Form1 N (SequenceAverages.N0 D.toSeqDom) → retainedLayerBonds D.toSeqDom Ω →
      Matrix (Fin N) (Fin N) ℂ}
    {F₀ : lieForms (n := SequenceAverages.N0 D.toSeqDom) hG →
      Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {Q : ComparisonConstants} {ε ρ' B₆ Cmm : ℝ} (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hε : 0 ≤ ε) (hρ : Q.ρ < ρ') (hB₆ : Q.B₆ = B₆ + 48 * Real.exp (4 * Q.δ₂))
    (hcomp : RetainedSupportComparisonAt D.toSeqDom hG (S.toTorus W) W₁' m₁ R₁ Ω hΩ U' U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ Q.a₀ (Q.B₃ * ε) Q.ρ Q.δ₂ B₆)
    (htwo : RetainedSupportTwoMovesAt hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ Q.ρ Q.δ₂ (B₆ + 48 * Real.exp (4 * Q.δ₂)) Q.Ctm)
    (hmove : RetainedSupportMovedMinimiserAt hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ ρ' Q.a₀ Cmm)
    (horb : ∀ B : SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ Q.ρ →
      (∀ c, B c ∈ G.lie) →
      SupportedRegularData D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (retainedBackgroundMovedData (RetainedGauge.layerData D.toSeqDom U') B) Q.ε' ∧
      RetainedSupportedMinimalOrbitAt hG D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (retainedBackgroundMovedData (RetainedGauge.layerData D.toSeqDom U') B) Q.a₀
        (Q.B₃ * Q.ε')) :
    IsRestrictionComparison hG hr D W V Q ε := by
  have h := isSupportedComparisonOn_retainedSupportMovedForm hρ hB₆ hcomp htwo hmove horb
  have hdata : RetainedGauge.layerData D.toSeqDom (V.toConfig.cast D.size_eq_N0) =
      (Data.averages hr V).toLayer D :=
    (congrArg _ (GField.toConfig_cast _ _)).symm.trans (D.layerData_eq_toLayer_averages hr hV)
  obtain ⟨hmin, hreg, hU₀, -⟩ := hcomp
  subst hU₀ hU'
  rw [D.ef_preimage_toTorus, hdata] at h
  rw [D.ef_preimage_toTorus, hdata, ← SupportField.toSupported_restrict] at hmin
  rw [D.ef_preimage_toTorus, ← SupportField.toSupported_restrict] at hreg
  exact ⟨(supportedMinimalField_toSupported_iff hr hRM hW hG Q.a₀_pos.le hc).1 hmin,
    (supportedRegularField_toSupported_iff hG _ _ (mul_nonneg Q.B₃_nonneg hε)).1 hreg,
    ⟨_, _, _, h⟩⟩

/-- `prop:comparison` (`exists_hasRestrictionComparison`) for a second sequence with the block size
exactly `M₁ = L^{m₁}`, from upstream's `retained_minimiser_comparison_and_two_moves`. -/
private theorem exists_isRestrictionComparison_of_eq [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {L : ℕ} (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ (m₁ R₂ : ℕ) (Q : ComparisonConstants), 21 * L ≤ R₂ ∧ Q.a₀ ≤ regAvgSmallConst G r L ∧
      Q.εMax ≤ avgDomainConst N r L ∧
      ∀ ⦃S : Scales⦄ ⦃m₁' : m₁ ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S m₁ m₁' R'⦄
        ⦃heM₁ : m₁ ≤ S.mT + S.k⦄ (W : D'.Support m₁ heM₁ (R₂ + 1)), D'.FitsBlock L m₁ (R₂ + 1) →
        Q.ϱ ≤ ((R' * S.L ^ m₁ : ℕ) : ℝ) → Q.Compares hG hr D' W.sites := by
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, ρ, δ, B₆, ϱ, Ctm, -, hm₂, hR₁, hR₂, haV0, haMax, hεMax,
    hε', hB₃, hρ, hδ, hB₆, hCtm, hup⟩ := retained_minimiser_comparison_and_two_moves
      (SeqDom.torus L hodd hL) hG G.isClosed_mats G.isConnected_carrier 0 (le_refl (1 : ℝ))
      (regAvgSmallConst_pos G hr.pos (by omega : 0 < L))
  have hR₂' : 21 * L ≤ R₂ := by
    have h1 : 21 * L ≤ R₁ := hR₁
    have h2 : L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    nlinarith
  refine ⟨m₁, R₂, ⟨aV0, min εMax (avgDomainConst N r L), B₃, ρ, ε', B₆ + 48 * Real.exp (4 * δ), δ,
    Ctm, ϱ, haV0, lt_min hεMax (avgDomainConst_pos hr.pos (by omega : 0 < L)), hB₃, hρ, hε',
    by positivity, hδ, hCtm⟩, hR₂', haMax, min_le_right _ _, ?_⟩
  clear hR₁ hR₂
  intro S m₁' R' _ D' heM₁ W hD' hϱ e he R _ D W₁ V₁ U ε h
  obtain rfl : S.L = L := hD'.L_eq
  have hRR' : R₂ + 1 ≤ R' := by simpa using hD'.le_reblock_R
  have hU : U ∈ regularFields D W₁ hG aV0 := h.isCritical.1.1
  have hRM' : 2 * S.L ≤ R' * S.L ^ m₁ :=
    (by omega : 2 * S.L ≤ R').trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hM : 2 ≤ (R₂ + 1) * S.L ^ m₁ :=
    (by omega : 2 ≤ R₂ + 1).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hdom : U.extend 1 ∈ layerAvgDomain hr D' univ :=
    D'.mem_layerAvgDomain_univ_of_plaqDev_le hr hRM'
      (W.hasCollar hM) haV0.le haMax
      fun j hj x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields D hG haV0.le hU 1 hj
        (hx.trans (inter_subset_inter h.W_subset (h.Ω_subset j)))
  have hdata : RetainedGauge.layerData D'.toSeqDom ((U.extend 1).toConfig.cast D'.size_eq_N0) =
      (Data.averages hr (U.extend 1)).toLayer D' :=
    (congrArg _ (GField.toConfig_cast _ _)).symm.trans (D'.layerData_eq_toLayer_averages hr hdom)
  have hreg := (W.isRegularData_iff hr (by omega) hRM'
    (h.ε_le_εMax.trans (min_le_right _ _))).1 h.isRegularData
  have hval : supportedConfigValue D'.toSeqDom
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) = (U.extend 1).toConfig.cast D'.size_eq_N0 :=
    SupportField.supportedConfigValue_toSupported D.toSeqDom D.size_eq_N0 U
  have hgrid : ∃ C ⊆ Lattices.Lat (ellT D'.toSeqDom.L D'.toSeqDom.mT)
      (WalkLocal.sM D'.toSeqDom 0),
      S.toTorus W.sites = ⋃ x ∈ C, cell (WalkLocal.sM D'.toSeqDom 0) x := by
    have hsM : WalkLocal.sM D'.toSeqDom 0 = sp S.L S.k m₁ := by
      have := natCast_pow_mul_sp S.L S.k m₁ 0
      rwa [add_zero] at this
    rw [hsM]
    exact Scales.exists_toTorus_eq_biUnion_cell heM₁ W.isUnion
  have key := hup D.toSeqDom D'.toSeqDom rfl rfl rfl rfl rfl ((Nat.le_succ _).trans hRR')
    hD'.ten_mul_lt hϱ (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))) (S.toTorus W.sites)
    (W.retainedSupportWideCollar (Nat.lt_succ_self R₂))
    (DomainSeq.supportCollar_iff.2 h.hasCollar) h.two_mul_L_le hgrid
    (U.toSupported D.toSeqDom D.size_eq_N0)
    ((supportedRegularField_toSupported_iff hG _ U haV0.le).2 hU) h.isCritical.2
  replace key := key (fun j x hx ↦ ?_) (fun x hx ↦ ?_) ε h.ε_nonneg
    (h.ε_le_εMax.trans (min_le_left _ _)) ?_
  · obtain ⟨Ω, Z, U₀, hΩ, F, F₀, -, -, hcomp, htwo, ⟨r', hr', hmove⟩, horb⟩ := key
    exact isRestrictionComparison_of_retainedSupportComparisonAt hG hr hRM'
      (W.supportCollar hM) hdom hval haMax h.ε_nonneg hr' rfl hcomp htwo hmove
      fun B hB hBl ↦ ⟨(horb B hB hBl).1, (horb B hB hBl).2.1⟩
  · exact Scales.toTorus_mono (h.Ω_subset j) hx
  · replace hx := (D'.ef_preimage_toTorus W.sites).subset hx
    exact Set.image_mono (Finset.coe_subset.2 h.W_subset) hx
  · rw [D'.ef_preimage_toTorus]
    rw [← hdata] at hreg
    exact (congrArg (fun U' ↦ SupportedRegularData D'.toSeqDom _
      (RetainedGauge.layerData D'.toSeqDom U') ε) hval).mpr hreg

/-- **Comparison of two minimisers** (Core, `prop:comparison`, with `lem:two-moves-comparison`):
for `L` odd, `L ≥ 3`, the proposition holds at a block size `M₁ = L^{m₁}` and a width `R₂`, with
numbers which depend on `L` and `G` only (`HasRestrictionComparison`). -/
theorem exists_hasRestrictionComparison [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) {L : ℕ}
    (hodd : Odd L) (hL : 3 ≤ L) : ∃ m₁ R₂ : ℕ, HasRestrictionComparison hG hr L m₁ R₂ := by
  obtain ⟨m₁, R₂, Q, -, ha₀, hε, h⟩ := exists_isRestrictionComparison_of_eq hG hr hodd hL
  refine ⟨m₁, R₂ + 1, Q, ha₀, hε, fun S e' he' R' _ D' hD' heM₁ W hϱ e he R _ D W₁ V₁ U ε hX ↦ ?_⟩
  exact .of_reblock hG (hm := hD'.eM₁_le) (h (W.reblock hD'.eM₁_le) hD'.reblock
    (by rwa [DomainSeq.reblock_mul_pow S hD'.eM₁_le]) (hX.reblock hD'.eM₁_le))

/-- **`prop:comparison` holds above the floors** (Core, `prop:comparison`, for the numbers `M₁`,
`R₂` of `thm:minimiser`): for a compact connected group and `L > 1`.  The Core's `L` is odd; there
are no sequences for an even `L` (`HasRestrictionComparison.of_not_odd`). -/
theorem hasRestrictionComparison_of_minimiserFloors_le [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {L : ℕ} (hL : 1 < L) {m₁ R₂ : ℕ} (hm : (minimiserFloors G r L).1 ≤ m₁)
    (hR : (minimiserFloors G r L).2 ≤ R₂) : HasRestrictionComparison hG hr L m₁ R₂ := by
  by_cases hodd : Odd L
  swap
  · exact .of_not_odd hG hr (by omega) hodd m₁ R₂
  have hL3 : 3 ≤ L := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have h : ∃ p : ℕ × ℕ, ∀ (hG : G.LieInput) (hr : G.IsLogRadius r),
      HasRestrictionComparison hG hr L p.1 p.2 :=
    let ⟨m, R, h⟩ := exists_hasRestrictionComparison hG hr hodd hL3
    ⟨(m, R), fun _ _ ↦ h⟩
  refine HasRestrictionComparison.mono ?_ hm hR
  rw [minimiserFloors_eq]
  exact comparisonFloors_spec G r L h hG hr

/-- **`prop:comparison` holds at the numbers of `thm:minimiser`** (Core, `prop:comparison`):
the numbers are above the floors (`hasRestrictionComparison_of_minimiserFloors_le`). -/
theorem MinimiserConstants.hasRestrictionComparison [ConnectedSpace G.carrier] {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) :
    HasRestrictionComparison hG hr L K.eM₁ K.R₂ :=
  hasRestrictionComparison_of_minimiserFloors_le hG hr K.one_lt_L K.minimiserFloors_fst_le
    K.minimiserFloors_snd_le

end WilsonLoop

end CoreLean
